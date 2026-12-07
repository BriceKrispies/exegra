import Exegra.Req.Query

/-!
The request step (docs/request-simulation.md, section 5): one request delivered against a store,
through admission, input checks, the derivation (needs, load, decide, the need loop and the retry
loop) and the generic commit, to a response. The first phase that refuses ends the request and
changes nothing.

Dispatch (phase 6) is not delivered here: the events and after-commit calls of a committed change
set are returned as the entries the request queues, and nothing reacts to them yet.

Isolation is serializable: the whole request sees the store as it was when it started and commits
at its end. A conflict retry therefore decides again against the same store.
-/

namespace Exegra.Req

open Exegra.Fn

/-! ### Admission -/

inductive Membership where
  | unset
  | none
  | authenticated
  | tenant
  deriving DecidableEq, Repr

/-- One admission alternative of a contract's `auth`. -/
structure Alt where
  scheme : String
  membership : Membership := .unset
  requires : List String := []
  roles : List String := []
  deriving Repr

structure RoleDef where
  id : String
  caps : List String

structure FlagDef where
  id : String
  gates : List String
  defaultOn : Bool := false

structure TenantDef where
  id : String
  plan : Option String := none
  flags : List (String × Bool) := []

/-- A principal of the world state: the scheme it presents and its roles, each held in one tenant
or, without a tenant, platform-wide. -/
structure PrincipalDef where
  id : String
  scheme : String
  roles : List (String × Option String) := []

structure Access where
  roles : List RoleDef := []
  plans : List (String × List String) := []
  core : List String := []
  flags : List FlagDef := []
  tenants : List TenantDef := []
  principals : List PrincipalDef := []

def anonymous : PrincipalDef := { id := "anonymous", scheme := "anonymous" }

def Access.role? (A : Access) (r : String) : Option RoleDef := A.roles.find? (·.id == r)
def Access.tenant? (A : Access) (t : String) : Option TenantDef := A.tenants.find? (·.id == t)

/-- A role assignment counts in tenant `t` when it is held in `t` or platform-wide. -/
def inScope (sc t : Option String) : Bool := sc.isNone || sc == t

def holdsRole (p : PrincipalDef) (t : Option String) (r : String) : Bool :=
  p.roles.any fun (r', sc) => r' == r && inScope sc t

def member (p : PrincipalDef) (t : String) : Bool := p.roles.any fun (_, sc) => sc == some t

/-- The role through which the principal holds a capability in tenant `t`. -/
def capVia (A : Access) (p : PrincipalDef) (t : Option String) (c : String) : Option String :=
  (p.roles.find? fun (r, sc) => inScope sc t && ((A.role? r).map (·.caps.contains c)).getD false).map (·.1)

/-- The tenant's plan entitles the capability, or it is core. A request made in no tenant is not
checked against a plan. -/
def entitled (A : Access) (t : Option String) (c : String) : Bool :=
  A.core.contains c ||
    match t with
    | none => true
    | some x =>
      match (A.tenant? x).bind (·.plan) with
      | some pl => ((A.plans.lookup pl).map (·.contains c)).getD false
      | none => false

def flagOn (A : Access) (t : Option String) (f : FlagDef) : Bool :=
  match t with
  | none => f.defaultOn
  | some x => (((A.tenant? x).map (·.flags)).bind (·.lookup f.id)).getD f.defaultOn

/-- A flag gating the capability that is off for the tenant. -/
def gatedOff (A : Access) (t : Option String) (c : String) : Option String :=
  (A.flags.find? fun f => f.gates.contains c && !flagOn A t f).map (·.id)

def requireCap (A : Access) (p : PrincipalDef) (t : Option String) (c : String) : Except String String :=
  match capVia A p t c with
  | none => .error s!"requires {c}: no role of {p.id} confers it here"
  | some r =>
    if !entitled A t c then .error s!"requires {c}: the tenant's plan does not entitle it"
    else match gatedOff A t c with
      | some f => .error s!"requires {c}: flag {f} is off"
      | none => .ok s!"{c} (role {r})"

/-- One alternative: the scheme matches, the membership holds, one of the roles is held, and every
required capability is held, entitled and not gated off. Its result says through which roles. -/
def admitAlt (A : Access) (p : PrincipalDef) (t : Option String) (a : Alt) : Except String (List String) := do
  if p.scheme != a.scheme then throw s!"scheme {a.scheme}: {p.id} presents {p.scheme}"
  let mem ← match a.membership with
    | .authenticated =>
      if p.scheme == "anonymous" then .error "membership authenticated: nobody is signed in"
      else .ok ["authenticated"]
    | .tenant =>
      match t with
      | none => .error "membership tenant: the request is made in no tenant"
      | some x => if member p x then .ok [s!"member of {x}"] else .error s!"membership tenant: {p.id} is not a member of {x}"
    | _ => .ok []
  if !(a.roles.isEmpty || a.roles.any (holdsRole p t)) then throw s!"roles {a.roles}: {p.id} holds none of them"
  let caps ← a.requires.mapM (requireCap A p t)
  return mem ++ caps

structure Admitted where
  alt : Nat
  via : List String

/-- The first alternative that admits, or why each refused. -/
def admitFirst (A : Access) (p : PrincipalDef) (t : Option String) : List Alt → Nat → Except (List (Nat × String)) Admitted
  | [], _ => .error []
  | a :: as, i =>
    match admitAlt A p t a with
    | .ok via => .ok ⟨i, via⟩
    | .error why =>
      match admitFirst A p t as (i + 1) with
      | .ok r => .ok r
      | .error rs => .error ((i, why) :: rs)

/-! ### Inputs -/

def FieldDef.storedTy (f : FieldDef) : Ty := if f.optional then .option f.ty else f.ty

/-- Every input decoded against its type and checked against its constraints. -/
def checkInputs (D : List Ty) : List FieldDef → List Value → Except String (List Val)
  | [], [] => .ok []
  | f :: fs, j :: js => do
    let v ← (decodeV D 100000 f.storedTy j).mapError (s!"input {f.name}: " ++ ·)
    match constraintProblem f v.1 with
    | some why => throw s!"input {f.name}: {why}"
    | none => return v.1 :: (← checkInputs D fs js)
  | _, _ => .error "the number of inputs does not match the contract"

/-! ### Loading under row access -/

/-- One row access entry of a contract: the rows of `record` whose `field` means what it says. -/
structure RowAccess where
  record : String
  field : String
  means : Means

/-- Who makes the request and where: `tenantScoped` when the contract reads only the request's tenant. -/
structure Ctx where
  principal : Option String
  tenant : Option String
  tenantScoped : Bool

def polHolds (ctx : Ctx) (r : Row) (field : String) : Means → Bool
  | .tenant => match ctx.tenant with
    | some t => r.inner field == some (.str t)
    | none => false
  | .principal => match ctx.principal with
    | some p => r.inner field == some (.str p)
    | none => false

/-- The record's row policies: with none every row is admitted; otherwise some permissive policy
and every restrictive one must accept it, as a relational store with row security does. -/
def policiesAdmit (ctx : Ctx) (R : RecDef) (r : Row) : Bool :=
  R.policies.isEmpty ||
    ((R.policies.filter (!·.restrictive)).any (fun p => polHolds ctx r p.field p.means) &&
      (R.policies.filter (·.restrictive)).all (fun p => polHolds ctx r p.field p.means))

/-- A request may read the row: it is of the request's tenant (for a per-tenant record read by a
contract scoped to the request), every row access entry of the contract for its record holds, and
the record's row policies accept it. -/
def visible (S : Schema) (ctx : Ctx) (ra : List RowAccess) (r : Row) : Bool :=
  match S.rec? r.record with
  | none => false
  | some R =>
    (!R.perTenant || !ctx.tenantScoped || r.tenant == ctx.tenant) &&
      (ra.filter (·.record == r.record)).all (fun e => polHolds ctx r e.field e.means) &&
      policiesAdmit ctx R r

/-- A need: the rows of `record` whose `field` has the value (the built-in type `need`). -/
structure Need where
  record : String
  field : String
  value : Cell
  deriving DecidableEq, Repr

def needMatches (S : Schema) (r : Row) (n : Need) : Bool :=
  r.record == n.record &&
    match S.rec? n.record with
    | some R =>
      match R.field? n.field with
      | some fd =>
        match convCell S.D 8 fd.ty n.value with
        | some v => r.inner n.field == some v
        | none => false
      | none => false
    | none => false

/-- Where the request's query terms run: its store, read through `visible`, and its inputs. -/
def qenv (S : Schema) (ctx : Ctx) (ra : List RowAccess) (s : Store) (ins : List Val) : QEnv :=
  ⟨S, visible S ctx ra, s, ins⟩

/-- The rows the needs name and the query terms read that the request may read, in store order,
once each. -/
def load (S : Schema) (ctx : Ctx) (ra : List RowAccess) (s : Store) (ins : List Val) (ns : List Need)
    (qs : List Query) : List Row :=
  s.filter fun r => visible S ctx ra r &&
    (ns.any (needMatches S r) || qs.any fun q => (evalQ (qenv S ctx ra s ins) q).any (·.contains r))

theorem load_sound {S : Schema} {ctx : Ctx} {ra : List RowAccess} {s : Store} {ins : List Val}
    {ns : List Need} {qs : List Query} {r : Row} (h : r ∈ load S ctx ra s ins ns qs) :
    r ∈ s ∧ visible S ctx ra r = true := by
  unfold load at h
  rw [List.mem_filter, Bool.and_eq_true] at h
  exact ⟨h.1, h.2.1⟩

/-! ### Values of the built-in types -/

def cellOf : Val → Option Cell
  | .inj 0 (.rcd (.cons (.str s) .nil)) => some (.text s)
  | .inj 1 (.rcd (.cons (.int z) .nil)) => some (.int z)
  | .inj 2 (.rcd (.cons (.num q) .nil)) => some (.num q)
  | .inj 3 (.rcd (.cons (.bool b) .nil)) => some (.bool b)
  | .inj 4 (.rcd .nil) => some .absent
  | _ => none

def fieldValues (v : Val) : Option (List (String × Cell)) :=
  v.items.mapM fun x =>
    match x with
    | .rcd (.cons (.str f) (.cons c .nil)) => (cellOf c).map (f, ·)
    | _ => none

def needOf : Val → Option Need
  | .rcd (.cons (.str r) (.cons (.str f) (.cons c .nil))) => (cellOf c).map (⟨r, f, ·⟩)
  | _ => none

def needsOf (v : Val) : Option (List Need) := v.items.mapM needOf

def writeOf : Val → Option Write
  | .inj 0 (.rcd (.cons (.str r) (.cons row .nil))) => (fieldValues row).map (.insert r)
  | .inj 1 (.rcd (.cons (.str r) (.cons key (.cons set (.cons ver .nil))))) => do
    let k ← fieldValues key
    let s ← fieldValues set
    let v ← match ver with
      | .none => some Option.none
      | .some (.int n) => some (some n)
      | _ => Option.none
    return .update r k s v
  | .inj 2 (.rcd (.cons (.str r) (.cons key .nil))) => (fieldValues key).map (.delete r)
  | .inj 3 (.rcd (.cons (.str r) (.cons row (.cons set .nil)))) => do
    return .upsert r (← fieldValues row) (← fieldValues set)
  | _ => none

def eventOf : Val → Option EventOut
  | .rcd (.cons (.str e) (.cons p .nil)) => (fieldValues p).map (⟨e, ·⟩)
  | _ => none

def callOf : Val → Option CallOut
  | .rcd (.cons (.str c) (.cons p .nil)) => (fieldValues p).map (⟨c, ·⟩)
  | _ => none

def changeSetOf : Val → Option ChangeSet
  | .rcd (.cons ws (.cons es (.cons cs .nil))) => do
    return ⟨← ws.items.mapM writeOf, ← es.items.mapM eventOf, ← cs.items.mapM callOf⟩
  | _ => none

/-! ### The derivation -/

/-- Where an argument of `needs` or `decide` comes from: an input, or the loaded rows of a record
projected onto a struct's fields. -/
inductive Src where
  | input (i : Nat)
  | rows (k : Nat)

structure RowParam where
  record : String
  fields : List String

/-- How the contract's outputs come from what `decide` gives: a command's decide gives the change
set (`changes`) or a struct holding it at a field beside the outputs; a read's gives the one
output (`value`) or a struct of the outputs. -/
inductive Shape where
  | changes
  | struct (changesAt : Nat) (outs : List (String × Nat))
  | value (out : String)
  | fields (outs : List (String × Nat))

structure Deriv where
  command : Bool
  /-- The needs function; with none the derivation loads by its query terms alone. -/
  needs : Option Nat
  /-- Query terms the load phase reads in every round, beside the needs. -/
  queries : List Query := []
  needsArgs : List Src
  /-- The names of the variants of the needs function's errors, when it declares errors. -/
  needsErrs : Option (List String) := none
  decide : Nat
  decideArgs : List Src
  decideErrs : Option (List String) := none
  rowParams : List RowParam := []
  insufficient : Option Nat := none
  needRounds : Nat := 0
  retries : Nat := 0
  shape : Shape
  conflict : String := "conflict"
  fault : String := "fault"

structure Contract where
  id : String
  alts : List Alt
  inputs : List FieldDef
  tenantScoped : Bool
  rowAccess : List RowAccess := []
  deriv : Deriv

/-- What the simulation knows of a specification: its functions, its store, its access model and
the derived contracts it can run. The schema's declared types are the program's. -/
structure Sys where
  prog : Checked
  schema : Schema
  access : Access
  contracts : List Contract

/-- A request: an entry of the queue. Inputs are JSON in the core's value format. -/
structure Req where
  contract : String
  principal : Option String
  tenant : Option String
  inputs : List Value

/-- How a call of a function ended. -/
inductive FnOut where
  | value (v : Val)
  | failed (variant : Nat) (payload : Val)
  | fault (why : String)

def callFn (c : Checked) (fn : Nat) (args : List Val) : Except String (Except Err Val) :=
  match h : c.S[fn]? with
  | none => .error s!"no function {fn}"
  | some g =>
    match decodeEnv c.D g.params (args.map encodeV) with
    | .error e => .error e
    | .ok env =>
      match FEnv.none? c.D g.fps with
      | none => .error s!"function {fn} takes function arguments"
      | some φ =>
        match c.prog.calls fn g h env φ with
        | .ok v => .ok (.ok v.1)
        | .error e => .ok (.error e)

def interp (errs : Option (List String)) : Except String (Except Err Val) → FnOut
  | .error why => .fault s!"arguments: {why}"
  | .ok (.error e) => .fault e.kind
  | .ok (.ok v) =>
    match errs, v with
    | none, v => .value v
    | some _, .ok x => .value x
    | some _, .err (.inj i p) => .failed i p
    | some _, _ => .fault "the result is not a result of the declared errors"

def errName (errs : Option (List String)) (i : Nat) : String :=
  ((errs.getD [])[i]?).getD s!"error {i}"

def rowsArg (loaded : List Row) (rp : RowParam) : Val :=
  .list (Vals.ofList ((loaded.filter (·.record == rp.record)).map fun r =>
    .rcd (Vals.ofList (rp.fields.map fun f => (r.get f).getD .none))))

def argVals (ins : List Val) (loaded : List Row) (rps : List RowParam) (srcs : List Src) : List Val :=
  srcs.map fun
    | .input i => ins.getD i .unit
    | .rows k => match rps[k]? with
      | some rp => rowsArg loaded rp
      | none => .unit

/-- One round of loading and deciding. -/
structure Round where
  needs : List Need
  loaded : List Row
  note : String
  decided : Option Val := none

inductive DecideEnd where
  | value (v : Val)
  | fail (name why : String)

/-- The need loop: load, decide, and while decide fails with the insufficient variant carrying a
need not asked for yet, within `needRounds` extra needs, add it and load again. -/
def rounds (sy : Sys) (c : Contract) (ctx : Ctx) (s : Store) (ins : List Val) :
    Nat → Nat → List Need → DecideEnd × List Round
  | fuel, done, ns =>
    let d := c.deriv
    let loaded := load sy.schema ctx c.rowAccess s ins ns d.queries
    match interp d.decideErrs (callFn sy.prog d.decide (argVals ins loaded d.rowParams d.decideArgs)) with
    | .value v => (.value v, [⟨ns, loaded, "decided", some v⟩])
    | .fault why => (.fail d.fault why, [⟨ns, loaded, s!"fault {why}", none⟩])
    | .failed i p =>
      let name := errName d.decideErrs i
      let stop := (DecideEnd.fail name s!"decide failed with {name}", [(⟨ns, loaded, name, none⟩ : Round)])
      match fuel, d.insufficient, (match p with
          | .rcd (.cons x .nil) => needOf x
          | _ => none) with
      | f + 1, some k, some n =>
        if i == k && done < d.needRounds && !ns.contains n then
          let (e, rs) := rounds sy c ctx s ins f (done + 1) (ns ++ [n])
          (e, ⟨ns, loaded, s!"{name}: one more need", none⟩ :: rs)
        else stop
      | _, _, _ => stop

inductive DEnd where
  | ok (store : Store) (committed : Option ChangeSet) (outputs : List (String × Val))
  | fail (name why : String)

structure DOut where
  dend : DEnd
  rounds : List Round
  conflicts : Nat
  proposed : Option ChangeSet := none
  commitError : Option String := none

def changesOf (sh : Shape) (v : Val) : Option (ChangeSet × List (String × Val)) :=
  match sh, v with
  | .changes, v => (changeSetOf v).map (·, [])
  | .struct k outs, .rcd fs =>
    fs.toList[k]?.bind fun c => (changeSetOf c).map (·, outs.map fun (n, j) => (n, (fs.toList[j]?).getD .unit))
  | _, _ => none

def outputsOf (sh : Shape) (v : Val) : Option (List (String × Val)) :=
  match sh, v with
  | .value o, v => some [(o, v)]
  | .fields outs, .rcd fs => some (outs.map fun (n, j) => (n, (fs.toList[j]?).getD .unit))
  | _, _ => none

/-- The first needs: what the needs function gives, none without one, or how it failed. -/
def firstNeeds (sy : Sys) (c : Contract) (ins : List Val) : Except (String × String) (List Need) :=
  let d := c.deriv
  match d.needs with
  | none => .ok []
  | some fn =>
    match interp d.needsErrs (callFn sy.prog fn (argVals ins [] d.rowParams d.needsArgs)) with
    | .failed i _ => .error (errName d.needsErrs i, "needs failed")
    | .fault why => .error (d.fault, why)
    | .value nv =>
      match needsOf nv with
      | none => .error ("simulator", "needs did not give a list of needs")
      | some ns => .ok ns

/-- The derivation: needs, the need loop, then for a command the generic commit, starting over
while the commit conflicts, at most `retries` times. -/
def attempts (sy : Sys) (c : Contract) (ctx : Ctx) (s : Store) (ins : List Val) : Nat → Nat → DOut
  | fuel, conflicts =>
    let d := c.deriv
    match firstNeeds sy c ins with
    | .error (n, w) => ⟨.fail n w, [], conflicts, none, none⟩
    | .ok ns =>
        match rounds sy c ctx s ins (d.needRounds + 1) 0 ns with
        | (.fail n w, rs) => ⟨.fail n w, rs, conflicts, none, none⟩
        | (.value v, rs) =>
          if d.command then
            match changesOf d.shape v with
            | none => ⟨.fail "simulator" "decide did not give a change set", rs, conflicts, none, none⟩
            | some (cs, outs) =>
              match commit sy.schema ctx.tenant s cs with
              | .ok s' => ⟨.ok s' (some cs) outs, rs, conflicts, some cs, none⟩
              | .error (.invalid why) => ⟨.fail d.fault s!"the commit refused the change set: {why}", rs, conflicts, some cs, some why⟩
              | .error (.conflict why) =>
                match fuel with
                | f + 1 =>
                  if conflicts < d.retries then
                    let o := attempts sy c ctx s ins f (conflicts + 1)
                    { o with rounds := rs ++ o.rounds }
                  else ⟨.fail d.conflict why, rs, conflicts, some cs, some why⟩
                | 0 => ⟨.fail d.conflict why, rs, conflicts, some cs, some why⟩
          else
            match outputsOf d.shape v with
            | some outs => ⟨.ok s none outs, rs, conflicts, none, none⟩
            | none => ⟨.fail "simulator" "decide did not give the outputs", rs, conflicts, none, none⟩

/-! ### The request -/

inductive Outcome where
  | ok (response : List (String × Val))
  | refused (phase : String) (why : String)
  | error (name : String) (why : String)

def Outcome.isOk : Outcome → Bool
  | .ok _ => true
  | _ => false

/-- An entry a request queues: an event or an after-commit call of its committed change set. -/
structure Entry where
  kind : String
  name : String
  payload : List (String × Cell)

def queueOf : Option ChangeSet → List Entry
  | none => []
  | some cs => cs.events.map (fun e => ⟨"event", e.event, e.payload⟩) ++
      cs.calls.map (fun c => ⟨"call", c.contract, c.inputs⟩)

structure Out where
  outcome : Outcome
  store : Store
  queued : List Entry
  admission : Except (List (Nat × String)) Admitted
  rounds : List Round := []
  conflicts : Nat := 0
  proposed : Option ChangeSet := none
  committed : Option ChangeSet := none
  commitError : Option String := none

/-- Every row the request loaded, in every round of every attempt. -/
def Out.loaded (o : Out) : List Row := o.rounds.flatMap (·.loaded)

def Sys.contract? (sy : Sys) (id : String) : Option Contract := sy.contracts.find? (·.id == id)

def principalOf (A : Access) : Option String → Option PrincipalDef
  | none => some anonymous
  | some p => A.principals.find? (·.id == p)

def ctxOf (c : Contract) (rq : Req) : Ctx := ⟨rq.principal, rq.tenant, c.tenantScoped⟩

def refusalText (rs : List (Nat × String)) : String :=
  "; ".intercalate (rs.map fun (i, w) => s!"alternative {i}: {w}")

/-- Deliver one request: phases 1 to 5. -/
def request (sy : Sys) (s : Store) (rq : Req) : Out :=
  let refused (adm : Except (List (Nat × String)) Admitted) (phase why : String) : Out :=
    { outcome := .refused phase why, store := s, queued := [], admission := adm }
  match sy.contract? rq.contract with
  | none => refused (.error []) "contract" s!"{rq.contract} is not a derived contract the simulator runs"
  | some c =>
  match principalOf sy.access rq.principal with
  | none => refused (.error []) "admission" s!"{rq.principal.getD ""} is not a principal of the world state"
  | some p =>
  match admitFirst sy.access p rq.tenant c.alts 0 with
  | .error rs => refused (.error rs) "admission"
      (if rs.isEmpty then "the contract states no admission" else refusalText rs)
  | .ok a =>
  match checkInputs sy.prog.D c.inputs rq.inputs with
  | .error why => refused (.ok a) "inputs" why
  | .ok ins =>
    let o := attempts sy c (ctxOf c rq) s ins (c.deriv.retries + 1) 0
    match o.dend with
    | .fail n w =>
      { outcome := .error n w, store := s, queued := [], admission := .ok a, rounds := o.rounds,
        conflicts := o.conflicts, proposed := o.proposed, commitError := o.commitError }
    | .ok s' cs outs =>
      { outcome := .ok outs, store := s', queued := queueOf cs, admission := .ok a, rounds := o.rounds,
        conflicts := o.conflicts, proposed := o.proposed, committed := cs }

/-! ### The world and one step of a run -/

/-- An entry of the queue: a request, or an event or call a committed request queued. -/
inductive QEntry where
  | request (at_ : Int) (rq : Req)
  | queued (at_ : Int) (e : Entry)

/-- The configuration of a business simulation: the store, the queue and the clock. The machines'
configuration joins it with dispatch. -/
structure World where
  store : Store
  queue : List QEntry
  clock : Int

/-- Deliver the head of the queue when it is a request; its queued entries join the end of the
queue at the request's time. An event or call at the head is not delivered yet (dispatch). -/
def step (sy : Sys) (w : World) : Option (World × Out) :=
  match w.queue with
  | .request at_ rq :: rest =>
    let o := request sy w.store rq
    some ({ store := o.store, queue := rest ++ o.queued.map (.queued at_), clock := at_ }, o)
  | _ => none

/-! ### What the request step guarantees -/

section
variable {sy : Sys} {c : Contract} {ctx : Ctx} {s : Store} {ins : List Val}

theorem rounds_loaded : ∀ (fuel done : Nat) (ns : List Need),
    ∀ rd ∈ (rounds sy c ctx s ins fuel done ns).2, rd.loaded = load sy.schema ctx c.rowAccess s ins rd.needs c.deriv.queries := by
  intro fuel
  induction fuel with
  | zero =>
    intro done ns rd hrd
    simp only [rounds] at hrd
    split at hrd
    · simp at hrd; subst hrd; rfl
    · simp at hrd; subst hrd; rfl
    · simp at hrd; subst hrd; rfl
  | succ f ih =>
    intro done ns rd hrd
    rw [rounds] at hrd
    simp only at hrd
    split at hrd
    · simp at hrd; subst hrd; rfl
    · simp at hrd; subst hrd; rfl
    · split at hrd
      · split at hrd
        · simp only [List.mem_cons] at hrd
          rcases hrd with h | h
          · subst h; rfl
          · rename_i hf _ _ _
            have : f = _ := Nat.succ.inj hf
            subst this
            exact ih _ _ rd h
        · simp at hrd; subst hrd; rfl
      · simp at hrd; subst hrd; rfl

theorem rounds_mem {fuel done : Nat} {ns : List Need} {e : DecideEnd} {rs : List Round}
    (h : rounds sy c ctx s ins fuel done ns = (e, rs)) :
    ∀ rd ∈ rs, rd.loaded = load sy.schema ctx c.rowAccess s ins rd.needs c.deriv.queries := by
  intro rd hrd
  have := rounds_loaded (sy := sy) (c := c) (ctx := ctx) (s := s) (ins := ins) fuel done ns rd
  rw [h] at this
  exact this hrd

theorem attempts_loaded : ∀ (fuel conflicts : Nat),
    ∀ rd ∈ (attempts sy c ctx s ins fuel conflicts).rounds,
      rd.loaded = load sy.schema ctx c.rowAccess s ins rd.needs c.deriv.queries := by
  intro fuel
  induction fuel with
  | zero =>
    intro conflicts rd hrd
    rw [attempts] at hrd
    simp only at hrd
    split at hrd
    · simp at hrd
    · split at hrd
      · rename_i heq; exact rounds_mem heq rd hrd
      · rename_i heq
        split at hrd
        · split at hrd
          · exact rounds_mem heq rd hrd
          · split at hrd <;> exact rounds_mem heq rd hrd
        · split at hrd <;> exact rounds_mem heq rd hrd
  | succ f ih =>
    intro conflicts rd hrd
    rw [attempts] at hrd
    simp only at hrd
    split at hrd
    · simp at hrd
    · split at hrd
      · rename_i heq; exact rounds_mem heq rd hrd
      · rename_i heq
        split at hrd
        · split at hrd
          · exact rounds_mem heq rd hrd
          · split at hrd
            · exact rounds_mem heq rd hrd
            · exact rounds_mem heq rd hrd
            · split at hrd
              · simp only [List.mem_append] at hrd
                rcases hrd with h | h
                · exact rounds_mem heq rd h
                · exact ih _ rd h
              · exact rounds_mem heq rd hrd
        · split at hrd <;> exact rounds_mem heq rd hrd

theorem attempts_ok : ∀ (fuel conflicts : Nat) {s' : Store} {cs : Option ChangeSet}
    {outs : List (String × Val)}, (attempts sy c ctx s ins fuel conflicts).dend = .ok s' cs outs →
      (cs = none ∧ s' = s) ∨ (∃ x, cs = some x ∧ commit sy.schema ctx.tenant s x = .ok s') := by
  intro fuel
  induction fuel with
  | zero =>
    intro conflicts s' cs outs h
    rw [attempts] at h
    simp only at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · split at h
          · simp at h
          · split at h
            · rename_i hc; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr ⟨_, rfl, hc⟩
            · simp at h
            · simp at h
        · split at h
          · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl⟩
          · simp at h
  | succ f ih =>
    intro conflicts s' cs outs h
    rw [attempts] at h
    simp only at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · split at h
          · simp at h
          · split at h
            · rename_i hc; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr ⟨_, rfl, hc⟩
            · simp at h
            · split at h
              · exact ih _ h
              · simp at h
        · split at h
          · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl⟩
          · simp at h

end

/-- The store a request leaves: the store it started from, or a commit of the change set it
committed, made in the request's tenant. -/
theorem request_store (sy : Sys) (s : Store) (rq : Req) :
    (request sy s rq).store = s ∨
      ∃ x, (request sy s rq).committed = some x ∧ commit sy.schema rq.tenant s x = .ok (request sy s rq).store := by
  unfold request
  split
  · exact Or.inl rfl
  · rename_i c _
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · rename_i ins _
          dsimp only
          split
          · exact Or.inl rfl
          · rename_i s' cs outs hd
            rcases attempts_ok _ _ hd with ⟨rfl, rfl⟩ | ⟨x, rfl, hx⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨x, rfl, hx⟩

/-- **Refusal is inert.** A request that does not end with a response (refused at admission or at
its inputs, or ending with an error in its derivation or its commit) leaves the store as it was
and queues nothing. -/
theorem request_refusal_inert (sy : Sys) (s : Store) (rq : Req)
    (h : (request sy s rq).outcome.isOk = false) :
    (request sy s rq).store = s ∧ (request sy s rq).queued = [] := by
  revert h
  unfold request
  split
  · intro _; exact ⟨rfl, rfl⟩
  · split
    · intro _; exact ⟨rfl, rfl⟩
    · split
      · intro _; exact ⟨rfl, rfl⟩
      · split
        · intro _; exact ⟨rfl, rfl⟩
        · dsimp only
          split
          · intro _; exact ⟨rfl, rfl⟩
          · intro h; simp [Outcome.isOk] at h

/-- **Atomic commit.** The store after a request is the store before it, or the store before it
with the whole change set of the request applied, write after write. -/
theorem request_atomic (sy : Sys) (s : Store) (rq : Req) :
    (request sy s rq).store = s ∨
      ∃ x, (request sy s rq).committed = some x ∧
        applyWrites sy.schema rq.tenant s x.writes = .ok (request sy s rq).store := by
  rcases request_store sy s rq with h | ⟨x, hx, hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hx, commit_applies hc⟩

/-- **Rules preserved.** A store that satisfies every record rule before a request does after it. -/
theorem request_rules_preserved (sy : Sys) (s : Store) (rq : Req) (h : rulesOk sy.schema s = true) :
    rulesOk sy.schema (request sy s rq).store = true := by
  rcases request_store sy s rq with h' | ⟨x, _, hc⟩
  · rw [h']; exact h
  · exact commit_rules hc

/-- **Tenant isolation.** A request made in tenant `x` changes no row of another tenant and no
shared row. -/
theorem request_tenant_isolation (sy : Sys) (s : Store) (rq : Req) {x : String} (ht : rq.tenant = some x) :
    others x (request sy s rq).store = others x s := by
  rcases request_store sy s rq with h | ⟨cs, _, hc⟩
  · rw [h]
  · rw [ht] at hc; exact commit_others hc

/-- **Row access respected.** Every row a request loads, in every round and every retry, is a row
of the store the request started from that its contract may read: of the request's tenant (for a
contract scoped to it), admitted by every row access entry of the contract and by the record's row
policies. `decide` is given only rows `load` returned. -/
theorem request_row_access (sy : Sys) (s : Store) (rq : Req) {c : Contract}
    (hc : sy.contract? rq.contract = some c) :
    ∀ r ∈ (request sy s rq).loaded, r ∈ s ∧ visible sy.schema (ctxOf c rq) c.rowAccess r = true := by
  intro r hr
  unfold request at hr
  rw [hc] at hr
  simp only at hr
  split at hr
  · simp [Out.loaded] at hr
  · split at hr
    · simp [Out.loaded] at hr
    · split at hr
      · simp [Out.loaded] at hr
      · split at hr <;>
        · simp only [Out.loaded, List.mem_flatMap] at hr
          obtain ⟨rd, hrd, hrr⟩ := hr
          rw [attempts_loaded _ _ rd hrd] at hrr
          exact load_sound hrr

/-- A row a request scoped to its tenant may read, of a per-tenant record, is of that tenant. -/
theorem visible_tenant {S : Schema} {ctx : Ctx} {ra : List RowAccess} {r : Row} {R : RecDef}
    (hv : visible S ctx ra r = true) (hR : S.rec? r.record = some R) (hp : R.perTenant = true)
    (hs : ctx.tenantScoped = true) : r.tenant = ctx.tenant := by
  unfold visible at hv
  rw [hR] at hv
  simp only [hp, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1.1

/-- **Query reads are visible reads.** Every row of every tuple a query term of a request gives,
joins and filters included, is a row of the store its contract may read. -/
theorem request_query_reads (sy : Sys) (s : Store) (rq : Req) (c : Contract) (ins : List Val)
    (q : Query) : ∀ t ∈ evalQ (qenv sy.schema (ctxOf c rq) c.rowAccess s ins) q, ∀ r ∈ t,
      r ∈ s ∧ visible sy.schema (ctxOf c rq) c.rowAccess r = true :=
  fun t ht => evalQ_sound _ q t ht

/-- **Tenant-scoped reads.** A request to a contract scoped to its tenant loads, by needs or by
query terms, no row of a per-tenant record that belongs to another tenant. -/
theorem request_tenant_reads (sy : Sys) (s : Store) (rq : Req) {c : Contract}
    (hc : sy.contract? rq.contract = some c) (hs : c.tenantScoped = true) :
    ∀ r ∈ (request sy s rq).loaded, ∀ R, sy.schema.rec? r.record = some R → R.perTenant = true →
      r.tenant = rq.tenant :=
  fun r hr _ hR hp => visible_tenant (request_row_access sy s rq hc r hr).2 hR hp hs

end Exegra.Req
