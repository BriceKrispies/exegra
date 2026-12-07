import Exegra.Fn.Check

/-!
The store of a request simulation and its generic commit (docs/request-simulation.md, sections 3
and 4): rows of records held per tenant or shared, the record rules a store must satisfy, change
sets as data, and the commit that applies a change set to a store all at once or not at all.

Field values are values of the business-language core (`Exegra.Fn.Val`), so a row a decision
reads and a value it computes are one domain. A record's field types are core types of the
program's table of declared types; an optional field holds `none` or `some v`.

The rules are checked by one function, `violations`: the commit refuses a result that has any, and
a world state that has any is refused before a simulation starts.
-/

namespace Exegra.Req

open Exegra.Fn

/-- A value a change set writes into a field: the built-in type `cell` (`Text`, `Int`, `Num`,
`Bool`, `Absent`), read from the core value by variant position. -/
inductive Cell where
  | text (s : String)
  | int (z : Int)
  | num (q : Rat)
  | bool (b : Bool)
  | absent
  deriving DecidableEq, Repr

/-- A field of a record, or an input of a contract: its core type and the constraints a value meets. -/
structure FieldDef where
  name : String
  ty : Ty
  optional : Bool := false
  refersTo : Option String := none
  min : Option Rat := none
  max : Option Rat := none
  minLength : Option Nat := none
  maxLength : Option Nat := none
  deriving Repr

/-- How a row policy (or a row access entry of a contract) decides a row: its field equals the
request's tenant, or the principal making the request. -/
inductive Means where
  | tenant
  | principal
  deriving DecidableEq, Repr

/-- A row policy for reading: permissive policies admit a row when any admits it, restrictive ones
when every one does. -/
structure Pol where
  name : String
  field : String
  means : Means
  restrictive : Bool := false
  deriving Repr

/-- A record of the store. `perTenant` rows carry their tenant; shared rows carry none. -/
structure RecDef where
  id : String
  perTenant : Bool
  fields : List FieldDef
  key : List String
  unique : List (List String) := []
  version : Option String := none
  policies : List Pol := []
  deriving Repr

structure Schema where
  D : List Ty
  recs : List RecDef

def Schema.rec? (S : Schema) (id : String) : Option RecDef := S.recs.find? (·.id == id)

def RecDef.field? (R : RecDef) (f : String) : Option FieldDef := R.fields.find? (·.name == f)

/-- A row: the record it belongs to, its tenant (none for a shared record) and its field values. -/
structure Row where
  record : String
  tenant : Option String
  vals : List (String × Val)
  deriving DecidableEq, Repr

abbrev Store := List Row

def Row.get (r : Row) (f : String) : Option Val := r.vals.lookup f

/-- The value of a field with an option unwrapped: what a reference, a need or a policy compares. -/
def Row.inner (r : Row) (f : String) : Option Val :=
  match r.get f with
  | some (.some v) => some v
  | some .none => none
  | x => x

/-! ### Values written by a change set -/

/-- The variant of a sum of unit variants (an enum) with the name `n`. -/
def enumIdx : TyFields → String → Nat → Option Nat
  | .nil, _, _ => none
  | .cons m (.record .nil) rest, n, i => if m == n then some i else enumIdx rest n (i + 1)
  | .cons _ _ rest, n, i => enumIdx rest n (i + 1)

/-- A cell as a value of a field's type, or none when it is not one. -/
def convCell (D : List Ty) : Nat → Ty → Cell → Option Val
  | _, .str, .text s => some (.str s)
  | _, .int lo hi, .int z => if lo ≤ z ∧ z ≤ hi then some (.int z) else none
  | _, .num, .num q => some (.num q)
  | _, .num, .int z => some (.num z)
  | _, .bool, .bool b => some (.bool b)
  | _, .sum vs, .text s => (enumIdx vs s 0).map fun i => .inj i (.rcd .nil)
  | n + 1, .named i, c =>
    match D[i]? with
    | some t => convCell D n t c
    | none => none
  | _, _, _ => none

/-- A cell as the stored value of a field: an optional field holds `none` or `some v`. -/
def FieldDef.conv (D : List Ty) (f : FieldDef) (c : Cell) : Option Val :=
  if f.optional then
    match c with
    | .absent => some .none
    | c => (convCell D 8 f.ty c).map .some
  else convCell D 8 f.ty c

/-- Whether a value has a field type the store holds (text, integers in range, numbers, booleans,
enum values). -/
def fits (D : List Ty) : Nat → Ty → Val → Bool
  | _, .str, .str _ => true
  | _, .int lo hi, .int z => decide (lo ≤ z ∧ z ≤ hi)
  | _, .num, .num _ => true
  | _, .bool, .bool _ => true
  | _, .sum vs, .inj i (.rcd .nil) =>
    match vs.get? i with
    | some (.record .nil) => true
    | _ => false
  | n + 1, .named i, v =>
    match D[i]? with
    | some t => fits D n t v
    | none => false
  | _, _, _ => false

def FieldDef.fitsStored (D : List Ty) (f : FieldDef) (v : Val) : Bool :=
  if f.optional then
    match v with
    | .none => true
    | .some x => fits D 8 f.ty x
    | _ => false
  else fits D 8 f.ty v

/-! ### The record rules -/

/-- A broken record rule: which rule, where, and why. -/
structure Violation where
  rule : String
  record : String
  field : String := ""
  row : String := ""
  detail : String
  deriving Repr

/-- Whether a violation is one a concurrent commit could cause (a key, unique set or reference),
which the derivation retries as its conflict, rather than a change set that is wrong in itself. -/
def Violation.conflict (v : Violation) : Bool :=
  v.rule == "key" || v.rule == "unique" || v.rule == "reference"

def valText (v : Val) : String := Json.write (encodeV v)

/-- A row named by its record, tenant and key. -/
def rowLabel (R : RecDef) (r : Row) : String :=
  let ks := R.key.map fun k => ((r.get k).map valText).getD "?"
  let t := match r.tenant with
    | some t => t ++ ", "
    | none => ""
  s!"{r.record}[{t}{", ".intercalate ks}]"

def ratOf : Val → Option Rat
  | .int z => some z
  | .num q => some q
  | _ => none

def unwrapOpt : Val → Option Val
  | .none => none
  | .some v => some v
  | v => some v

/-- The constraints of a field on a present value. -/
def constraintProblem (f : FieldDef) (v : Val) : Option String :=
  match unwrapOpt v with
  | none => none
  | some x =>
    let lo := match f.min, ratOf x with
      | some m, some q => if q < m then some s!"{valText x} is below the minimum {m}" else none
      | _, _ => none
    let hi := match f.max, ratOf x with
      | some m, some q => if m < q then some s!"{valText x} is above the maximum {m}" else none
      | _, _ => none
    let len := match x with
      | .str s =>
        match f.minLength, f.maxLength with
        | some m, _ => if s.length < m then some s!"{valText x} is shorter than {m}" else
            match f.maxLength with
            | some k => if k < s.length then some s!"{valText x} is longer than {k}" else none
            | none => none
        | none, some k => if k < s.length then some s!"{valText x} is longer than {k}" else none
        | none, none => none
      | _ => none
    lo <|> hi <|> len

/-- The problems of one field of a row: missing, of the wrong type, out of its constraints, or a
reference that does not resolve within the row's tenant (or anywhere, for a shared target). -/
def fieldViolations (S : Schema) (s : Store) (R : RecDef) (r : Row) (f : FieldDef) : List Violation :=
  let lbl := rowLabel R r
  match r.get f.name with
  | none => [{ rule := "missing", record := R.id, field := f.name, row := lbl,
               detail := s!"{lbl} has no value for the required field {f.name}" }]
  | some v =>
    if !f.fitsStored S.D v then
      [{ rule := "type", record := R.id, field := f.name, row := lbl,
         detail := s!"{lbl}: {valText v} is not a value of the type of {f.name}" }]
    else
      let c := match constraintProblem f v with
        | some why => [{ rule := "constraint", record := R.id, field := f.name, row := lbl,
                         detail := s!"{lbl}.{f.name}: {why}" }]
        | none => []
      let ref := match f.refersTo, r.inner f.name with
        | some q, some x =>
          match S.rec? q with
          | some Q =>
            match Q.key with
            | [k] =>
              if s.any (fun y => y.record == q && (!Q.perTenant || y.tenant == r.tenant) && y.get k == some x)
              then []
              else [{ rule := "reference", record := R.id, field := f.name, row := lbl,
                      detail := s!"{lbl}.{f.name} = {valText x} refers to no {q}{if Q.perTenant then " of the same tenant" else ""}" }]
            | _ => [{ rule := "reference", record := R.id, field := f.name, row := lbl,
                      detail := s!"{lbl}.{f.name} refers to {q}, whose key is not one field" }]
          | none => [{ rule := "unknown-record", record := q, field := f.name, row := lbl,
                       detail := s!"{lbl}.{f.name} refers to {q}, which is not a record of the store" }]
        | _, _ => []
      c ++ ref

/-- The problems of one row: its record, its tenant, unknown fields, and each field. -/
def rowViolations (S : Schema) (s : Store) (r : Row) : List Violation :=
  match S.rec? r.record with
  | none => [{ rule := "unknown-record", record := r.record, detail := s!"{r.record} is not a record of the store" }]
  | some R =>
    let lbl := rowLabel R r
    let tenant := match R.perTenant, r.tenant with
      | true, none => [{ rule := "tenant", record := R.id, row := lbl,
                         detail := s!"{lbl}: {R.id} is held per tenant and the row has no tenant" : Violation }]
      | false, some t => [{ rule := "tenant", record := R.id, row := lbl,
                            detail := s!"{lbl}: {R.id} is shared and the row names tenant {t}" }]
      | _, _ => []
    let unknown := (r.vals.filter fun (n, _) => (R.field? n).isNone).map fun (n, _) =>
      ({ rule := "unknown-field", record := R.id, field := n, row := lbl,
         detail := s!"{lbl}: {n} is not a field of {R.id}" } : Violation)
    tenant ++ unknown ++ R.fields.flatMap (fieldViolations S s R r)

def nodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- No two rows of the record (in one tenant) agree on the fields; a row with an absent value in
them is not compared, as a relational store compares nulls. -/
def distinct (rows : List Row) (fs : List String) : Bool :=
  nodupB ((rows.filter fun r => fs.all fun f => match r.get f with
      | some .none | none => false
      | _ => true).map fun r => (r.tenant, fs.map r.get))

def setViolations (s : Store) (R : RecDef) : List Violation :=
  let rows := s.filter (·.record == R.id)
  let k := if distinct rows R.key then [] else
    [{ rule := "key", record := R.id, detail := s!"two rows of {R.id} have the same key {R.key}" : Violation }]
  k ++ R.unique.filterMap fun u => if distinct rows u then none else
    some { rule := "unique", record := R.id, detail := s!"two rows of {R.id} agree on the unique set {u}" }

/-- Every broken record rule of a store, rows first. -/
def violations (S : Schema) (s : Store) : List Violation :=
  s.flatMap (rowViolations S s) ++ S.recs.flatMap (setViolations s)

/-- The store satisfies every record rule. -/
def rulesOk (S : Schema) (s : Store) : Bool := (violations S s).isEmpty

/-! ### Change sets and the generic commit -/

inductive Write where
  | insert (record : String) (row : List (String × Cell))
  | update (record : String) (key : List (String × Cell)) (set : List (String × Cell)) (version : Option Int)
  | delete (record : String) (key : List (String × Cell))
  /-- Insert `row`, or, when a row with its key is already there, set `set` on that row (an
  insert with a conflict clause). The version is bumped and not checked. -/
  | upsert (record : String) (row : List (String × Cell)) (set : List (String × Cell))
  deriving DecidableEq, Repr

structure EventOut where
  event : String
  payload : List (String × Cell)
  deriving DecidableEq, Repr

structure CallOut where
  contract : String
  inputs : List (String × Cell)
  deriving DecidableEq, Repr

/-- A change set: what a decision changes, raises and starts, as data (section 4). -/
structure ChangeSet where
  writes : List Write
  events : List EventOut
  calls : List CallOut
  deriving DecidableEq, Repr

/-- Why a commit failed: a conflict (a key, unique set, reference, constraint, version, or a row
that is no longer there), which the derivation may retry, or an ill-formed write. -/
inductive CommitErr where
  | conflict (why : String)
  | invalid (why : String)
  deriving DecidableEq, Repr

/-- The tenant a write to record `R` lands in: the request's for a per-tenant record. A shared
record is written only by a request made in no tenant, so a tenant's request writes only its rows. -/
def writeTenant (R : RecDef) (t : Option String) : Except CommitErr (Option String) :=
  if R.perTenant then
    match t with
    | some x => .ok (some x)
    | none => .error (.invalid s!"{R.id} is held per tenant and the request is made in no tenant")
  else
    match t with
    | none => .ok none
    | some x => .error (.invalid s!"{R.id} is shared, and a request made in tenant {x} does not write it")

def recOf (S : Schema) (id : String) : Except CommitErr RecDef :=
  match S.rec? id with
  | some R => .ok R
  | none => .error (.invalid s!"{id} is not a record of the store")

def cellField (S : Schema) (R : RecDef) (f : String) (c : Cell) : Except CommitErr Val :=
  match R.field? f with
  | none => .error (.invalid s!"{f} is not a field of {R.id}")
  | some fd =>
    match fd.conv S.D c with
    | some v => .ok v
    | none => .error (.invalid s!"{repr c} is not a value of {R.id}.{f}")

/-- The values of an inserted row, in field order; the version field starts at 1 when not given. -/
def buildRow (S : Schema) (R : RecDef) (cells : List (String × Cell)) : Except CommitErr (List (String × Val)) := do
  for (n, _) in cells do
    if (R.field? n).isNone then throw (.invalid s!"{n} is not a field of {R.id}")
  R.fields.mapM fun f =>
    match cells.lookup f.name with
    | some c => do return (f.name, ← cellField S R f.name c)
    | none =>
      if R.version == some f.name then .ok (f.name, .int 1)
      else if f.optional then .ok (f.name, .none)
      else .error (.invalid s!"the insert into {R.id} gives no value for the required field {f.name}")

/-- Whether a row is the one a key names, in the tenant a write lands in. -/
def keyMatch (S : Schema) (R : RecDef) (tw : Option String) (key : List (String × Cell)) (r : Row) : Bool :=
  r.record == R.id && r.tenant == tw &&
    key.all fun (f, c) =>
      match R.field? f with
      | some fd => match fd.conv S.D c with
        | some v => r.get f == some v
        | none => false
      | none => false

def keyShape (R : RecDef) (key : List (String × Cell)) : Except CommitErr Unit :=
  if key.length == R.key.length && R.key.all (fun k => (key.lookup k).isSome) then .ok ()
  else .error (.invalid s!"a key of {R.id} gives exactly its key fields {R.key}")

/-- The one row a key names, or a conflict: the row is not there (another commit removed it). -/
def target (S : Schema) (R : RecDef) (tw : Option String) (key : List (String × Cell)) (s : Store) :
    Except CommitErr Row :=
  match s.filter (keyMatch S R tw key) with
  | [r] => .ok r
  | [] => .error (.conflict s!"no row of {R.id} has the key {repr key}")
  | _ => .error (.conflict s!"several rows of {R.id} have the key {repr key}")

def setVals (vals : List (String × Val)) (f : String) (v : Val) : List (String × Val) :=
  vals.map fun (n, x) => if n == f then (n, v) else (n, x)

def bumpVersion (R : RecDef) (vals : List (String × Val)) : List (String × Val) :=
  match R.version with
  | some vf =>
    match vals.lookup vf with
    | some (.int n) => setVals vals vf (.int (n + 1))
    | _ => vals
  | none => vals

/-- The values of an updated row: the fields set (never a key field), the version checked and bumped. -/
def updatedVals (S : Schema) (R : RecDef) (r : Row) (set : List (String × Cell)) (version : Option Int) :
    Except CommitErr (List (String × Val)) := do
  match version, R.version with
  | some n, some vf =>
    if r.get vf != some (.int n) then
      throw (.conflict s!"{rowLabel R r} is at version {((r.get vf).map valText).getD "?"}, not {n}")
  | some _, none => throw (.invalid s!"{R.id} has no version field to check")
  | none, _ => pure ()
  let mut vals := r.vals
  for (f, c) in set do
    if R.key.contains f then throw (.invalid s!"an update of {R.id} sets the key field {f}")
    let v ← cellField S R f c
    vals := setVals vals f v
  return bumpVersion R vals

/-- The key of an upserted row: its key fields, as the row gives them. -/
def rowKey (R : RecDef) (row : List (String × Cell)) : Except CommitErr (List (String × Cell)) :=
  R.key.mapM fun k =>
    match row.lookup k with
    | some c => .ok (k, c)
    | none => .error (.invalid s!"the upsert into {R.id} gives no value for the key field {k}")

/-- Apply one write. -/
def applyWrite (S : Schema) (t : Option String) (s : Store) : Write → Except CommitErr Store
  | .insert rec cells => do
    let R ← recOf S rec
    let tw ← writeTenant R t
    let vals ← buildRow S R cells
    return s ++ [{ record := rec, tenant := tw, vals }]
  | .update rec key set version => do
    let R ← recOf S rec
    let tw ← writeTenant R t
    keyShape R key
    let r ← target S R tw key s
    let vals ← updatedVals S R r set version
    return s.map fun x => if keyMatch S R tw key x then { r with vals } else x
  | .delete rec key => do
    let R ← recOf S rec
    let tw ← writeTenant R t
    keyShape R key
    let _ ← target S R tw key s
    return s.filter fun x => !keyMatch S R tw key x
  | .upsert rec row set => do
    let R ← recOf S rec
    let tw ← writeTenant R t
    let key ← rowKey R row
    match s.filter (keyMatch S R tw key) with
    | [] =>
      let vals ← buildRow S R row
      return s ++ [{ record := rec, tenant := tw, vals }]
    | [r] =>
      let vals ← updatedVals S R r set none
      return s.map fun x => if keyMatch S R tw key x then { r with vals } else x
    | _ => throw (.conflict s!"several rows of {R.id} have the key {repr key}")

/-- Apply the writes in order; the first that fails fails them all. -/
def applyWrites (S : Schema) (t : Option String) : Store → List Write → Except CommitErr Store
  | s, [] => .ok s
  | s, w :: ws => do
    let s' ← applyWrite S t s w
    applyWrites S t s' ws

/-- The generic commit: apply the writes, then check every record rule on the result. A broken
key, unique set or reference is a conflict, which a retry may clear; any other broken rule (a type,
a constraint, a tenant) is a change set the commit refuses outright. -/
def commit (S : Schema) (t : Option String) (s : Store) (cs : ChangeSet) : Except CommitErr Store := do
  let s' ← applyWrites S t s cs.writes
  match violations S s' with
  | [] => .ok s'
  | v :: _ => .error (if v.conflict then .conflict v.detail else .invalid v.detail)

/-! ### What the commit guarantees -/

/-- A successful commit leaves a store that satisfies every record rule: the commit checks them on
its result. -/
theorem commit_rules {S : Schema} {t : Option String} {s s' : Store} {cs : ChangeSet}
    (h : commit S t s cs = .ok s') : rulesOk S s' = true := by
  unfold commit at h
  cases ha : applyWrites S t s cs.writes with
  | error e => rw [ha] at h; cases h
  | ok s₁ =>
    rw [ha] at h
    simp only [bind, Except.bind] at h
    cases hv : violations S s₁ with
    | nil =>
      rw [hv] at h
      cases h
      simp [rulesOk, hv]
    | cons v vs => rw [hv] at h; cases h

/-- A successful commit's store is the whole change set applied to the store it started from. -/
theorem commit_applies {S : Schema} {t : Option String} {s s' : Store} {cs : ChangeSet}
    (h : commit S t s cs = .ok s') : applyWrites S t s cs.writes = .ok s' := by
  unfold commit at h
  cases ha : applyWrites S t s cs.writes with
  | error e => rw [ha] at h; cases h
  | ok s₁ =>
    rw [ha] at h
    simp only [bind, Except.bind] at h
    cases hv : violations S s₁ with
    | nil => rw [hv] at h; cases h; rfl
    | cons v vs => rw [hv] at h; cases h

/-! ### Tenant isolation of writes -/

/-- The rows of other tenants (and shared rows) of a store, seen from tenant `x`. -/
def others (x : String) (s : Store) : Store := s.filter fun r => r.tenant != some x

theorem writeTenant_some {R : RecDef} {x : String} {tw : Option String}
    (h : writeTenant R (some x) = .ok tw) : tw = some x := by
  unfold writeTenant at h
  split at h
  · cases h; rfl
  · cases h

theorem keyMatch_tenant {S : Schema} {R : RecDef} {tw : Option String} {key : List (String × Cell)}
    {r : Row} (h : keyMatch S R tw key r = true) : r.tenant = tw := by
  unfold keyMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem target_tenant {S : Schema} {R : RecDef} {tw : Option String} {key : List (String × Cell)}
    {s : Store} {r : Row} (h : target S R tw key s = .ok r) : r.tenant = tw := by
  unfold target at h
  split at h
  · rename_i heq
    cases h
    have : r ∈ s.filter (keyMatch S R tw key) := by rw [heq]; simp
    exact keyMatch_tenant (List.mem_filter.mp this).2
  · cases h
  · cases h

theorem others_map {x : String} {p : Row → Bool} {r' : Row} (hr : r'.tenant = some x)
    (hp : ∀ y, p y = true → y.tenant = some x) :
    ∀ s : Store, others x (s.map fun y => if p y then r' else y) = others x s
  | [] => rfl
  | y :: ys => by
    have ih := others_map hr hp ys
    unfold others at ih ⊢
    by_cases hy : p y = true
    · have hyt := hp y hy
      simp [hy, hr, hyt, ih]
    · have hy' : p y = false := by simpa using hy
      simp [List.filter_cons, hy', ih]

theorem others_filter {x : String} {p : Row → Bool} (hp : ∀ y, p y = true → y.tenant = some x) :
    ∀ s : Store, others x (s.filter fun y => !p y) = others x s
  | [] => rfl
  | y :: ys => by
    have ih := others_filter hp ys
    unfold others at ih ⊢
    by_cases hy : p y = true
    · have hyt := hp y hy
      simp [hy, hyt, ih]
    · have hy' : p y = false := by simpa using hy
      simp [List.filter_cons, hy', ih]

/-- A write made by a request in tenant `x` leaves the rows of every other tenant, and the shared
rows, as they were. -/
theorem applyWrite_others {S : Schema} {x : String} {s s' : Store} {w : Write}
    (h : applyWrite S (some x) s w = .ok s') : others x s' = others x s := by
  cases w with
  | insert rec cells =>
    simp only [applyWrite, bind, Except.bind] at h
    cases hR : recOf S rec with
    | error e => simp [hR] at h
    | ok R =>
      cases hw : writeTenant R (some x) with
      | error e => simp [hR, hw] at h
      | ok tw =>
        cases hb : buildRow S R cells with
        | error e => simp [hR, hw, hb] at h
        | ok vals =>
          simp [hR, hw, hb, pure, Except.pure] at h
          subst h
          have := writeTenant_some hw
          subst this
          simp [others, List.filter_append]
  | update rec key set version =>
    simp only [applyWrite, bind, Except.bind] at h
    cases hR : recOf S rec with
    | error e => simp [hR] at h
    | ok R =>
      cases hw : writeTenant R (some x) with
      | error e => simp [hR, hw] at h
      | ok tw =>
        cases hk : keyShape R key with
        | error e => simp [hR, hw, hk] at h
        | ok u =>
          cases ht : target S R tw key s with
          | error e => simp [hR, hw, hk, ht] at h
          | ok r =>
            cases hv : updatedVals S R r set version with
            | error e => simp [hR, hw, hk, ht, hv] at h
            | ok vals =>
              simp [hR, hw, hk, ht, hv, pure, Except.pure] at h
              subst h
              have hx := writeTenant_some hw
              subst hx
              have hrt : r.tenant = some x := target_tenant ht
              exact others_map (r' := { r with vals }) hrt
                (fun y hy => keyMatch_tenant hy) s
  | delete rec key =>
    simp only [applyWrite, bind, Except.bind] at h
    cases hR : recOf S rec with
    | error e => simp [hR] at h
    | ok R =>
      cases hw : writeTenant R (some x) with
      | error e => simp [hR, hw] at h
      | ok tw =>
        cases hk : keyShape R key with
        | error e => simp [hR, hw, hk] at h
        | ok u =>
          cases ht : target S R tw key s with
          | error e => simp [hR, hw, hk, ht] at h
          | ok r =>
            simp [hR, hw, hk, ht, pure, Except.pure] at h
            subst h
            have hx := writeTenant_some hw
            subst hx
            exact others_filter (fun y hy => keyMatch_tenant hy) s
  | upsert rec row set =>
    simp only [applyWrite, bind, Except.bind] at h
    cases hR : recOf S rec with
    | error e => simp [hR] at h
    | ok R =>
      cases hw : writeTenant R (some x) with
      | error e => simp [hR, hw] at h
      | ok tw =>
        have hx := writeTenant_some hw
        subst hx
        cases hk : rowKey R row with
        | error e => simp [hR, hw, hk] at h
        | ok key =>
          simp only [hR, hw, hk] at h
          split at h
          · cases hb : buildRow S R row with
            | error e => simp [hb] at h
            | ok vals =>
              simp [hb, pure, Except.pure] at h
              subst h
              simp [others, List.filter_append]
          · rename_i r heq
            cases hv : updatedVals S R r set none with
            | error e => simp [hv] at h
            | ok vals =>
              simp [hv, pure, Except.pure] at h
              subst h
              have hmem : r ∈ s.filter (keyMatch S R (some x) key) := by rw [heq]; simp
              have hrt : r.tenant = some x := keyMatch_tenant (List.mem_filter.mp hmem).2
              exact others_map (r' := { r with vals }) hrt (fun y hy => keyMatch_tenant hy) s
          · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem applyWrites_others {S : Schema} {x : String} :
    ∀ {s s' : Store} {ws : List Write}, applyWrites S (some x) s ws = .ok s' → others x s' = others x s
  | s, s', [], h => by simp [applyWrites] at h; cases h; rfl
  | s, s', w :: ws, h => by
    simp only [applyWrites, bind, Except.bind] at h
    cases h1 : applyWrite S (some x) s w with
    | error e => simp [h1] at h
    | ok s₁ =>
      simp [h1] at h
      rw [applyWrites_others h, applyWrite_others h1]

/-- **Tenant isolation of the commit.** A commit made in tenant `x` changes only rows of `x`: every
row of another tenant, and every shared row, is as it was. -/
theorem commit_others {S : Schema} {x : String} {s s' : Store} {cs : ChangeSet}
    (h : commit S (some x) s cs = .ok s') : others x s' = others x s :=
  applyWrites_others (commit_applies h)

end Exegra.Req
