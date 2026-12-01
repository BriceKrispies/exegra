import Exegra.Format2B
import Exegra.Core.BehavCheck
import Exegra.ClaimAgg

/-!
The explorer of `exegra prove` on the behaviour calculus: claim invariants (`claimInvB`),
elaborated inputs (`prepare`), the replay of a path, temporal claims (`tcheckB`) and the verdicts a
generated proof file states (`verdictOf`, `tverdictOf`). The module header is in `ProveB.lean`.
-/

namespace Exegra.V2.ProveB

open Exegra
open Exegra.V2.B

abbrev State := Core.Behav.State

/-- The largest support whose every value the explorer tries. -/
def drawCap : Nat := 1000

/-- The size of a support, without building it. -/
def supportSize : Core.Behav.Dist → Nat
  | .fixed _ => 1
  | .choice vs => vs.length
  | .uniform lo hi => hi + 1 - lo
  | .table pts => match pts.map Prod.snd with
    | [] => 0
    | x :: xs => xs.foldl max x + 1 - xs.foldl min x

/-! ### State invariants of claims -/

/-- Reference resolution of a claim expression in a calculus configuration (`configResolver` of
`src/core/claims.js`): `time`, `<behavior>.state`, `<behavior>.<variable>`, and the aggregates
over the live instances of a counted or keyed behaviour. -/
def claimResolveB (I : Info) (c : Core.Behav.Cfg) : List String → Value
  | ["time"] => .num (↑c.time : Rat)
  | [b, name] =>
    match I.behs.findIdx? (·.id == b) with
    | none => .undef
    | some j =>
      let bh := I.behs.getD j default
      if Elab.instCount bh ≠ 1 then .undef
      else match c.machines[Elab.machineOf I.behs j 0]? with
        | none => .undef
        | some ms =>
          if name == "state" then .str ((Elab.statesOf bh).getD ms.ctrl "")
          else match bh.variables.findIdx? (·.name == name) with
            | some k => (ms.vars[k]?.map toValue).getD .undef
            | none => .undef
  | [b, op, x] =>
    match I.behs.findIdx? (·.id == b) with
    | none => .undef
    | some j =>
      let bh := I.behs.getD j default
      if bh.instances matches .single then .undef
      else ClaimAgg.aggregate (((List.range (Elab.instCount bh)).filterMap fun k =>
        c.machines[Elab.machineOf I.behs j k]?).filter (·.live) |>.map fun ms =>
          { state := (Elab.statesOf bh).getD ms.ctrl "",
            var := fun n => match bh.variables.findIdx? (·.name == n) with
              | some k => (ms.vars[k]?.map toValue).getD .undef
              | none => .undef }) op x
  | _ => .undef

/-- **The evaluator of claim expressions** (the one `exegra prove` and the live view share): the
expression evaluated as a behaviour's expressions are (`Exegra.eval`, untyped), with references
resolved by `resolve`. `true` or `false`, or why it is neither: a parse failure, an evaluation error
(a division by zero, an unknown reference), or a value that is not a Boolean. A claim treats each of
these as a violation. -/
def claimTruthAst (resolve : List String → Value) (ast : Ast) : Except String Bool :=
  match eval resolve TyEnv.untyped ast with
  | .ok (.bool b) => .ok b
  | .ok v => .error s!"The expression evaluates to {match v with
      | .num _ => "number" | .str _ => "string" | .null => "null" | .undef => "undefined"
      | .arr _ _ => "object" | .obj _ _ => "object" | .bool _ => "boolean"}, not a boolean."
  | .error e => .error e

def claimTruth (resolve : List String → Value) (src : String) : Except String Bool :=
  match parseExpr src with
  | .ok ast => claimTruthAst resolve ast
  | .error e => .error s!"The expression does not parse: {e}"

/-- A claim's state invariant as a predicate on calculus states: the expression evaluates to
`true` in the state's configuration (`claimTruth`); anything else (false, not a Boolean, an error, a
parse failure) is a violation. -/
def claimInvB (I : Info) (src : String) : State → Bool :=
  match parseExpr src with
  | .ok ast => fun s => match claimTruthAst (claimResolveB I s.cfg) ast with
    | .ok true => true
    | _ => false
  | .error _ => fun _ => false

/-- Is the expression `true`, `false`, or neither in a configuration? -/
def evalB (I : Info) (src : String) (c : Core.Behav.Cfg) : Option Bool :=
  (claimTruth (claimResolveB I c) src).toOption

/-- Reference resolution in a configuration of a trace (`config` of a step: `time`, and per machine
key its `state` and `vars`), as `configResolver` of `src/core/claims.js` reads it. -/
def fieldOf? (v : Value) (k : String) : Option Value :=
  match v with
  | .obj _ fs => objGet? fs k
  | _ => none

def configResolve (cfg : Value) : List String → Value
  | ["time"] => (fieldOf? cfg "time").getD .undef
  | [b, x] =>
    match fieldOf? cfg "machines" >>= (fieldOf? · b) with
    | none => .undef
    | some m =>
      if x == "state" then (fieldOf? m "state").getD .undef
      else ((fieldOf? m "vars").bind (fieldOf? · x)).getD .undef
  | [b, op, x] =>
    -- Instances are the machines keyed `b#<instance>`; a behaviour with one instance is keyed `b`.
    match fieldOf? cfg "machines" with
    | some (.obj _ ms) =>
      if ms.any (·.1 == b) then .undef
      else ClaimAgg.aggregate ((ms.filter (·.1.startsWith (b ++ "#"))).map fun (_, m) =>
        { state := match fieldOf? m "state" with | some (.str s) => s | _ => "",
          var := fun n => ((fieldOf? m "vars").bind (fieldOf? · n)).getD .undef }) op x
    | _ => .undef
  | _ => .undef

/-! ### Elaborated inputs -/

/-- A decoded, validated and elaborated input, or why it is not explored. -/
def prepare (v : Value) : Except String (Input × Core.Behav.Sys × Info) := do
  let root ← match v with
    | .obj _ fs => pure fs
    | _ => throw "an engine input must be an object"
  match objGet? root "version" with
  | some (.num x) => if x == 2 then pure () else throw "exegra prove takes a version-2 engine input"
  | _ => throw "exegra prove takes a version-2 engine input"
  let i ← Decode.input root
  validate i
  match Elab.elabProve i with
  | .ok sys => pure (i, sys, mkInfo i)
  | .error (.outOfFragment what) =>
    throw s!"not covered by the calculus: the scenario uses {what}, which the behaviour calculus does not cover, so nothing is claimed about it"
  | .error r => throw r.message

/-- Whether a support is above the cap, so that the explorer would not try every draw. -/
def capped (sys : Core.Behav.Sys) : Bool := sys.dists.any fun d => drawCap < supportSize d

/-- The explorer's result for one invariant. -/
def exploreClaim (sys : Core.Behav.Sys) (I : Info) (src : String) (bound cap : Nat) : Gen.Result State :=
  if capped sys then .incomplete .cap 0
  else Core.Behav.exploreB sys (claimInvB I src) bound cap

/-! ### Replaying a path with the format-2 records -/

/-- The bookkeeping of the entries of `pend`, taken from `pairs` (each entry matched once). -/
def alignMetas (pend : List CEntry) (pairs : List (CEntry × PMeta)) : List PMeta :=
  (pend.foldl (fun (acc : List PMeta × List (CEntry × PMeta)) e =>
    match acc.2.findIdx? (·.1 == e) with
    | some k => (acc.1 ++ [(acc.2.getD k (e, default)).2], acc.2.eraseIdx k)
    | none => (acc.1 ++ [default], acc.2)) ([], pairs)).1

/-- The replay of a search path: each pick is a successor of `Exec.successors`; its step is
recorded by `stepRec` with the delivered entry moved to the front and the path's draws. -/
def replay (I : Info) (sys : Core.Behav.Sys) (created : List Nat := []) (rcs : List (String × Nat) := [])
    (lq : LQIds := []) :
    Nat → State → List PMeta → Nat → List Nat → List Step2 × List Nat
  | _, _, _, _, [] => ([], [])
  | idx, s, metas, seq, k :: ks =>
    match s, (Core.Behav.Exec.successors sys s)[k]? with
    | .run mask c, some (l, t) =>
      match c.pending.idxOf? l.entry with
      | none => ([], [])
      | some pos =>
        let pairs := c.pending.zip metas
        let front := (pairs.getD pos (l.entry, default)) :: pairs.eraseIdx pos
        let c' := { c with pending := front.map (·.1) }
        let metas' := front.map (·.2)
        let head := headOf I c' metas'
        match stepRecWith I sys mask c' metas' seq idx {} (some l.draws) (created := created) (rcs := rcs)
            (rvOv := some (l.wdraws.take (sys.nR c' l.entry))) (lq := lq), t with
        | .ok o, .run _ ct =>
          let ms := alignMetas ct.pending o.pairs
          let r : Step2 := { blankB I idx (o.head.getD head) o.kind (toConf I ct ms {} (created := o.created) (rcs := o.rcs) (lq := o.lq)) with
            fired := o.fired, ignored := o.ignored, faults := o.faults, responsible := o.responsible }
          let (rest, ps) := replay I sys o.created o.rcs o.lq (idx + 1) t ms o.seq ks
          (r :: rest, pos :: ps)
        | .fail kind msg h, _ =>
          let head := h.getD head
          ([{ blankB I idx head kind (toConf I c metas {} (created := created) (rcs := rcs) (lq := lq)) with
               responsible := [head.event], error := some msg }], [pos])
        | _, _ => ([], [])
    | _, _ => ([], [])

/-! ### Temporal claims -/

inductive Matcher where
  | event (id : String)
  | transition (id : String)
  deriving DecidableEq, Repr

inductive Form where
  | never (m : Matcher)
  | precedes (first thn : Matcher)
  | eventually (occurs : Option Matcher) (expr : Option String)
  | within (trig resp : Matcher) (d : Nat)
  | quietAfter (trig forb : Matcher) (d : Nat)
  deriving DecidableEq, Repr

/-- What a step of the calculus shows to a matcher: the event it delivers (a delivery that is
neither dropped nor delayed, committed or failed), the transitions that fire in it (committed) and
the model time of the step. -/
structure Occ where
  delivered : Option String
  fired : List String
  time : Nat

/-- The occurrences of the step labelled `l` from configuration `c` to state `t`. -/
def occOf (I : Info) (sys : Core.Behav.Sys) (mask : List Bool) (c : Core.Behav.Cfg) (l : Core.Behav.Label)
    (t : State) : Occ :=
  let e := l.entry
  let act := sys.active mask
  let att := c.attemptsOf e.event + 1
  if act.any (fun p => p.2.hits [.drop, .lose] e.event att e.time) then { delivered := none, fired := [], time := e.time }
  else match Core.Behav.delayFault act e att with
    | some _ => { delivered := none, fired := [], time := e.time }
    | none =>
      let fired := match t with
        | .run _ _ =>
          match Core.Behav.winners (sys.resolve l.draws) act (c.popE e) e with
          | .ok ws => ws.map fun w => (((I.beh w.mach.val).transitions[w.idx.val]?).map (·.id)).getD ""
          | .error _ => []
        | .err _ _ => []
      { delivered := some (I.event e.event), fired, time := e.time }

def Matcher.hit : Matcher → Occ → Bool
  | .event e, o => o.delivered == some e
  | .transition tr, o => o.fired.contains tr

/-- The monitor of a run: whether the watched occurrence (`first` of `precedes`, `occurs` of
`eventually`) has been seen, whether the run already violates the form, the time of the earliest
unanswered trigger of `within`, and the deadline `quietAfter` sets at its first trigger. -/
structure Mon where
  seen : Bool := false
  viol : Bool := false
  pending : Option Nat := none
  deadline : Option Nat := none
  deriving DecidableEq, Hashable, Repr

def Form.step : Form → Mon → Occ → Mon
  | .never m, mo, o => { mo with viol := mo.viol || m.hit o }
  | .precedes a b, mo, o =>
    let sameOk := match a, b with
      | .event _, .transition _ => true
      | _, _ => false
    let seenNow := mo.seen || (sameOk && a.hit o)
    { seen := mo.seen || a.hit o, viol := mo.viol || (b.hit o && !seenNow) }
  | .eventually occ _, mo, o => { mo with seen := mo.seen || (occ.map (·.hit o)).getD false }
  | .within tr rs d, mo, o =>
    let late := match mo.pending with
      | some t => decide (o.time > t + d)
      | none => false
    let answered := rs.hit o && !late
    let p1 := if answered then none else mo.pending
    let p2 := if tr.hit o && p1.isNone then some o.time else p1
    { mo with pending := p2, viol := mo.viol || late }
  | .quietAfter tr fb d, mo, o =>
    let dl := match mo.deadline with
      | some x => some x
      | none => if tr.hit o then some (o.time + d) else none
    let v := match mo.deadline with
      | some x => fb.hit o && decide (o.time > x)
      | none => false
    { mo with deadline := dl, viol := mo.viol || v }

/-- The product of the calculus with a monitor. -/
abbrev TNode := State × Mon

def tsucc (I : Info) (sys : Core.Behav.Sys) (f : Form) (n : TNode) : List TNode :=
  match n.1 with
  | .run mask c => (Core.Behav.Exec.successors sys n.1).map fun (l, t) => (t, f.step n.2 (occOf I sys mask c l t))
  | .err _ _ => []

def tsysB (I : Info) (sys : Core.Behav.Sys) (f : Form) : Gen.Sys TNode where
  init := (Core.Behav.Exec.inits sys).map fun s => (s, {})
  width n := (tsucc I sys f n).length
  next n k := (tsucc I sys f n)[k]?
  lt := by
    intro n k t h
    exact (List.getElem?_eq_some_iff.mp h).1
  all n := Gen.indexed (tsucc I sys f n)
  mem_all _ _ _ := Gen.mem_indexed

/-- A product node that violates the form: a violation of `never`, `precedes` or `quietAfter`; for
`within`, also a run that ends with its trigger unanswered; for `eventually`, a state with no
successor (the run ends) where the occurrence was not seen or the expression is not true in the
final configuration. -/
def bad (I : Info) (sys : Core.Behav.Sys) (f : Form) (n : TNode) : Bool :=
  match f with
  | .never _ | .precedes _ _ | .quietAfter _ _ _ => n.2.viol
  | .within _ _ _ => n.2.viol || ((tsucc I sys f n).isEmpty && n.2.pending.isSome)
  | .eventually occ expr =>
    (tsucc I sys f n).isEmpty &&
      ((occ.isSome && !n.2.seen) || (expr.map (fun x => evalB I x n.1.cfg != some true)).getD false)

/-- The temporal check: the search of the product for a violating node. -/
def tcheckB (I : Info) (sys : Core.Behav.Sys) (f : Form) (bound cap : Nat) : Gen.Result TNode :=
  if capped sys then .incomplete .cap 0
  else Gen.search (tsysB I sys f) (fun n => !bad I sys f n) bound cap

/-! ### What a generated proof file states -/

/-- The elaborated system and the names of an engine input text, if it elaborates. -/
def prepareText (text : String) : Option (Core.Behav.Sys × Info) :=
  match Json.parse text >>= prepare with
  | .ok (_, sys, I) => some (sys, I)
  | .error _ => none

/-- The verdict of an invariant claim on an engine input text, as a generated proof file states
it: `("holds", n)`, `("incomplete:bound", n)`, `("incomplete:cap", n)` or `("counterexample", picks)`. -/
def verdictOf (text src : String) (bound cap : Nat) : String × List Nat :=
  match prepareText text with
  | none => ("refused", [])
  | some (sys, I) => match exploreClaim sys I src bound cap with
    | .holds n => ("holds", [n])
    | .incomplete why n => ("incomplete:" ++ why.name, [n])
    | .counterexample p => ("counterexample", p.picks)

/-- The verdict of a temporal claim, as a generated proof file states it. -/
def tverdictOf (text : String) (f : Form) (bound cap : Nat) : String × List Nat :=
  match prepareText text with
  | none => ("refused", [])
  | some (sys, I) => match tcheckB I sys f bound cap with
    | .holds n => ("holds", [n])
    | .incomplete why n => ("incomplete:" ++ why.name, [n])
    | .counterexample p => ("counterexample", p.picks)

end Exegra.V2.ProveB
