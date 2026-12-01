import Exegra.Value

/-!
Aggregates over instances in claim expressions (`<b>.count.<state>`, `<b>.sum|min|max.<var>`,
`<b>.instances.count`), read as a behaviour's guards read them (`resolve` of `V2/Conf.lean`): `min`
and `max` of no instance are `null`, a value that is not a number makes the aggregate undefined.
The trace resolver and the explorer's resolver (`ProveB.lean`) both call `aggregate`, so `claims`
and `prove` agree on every configuration.
-/

namespace Exegra.ClaimAgg

open Exegra

/-- One instance as an aggregate reads it: its control state and its variables. -/
structure Inst where
  state : String
  var : String → Value

def nums : List Value → Option (List Rat)
  | [] => some []
  | .num x :: vs => (nums vs).map (x :: ·)
  | _ :: _ => none

/-- The aggregate `op.x` (the last two parts of the reference) over `insts`; `undef` for anything else. -/
def aggregate (insts : List Inst) (op x : String) : Value :=
  if op == "instances" && x == "count" then .num (insts.length : Rat)
  else if op == "count" then .num ((insts.filter (·.state == x)).length : Rat)
  else if op == "sum" || op == "min" || op == "max" then
    match nums (insts.map (·.var x)) with
    | none => .undef
    | some ns => match op, ns with
      | "sum", _ => .num (ns.foldl (· + ·) 0)
      | _, [] => .null
      | "min", n :: rest => .num (rest.foldl (fun a b => if b < a then b else a) n)
      | _, n :: rest => .num (rest.foldl (fun a b => if b > a then b else a) n)
  else .undef

end Exegra.ClaimAgg
