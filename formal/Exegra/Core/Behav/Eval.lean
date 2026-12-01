import Exegra.Core.Behav.Syntax

/-! Evaluation of expressions of the behaviour calculus. -/

namespace Exegra.Core.Behav

/-! ### Evaluation -/

/-- What an expression is evaluated against: the snapshot (the start-of-step machines and time),
the machine's own state as its earlier effects left it, and the payload of the delivered entry. -/
structure Ctx where
  snap : List MState
  time : Nat
  own : MState
  payload : List (Nat × Val)
  /-- The start-of-step world. -/
  world : World := {}

/-- The value of field `f` of a payload. -/
def lookupField (f : Nat) : List (Nat × Val) → Option Val
  | [] => none
  | (g, v) :: rest => if f = g then some v else lookupField f rest

/-- Element `i` of a list, or the error `shape`. -/
@[inline] def at? {β : Type} (l : List β) (i : Nat) : Except Err β :=
  match l[i]? with
  | some x => .ok x
  | none => .error .shape

/-- The number of machines of `g` whose control state in `snap` is named `name`. -/
def countIn (S : Sig) (snap : List MState) (name : String) : List (Fin S.machines) → Except Err Nat
  | [] => .ok 0
  | m :: g => match at? snap m.val with
    | .error e => .error e
    | .ok x => match at? (S.states m) x.ctrl with
      | .error e => .error e
      | .ok nm => match countIn S snap name g with
        | .error e => .error e
        | .ok k => .ok (if x.live ∧ nm = name then k + 1 else k)

/-- The values of the variables `g` names in `snap`, every one a number; a value of another sort is
`sort`. -/
def intsIn {S : Sig} (snap : List MState) : List ((m : Fin S.machines) × Fin (S.vars m).length) →
    Except Err (List Val)
  | [] => .ok []
  | p :: g => match at? snap p.1.val with
    | .error e => .error e
    | .ok x => match at? x.vars p.2.val with
      | .error e => .error e
      | .ok v => match v.num? with
        | some _ => match intsIn snap g with
          | .error e => .error e
          | .ok ns => .ok (if x.live then v :: ns else ns)
        | none => .error .sort

/-- What `Ref.one` reads of machine state `x` of machine `m`: a variable, or the name of its
control state. -/
def oneAt (S : Sig) (m : Fin S.machines) (x : MState) : Option (Fin (S.vars m).length) → Except Err Val
  | some v => at? x.vars v.val
  | none => match at? (S.states m) x.ctrl with
    | .ok nm => .ok (.str nm)
    | .error e => .error e

/-- What `Ref.one` reads of each live machine of `g` in `snap`. -/
def oneIn (S : Sig) (snap : List MState) :
    List ((m : Fin S.machines) × Option (Fin (S.vars m).length)) → Except Err (List Val)
  | [] => .ok []
  | p :: g => match at? snap p.1.val with
    | .error e => .error e
    | .ok x => match oneAt S p.1 x p.2 with
      | .error e => .error e
      | .ok v => match oneIn S snap g with
        | .error e => .error e
        | .ok vs => .ok (if x.live then v :: vs else vs)

/-- The integers of a list of values, when every one is an integer. -/
def allInts : List Val → Option (List Int)
  | [] => some []
  | .int n :: vs => (allInts vs).map (n :: ·)
  | _ :: _ => none

def ratMin (a b : Rat) : Rat := if b < a then b else a
def ratMax (a b : Rat) : Rat := if b > a then b else a

/-- An aggregate of integers, checked in the range of untyped numbers. -/
def AggOp.applyInt : AggOp → List Int → Except Err Val
  | .sum, ns => Val.check Ty.num (.int (ns.foldl (· + ·) 0))
  | .min, [] => .error .unknownRef
  | .min, n :: ns => Val.check Ty.num (.int (ns.foldl Min.min n))
  | .max, [] => .error .unknownRef
  | .max, n :: ns => Val.check Ty.num (.int (ns.foldl Max.max n))

/-- An aggregate of rationals, checked in the range of untyped numbers. -/
def AggOp.applyRat : AggOp → List Rat → Except Err Val
  | .sum, ns => Val.check Ty.num (Val.ofRat (ns.foldl (· + ·) 0))
  | .min, [] => .error .unknownRef
  | .min, n :: ns => Val.check Ty.num (Val.ofRat (ns.foldl ratMin n))
  | .max, [] => .error .unknownRef
  | .max, n :: ns => Val.check Ty.num (Val.ofRat (ns.foldl ratMax n))

/-- An aggregate of numbers, checked in the range of untyped numbers: on integers in integer
arithmetic, otherwise on rationals. The minimum or maximum of no value is `unknownRef` (format 2
gives `null`): a keyed behaviour may have no instance yet. -/
def AggOp.apply (op : AggOp) (vs : List Val) : Except Err Val :=
  match allInts vs with
  | some ns => op.applyInt ns
  | none => op.applyRat (vs.filterMap Val.num?)

/-- A payload field is read at its sort: a value that does not fit it (another sort, or an integer
outside its range) is the error `fieldSort`. -/
@[inline] def Ref.eval {S : Sig} {me : Fin S.machines} (cx : Ctx) : Ref S me → Except Err Val
  | .own v => at? cx.own.vars v.val
  | .other m v => match at? cx.snap m.val with
    | .ok ms => at? ms.vars v.val
    | .error e => .error e
  | .state m => match at? cx.snap m.val with
    | .ok ms => match at? (S.states m) ms.ctrl with
      | .ok name => .ok (.str name)
      | .error e => .error e
    | .error e => .error e
  | .field f τ => match lookupField f cx.payload with
    | none => .error (.absentField f)
    | some v => if v.fits τ then .ok v else .error (.fieldSort f)
  | .time => .ok (.int cx.time)
  | .count g name => match countIn S cx.snap name g with
    | .ok k => .ok (.int k)
    | .error e => .error e
  | .agg op g => match intsIn cx.snap g with
    | .ok ns => op.apply ns
    | .error e => .error e
  | .absent _ => .error .unknownRef
  | .res r q => match cx.world.res[r]? with
    | some s => Val.check Ty.num (.int (q.read s))
    | none => .error .unknownRef
  | .one g _ => match oneIn S cx.snap g with
    | .ok [] => .error .unknownRef
    | .ok [v] => .ok v
    | .ok (_ :: _ :: _) => .error .ambiguous
    | .error e => .error e
  | .uniq g => match oneIn S cx.snap g with
    | .ok (_ :: _ :: _) => .error .ambiguous
    | .ok _ => .ok (.bool true)
    | .error e => .error e
  | .key τ => match cx.own.key with
    | some v => if v.fits τ then .ok v else .error .keySort
    | none => .error .unknownRef

@[inline] def UOp.apply : UOp → Val → Except Err Val
  | .neg τ, .int v => checked τ v 0 (-v)
  | .neg .untyped, .rat q => ratChecked q 0 (-q)
  | .neg (.int _ _), .rat _ => .error .operand
  | .not, .bool b => .ok (.bool (!b))
  | _, _ => .error .sort

/-- Equality of values (format 2's `==`): JSON constants by their canonical texts, other values
by value. -/
def Val.equiv : Val → Val → Bool
  | .lit a _, .lit b _ => a == b
  | a, b => a == b

/-- A strict binary operator on two values (every operator except `and`, `or`, `imp`). -/
@[inline] def BOp.apply : BOp → Val → Val → Except Err Val
  | .arith op τ, x, y => arithVals op τ x y
  | .lt, .int a, .int b => .ok (.bool (decide (a < b)))
  | .le, .int a, .int b => .ok (.bool (decide (a ≤ b)))
  | .lt, x, y => match x.num?, y.num? with
    | some a, some b => .ok (.bool (decide (a < b)))
    | _, _ => .error .sort
  | .le, x, y => match x.num?, y.num? with
    | some a, some b => .ok (.bool (decide (a ≤ b)))
    | _, _ => .error .sort
  | .eq, a, b => if Val.sameSort a b.ty then .ok (.bool (a.equiv b)) else .error .sort
  | .ne, a, b => if Val.sameSort a b.ty then .ok (.bool (!a.equiv b)) else .error .sort
  | .concat, .str x, .str y => .ok (.str (x ++ y))
  | .concat, .str x, y => match y.num? with
    | some q => .ok (.str (x ++ Exegra.Num.jsNumberToString q))
    | none => .error .sort
  | .concat, x, .str y => match x.num? with
    | some q => .ok (.str (Exegra.Num.jsNumberToString q ++ y))
    | none => .error .sort
  | _, _, _ => .error .sort

/-- Evaluation. `and`, `or` and `imp` short-circuit: the right operand is not evaluated, and so
cannot fail, when the left one decides the result. -/
def Expr.eval {S : Sig} {me : Fin S.machines} (cx : Ctx) : Expr S me → Except Err Val
  | .val v => .ok v
  | .ref r => r.eval cx
  | .un op a => match a.eval cx with
    | .ok v => op.apply v
    | .error e => .error e
  | .bin .and a b => match a.eval cx with
    | .ok (.bool false) => .ok (.bool false)
    | .ok (.bool true) => match b.eval cx with
      | .ok (.bool q) => .ok (.bool q)
      | .ok _ => .error .sort
      | .error e => .error e
    | .ok _ => .error .sort
    | .error e => .error e
  | .bin .or a b => match a.eval cx with
    | .ok (.bool true) => .ok (.bool true)
    | .ok (.bool false) => match b.eval cx with
      | .ok (.bool q) => .ok (.bool q)
      | .ok _ => .error .sort
      | .error e => .error e
    | .ok _ => .error .sort
    | .error e => .error e
  | .bin .imp a b => match a.eval cx with
    | .ok (.bool false) => .ok (.bool true)
    | .ok (.bool true) => match b.eval cx with
      | .ok (.bool q) => .ok (.bool q)
      | .ok _ => .error .sort
      | .error e => .error e
    | .ok _ => .error .sort
    | .error e => .error e
  | .bin op a b => match a.eval cx, b.eval cx with
    | .ok x, .ok y => op.apply x y
    | .error e, _ => .error e
    | .ok _, .error e => .error e

end Exegra.Core.Behav
