import Exegra.Fn.Order
import Exegra.Fn.Views
import Exegra.Fn.Decimal
import Exegra.Core.Behav.Syntax

/-!
The primitive catalogue of the business-language core (docs/business-language.md, 4.4). Each
primitive has its argument and result types in its index and one definition, `Prim.apply`, which is
the specification every backend matches.

Integer arithmetic is the behaviour calculus's: `arith op lo hi` is `Core.Behav.AOp.apply op
(.int lo hi)` (`arith_is_behav`), so overflow, the operand check, truncating division, the
remainder's sign and division by zero are the definitions machines already use. Untyped numbers
(`num`) compute with the calculus's exact rational arithmetic, checked in `±(2^53 - 1)`.
-/

namespace Exegra.Fn

open Exegra.Core

/-- Errors of evaluation. A declared error of a function is not one of these: it is a value
(`fail`), carried apart (`Fail`, `Exegra.Fn.Eval`). -/
inductive Err where
  /-- An arithmetic result outside the range of its type. -/
  | overflow
  /-- An operand outside the range of its type. -/
  | operand
  | divZero
  /-- A conversion whose value is not in the target type (a fraction to an integer, a value
  outside the target range). -/
  | outOfRange
  /-- A self-call whose decreasing argument is not smaller than the caller's (4.8). -/
  | recursion
  deriving DecidableEq, Repr

/-- The behaviour calculus's arithmetic errors as the core's. `AOp.apply` and `ratApply` give only
`divZero`, `operand` and `overflow`. -/
def Err.ofBehav : Behav.Err → Err
  | .divZero => .divZero
  | .operand => .operand
  | _ => .overflow

/-- The largest magnitude of the format's `u64` and `i64` (`2^53 - 1`). -/
def maxSafe : Int := Behav.maxSafe

/-- Order comparisons. -/
inductive CmpOp where
  | lt | le | gt | ge
  deriving DecidableEq, Repr

def CmpOp.holds : CmpOp → Ordering → Bool
  | .lt, o => o == .lt
  | .le, o => o != .gt
  | .gt, o => o == .gt
  | .ge, o => o != .lt

/-- Character classes of `asciiAll` (Rust's `char::is_ascii_*`). -/
inductive AsciiClass where
  | lower | upper | alpha | digit | alnum
  deriving DecidableEq, Repr

def AsciiClass.test : AsciiClass → Char → Bool
  | .lower, c => 'a' ≤ c && c ≤ 'z'
  | .upper, c => 'A' ≤ c && c ≤ 'Z'
  | .alpha, c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
  | .digit, c => '0' ≤ c && c ≤ '9'
  | .alnum, c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

/-- Rust's `White_Space` characters, which `str::trim` removes (U+0085 is one, U+FEFF is not). -/
def isWhiteSpace (c : Char) : Bool :=
  let n := c.toNat
  (0x9 ≤ n && n ≤ 0xD) || n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
    n == 0x3000

def trimWS (s : String) : String :=
  String.ofList (((s.toList.dropWhile isWhiteSpace).reverse.dropWhile isWhiteSpace).reverse)

/-- A PascalCase name in snake_case: every ASCII capital becomes its lower case, preceded by `_`
unless it is the first character. -/
def snakeCase (s : String) : String :=
  let rec go : List Char → Bool → List Char
    | [], _ => []
    | c :: cs, first =>
      if 'A' ≤ c && c ≤ 'Z' then
        (if first then [] else ['_']) ++ [Char.ofNat (c.toNat + 32)] ++ go cs false
      else c :: go cs false
  String.ofList (go s.toList true)

/-- The catalogue. -/
inductive Prim : List Ty → Ty → Type where
  | arith (op : Behav.AOp) (lo hi : Int) : Prim [.int lo hi, .int lo hi] (.int lo hi)
  | neg (lo hi : Int) : Prim [.int lo hi] (.int lo hi)
  | numArith (op : Behav.AOp) : Prim [.num, .num] .num
  | intToNum (lo hi : Int) : Prim [.int lo hi] .num
  | numToInt (lo hi : Int) : Prim [.num] (.int lo hi)
  | intCast (lo hi lo' hi' : Int) : Prim [.int lo hi] (.int lo' hi')
  | eq (t : Ty) : Prim [t, t] .bool
  | cmp (o : CmpOp) (t : Ty) : Prim [t, t] .bool
  | not : Prim [.bool] .bool
  | decAdd (s : Nat) : Prim [.dec s, .dec s] (.dec s)
  | decSub (s : Nat) : Prim [.dec s, .dec s] (.dec s)
  | decMul (s t u : Nat) (r : Rounding) : Prim [.dec s, .dec t] (.dec u)
  | decDiv (s t u : Nat) (r : Rounding) : Prim [.dec s, .dec t] (.dec u)
  | rescale (s u : Nat) (r : Rounding) : Prim [.dec s] (.dec u)
  | decOfInt (lo hi : Int) (s : Nat) : Prim [.int lo hi] (.dec s)
  | strConcat : Prim [.str, .str] .str
  | strLen : Prim [.str] (.int 0 maxSafe)
  | startsWith : Prim [.str, .str] .bool
  | endsWith : Prim [.str, .str] .bool
  | trim : Prim [.str] .str
  | chars : Prim [.str] (.list .str)
  | asciiAll (c : AsciiClass) : Prim [.str] .bool
  | snakeCase : Prim [.str] .str
  | showInt (lo hi : Int) : Prim [.int lo hi] .str
  | showBool : Prim [.bool] .str
  | variantName (vs : TyFields) : Prim [.sum vs] .str
  | listLen (a : Ty) : Prim [.list a] (.int 0 maxSafe)
  | listGet (a : Ty) : Prim [.list a, .num] (.option a)
  | take (a : Ty) : Prim [.list a, .num] (.list a)
  | concat (a : Ty) : Prim [.list a, .list a] (.list a)
  | reverse (a : Ty) : Prim [.list a] (.list a)
  /-- Sort `{key, item}` records by key, stably, and keep the items. -/
  | sortByKey (k a : Ty) : Prim [.list (.record (.cons "key" k (.cons "item" a .nil)))] (.list a)
  | mapEmpty (k v : Ty) : Prim [] (.map k v)
  | mapGet (k v : Ty) : Prim [.map k v, k] (.option v)
  | mapInsert (k v : Ty) : Prim [.map k v, k, v] (.map k v)
  | mapRemove (k v : Ty) : Prim [.map k v, k] (.map k v)
  | mapKeys (k v : Ty) : Prim [.map k v] (.list k)
  | mapValues (k v : Ty) : Prim [.map k v] (.list v)

variable {D : List Ty}

/-- The integer a value holds (`0` for any other value). -/
def intVal : Val → Int
  | .int z => z
  | _ => 0

def ratVal : Val → Rat
  | .num q => q
  | _ => 0

def decVal : Val → Int
  | .dec m => m
  | _ => 0

def strVal : Val → String
  | .str s => s
  | _ => ""

theorem Has.int_bounds {v : Val} {lo hi : Int} (h : Has D v (.int lo hi)) :
    v = .int (intVal v) ∧ lo ≤ intVal v ∧ intVal v ≤ hi := by
  cases h with
  | int h1 h2 => exact ⟨rfl, h1, h2⟩

/-- An integer of a bounded type, or `outOfRange`. -/
def mkInt (lo hi z : Int) : Except Err (Ty.denote D (.int lo hi)) :=
  if h : lo ≤ z ∧ z ≤ hi then .ok ⟨.int z, .int h.1 h.2⟩ else .error .outOfRange

theorem checked_typed {lo hi a b r : Int} {v : Behav.Val}
    (h : Behav.checked (.int lo hi) a b r = .ok v) : v = .int r ∧ lo ≤ r ∧ r ≤ hi := by
  unfold Behav.checked at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hr
        cases h
        simp only [Behav.ATy.holds, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact ⟨rfl, hr⟩
      · cases h

/-- On a typed node `AOp.apply` gives an integer of the type or an error. -/
theorem apply_typed {op : Behav.AOp} {lo hi a b : Int} {v : Behav.Val}
    (h : Behav.AOp.apply op (.int lo hi) a b = .ok v) : ∃ r, v = .int r ∧ lo ≤ r ∧ r ≤ hi := by
  cases op <;> simp only [Behav.AOp.apply] at h
  all_goals first
    | exact ⟨_, checked_typed h⟩
    | (split at h
       · cases h
       · exact ⟨_, checked_typed h⟩)

/-- The behaviour calculus's integer value of `AOp.apply` on a typed node, as a core value. -/
def ofBehavInt {lo hi : Int} : (e : Except Behav.Err Behav.Val) →
    (∀ v, e = .ok v → ∃ r, v = .int r ∧ lo ≤ r ∧ r ≤ hi) → Except Err (Ty.denote D (.int lo hi))
  | .error x, _ => .error (Err.ofBehav x)
  | .ok v, h =>
    let r := match v with
      | .int r => r
      | _ => 0
    .ok ⟨.int r, by obtain ⟨r', hv, h2, h3⟩ := h v rfl; subst hv; exact .int h2 h3⟩

/-- Checked integer arithmetic: the behaviour calculus's `AOp.apply` on the integer type. -/
def arithApply (op : Behav.AOp) (lo hi a b : Int) : Except Err (Ty.denote D (.int lo hi)) :=
  ofBehavInt (Behav.AOp.apply op (.int lo hi) a b) (fun _ h => apply_typed h)

/-- Exact rational arithmetic on untyped numbers: the behaviour calculus's untyped `arithVals`. -/
def numApply (op : Behav.AOp) (a b : Rat) : Except Err (Ty.denote D .num) :=
  match Behav.arithVals op .untyped (Behav.Val.ofRat a) (Behav.Val.ofRat b) with
  | .ok (.int r) => .ok ⟨.num r, .num _⟩
  | .ok (.rat q) => .ok ⟨.num q, .num _⟩
  | .ok _ => .error .operand
  | .error e => .error (Err.ofBehav e)

/-- Stable insertion of a keyed item after every item of a key not greater. -/
def insertKeyed {α : Type} (k : Val) (x : α) : List (Val × α) → List (Val × α)
  | [] => [(k, x)]
  | (k', y) :: rest =>
    if Val.cmp k k' == .lt then (k, x) :: (k', y) :: rest else (k', y) :: insertKeyed k x rest

/-- Insertion sort from the first item: an item goes after every earlier item of a key not greater,
so items of equal keys keep their order. -/
def sortKeyed {α : Type} (xs : List (Val × α)) : List (Val × α) :=
  xs.foldl (fun acc p => insertKeyed p.1 p.2 acc) []

/-- Insert an entry in ascending key order, replacing an entry of an equal key. -/
def insertEntry {α β : Type} (key : α → Val) (k : α) (v : β) : List (α × β) → List (α × β)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    match Val.cmp (key k) (key k') with
    | .lt => (k, v) :: (k', v') :: rest
    | .eq => (k, v) :: rest
    | .gt => (k', v') :: insertEntry key k v rest

/-- Apply a primitive to its arguments. -/
def Prim.apply : {args : List Ty} → {r : Ty} → Prim args r → Env D args → Except Err (Ty.denote D r)
  | _, _, .arith op lo hi, .cons a (.cons b .nil) => arithApply op lo hi (intVal a.1) (intVal b.1)
  | _, _, .neg lo hi, .cons a .nil => arithApply .sub lo hi 0 (intVal a.1)
  | _, _, .numArith op, .cons a (.cons b .nil) => numApply op (ratVal a.1) (ratVal b.1)
  | _, _, .intToNum _ _, .cons a .nil => .ok ⟨.num (intVal a.1), .num _⟩
  | _, _, .numToInt lo hi, .cons a .nil =>
    let q := ratVal a.1
    if q.den = 1 then mkInt lo hi q.num else .error .outOfRange
  | _, _, .intCast _ _ lo' hi', .cons a .nil => mkInt lo' hi' (intVal a.1)
  | _, _, .eq _, .cons a (.cons b .nil) => .ok ⟨.bool (decide (a.1 = b.1)), .bool _⟩
  | _, _, .cmp o _, .cons a (.cons b .nil) => .ok ⟨.bool (o.holds (Val.cmp a.1 b.1)), .bool _⟩
  | _, _, .not, .cons a .nil => .ok ⟨.bool (!boolOf a), .bool _⟩
  | _, _, .decAdd s, .cons a (.cons b .nil) => .ok ⟨.dec (decVal a.1 + decVal b.1), .dec s _⟩
  | _, _, .decSub s, .cons a (.cons b .nil) => .ok ⟨.dec (decVal a.1 - decVal b.1), .dec s _⟩
  | _, _, .decMul s t u r, .cons a (.cons b .nil) =>
    .ok ⟨.dec (Exegra.Fn.decMul s t u r (decVal a.1) (decVal b.1)), .dec u _⟩
  | _, _, .decDiv s t u r, .cons a (.cons b .nil) =>
    if decVal b.1 = 0 then .error .divZero
    else .ok ⟨.dec (Exegra.Fn.decDiv s t u r (decVal a.1) (decVal b.1)), .dec u _⟩
  | _, _, .rescale s u r, .cons a .nil => .ok ⟨.dec (Exegra.Fn.rescale s u r (decVal a.1)), .dec u _⟩
  | _, _, .decOfInt _ _ s, .cons a .nil => .ok ⟨.dec (intVal a.1 * 10 ^ s), .dec s _⟩
  | _, _, .strConcat, .cons a (.cons b .nil) => .ok ⟨.str (strVal a.1 ++ strVal b.1), .str _⟩
  | _, _, .strLen, .cons a .nil => mkInt 0 maxSafe (strVal a.1).length
  | _, _, .startsWith, .cons a (.cons b .nil) =>
    .ok ⟨.bool ((strVal a.1).toList.take (strVal b.1).length == (strVal b.1).toList), .bool _⟩
  | _, _, .endsWith, .cons a (.cons b .nil) =>
    .ok ⟨.bool ((strVal a.1).toList.reverse.take (strVal b.1).length ==
      (strVal b.1).toList.reverse), .bool _⟩
  | _, _, .trim, .cons a .nil => .ok ⟨.str (trimWS (strVal a.1)), .str _⟩
  | _, _, .chars, .cons a .nil =>
    .ok (ofListV ((strVal a.1).toList.map fun c => (⟨.str (String.singleton c), .str _⟩ : Ty.denote D .str)))
  | _, _, .asciiAll c, .cons a .nil =>
    let cs := (strVal a.1).toList
    .ok ⟨.bool (!cs.isEmpty && cs.all c.test), .bool _⟩
  | _, _, .snakeCase, .cons a .nil => .ok ⟨.str (Exegra.Fn.snakeCase (strVal a.1)), .str _⟩
  | _, _, .showInt _ _, .cons a .nil => .ok ⟨.str (toString (intVal a.1)), .str _⟩
  | _, _, .showBool, .cons a .nil => .ok ⟨.str (if boolOf a then "true" else "false"), .str _⟩
  | _, _, .variantName vs, .cons a .nil => .ok ⟨.str ((vs.name? a.1.tagIdx).getD ""), .str _⟩
  | _, _, .listLen _, .cons a .nil => mkInt 0 maxSafe (toListV a).length
  | _, _, .listGet _, .cons a (.cons i .nil) =>
    let q := ratVal i.1
    let xs := toListV a
    if q.den = 1 ∧ 0 ≤ q.num then
      match xs[q.num.toNat]? with
      | some x => .ok ⟨.some x.1, .some x.2⟩
      | none => .ok ⟨.none, .none⟩
    else .ok ⟨.none, .none⟩
  | _, _, .take _, .cons a (.cons k .nil) =>
    let q := ratVal k.1
    .ok (ofListV ((toListV a).take (if q < 0 then 0 else q.floor.toNat)))
  | _, _, .concat _, .cons a (.cons b .nil) => .ok (ofListV (toListV a ++ toListV b))
  | _, _, .reverse _, .cons a .nil => .ok (ofListV (toListV a).reverse)
  | _, _, .sortByKey _ _, .cons a .nil =>
    let keyed := (toListV a).map fun r => ((r.1.field 0), projV r 1 rfl)
    .ok (ofListV ((sortKeyed keyed).map (·.2)))
  | _, _, .mapEmpty _ _, .nil => .ok (ofEntriesV [])
  | _, _, .mapGet _ _, .cons m (.cons k .nil) =>
    match (toEntriesV m).find? (fun e => e.1.1 = k.1) with
    | some e => .ok ⟨.some e.2.1, .some e.2.2⟩
    | none => .ok ⟨.none, .none⟩
  | _, _, .mapInsert _ _, .cons m (.cons k (.cons v .nil)) =>
    .ok (ofEntriesV (insertEntry (fun x => x.1) k v (toEntriesV m)))
  | _, _, .mapRemove _ _, .cons m (.cons k .nil) =>
    .ok (ofEntriesV ((toEntriesV m).filter fun e => e.1.1 ≠ k.1))
  | _, _, .mapKeys _ _, .cons m .nil => .ok (ofListV ((toEntriesV m).map (·.1)))
  | _, _, .mapValues _ _, .cons m .nil => .ok (ofListV ((toEntriesV m).map (·.2)))

/-- **The core's integer arithmetic is the behaviour calculus's**: the arithmetic primitive is
`Core.Behav.AOp.apply` on the integer type, read back as a core integer. -/
theorem arith_is_behav (op : Behav.AOp) (lo hi : Int) (a b : Ty.denote D (.int lo hi)) :
    Prim.apply (.arith op lo hi) (.cons a (.cons b .nil)) =
      ofBehavInt (Behav.AOp.apply op (.int lo hi) (intVal a.1) (intVal b.1)) (fun _ h => apply_typed h) :=
  rfl

end Exegra.Fn
