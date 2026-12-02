import Exegra.Fn.Order
import Exegra.Fn.Views
import Exegra.Fn.Decimal
import Exegra.Fn.JsonV
import Exegra.Fn.Text
import Exegra.Fn.Regex
import Exegra.Fn.Time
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

/-- The primitives on text, numbers, regular expressions and dates. -/
inductive XPrim : List Ty → Ty → Type where
  /-- ASCII-exact case: only `A`-`Z` and `a`-`z` change (`Fn/Text`). -/
  | lower : XPrim [.str] .str
  | upper : XPrim [.str] .str
  | split : XPrim [.str, .str] (.list .str)
  | join : XPrim [.list .str, .str] .str
  /-- Characters `i` to `j` by scalar value; a count is truncated toward zero, as `take`'s. -/
  | slice : XPrim [.str, .num, .num] .str
  | replace : XPrim [.str, .str, .str] .str
  | parseInt (lo hi : Int) : XPrim [.str] (.result (.int lo hi) .str)
  | parseNum : XPrim [.str] (.result .num .str)
  | isInteger : XPrim [.num] .bool
  | formatFixed (places : Nat) : XPrim [.num] .str
  /-- Regular expressions of the subset of `Fn/Regex`, the pattern checked when the term is. -/
  | reTest (pat : String) : XPrim [.str] .bool
  | reFind (pat : String) : XPrim [.str] (.option .str)
  | reCaptures (pat : String) : XPrim [.str] (.option (.list (.option .str)))
  | reReplace (pat : String) : XPrim [.str, .str] .str
  /-- Dates (`Fn/Time`): a day number is an `i64`, an instant a number of milliseconds, floored. -/
  | parseDate (lo hi : Int) : XPrim [.str] (.result (.int lo hi) .str)
  | formatDate (lo hi : Int) : XPrim [.int lo hi] .str
  | parseInstant : XPrim [.str] (.result .num .str)
  | formatInstant : XPrim [.num] .str
  | parseOffset (lo hi : Int) : XPrim [.str] (.result (.int lo hi) .str)
  | dateOf (lo hi : Int) : XPrim [.num, .int lo hi] (.int lo hi)
  | startOf (lo hi : Int) : XPrim [.int lo hi, .int lo hi] .num
  /-- 0 the year, 1 the month, 2 the day of the month, 3 the ISO weekday of a day number. -/
  | datePart (k : Nat) (lo hi : Int) : XPrim [.int lo hi] (.int lo hi)
  | addMonths (lo hi : Int) : XPrim [.int lo hi, .int lo hi] (.int lo hi)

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
  /-- A JSON value as its kind and payload, and back. -/
  | jsonView : Prim [.json] (.sum jsonFields)
  | jsonOf : Prim [.sum jsonFields] .json
  /-- A typed value as JSON, and JSON read as a typed value or the reason it is not one. -/
  | toJson (t : Ty) : Prim [t] .json
  | fromJson (t : Ty) : Prim [.json] (.result t .str)
  /-- Text, numbers, regular expressions and dates (`XPrim`). -/
  | ext {args : List Ty} {r : Ty} (p : XPrim args r) : Prim args r

variable {D : List Ty}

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

/-- A string result, or the error message. -/
def strResult {t : Ty} : Except String (Ty.denote D t) → Ty.denote D (.result t .str)
  | .ok v => ⟨.ok v.1, .ok v.2⟩
  | .error m => ⟨.err (.str m), .err (.str m)⟩

def strV (s : String) : Ty.denote D .str := ⟨.str s, .str s⟩

/-- A safe integer as a number, or `overflow`. -/
def mkSafeNum (z : Int) : Except Err (Ty.denote D .num) :=
  if -maxSafe ≤ z ∧ z ≤ maxSafe then .ok ⟨.num z, .num _⟩ else .error .overflow

def countArg (q : Rat) : Nat := if q < 0 then 0 else q.floor.toNat

def optStr (o : Option String) : Ty.denote D (.option .str) :=
  match o with
  | some s => ⟨.some (.str s), .some (.str s)⟩
  | none => ⟨.none, .none⟩

/-- Apply a text, number, regular expression or date primitive. -/
def XPrim.apply : {args : List Ty} → {r : Ty} → XPrim args r → Env D args → Except Err (Ty.denote D r)
  | _, _, .lower, .cons a .nil => .ok (strV (asciiLower (strVal a.1)))
  | _, _, .upper, .cons a .nil => .ok (strV (asciiUpper (strVal a.1)))
  | _, _, .split, .cons a (.cons b .nil) => .ok (ofListV ((splitOn (strVal a.1) (strVal b.1)).map strV))
  | _, _, .join, .cons a (.cons b .nil) =>
    .ok (strV (String.intercalate (strVal b.1) ((toListV a).map fun x => strVal x.1)))
  | _, _, .slice, .cons a (.cons i (.cons j .nil)) =>
    .ok (strV (sliceChars (strVal a.1) (countArg (ratVal i.1)) (countArg (ratVal j.1))))
  | _, _, .replace, .cons a (.cons p (.cons r .nil)) =>
    .ok (strV (replaceAll (strVal a.1) (strVal p.1) (strVal r.1)))
  | _, _, .parseInt lo hi, .cons a .nil =>
    let s := strVal a.1
    .ok (strResult (match parseZ s with
      | some z => if h : lo ≤ z ∧ z ≤ hi then .ok ⟨.int z, .int h.1 h.2⟩
        else .error s!"not an integer in {lo}..{hi}: {s}"
      | none => .error s!"not an integer: {s}"))
  | _, _, .parseNum, .cons a .nil =>
    let s := strVal a.1
    .ok (strResult (match parseDec s with
      | some q => .ok ⟨.num q, .num q⟩
      | none => .error s!"not a number: {s}"))
  | _, _, .isInteger, .cons a .nil => .ok ⟨.bool ((ratVal a.1).den == 1), .bool _⟩
  | _, _, .formatFixed k, .cons a .nil => .ok (strV (fmtFixed (ratVal a.1) k))
  | _, _, .reTest pat, .cons a .nil =>
    .ok ⟨.bool (match Regex.compile pat with
      | .ok p => Regex.test p (strVal a.1)
      | .error _ => false), .bool _⟩
  | _, _, .reFind pat, .cons a .nil =>
    .ok (optStr (match Regex.compile pat with
      | .ok p => Regex.find p (strVal a.1)
      | .error _ => none))
  | _, _, .reCaptures pat, .cons a .nil =>
    match (Regex.compile pat).toOption.bind (fun p => Regex.captures p (strVal a.1)) with
    | some gs => .ok ⟨.some (.list (Vals.ofList (gs.map fun g => (optStr (D := D) g).1))),
        .some (.list (by
          induction gs with
          | nil => exact .nil
          | cons g gs ih => exact .cons (optStr g).2 ih))⟩
    | none => .ok ⟨.none, .none⟩
  | _, _, .reReplace pat, .cons a (.cons r .nil) =>
    .ok (strV (match Regex.compile pat with
      | .ok p => Regex.replaceAll p (strVal a.1) (strVal r.1)
      | .error _ => strVal a.1))
  | _, _, .parseDate lo hi, .cons a .nil =>
    .ok (strResult ((Time.parseDate (strVal a.1)).bind fun z =>
      match mkInt (D := D) lo hi z with
      | .ok v => .ok v
      | .error _ => .error s!"not a date (YYYY-MM-DD): {strVal a.1}"))
  | _, _, .formatDate _ _, .cons a .nil => .ok (strV (Time.formatDate (intVal a.1)))
  | _, _, .parseInstant, .cons a .nil =>
    .ok (strResult ((Time.parseInstant (strVal a.1)).map fun z => ⟨.num z, .num _⟩))
  | _, _, .formatInstant, .cons a .nil => .ok (strV (Time.formatInstant (ratVal a.1).floor))
  | _, _, .parseOffset lo hi, .cons a .nil =>
    .ok (strResult ((Time.parseOffset (strVal a.1)).bind fun z =>
      match mkInt (D := D) lo hi z with
      | .ok v => .ok v
      | .error _ => .error s!"not an offset (Z, +HH:MM or -HH:MM): {strVal a.1}"))
  | _, _, .dateOf lo hi, .cons a (.cons o .nil) => mkInt lo hi (Time.dateOf (ratVal a.1).floor (intVal o.1))
  | _, _, .startOf _ _, .cons a (.cons o .nil) => mkSafeNum (Time.startOf (intVal a.1) (intVal o.1))
  | _, _, .datePart k lo hi, .cons a .nil =>
    let z := intVal a.1
    let (y, m, d) := Time.civil z
    mkInt lo hi (match k with
      | 0 => y | 1 => m | 2 => d | _ => Time.weekday z)
  | _, _, .addMonths lo hi, .cons a (.cons n .nil) => mkInt lo hi (Time.addMonths (intVal a.1) (intVal n.1))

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
  | _, _, .jsonView, .cons a .nil => .ok ⟨a.1, a.2.json_inv⟩
  | _, _, .jsonOf, .cons a .nil => .ok ⟨a.1, .json a.2⟩
  | _, _, .toJson t, .cons a .nil => .ok (toJ t a.1)
  | _, _, .fromJson t, .cons a .nil => .ok (Exegra.Fn.fromJson t a)
  | _, _, .ext p, xs => p.apply xs

/-- **The core's integer arithmetic is the behaviour calculus's**: the arithmetic primitive is
`Core.Behav.AOp.apply` on the integer type, read back as a core integer. -/
theorem arith_is_behav (op : Behav.AOp) (lo hi : Int) (a b : Ty.denote D (.int lo hi)) :
    Prim.apply (.arith op lo hi) (.cons a (.cons b .nil)) =
      ofBehavInt (Behav.AOp.apply op (.int lo hi) (intVal a.1) (intVal b.1)) (fun _ h => apply_typed h) :=
  rfl

end Exegra.Fn
