import Exegra.Fn.Decimal

/-!
Text, numbers and dates of the business-language core (docs/business-language.md, 4.6 and 4.7):
plain functions on strings, integers and rationals that the primitives of `Fn/Prim` apply, with
the laws backends rely on.

* **Case** is ASCII-exact: `asciiLower` and `asciiUpper` change `A`-`Z` and `a`-`z` and keep every
  other character, so `É` stays `É`. Both are idempotent (`asciiLower_idem`, `asciiUpper_idem`).
* **Trim** removes Rust's White_Space from both ends and is idempotent (`trimWS_idem`).
* **Integers** are written in decimal with a leading `-` (`showZ`) and read back by `parseZ`, which
  takes an optional sign and at least one digit; `parseZ_showZ` is the round trip.
* **Dates.** An instant is milliseconds since 1970-01-01T00:00:00Z; a calendar date is a day number,
  days since 1970-01-01, in the proleptic Gregorian calendar (`civil`, `daysOf`). A time zone is an
  explicit offset in minutes: the core has no time-zone database, so daylight saving is the caller's
  to resolve.
-/

namespace Exegra.Fn

theorem toNat_ofNat_lt {n : Nat} (h : n < 0xd800) : (Char.ofNat n).toNat = n := by
  simp [Char.ofNat, Char.ofNatAux, Nat.isValidChar, h]

/-! ### Strings -/

def lowerC (c : Char) : Char := if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c
def upperC (c : Char) : Char := if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then Char.ofNat (c.toNat - 32) else c

def asciiLower (s : String) : String := String.ofList (s.toList.map lowerC)
def asciiUpper (s : String) : String := String.ofList (s.toList.map upperC)

theorem lowerC_idem (c : Char) : lowerC (lowerC c) = lowerC c := by
  unfold lowerC
  by_cases h : 65 ≤ c.toNat ∧ c.toNat ≤ 90
  · have hv : (Char.ofNat (c.toNat + 32)).toNat = c.toNat + 32 := toNat_ofNat_lt (by omega)
    rw [if_pos h, hv, if_neg (by omega)]
  · rw [if_neg h, if_neg h]

theorem upperC_idem (c : Char) : upperC (upperC c) = upperC c := by
  unfold upperC
  by_cases h : 97 ≤ c.toNat ∧ c.toNat ≤ 122
  · have hv : (Char.ofNat (c.toNat - 32)).toNat = c.toNat - 32 := toNat_ofNat_lt (by omega)
    rw [if_pos h, hv, if_neg (by omega)]
  · rw [if_neg h, if_neg h]

theorem asciiLower_idem (s : String) : asciiLower (asciiLower s) = asciiLower s := by
  simp [asciiLower, List.map_map, Function.comp_def, lowerC_idem]

theorem asciiUpper_idem (s : String) : asciiUpper (asciiUpper s) = asciiUpper s := by
  simp [asciiUpper, List.map_map, Function.comp_def, upperC_idem]

/-- Rust's `White_Space` characters, which `str::trim` removes (U+0085 is one, U+FEFF is not). -/
def isWhiteSpace (c : Char) : Bool :=
  let n := c.toNat
  (0x9 ≤ n && n ≤ 0xD) || n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
    n == 0x3000

def trimList (l : List Char) : List Char :=
  ((l.dropWhile isWhiteSpace).reverse.dropWhile isWhiteSpace).reverse

def trimWS (s : String) : String := String.ofList (trimList s.toList)

/-- A list whose first item is not white space is kept by `dropWhile`. -/
theorem dropWhile_ws_self : ∀ {l : List Char}, (∀ c, l.head? = some c → isWhiteSpace c = false) →
    l.dropWhile isWhiteSpace = l
  | [], _ => rfl
  | c :: _, h => by simp [h c rfl]

theorem head_dropWhile_ws : ∀ (l : List Char) (c : Char),
    (l.dropWhile isWhiteSpace).head? = some c → isWhiteSpace c = false
  | [], _, h => by simp at h
  | d :: l, c, h => by
    by_cases hd : isWhiteSpace d = true
    · simp only [List.dropWhile_cons, hd, if_true] at h
      exact head_dropWhile_ws l c h
    · simp only [List.dropWhile_cons, hd] at h
      simp at h; subst h; simpa using hd

theorem trimList_idem (l : List Char) : trimList (trimList l) = trimList l := by
  unfold trimList
  generalize ha : l.dropWhile isWhiteSpace = a
  generalize hx : a.reverse.dropWhile isWhiteSpace = x
  have hxa : ∃ p, a.reverse = p ++ x := by
    rw [← hx]; exact ⟨_, (List.takeWhile_append_dropWhile).symm⟩
  have hhead_x : ∀ c, x.head? = some c → isWhiteSpace c = false := by
    rw [← hx]; exact head_dropWhile_ws _
  have hhead_a : ∀ c, a.head? = some c → isWhiteSpace c = false := by
    rw [← ha]; exact head_dropWhile_ws _
  have h1 : x.reverse.dropWhile isWhiteSpace = x.reverse := by
    apply dropWhile_ws_self
    intro c hc
    rw [List.head?_reverse] at hc
    obtain ⟨p, hp⟩ := hxa
    have : a.reverse.getLast? = some c := by
      rw [hp, List.getLast?_append]; simp [hc]
    rw [List.getLast?_reverse] at this
    exact hhead_a c this
  rw [h1, List.reverse_reverse, dropWhile_ws_self hhead_x]

theorem trimWS_idem (s : String) : trimWS (trimWS s) = trimWS s := by
  simp [trimWS, trimList_idem]

/-- `s` split at every occurrence of `sep` (Rust `str::split`); an empty separator splits into
characters. -/
def splitOn (s sep : String) : List String :=
  if sep.isEmpty then s.toList.map String.singleton else s.splitOn sep

/-- Characters `i` to `j` (exclusive) by scalar value, clamped to the string. -/
def sliceChars (s : String) (i j : Nat) : String := String.ofList ((s.toList.drop i).take (j - i))

/-- Every non-overlapping occurrence of `p`, left to right, replaced by `r`; an empty `p` changes
nothing. -/
def replaceAll (s p r : String) : String := if p.isEmpty then s else s.replace p r

/-! ### Integers in decimal -/

/-- The decimal digits of `n`, least significant first; `0` has the one digit `0`. -/
def rdigits (n : Nat) : List Nat :=
  if h : n < 10 then [n] else n % 10 :: rdigits (n / 10)
termination_by n
decreasing_by omega

def ofRDigits : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * ofRDigits ds

theorem ofRDigits_rdigits (n : Nat) : ofRDigits (rdigits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold rdigits
    split
    · simp [ofRDigits]
    · simp only [ofRDigits]; rw [ih (n / 10) (by omega)]; omega

theorem rdigits_lt (n : Nat) : ∀ d ∈ rdigits n, d < 10 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold rdigits
    split
    · simpa
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with h | h
      · omega
      · exact ih (n / 10) (by omega) d h

def digitChar (d : Nat) : Char := Char.ofNat (48 + d)

def charDigit? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48) else none

theorem charDigit_digitChar {d : Nat} (h : d < 10) : charDigit? (digitChar d) = some d := by
  have hv : (digitChar d).toNat = 48 + d := toNat_ofNat_lt (by omega)
  unfold charDigit?
  rw [hv, if_pos (by omega)]
  simp

/-- Read most significant digit first. -/
def natOfChars : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => (charDigit? c).bind fun d => natOfChars cs (10 * acc + d)

theorem natOfChars_map (bs : List Nat) (hb : ∀ d ∈ bs, d < 10) (acc : Nat) :
    natOfChars (bs.map digitChar) acc = some (bs.foldl (fun a d => 10 * a + d) acc) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons d bs ih =>
    simp only [List.map_cons, natOfChars, charDigit_digitChar (hb d List.mem_cons_self),
      Option.bind_some, List.foldl_cons]
    exact ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)) _

theorem foldl_reverse_ofRDigits (ds : List Nat) :
    ds.reverse.foldl (fun a d => 10 * a + d) 0 = ofRDigits ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.reverse_cons, List.foldl_append, ih, List.foldl_cons,
      List.foldl_nil, ofRDigits]; omega

theorem natOfChars_rdigits (n : Nat) :
    natOfChars ((rdigits n).reverse.map digitChar) 0 = some n := by
  rw [natOfChars_map _ (fun d hd => rdigits_lt n d (List.mem_reverse.mp hd)),
    foldl_reverse_ofRDigits, ofRDigits_rdigits]

theorem rdigits_ne_nil (n : Nat) : rdigits n ≠ [] := by
  unfold rdigits; split <;> simp

theorem digitChar_ne {d : Nat} (h : d < 10) (c : Char) (hc : c = '-' ∨ c = '+') : digitChar d ≠ c := by
  intro e
  have hv : (digitChar d).toNat = 48 + d := toNat_ofNat_lt (by omega)
  rcases hc with rfl | rfl <;> (rw [e] at hv; simp at hv; omega)

/-- An integer in decimal, `-` before a negative one. -/
def showZ (z : Int) : String :=
  String.ofList ((if z < 0 then ['-'] else []) ++ (rdigits z.natAbs).reverse.map digitChar)

/-- An optional sign and at least one decimal digit, nothing else. -/
def parseZ (s : String) : Option Int :=
  match s.toList with
  | [] => none
  | c :: cs =>
    if c = '-' then (if cs = [] then none else (natOfChars cs 0).map fun n => -(n : Int))
    else if c = '+' then (if cs = [] then none else (natOfChars cs 0).map fun n => (n : Int))
    else (natOfChars (c :: cs) 0).map fun n => (n : Int)

theorem parseZ_showZ (z : Int) : parseZ (showZ z) = some z := by
  have hne := rdigits_ne_nil z.natAbs
  have hlt : ∀ d ∈ (rdigits z.natAbs).reverse, d < 10 := fun d hd => rdigits_lt _ d (List.mem_reverse.mp hd)
  obtain ⟨b, bs, hbs⟩ : ∃ b bs, (rdigits z.natAbs).reverse = b :: bs := by
    cases h : (rdigits z.natAbs).reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hne
    | cons b bs => exact ⟨b, bs, rfl⟩
  have hb : b < 10 := hlt b (by rw [hbs]; exact List.mem_cons_self)
  have hn := natOfChars_rdigits z.natAbs
  rw [hbs, List.map_cons] at hn
  unfold parseZ showZ
  rw [String.toList_ofList, hbs, List.map_cons]
  by_cases hz : z < 0
  · simp only [hz, if_true, List.cons_append, List.nil_append]
    rw [if_neg (List.cons_ne_nil _ _), hn]
    simp; omega
  · simp only [hz, if_false, List.nil_append]
    rw [if_neg (digitChar_ne hb _ (.inl rfl)), if_neg (digitChar_ne hb _ (.inr rfl)), hn]
    simp; omega

/-! ### Decimal numbers -/

/-- An optional sign, digits, and optionally a point and digits, as an exact rational. -/
def parseDec (s : String) : Option Rat :=
  let (neg, cs) := match s.toList with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  let isD (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57
  let ip := cs.takeWhile isD
  let rest := cs.dropWhile isD
  let fp : Option (List Char) := match rest with
    | [] => some []
    | '.' :: fs => if !fs.isEmpty && fs.all isD then some fs else none
    | _ => none
  if ip.isEmpty then none else
  match fp, natOfChars (ip ++ fp.getD []) 0 with
  | some fs, some m =>
    let q : Rat := (m : Rat) / ((10 ^ fs.length : Nat) : Rat)
    some (if neg then -q else q)
  | _, _ => none

/-- `q` with `places` digits after the point, rounded half to even. -/
def fmtFixed (q : Rat) (places : Nat) : String :=
  let m := roundTo .halfEven places q
  let ds := (rdigits m.natAbs).reverse.map digitChar
  let ds := List.replicate (places + 1 - ds.length) '0' ++ ds
  let body := if places = 0 then ds else ds.take (ds.length - places) ++ ['.'] ++ ds.drop (ds.length - places)
  String.ofList ((if m < 0 then ['-'] else []) ++ body)

end Exegra.Fn
