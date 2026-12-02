/-!
Regular expressions of the business-language core (docs/business-language.md, 4.6): an RE2-style
subset, compiled to a program and run by a Pike VM, so matching takes time linear in the input and
is total by structure (no backtracking, no backreferences, no lookaround).

The subset: literals; `.` (any character but a newline); classes `[a-z_]` and `[^...]`; the escapes
`\d \D \w \W \s \S`, `\n \t \r` and an escaped punctuation character; anchors `^` and `$` (of the
whole string); groups `(...)` (capturing, numbered by their opening parenthesis) and `(?:...)`;
alternation `|`; quantifiers `* + ?` and `{n}`, `{n,}`, `{n,m}` (at most 100), each lazy with a
trailing `?`. Matching is leftmost-first, as RE2 and Perl: among the matches starting at the
leftmost position the one an ordered backtracking search would find. Characters are Unicode scalar
values; `\d`, `\w` and `\s` are ASCII.
-/

namespace Exegra.Fn.Regex

/-- A set of characters: inclusive ranges, possibly negated. -/
structure CSet where
  ranges : List (Nat × Nat)
  neg : Bool := false
  deriving Repr, DecidableEq

def CSet.test (s : CSet) (c : Char) : Bool :=
  (s.ranges.any fun r => r.1 ≤ c.toNat && c.toNat ≤ r.2) != s.neg

inductive Re where
  | set (s : CSet)
  | empty
  | cat (a b : Re)
  | alt (a b : Re)
  | star (a : Re) (greedy : Bool)
  | plus (a : Re) (greedy : Bool)
  | opt (a : Re) (greedy : Bool)
  | group (k : Nat) (a : Re)
  | bol
  | eol
  deriving Repr, Inhabited

inductive Inst where
  | set (s : CSet)
  | split (x y : Nat)
  | jmp (x : Nat)
  | save (k : Nat)
  | bol
  | eol
  | done
  deriving Repr, Inhabited

/-! ### Parsing -/

def digitR : List (Nat × Nat) := [(48, 57)]
def wordR : List (Nat × Nat) := [(48, 57), (65, 90), (95, 95), (97, 122)]
def spaceR : List (Nat × Nat) := [(9, 10), (12, 13), (32, 32)]

/-- The set of an escape `\c`, outside or inside a class. -/
def escSet (c : Char) : Except String CSet :=
  match c with
  | 'd' => .ok ⟨digitR, false⟩ | 'D' => .ok ⟨digitR, true⟩
  | 'w' => .ok ⟨wordR, false⟩ | 'W' => .ok ⟨wordR, true⟩
  | 's' => .ok ⟨spaceR, false⟩ | 'S' => .ok ⟨spaceR, true⟩
  | 'n' => .ok ⟨[(10, 10)], false⟩ | 't' => .ok ⟨[(9, 9)], false⟩ | 'r' => .ok ⟨[(13, 13)], false⟩
  | c => if "\\.+*?()|[]{}^$-/".toList.contains c then .ok ⟨[(c.toNat, c.toNat)], false⟩
    else .error s!"unknown escape \\{c}"

abbrev P := Except String

def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- A decimal number at the front. -/
def readNat : List Char → Option (Nat × List Char)
  | c :: cs => if isDigitC c then
      let ds := (c :: cs).takeWhile isDigitC
      some (ds.foldl (fun a d => 10 * a + (d.toNat - 48)) 0, (c :: cs).dropWhile isDigitC)
    else none
  | [] => none

/-- The items of a class up to `]`. -/
def parseClass : Nat → List Char → List (Nat × Nat) → P (List (Nat × Nat) × List Char)
  | 0, _, _ => .error "the pattern is too long"
  | _ + 1, [], _ => .error "missing ]"
  | _ + 1, ']' :: rest, acc => .ok (acc, rest)
  | n + 1, '\\' :: c :: rest, acc => do
    let s ← escSet c
    if s.neg then throw s!"\\{c} inside a class" else parseClass n rest (acc ++ s.ranges)
  | n + 1, a :: '-' :: b :: rest, acc =>
    if b == ']' then parseClass n (']' :: rest) (acc ++ [(a.toNat, a.toNat), (45, 45)])
    else if b.toNat < a.toNat then .error s!"the range {a}-{b} is reversed"
    else parseClass n rest (acc ++ [(a.toNat, b.toNat)])
  | n + 1, a :: rest, acc => parseClass n rest (acc ++ [(a.toNat, a.toNat)])

/-- `a` repeated `k` times. -/
def Re.times (a : Re) : Nat → Re
  | 0 => .empty
  | k + 1 => .cat a (a.times k)

/-- `a` at most `k` times, nested so that the greedy order is longest first. -/
def Re.upTo (a : Re) (g : Bool) : Nat → Re
  | 0 => .empty
  | k + 1 => .opt (.cat a (a.upTo g k)) g

def maxRep : Nat := 100

/-- A counted quantifier's bounds after the `{`. -/
def parseCount (cs : List Char) : P (Nat × Option Nat × List Char) := do
  let some (lo, r1) := readNat cs | throw "a count is expected after {"
  match r1 with
  | '}' :: r => return (lo, some lo, r)
  | ',' :: '}' :: r => return (lo, none, r)
  | ',' :: r2 =>
    let some (hi, r3) := readNat r2 | throw "a count is expected after ,"
    match r3 with
    | '}' :: r => if hi < lo then throw s!"the count {lo},{hi} is reversed" else return (lo, some hi, r)
    | _ => throw "missing }"
  | _ => throw "missing }"

/-- Apply the quantifiers that follow an atom. -/
def quantify : Nat → Re → List Char → P (Re × List Char)
  | 0, _, _ => .error "the pattern is too long"
  | n + 1, a, cs =>
    let lazy (r : List Char) : Bool × List Char := match r with
      | '?' :: r => (false, r)
      | r => (true, r)
    match cs with
    | '*' :: r => let (g, r) := lazy r; quantify n (.star a g) r
    | '+' :: r => let (g, r) := lazy r; quantify n (.plus a g) r
    | '?' :: r => let (g, r) := lazy r; quantify n (.opt a g) r
    | '{' :: r => do
      let (lo, hi, r) ← parseCount r
      if lo > maxRep || (hi.getD lo) > maxRep then throw s!"a count above {maxRep}"
      let (g, r) := lazy r
      let e := match hi with
        | none => .cat (a.times lo) (.star a g)
        | some h => .cat (a.times lo) (a.upTo g (h - lo))
      quantify n e r
    | r => .ok (a, r)

mutual
/-- Alternatives separated by `|`; `k` is the number of groups opened so far. -/
def parseAlt : Nat → List Char → Nat → P (Re × List Char × Nat)
  | 0, _, _ => .error "the pattern is too long"
  | n + 1, cs, k => do
    let (a, r, k) ← parseCat n cs k .empty
    match r with
    | '|' :: r => do
      let (b, r, k) ← parseAlt n r k
      return (.alt a b, r, k)
    | r => return (a, r, k)

/-- A sequence, up to `|`, `)` or the end. -/
def parseCat : Nat → List Char → Nat → Re → P (Re × List Char × Nat)
  | 0, _, _, _ => .error "the pattern is too long"
  | _ + 1, [], k, acc => .ok (acc, [], k)
  | _ + 1, '|' :: r, k, acc => .ok (acc, '|' :: r, k)
  | _ + 1, ')' :: r, k, acc => .ok (acc, ')' :: r, k)
  | n + 1, cs, k, acc => do
    let (a, r, k) ← parseAtom n cs k
    let (a, r) ← quantify (r.length + 1) a r
    parseCat n r k (match acc with | .empty => a | acc => .cat acc a)

/-- One atom. -/
def parseAtom : Nat → List Char → Nat → P (Re × List Char × Nat)
  | 0, _, _ => .error "the pattern is too long"
  | n + 1, cs, k =>
    match cs with
    | '(' :: '?' :: ':' :: r => do
      let (a, r, k) ← parseAlt n r k
      match r with
      | ')' :: r => return (a, r, k)
      | _ => throw "missing )"
    | '(' :: '?' :: _ => .error "only (?: ...) groups are supported"
    | '(' :: r => do
      let (a, r, k') ← parseAlt n r (k + 1)
      match r with
      | ')' :: r => return (.group (k + 1) a, r, k')
      | _ => throw "missing )"
    | '[' :: '^' :: r => do
      let (rs, r) ← parseClass (r.length + 1) r []
      return (.set ⟨rs, true⟩, r, k)
    | '[' :: r => do
      let (rs, r) ← parseClass (r.length + 1) r []
      return (.set ⟨rs, false⟩, r, k)
    | '.' :: r => .ok (.set ⟨[(10, 10)], true⟩, r, k)
    | '^' :: r => .ok (.bol, r, k)
    | '$' :: r => .ok (.eol, r, k)
    | '\\' :: c :: r => do return (.set (← escSet c), r, k)
    | ['\\'] => .error "a trailing \\"
    | c :: r =>
      if "*+?{".toList.contains c then .error s!"nothing to repeat before {c}"
      else if c == ']' || c == '}' then .error s!"an unmatched {c}"
      else .ok (.set ⟨[(c.toNat, c.toNat)], false⟩, r, k)
    | [] => .error "an empty atom"
end

/-! ### Compiling -/

/-- The code of `a` placed at `pc`. -/
def comp : Re → Nat → List Inst
  | .set s, _ => [.set s]
  | .empty, _ => []
  | .bol, _ => [.bol]
  | .eol, _ => [.eol]
  | .cat a b, pc => let ca := comp a pc; ca ++ comp b (pc + ca.length)
  | .alt a b, pc =>
    let ca := comp a (pc + 1)
    let cb := comp b (pc + 2 + ca.length)
    [.split (pc + 1) (pc + 2 + ca.length)] ++ ca ++ [.jmp (pc + 2 + ca.length + cb.length)] ++ cb
  | .star a g, pc =>
    let ca := comp a (pc + 1)
    let out := pc + 2 + ca.length
    [if g then .split (pc + 1) out else .split out (pc + 1)] ++ ca ++ [.jmp pc]
  | .plus a g, pc =>
    let ca := comp a pc
    let out := pc + ca.length + 1
    ca ++ [if g then .split pc out else .split out pc]
  | .opt a g, pc =>
    let ca := comp a (pc + 1)
    let out := pc + 1 + ca.length
    [if g then .split (pc + 1) out else .split out (pc + 1)] ++ ca
  | .group k a, pc => [.save (2 * k)] ++ comp a (pc + 1) ++ [.save (2 * k + 1)]

/-- A compiled pattern: its program and its number of groups (group 0 is the whole match). -/
structure Prog where
  code : Array Inst
  groups : Nat
  deriving Inhabited

def maxCode : Nat := 20000

def compile (pattern : String) : Except String Prog := do
  let cs := pattern.toList
  let (re, rest, k) ← parseAlt (2 * cs.length + 2) cs 0
  if !rest.isEmpty then throw "an unmatched )"
  let code := comp (.group 0 re) 0 ++ [.done]
  if code.length > maxCode then throw "the pattern is too large"
  return ⟨code.toArray, k + 1⟩

/-! ### Running -/

abbrev Caps := Array (Option Nat)

/-- Follow the instructions that consume nothing from `pc`, adding the threads that wait on a
character (or the end) to `list` in priority order. `seen` holds the instructions already
reached at this position; `fuel` bounds the depth by the program's length. -/
def addThread (p : Prog) (n pos : Nat) : Nat → List (Nat × Caps) × Array Bool → Nat → Caps →
    List (Nat × Caps) × Array Bool
  | 0, st, _, _ => st
  | fuel + 1, (list, seen), pc, caps =>
    if seen.getD pc true then (list, seen) else
    let seen := seen.set! pc true
    match p.code[pc]? with
    | some (.jmp x) => addThread p n pos fuel (list, seen) x caps
    | some (.split x y) =>
      let st := addThread p n pos fuel (list, seen) x caps
      addThread p n pos fuel st y caps
    | some (.save k) => addThread p n pos fuel (list, seen) (pc + 1) (caps.set! k (some pos))
    | some .bol => if pos == 0 then addThread p n pos fuel (list, seen) (pc + 1) caps else (list, seen)
    | some .eol => if pos == n then addThread p n pos fuel (list, seen) (pc + 1) caps else (list, seen)
    | some _ => (list ++ [(pc, caps)], seen)
    | none => (list, seen)

def fresh (p : Prog) : Array Bool := Array.replicate p.code.size false

/-- Step every thread over the character `c` at `pos` into `st`, the threads of the next
position; stop at the first thread that has matched, which outranks the rest. -/
def step (p : Prog) (n pos : Nat) (c : Option Char) :
    List (Nat × Caps) → List (Nat × Caps) × Array Bool → Option Caps →
    (List (Nat × Caps) × Array Bool) × Option Caps
  | [], st, m => (st, m)
  | (pc, caps) :: rest, st, m =>
    match p.code[pc]? with
    | some .done => (st, some caps)
    | some (.set s) =>
      match c with
      | some ch => if s.test ch then
          step p n pos c rest (addThread p n (pos + 1) (p.code.size + 1) st (pc + 1) caps) m
        else step p n pos c rest st m
      | none => step p n pos c rest st m
    | _ => step p n pos c rest st m

/-- Search from `pos` over the characters `cs` (the rest of the string, of total length `n`),
`st` the threads already at `pos`: the captures of the leftmost-first match. While nothing has
matched, a new thread starts at every position, below the others. -/
def run (p : Prog) (n : Nat) : List Char → Nat → List (Nat × Caps) × Array Bool → Option Caps →
    Option Caps
  | cs, pos, st, m =>
    let st := if m.isNone then
        addThread p n pos (p.code.size + 1) st 0 (Array.replicate (2 * p.groups) none)
      else st
    match cs with
    | [] => (step p n pos none st.1 ([], fresh p) m).2
    | c :: rest =>
      let (next, m) := step p n pos (some c) st.1 ([], fresh p) m
      if next.1.isEmpty && m.isSome then m else run p n rest (pos + 1) next m

/-- The captures of the leftmost-first match at or after `start`, as character offsets. -/
def search (p : Prog) (cs : List Char) (start : Nat) : Option Caps :=
  run p cs.length (cs.drop start) start ([], fresh p) none

def slice (cs : List Char) (i j : Nat) : String := String.ofList ((cs.drop i).take (j - i))

def test (p : Prog) (s : String) : Bool := (search p s.toList 0).isSome

def find (p : Prog) (s : String) : Option String :=
  let cs := s.toList
  (search p cs 0).bind fun caps =>
    match caps[0]?, caps[1]? with
    | some (some i), some (some j) => some (slice cs i j)
    | _, _ => none

/-- Every group of the first match: the whole match first, `none` for a group that took no part. -/
def captures (p : Prog) (s : String) : Option (List (Option String)) :=
  let cs := s.toList
  (search p cs 0).map fun caps =>
    (List.range p.groups).map fun g =>
      match caps[2 * g]?, caps[2 * g + 1]? with
      | some (some i), some (some j) => some (slice cs i j)
      | _, _ => none

/-- Every non-overlapping match replaced by `r`, left to right; after an empty match the next
search starts one character later. -/
def replaceAll (p : Prog) (s r : String) : String :=
  let cs := s.toList
  let rec go : Nat → Nat → String → String
    | 0, _, acc => acc
    | fuel + 1, pos, acc =>
      match search p cs pos with
      | some caps =>
        match caps[0]?, caps[1]? with
        | some (some i), some (some j) =>
          let acc := acc ++ slice cs pos i ++ r
          if j == i then
            if j < cs.length then go fuel (j + 1) (acc ++ slice cs j (j + 1)) else acc
          else go fuel j acc
        | _, _ => acc ++ slice cs pos cs.length
      | none => acc ++ slice cs pos cs.length
  go (cs.length + 2) 0 ""

end Exegra.Fn.Regex
