import Exegra.Fn.Text

/-!
Dates and instants of the business-language core (docs/business-language.md, 4.7). An instant is
an integer of milliseconds since 1970-01-01T00:00:00Z, with no leap seconds; a calendar date is a
day number, days since 1970-01-01, in the proleptic Gregorian calendar. Conversion between the two
takes an explicit offset from UTC in minutes: the core has no time-zone database and no clock, so
the offset in force (daylight saving included) and the current time are inputs.

ISO 8601 is read and written in its extended form: `YYYY-MM-DD` for a date, and
`YYYY-MM-DDTHH:MM[:SS[.f]](Z|+HH:MM|-HH:MM)` for an instant, with one to three fraction digits.
An instant is written `YYYY-MM-DDTHH:MM:SS.sssZ`; a year outside 0..9999 is written with a sign
and six digits, as JavaScript's `toISOString` does.
-/

namespace Exegra.Fn.Time

def msPerDay : Int := 86400000

/-- The day number of a civil date (H. Hinnant's `days_from_civil`). -/
def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let doy := (153 * (if m > 2 then m - 3 else m + 9) + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The civil date of a day number (`civil_from_days`). -/
def civil (z : Int) : Int × Int × Int :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400, m, d)

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Int) : Int :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- The day number of a valid civil date. -/
def daysOf (y m d : Int) : Option Int :=
  if 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m then some (daysFromCivil y m d) else none

/-- 1 for Monday to 7 for Sunday (ISO); 1970-01-01 was a Thursday. -/
def weekday (z : Int) : Int := (z + 3) % 7 + 1

/-- `n` months later (earlier for a negative `n`), the day clamped to the month's last day. -/
def addMonths (z n : Int) : Int :=
  let (y, m, d) := civil z
  let k := y * 12 + (m - 1) + n
  let y' := k / 12
  let m' := k % 12 + 1
  daysFromCivil y' m' (min d (daysInMonth y' m'))

/-- The day number at an instant, at an offset of `off` minutes from UTC. -/
def dateOf (ms off : Int) : Int := (ms + off * 60000) / msPerDay

/-- The instant a day starts, at an offset of `off` minutes from UTC. -/
def startOf (z off : Int) : Int := z * msPerDay - off * 60000

/-! ### ISO 8601 -/

def dig (c : Char) : Option Int := (charDigit? c).map Int.ofNat

def num2 (a b : Char) : Option Int := do return 10 * (← dig a) + (← dig b)
def num4 (a b c d : Char) : Option Int := do return 100 * (← num2 a b) + (← num2 c d)

def pad (k : Nat) (n : Nat) : String :=
  let s := showZ n
  String.ofList (List.replicate (k - s.length) '0') ++ s

def showYear (y : Int) : String :=
  if 0 ≤ y ∧ y ≤ 9999 then pad 4 y.toNat
  else (if y < 0 then "-" else "+") ++ pad 6 y.natAbs

def formatDate (z : Int) : String :=
  let (y, m, d) := civil z
  showYear y ++ "-" ++ pad 2 m.toNat ++ "-" ++ pad 2 d.toNat

/-- `YYYY-MM-DD`. -/
def readDate : List Char → Option (Int × List Char)
  | y1 :: y2 :: y3 :: y4 :: '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: rest => do
    let z ← daysOf (← num4 y1 y2 y3 y4) (← num2 m1 m2) (← num2 d1 d2)
    return (z, rest)
  | _ => none

def parseDate (s : String) : Except String Int :=
  match readDate s.toList with
  | some (z, []) => .ok z
  | _ => .error s!"not a date (YYYY-MM-DD): {s}"

/-- `Z`, `+HH:MM` or `-HH:MM`, as minutes east of UTC. -/
def readOffset : List Char → Option Int
  | ['Z'] => some 0
  | [sg, h1, h2, ':', m1, m2] => do
    let h ← num2 h1 h2
    let m ← num2 m1 m2
    if h > 23 ∨ m > 59 then none
    else if sg == '+' then some (h * 60 + m) else if sg == '-' then some (-(h * 60 + m)) else none
  | _ => none

def parseOffset (s : String) : Except String Int :=
  match readOffset s.toList with
  | some o => .ok o
  | none => .error s!"not an offset (Z, +HH:MM or -HH:MM): {s}"

/-- Seconds and a fraction of one to three digits, as milliseconds, then the rest. -/
def readSecs : List Char → Option (Int × List Char)
  | ':' :: s1 :: s2 :: '.' :: rest => do
    let s ← num2 s1 s2
    let ds := rest.takeWhile isDigitC
    if ds.length < 1 ∨ ds.length > 3 then none
    let f ← natOfChars ds 0
    return (s * 1000 + f * 10 ^ (3 - ds.length), rest.dropWhile isDigitC)
  | ':' :: s1 :: s2 :: rest => do return ((← num2 s1 s2) * 1000, rest)
  | rest => some (0, rest)
where isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def parseInstant (s : String) : Except String Int :=
  let bad : Except String Int := .error s!"not an ISO 8601 instant: {s}"
  match readDate s.toList with
  | some (z, []) => .ok (z * msPerDay)
  | some (z, 'T' :: h1 :: h2 :: ':' :: n1 :: n2 :: rest) =>
    match num2 h1 h2, num2 n1 n2, readSecs rest with
    | some h, some n, some (ms, zone) =>
      match readOffset zone with
      | some off =>
        if h > 23 ∨ n > 59 ∨ ms ≥ 60000 then bad
        else .ok (z * msPerDay + h * 3600000 + n * 60000 + ms - off * 60000)
      | none => bad
    | _, _, _ => bad
  | _ => bad

def formatInstant (ms : Int) : String :=
  let z := ms / msPerDay
  let r := (ms - z * msPerDay).toNat
  formatDate z ++ "T" ++ pad 2 (r / 3600000) ++ ":" ++ pad 2 (r / 60000 % 60) ++ ":" ++
    pad 2 (r / 1000 % 60) ++ "." ++ pad 3 (r % 1000) ++ "Z"

end Exegra.Fn.Time
