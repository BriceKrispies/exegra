import Exegra.Fn.Eval
import Exegra.Json

/-!
Core terms, types and values as JSON, and the checker that turns a JSON term into an
intrinsically typed `Tm`, or refuses it. The elaborator of the surface body language
(`src/core/function-core.js`) produces this JSON; nothing it produces is trusted: a term that is
ill typed, refers to a variable, field, variant, declared type or function that does not exist,
or calls a function declared after it, is refused here, because it has no `Tm`.

The checker is bidirectional (`check` against an expected type, `infer` where the term determines
its type) and total: it runs on a fuel bound that decreases at every step.

Formats (`docs/business-language.md`, section 9 records them):

* type: `"unit" | "bool" | "num" | "str" | {"int":[lo,hi]} | {"dec":s} | {"list":T} |
  {"map":[K,V]} | {"option":T} | {"result":[T,E]} | {"record":[[name,T],...]} |
  {"sum":[[name,T],...]} | {"named":i}`;
* term: an array whose first item names the construct (`["var",i]`, `["let",e,b]`,
  `["prim",P,[args]]`, `["case",e,[alts]]`, `["ann",T,e]`, ...);
* value, read by its type: `null` unit, a bool, a number for an integer, `"n/d"` or a number for
  `num`, a string mantissa for `dec`, a string, an array for a list or a record, `[[k,v],...]` for
  a map, `null` or `[x]` for an option, `{"ok":x}` or `{"err":x}` for a result, `[i,x]` for a
  variant.
-/

namespace Exegra.Fn

open Exegra (Value objGet?)

abbrev CE := Except String

def jInt : Value → CE Int
  | .num q => if q.den = 1 then .ok q.num else .error "an integer is expected"
  | _ => .error "an integer is expected"

def jNat (j : Value) : CE Nat := do
  let z ← jInt j
  if z < 0 then throw "a natural number is expected" else pure z.toNat

def jStr : Value → CE String
  | .str s => .ok s
  | _ => .error "a string is expected"

def jArr : Value → CE (List Value)
  | .arr _ xs => .ok xs
  | _ => .error "an array is expected"

/-- A rational written `"n"` or `"n/d"`, or a JSON number. -/
def jRat : Value → CE Rat
  | .num q => .ok q
  | .str s =>
    match s.splitOn "/" with
    | [n] => match n.toInt? with
      | some z => .ok z
      | none => .error s!"not a rational: {s}"
    | [n, d] => match n.toInt?, d.toNat? with
      | some z, some k => if k = 0 then .error "a zero denominator" else .ok ((z : Rat) / (k : Rat))
      | _, _ => .error s!"not a rational: {s}"
    | _ => .error s!"not a rational: {s}"
  | _ => .error "a rational is expected"

/-- A mantissa written as a string or a JSON integer. -/
def jMantissa : Value → CE Int
  | .str s => match s.toInt? with
    | some z => .ok z
    | none => .error s!"not an integer: {s}"
  | j => jInt j

def single (fs : List (String × Value)) : CE (String × Value) :=
  match fs with
  | [kv] => .ok kv
  | _ => .error "an object with one member is expected"

mutual
def parseTy : Nat → Value → CE Ty
  | 0, _ => .error "the type is too deep"
  | _ + 1, .str "unit" => .ok .unit
  | _ + 1, .str "bool" => .ok .bool
  | _ + 1, .str "num" => .ok .num
  | _ + 1, .str "str" => .ok .str
  | _ + 1, .str "json" => .ok .json
  | n + 1, .obj _ fs => do
    let (k, v) ← single fs
    match k with
    | "int" => match v with
      | .arr _ [lo, hi] => return .int (← jInt lo) (← jInt hi)
      | _ => throw "int takes [lo, hi]"
    | "dec" => return .dec (← jNat v)
    | "list" => return .list (← parseTy n v)
    | "option" => return .option (← parseTy n v)
    | "map" => match v with
      | .arr _ [a, b] => return .map (← parseTy n a) (← parseTy n b)
      | _ => throw "map takes [K, V]"
    | "result" => match v with
      | .arr _ [a, b] => return .result (← parseTy n a) (← parseTy n b)
      | _ => throw "result takes [T, E]"
    | "record" => return .record (← parseFields n (← jArr v))
    | "sum" => return .sum (← parseFields n (← jArr v))
    | "named" => return .named (← jNat v)
    | other => throw s!"unknown type {other}"
  | _ + 1, _ => .error "not a type"

def parseFields : Nat → List Value → CE TyFields
  | 0, _ => .error "the type is too deep"
  | _ + 1, [] => .ok .nil
  | n + 1, .arr _ [name, t] :: rest => do
    return .cons (← jStr name) (← parseTy n t) (← parseFields n rest)
  | _ + 1, _ => .error "a field is [name, type]"
end

def parseRounding : String → CE Rounding
  | "down" => .ok .down | "up" => .ok .up | "halfUp" => .ok .halfUp | "halfDown" => .ok .halfDown
  | "halfEven" => .ok .halfEven | "ceiling" => .ok .ceiling | "floor" => .ok .floor
  | r => .error s!"unknown rounding {r}"

def parseAOp : String → CE Core.Behav.AOp
  | "add" => .ok .add | "sub" => .ok .sub | "mul" => .ok .mul | "div" => .ok .div | "mod" => .ok .mod
  | o => .error s!"unknown arithmetic operator {o}"

def parseCmp : String → CE CmpOp
  | "lt" => .ok .lt | "le" => .ok .le | "gt" => .ok .gt | "ge" => .ok .ge
  | o => .error s!"unknown comparison {o}"

def parseAscii : String → CE AsciiClass
  | "lower" => .ok .lower | "upper" => .ok .upper | "alpha" => .ok .alpha | "digit" => .ok .digit
  | "alnum" => .ok .alnum | c => .error s!"unknown character class {c}"

/-- A primitive with its signature. -/
def parsePrim (j : Value) : CE (Σ args r, Prim args r) := do
  let xs ← jArr j
  let ty := parseTy 64
  let regex (p : String) : CE Unit := match Regex.compile p with
    | .ok _ => pure ()
    | .error m => throw s!"the pattern {p}: {m}"
  match xs with
  | [.str "arith", .str op, lo, hi] => return ⟨_, _, .arith (← parseAOp op) (← jInt lo) (← jInt hi)⟩
  | [.str "neg", lo, hi] => return ⟨_, _, .neg (← jInt lo) (← jInt hi)⟩
  | [.str "numArith", .str op] => return ⟨_, _, .numArith (← parseAOp op)⟩
  | [.str "intToNum", lo, hi] => return ⟨_, _, .intToNum (← jInt lo) (← jInt hi)⟩
  | [.str "numToInt", lo, hi] => return ⟨_, _, .numToInt (← jInt lo) (← jInt hi)⟩
  | [.str "intCast", lo, hi, lo', hi'] =>
    return ⟨_, _, .intCast (← jInt lo) (← jInt hi) (← jInt lo') (← jInt hi')⟩
  | [.str "eq", t] => return ⟨_, _, .eq (← ty t)⟩
  | [.str "cmp", .str o, t] => return ⟨_, _, .cmp (← parseCmp o) (← ty t)⟩
  | [.str "not"] => return ⟨_, _, .not⟩
  | [.str "decAdd", s] => return ⟨_, _, .decAdd (← jNat s)⟩
  | [.str "decSub", s] => return ⟨_, _, .decSub (← jNat s)⟩
  | [.str "decMul", s, t, u, .str r] =>
    return ⟨_, _, .decMul (← jNat s) (← jNat t) (← jNat u) (← parseRounding r)⟩
  | [.str "decDiv", s, t, u, .str r] =>
    return ⟨_, _, .decDiv (← jNat s) (← jNat t) (← jNat u) (← parseRounding r)⟩
  | [.str "rescale", s, u, .str r] => return ⟨_, _, .rescale (← jNat s) (← jNat u) (← parseRounding r)⟩
  | [.str "decOfInt", lo, hi, s] => return ⟨_, _, .decOfInt (← jInt lo) (← jInt hi) (← jNat s)⟩
  | [.str "strConcat"] => return ⟨_, _, .strConcat⟩
  | [.str "strLen"] => return ⟨_, _, .strLen⟩
  | [.str "startsWith"] => return ⟨_, _, .startsWith⟩
  | [.str "endsWith"] => return ⟨_, _, .endsWith⟩
  | [.str "trim"] => return ⟨_, _, .trim⟩
  | [.str "chars"] => return ⟨_, _, .chars⟩
  | [.str "asciiAll", .str c] => return ⟨_, _, .asciiAll (← parseAscii c)⟩
  | [.str "snakeCase"] => return ⟨_, _, .snakeCase⟩
  | [.str "showInt", lo, hi] => return ⟨_, _, .showInt (← jInt lo) (← jInt hi)⟩
  | [.str "showBool"] => return ⟨_, _, .showBool⟩
  | [.str "variantName", vs] => return ⟨_, _, .variantName (← parseFields 64 (← jArr vs))⟩
  | [.str "listLen", a] => return ⟨_, _, .listLen (← ty a)⟩
  | [.str "listGet", a] => return ⟨_, _, .listGet (← ty a)⟩
  | [.str "take", a] => return ⟨_, _, .take (← ty a)⟩
  | [.str "concat", a] => return ⟨_, _, .concat (← ty a)⟩
  | [.str "reverse", a] => return ⟨_, _, .reverse (← ty a)⟩
  | [.str "sortByKey", k, a] => return ⟨_, _, .sortByKey (← ty k) (← ty a)⟩
  | [.str "mapEmpty", k, v] => return ⟨_, _, .mapEmpty (← ty k) (← ty v)⟩
  | [.str "mapGet", k, v] => return ⟨_, _, .mapGet (← ty k) (← ty v)⟩
  | [.str "mapInsert", k, v] => return ⟨_, _, .mapInsert (← ty k) (← ty v)⟩
  | [.str "mapRemove", k, v] => return ⟨_, _, .mapRemove (← ty k) (← ty v)⟩
  | [.str "mapKeys", k, v] => return ⟨_, _, .mapKeys (← ty k) (← ty v)⟩
  | [.str "mapValues", k, v] => return ⟨_, _, .mapValues (← ty k) (← ty v)⟩
  | [.str "jsonView"] => return ⟨_, _, .jsonView⟩
  | [.str "jsonOf"] => return ⟨_, _, .jsonOf⟩
  | [.str "toJson", t] => return ⟨_, _, .toJson (← ty t)⟩
  | [.str "fromJson", t] => return ⟨_, _, .fromJson (← ty t)⟩
  | [.str "lower"] => return ⟨_, _, .ext .lower⟩
  | [.str "upper"] => return ⟨_, _, .ext .upper⟩
  | [.str "split"] => return ⟨_, _, .ext .split⟩
  | [.str "join"] => return ⟨_, _, .ext .join⟩
  | [.str "slice"] => return ⟨_, _, .ext .slice⟩
  | [.str "replace"] => return ⟨_, _, .ext .replace⟩
  | [.str "parseInt", lo, hi] => return ⟨_, _, .ext (.parseInt (← jInt lo) (← jInt hi))⟩
  | [.str "parseNum"] => return ⟨_, _, .ext .parseNum⟩
  | [.str "isInteger"] => return ⟨_, _, .ext .isInteger⟩
  | [.str "formatFixed", k] => return ⟨_, _, .ext (.formatFixed (← jNat k))⟩
  | [.str "reTest", .str p] => do let _ ← regex p; return ⟨_, _, .ext (.reTest p)⟩
  | [.str "reFind", .str p] => do let _ ← regex p; return ⟨_, _, .ext (.reFind p)⟩
  | [.str "reCaptures", .str p] => do let _ ← regex p; return ⟨_, _, .ext (.reCaptures p)⟩
  | [.str "reReplace", .str p] => do let _ ← regex p; return ⟨_, _, .ext (.reReplace p)⟩
  | [.str "parseDate", lo, hi] => return ⟨_, _, .ext (.parseDate (← jInt lo) (← jInt hi))⟩
  | [.str "formatDate", lo, hi] => return ⟨_, _, .ext (.formatDate (← jInt lo) (← jInt hi))⟩
  | [.str "parseInstant"] => return ⟨_, _, .ext .parseInstant⟩
  | [.str "formatInstant"] => return ⟨_, _, .ext .formatInstant⟩
  | [.str "parseOffset", lo, hi] => return ⟨_, _, .ext (.parseOffset (← jInt lo) (← jInt hi))⟩
  | [.str "dateOf", lo, hi] => return ⟨_, _, .ext (.dateOf (← jInt lo) (← jInt hi))⟩
  | [.str "startOf", lo, hi] => return ⟨_, _, .ext (.startOf (← jInt lo) (← jInt hi))⟩
  | [.str "datePart", k, lo, hi] => return ⟨_, _, .ext (.datePart (← jNat k) (← jInt lo) (← jInt hi))⟩
  | [.str "addMonths", lo, hi] => return ⟨_, _, .ext (.addMonths (← jInt lo) (← jInt hi))⟩
  | _ => throw s!"unknown primitive {Json.write j}"

/-- A variable of the context at position `i`, with its type. -/
def mkVar : (Γ : List Ty) → Nat → Option (Σ t, Var Γ t)
  | [], _ => none
  | t :: _, 0 => some ⟨t, .here⟩
  | _ :: Γ, i + 1 => (mkVar Γ i).map fun ⟨t, x⟩ => ⟨t, .there x⟩

/-- A function variable at position `i`, with its type. -/
def mkFVar : (Φ : List FTy) → Nat → Option (Σ f, FVar Φ f)
  | [], _ => none
  | f :: _, 0 => some ⟨f, .here⟩
  | _ :: Φ, i + 1 => (mkFVar Φ i).map fun ⟨f, x⟩ => ⟨f, .there x⟩

def tyName (t : Ty) : String := reprStr t

/-- A function type `{"fn": [[args], ret]}`. -/
def parseFTy (j : Value) : CE FTy := do
  match j with
  | .obj _ [("fn", .arr _ [args, ret])] =>
    return ⟨← (← jArr args).mapM (parseTy 64), ← parseTy 64 ret⟩
  | _ => throw "a function type is {\"fn\": [[args], ret]}"

section
variable (D : List Ty) (S : List Sig)

mutual
/-- Check a term against a type. -/
def check : Nat → (me : Sig) → (Φ : List FTy) → (Γ : List Ty) → (t : Ty) → Value → CE (Tm D S me Φ Γ t)
  | 0, _, _, _, _, _ => .error "the term is too deep"
  | _ + 1, _, _, _, .int lo hi, .arr _ [.str "int", z] => do
    let z ← jInt z
    if h : lo ≤ z ∧ z ≤ hi then return .int z h else throw s!"{z} is outside {lo}..{hi}"
  | _ + 1, _, _, _, .dec _, .arr _ [.str "dec", m] => return .dec (← jMantissa m)
  | _ + 1, _, _, _, .list _, .arr _ [.str "nil"] => return .nil
  | n + 1, me, Φ, Γ, .list a, .arr _ [.str "cons", x, rest] =>
    return .cons (← check n me Φ Γ a x) (← check n me Φ Γ (.list a) rest)
  | _ + 1, _, _, _, .option _, .arr _ [.str "none"] => return .none
  | n + 1, me, Φ, Γ, .option a, .arr _ [.str "some", x] => return .some (← check n me Φ Γ a x)
  | n + 1, me, Φ, Γ, .result a _, .arr _ [.str "ok", x] => return .ok (← check n me Φ Γ a x)
  | n + 1, me, Φ, Γ, .result _ e, .arr _ [.str "err", x] => return .err (← check n me Φ Γ e x)
  | n + 1, me, Φ, Γ, .record tfs, .arr _ [.str "record", fs] =>
    return .record (← checkFields n me Φ Γ tfs (← jArr fs))
  | n + 1, me, Φ, Γ, .sum vs, .arr _ [.str "mk", i, x] => do
    let i ← jNat i
    match h : vs.get? i with
    | some p => return .mk i h (← check n me Φ Γ p x)
    | none => throw s!"the sum has no variant {i}"
  | n + 1, me, Φ, Γ, .named i, .arr _ [.str "roll", x] =>
    match h : D[i]? with
    | some u => return .roll h (← check n me Φ Γ u x)
    | none => throw s!"no declared type {i}"
  | n + 1, me, Φ, Γ, _, .arr _ [.str "fail", x] =>
    match h : me.err with
    | some e => return .fail h (← check n me Φ Γ e x)
    | none => throw "fail in a function that declares no errors (or in a lambda)"
  | n + 1, me, Φ, Γ, t, .arr _ [.str "if", c, a, b] =>
    return .ite (← check n me Φ Γ .bool c) (← check n me Φ Γ t a) (← check n me Φ Γ t b)
  | n + 1, me, Φ, Γ, t, .arr _ [.str "let", e, b] => do
    let ⟨s, e'⟩ ← infer n me Φ Γ e
    return .let_ e' (← check n me Φ (s :: Γ) t b)
  | n + 1, me, Φ, Γ, t, .arr _ [.str "letFn", f, b] => do
    let ⟨g, f'⟩ ← inferFArg n me Φ Γ f
    return .letFn f' (← check n me (g :: Φ) Γ t b)
  | n + 1, me, Φ, Γ, t, .arr _ [.str "optCase", e, none_, some_] => do
    let ⟨s, e'⟩ ← infer n me Φ Γ e
    match s, e' with
    | .option a, e' => return .optCase e' (← check n me Φ Γ t none_) (← check n me Φ (a :: Γ) t some_)
    | other, _ => throw s!"optCase of {tyName other}"
  | n + 1, me, Φ, Γ, t, .arr _ [.str "resCase", e, ok_, err_] => do
    let ⟨s, e'⟩ ← infer n me Φ Γ e
    match s, e' with
    | .result a er, e' =>
      return .resCase e' (← check n me Φ (a :: Γ) t ok_) (← check n me Φ (er :: Γ) t err_)
    | other, _ => throw s!"resCase of {tyName other}"
  | n + 1, me, Φ, Γ, t, .arr _ [.str "case", e, alts] => do
    let ⟨s, e'⟩ ← infer n me Φ Γ e
    match s, e' with
    | .sum vs, e' => return .case e' (← checkAlts n me Φ Γ vs t (← jArr alts))
    | other, _ => throw s!"case of {tyName other}"
  | n + 1, me, Φ, Γ, t, .arr _ [.str "fold", l, z, f] => do
    let ⟨s, l'⟩ ← infer n me Φ Γ l
    match s, l' with
    | .list a, l' => return .fold l' (← check n me Φ Γ t z) (← check n me Φ (a :: t :: Γ) t f)
    | other, _ => throw s!"fold over {tyName other}"
  | n + 1, me, Φ, Γ, t, .arr _ [.str "foldl", f, l, z] => do
    let ⟨s, l'⟩ ← infer n me Φ Γ l
    match s, l' with
    | .list a, l' => do
      let z' ← check n me Φ Γ t z
      return .foldl (← checkFArg n me Φ Γ ⟨[t, a], t⟩ f) l' z'
    | other, _ => throw s!"foldl over {tyName other}"
  | n + 1, me, Φ, Γ, t, j => do
    let ⟨s, e⟩ ← infer n me Φ Γ j
    if h : s = t then return h ▸ e
    else throw s!"a term of type {tyName s} where {tyName t} is expected: {Json.write j}"

/-- Infer the type of a term that determines it. -/
def infer : Nat → (me : Sig) → (Φ : List FTy) → (Γ : List Ty) → Value → CE (Σ t, Tm D S me Φ Γ t)
  | 0, _, _, _, _ => .error "the term is too deep"
  | n + 1, me, Φ, Γ, j => do
    let xs ← jArr j
    match xs with
    | [.str "var", i] => do
      match mkVar Γ (← jNat i) with
      | some ⟨t, x⟩ => return ⟨t, .var x⟩
      | none => throw "a variable outside the context"
    | [.str "unit"] => return ⟨_, .unit⟩
    | [.str "bool", .bool b] => return ⟨_, .bool b⟩
    | [.str "num", q] => return ⟨_, .num (← jRat q)⟩
    | [.str "str", .str s] => return ⟨_, .str s⟩
    | [.str "ann", t, e] => do
      let t ← parseTy 64 t
      return ⟨t, ← check n me Φ Γ t e⟩
    | [.str "prim", p, args] => do
      let ⟨ts, r, p⟩ ← parsePrim p
      return ⟨r, .prim p (← checkArgs n me Φ Γ ts (← jArr args))⟩
    | [.str "proj", e, i] => do
      let ⟨s, e'⟩ ← infer n me Φ Γ e
      let i ← jNat i
      match s, e' with
      | .record fs, e' =>
        match h : fs.get? i with
        | some t => return ⟨t, .proj e' i h⟩
        | none => throw s!"the record has no field {i}"
      | other, _ => throw s!"proj of {tyName other}"
    | [.str "unroll", e] => do
      let ⟨s, e'⟩ ← infer n me Φ Γ e
      match s, e' with
      | .named i, e' =>
        match h : D[i]? with
        | some t => return ⟨t, .unroll h e'⟩
        | none => throw s!"no declared type {i}"
      | other, _ => throw s!"unroll of {tyName other}"
    | .str "call" :: f :: args :: fargs => do
      let f ← jNat f
      match h : S[f]? with
      | some g =>
        let fa ← checkFArgs n me Φ Γ g.fps (← match fargs with
          | [] => pure []
          | [fs] => jArr fs
          | _ => throw "call takes [f, args, fargs?]")
        return ⟨g.out, .call f h (← checkArgs n me Φ Γ g.params (← jArr args)) fa⟩
      | none => throw s!"call of function {f}, which is not declared before this one"
    | .str "self" :: args :: fargs => do
      let fa ← checkFArgs n me Φ Γ me.fps (← match fargs with
        | [] => pure []
        | [fs] => jArr fs
        | _ => throw "self takes [args, fargs?]")
      return ⟨me.out, .self (← checkArgs n me Φ Γ me.params (← jArr args)) fa⟩
    | [.str "app", i, args] => do
      match mkFVar Φ (← jNat i) with
      | some ⟨f, x⟩ => return ⟨f.ret, .app x (← checkArgs n me Φ Γ f.args (← jArr args))⟩
      | none => throw "a function variable outside the context"
    | [.str "let", e, b] => do
      let ⟨s, e'⟩ ← infer n me Φ Γ e
      let ⟨t, b'⟩ ← infer n me Φ (s :: Γ) b
      return ⟨t, .let_ e' b'⟩
    | [.str "letFn", f, b] => do
      let ⟨g, f'⟩ ← inferFArg n me Φ Γ f
      let ⟨t, b'⟩ ← infer n me (g :: Φ) Γ b
      return ⟨t, .letFn f' b'⟩
    | [.str "map", f, l] => do
      let ⟨s, l'⟩ ← infer n me Φ Γ l
      match s, l' with
      | .list a, l' => do
        let ⟨g, f'⟩ ← inferFArg n me Φ Γ f
        if h : g = ⟨[a], g.ret⟩ then return ⟨.list g.ret, .map (cast (congrArg _ h) f') l'⟩
        else throw s!"map of a function that does not take one {tyName a}"
      | other, _ => throw s!"map over {tyName other}"
    | [.str "filter", f, l] => do
      let ⟨s, l'⟩ ← infer n me Φ Γ l
      match s, l' with
      | .list a, l' => return ⟨.list a, .filter (← checkFArg n me Φ Γ ⟨[a], .bool⟩ f) l'⟩
      | other, _ => throw s!"filter over {tyName other}"
    | [.str "sortBy", f, l] => do
      let ⟨s, l'⟩ ← infer n me Φ Γ l
      match s, l' with
      | .list a, l' => do
        let ⟨g, f'⟩ ← inferFArg n me Φ Γ f
        if h : g = ⟨[a], g.ret⟩ then return ⟨.list a, .sortBy (cast (congrArg _ h) f') l'⟩
        else throw s!"sortBy with a function that does not take one {tyName a}"
      | other, _ => throw s!"sortBy over {tyName other}"
    | [.str "foldl", f, l, z] => do
      let ⟨s, l'⟩ ← infer n me Φ Γ l
      match s, l' with
      | .list a, l' => do
        let ⟨t, z'⟩ ← infer n me Φ Γ z
        return ⟨t, .foldl (← checkFArg n me Φ Γ ⟨[t, a], t⟩ f) l' z'⟩
      | other, _ => throw s!"foldl over {tyName other}"
    | _ => throw s!"the type of this term is not determined; annotate it: {Json.write j}"

/-- A function value with its type: `["lam", [args], ret, body]` or `["fvar", i]`. -/
def inferFArg : Nat → (me : Sig) → (Φ : List FTy) → (Γ : List Ty) → Value →
    CE (Σ f, FArg D S me Φ Γ f)
  | 0, _, _, _, _ => .error "the term is too deep"
  | n + 1, me, Φ, Γ, j => do
    match ← jArr j with
    | [.str "lam", args, ret, body] => do
      let args ← (← jArr args).mapM (parseTy 64)
      let ret ← parseTy 64 ret
      let f : FTy := ⟨args, ret⟩
      return ⟨f, .lam (← check n me.lam Φ (f.args ++ Γ) f.ret body)⟩
    | [.str "fvar", i] => do
      match mkFVar Φ (← jNat i) with
      | some ⟨f, x⟩ => return ⟨f, .fvar x⟩
      | none => throw "a function variable outside the context"
    | _ => throw s!"not a function value: {Json.write j}"

def checkFArg : Nat → (me : Sig) → (Φ : List FTy) → (Γ : List Ty) → (f : FTy) → Value →
    CE (FArg D S me Φ Γ f)
  | 0, _, _, _, _, _ => .error "the term is too deep"
  | n + 1, me, Φ, Γ, f, j => do
    let ⟨g, a⟩ ← inferFArg n me Φ Γ j
    if h : g = f then return h ▸ a
    else throw s!"a function value of another type: {Json.write j}"

def checkFArgs : Nat → (me : Sig) → (Φ : List FTy) → (Γ : List Ty) → (fs : List FTy) → List Value →
    CE (FArgs D S me Φ Γ fs)
  | 0, _, _, _, _, _ => .error "the term is too deep"
  | _ + 1, _, _, _, [], [] => .ok .nil
  | n + 1, me, Φ, Γ, f :: fs, j :: js =>
    return .cons (← checkFArg n me Φ Γ f j) (← checkFArgs n me Φ Γ fs js)
  | _ + 1, _, _, _, _, _ => .error "the number of function arguments does not match"

def checkArgs : Nat → (me : Sig) → (Φ : List FTy) → (Γ : List Ty) → (ts : List Ty) → List Value →
    CE (Args D S me Φ Γ ts)
  | 0, _, _, _, _, _ => .error "the term is too deep"
  | _ + 1, _, _, _, [], [] => .ok .nil
  | n + 1, me, Φ, Γ, t :: ts, j :: js => return .cons (← check n me Φ Γ t j) (← checkArgs n me Φ Γ ts js)
  | _ + 1, _, _, _, _, _ => .error "the number of arguments does not match"

def checkFields : Nat → (me : Sig) → (Φ : List FTy) → (Γ : List Ty) → (fs : TyFields) → List Value →
    CE (Fields D S me Φ Γ fs)
  | 0, _, _, _, _, _ => .error "the term is too deep"
  | _ + 1, _, _, _, .nil, [] => .ok .nil
  | n + 1, me, Φ, Γ, .cons _ t fs, j :: js =>
    return .cons (← check n me Φ Γ t j) (← checkFields n me Φ Γ fs js)
  | _ + 1, _, _, _, _, _ => .error "the number of fields does not match"

def checkAlts : Nat → (me : Sig) → (Φ : List FTy) → (Γ : List Ty) → (vs : TyFields) → (t : Ty) →
    List Value → CE (Alts D S me Φ Γ vs t)
  | 0, _, _, _, _, _, _ => .error "the term is too deep"
  | _ + 1, _, _, _, .nil, _, [] => .ok .nil
  | n + 1, me, Φ, Γ, .cons _ p vs, t, j :: js =>
    return .cons (← check n me Φ (p :: Γ) t j) (← checkAlts n me Φ Γ vs t js)
  | _ + 1, _, _, _, _, _, _ => .error "a case needs one alternative per variant, in order"
end

end

/-! ### Values -/

/-- Read a value of a type. A map's entries are put in ascending key order (a later duplicate
key replaces an earlier one). -/
def decodeV (D : List Ty) : Nat → (t : Ty) → Value → CE (Ty.denote D t)
  | 0, _, _ => .error "the value is too deep"
  | _ + 1, .unit, .null => .ok ⟨.unit, .unit⟩
  | _ + 1, .bool, .bool b => .ok ⟨.bool b, .bool b⟩
  | _ + 1, .int lo hi, j => do
    let z ← jInt j
    if h : lo ≤ z ∧ z ≤ hi then return ⟨.int z, .int h.1 h.2⟩ else throw s!"{z} is outside {lo}..{hi}"
  | _ + 1, .num, j => return ⟨.num (← jRat j), .num _⟩
  | _ + 1, .dec s, j => return ⟨.dec (← jMantissa j), .dec s _⟩
  | _ + 1, .str, .str s => .ok ⟨.str s, .str s⟩
  | n + 1, .list t, .arr _ xs => do
    let vs ← xs.mapM (decodeV D n t)
    return ofListV vs
  | n + 1, .map k v, .arr _ es => do
    let pairs ← es.mapM fun e => match e with
      | .arr _ [a, b] => do return (← decodeV D n k a, ← decodeV D n v b)
      | _ => throw "a map entry is [key, value]"
    return ofEntriesV (pairs.foldl (fun acc (a, b) => insertEntry (fun x => x.1) a b acc) [])
  | _ + 1, .option _, .null => .ok ⟨.none, .none⟩
  | n + 1, .option t, .arr _ [x] => do
    let a ← decodeV D n t x
    return ⟨.some a.1, .some a.2⟩
  | n + 1, .result t _, .obj _ [("ok", x)] => do
    let a ← decodeV D n t x
    return ⟨.ok a.1, .ok a.2⟩
  | n + 1, .result _ e, .obj _ [("err", x)] => do
    let a ← decodeV D n e x
    return ⟨.err a.1, .err a.2⟩
  | n + 1, .record fs, .arr _ xs => do
    let vs ← decodeFields D n fs xs
    return ⟨.rcd vs.1, .rcd vs.2⟩
  | n + 1, .sum vs, .arr _ [i, x] => do
    let i ← jNat i
    match h : vs.get? i with
    | some p => do
      let a ← decodeV D n p x
      return ⟨.inj i a.1, .inj h a.2⟩
    | none => throw s!"the sum has no variant {i}"
  | n + 1, .named i, j =>
    match h : D[i]? with
    | some t => do
      let a ← decodeV D n t j
      return ⟨a.1, .named h a.2⟩
    | none => .error s!"no declared type {i}"
  | n + 1, .json, j => do
    let a ← decodeV D n (.sum jsonFields) j
    return ⟨a.1, .json a.2⟩
  | _ + 1, t, j => .error s!"{Json.write j} is not a value of {tyName t}"
where
  decodeFields (D : List Ty) : Nat → (fs : TyFields) → List Value → CE { vs : Vals // HasFields D fs vs }
    | 0, _, _ => .error "the value is too deep"
    | _ + 1, .nil, [] => .ok ⟨.nil, .nil⟩
    | n + 1, .cons _ t fs, x :: xs => do
      let a ← decodeV D n t x
      let rest ← decodeFields D n fs xs
      return ⟨.cons a.1 rest.1, .cons a.2 rest.2⟩
    | _ + 1, _, _ => .error "the number of fields does not match"

def decodeEnv (D : List Ty) : (ts : List Ty) → List Value → CE (Env D ts)
  | [], [] => .ok .nil
  | t :: ts, j :: js => return .cons (← decodeV D 100000 t j) (← decodeEnv D ts js)
  | _, _ => .error "the number of arguments does not match the parameters"

def ratText (q : Rat) : String :=
  if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

mutual
/-- A value as JSON, in the format `decodeV` reads. -/
def encodeV : Val → Value
  | .unit => .null
  | .bool b => .bool b
  | .int z => .num z
  | .num q => .str (ratText q)
  | .dec m => .str (toString m)
  | .str s => .str s
  | .list xs => .arr 0 (encodeVs xs)
  | .map kvs => .arr 0 (encodeVs kvs)
  | .rcd vs => .arr 0 (encodeVs vs)
  | .inj i x => .arr 0 [.num (i : Int), encodeV x]
  | .none => .null
  | .some x => .arr 0 [encodeV x]
  | .ok x => .obj 0 [("ok", encodeV x)]
  | .err x => .obj 0 [("err", encodeV x)]

def encodeVs : Vals → List Value
  | .nil => []
  | .cons v vs => encodeV v :: encodeVs vs
end

def Err.kind : Err → String
  | .overflow => "overflow"
  | .operand => "operand"
  | .divZero => "divZero"
  | .outOfRange => "outOfRange"
  | .recursion => "recursion"

/-! ### Programs -/

/-- A program checked from JSON, with its declared types. -/
structure Checked where
  D : List Ty
  S : List Sig
  prog : Prog D S

def parseSig (j : Value) : CE Sig := do
  match j with
  | .obj _ fs =>
    let params ← (← jArr ((objGet? fs "params").getD (.arr 0 []))).mapM (parseTy 64)
    let ret ← parseTy 64 ((objGet? fs "ret").getD .null)
    let err ← match objGet? fs "err" with
      | none | some .null => pure none
      | some t => some <$> parseTy 64 t
    let dec ← match objGet? fs "dec" with
      | none | some .null => pure none
      | some k => some <$> jNat k
    let fps ← (← jArr ((objGet? fs "fps").getD (.arr 0 []))).mapM parseFTy
    return { params, ret, err, dec, fps }
  | _ => throw "a function is an object {params, ret, err?, dec?, fps?, body}"

/-- Check every function of a program in order: each body against the functions before it. -/
def checkProgram (j : Value) : CE Checked := do
  let fs ← match j with
    | .obj _ fs => pure fs
    | _ => throw "a program is an object {types, fns}"
  let D ← (← jArr ((objGet? fs "types").getD (.arr 0 []))).mapM (parseTy 64)
  let fns ← jArr ((objGet? fs "fns").getD (.arr 0 []))
  let rec go : (S : List Sig) → Prog D S → List Value → Nat → CE Checked
    | S, p, [], _ => pure ⟨D, S, p⟩
    | S, p, f :: rest, k => do
      let me ← parseSig f
      let body ← match f with
        | .obj _ ms => pure ((objGet? ms "body").getD .null)
        | _ => throw "a function is an object"
      let b ← (check D S 100000 me me.fps me.params me.ret body).mapError (s!"function {k}: " ++ ·)
      go (S ++ [me]) (.snoc p me b) rest (k + 1)
  go [] .nil fns 0

/-- The function environment of a function without function parameters. -/
def FEnv.none? (D : List Ty) : (fs : List FTy) → Option (FEnv D fs)
  | [] => some .nil
  | _ :: _ => none

/-- Run function `fn` of a checked program on arguments given as JSON. -/
def runChecked (c : Checked) (fn : Nat) (args : List Value) : CE Value := do
  match h : c.S[fn]? with
  | none => throw s!"no function {fn}"
  | some g =>
    let env ← decodeEnv c.D g.params args
    let fenv ← match FEnv.none? c.D g.fps with
      | some φ => pure φ
      | none => throw s!"function {fn} takes function arguments, so it cannot be run on values alone"
    match c.prog.calls fn g h env fenv with
    | .ok v => return .obj 0 [("value", encodeV v.1)]
    | .error e => return .obj 0 [("error", .str e.kind)]

end Exegra.Fn
