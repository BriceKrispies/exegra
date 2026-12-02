import Exegra.Fn.Order
import Exegra.Fn.Views

/-!
JSON values in the core (docs/business-language.md, 4.0): `json` is the built-in recursive sum
`jsonFields` (`Null | Bool | Number | String | Array | Object`), so a JSON value is an ordinary
value, ordered and compared as one, and a test of its kind is a `case` on it. Nothing dynamic
leaks: reading a JSON value as a declared type is `fromJ`, a total function that returns the
value or the reason it is not one.

The JSON form of a typed value (`toJ`) is the form examples use (serde's external form): a record
is an object of its fields, a unit variant its name, another variant `{"Name": payload}` (a newtype
variant, a record payload whose one field is named `""`, gives its field), a result
`{"Ok": x}` or `{"Err": e}`, an option `null` or its value, a map with string or integer keys an
object, any other map an array of `[key, value]` pairs, a decimal its exact number.
-/

namespace Exegra.Fn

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

abbrev JV (D : List Ty) := Ty.denote D .json

def jvNull : JV D := ⟨.inj 0 .unit, .json (.inj rfl .unit)⟩
def jvBool (b : Bool) : JV D := ⟨.inj 1 (.bool b), .json (.inj rfl (.bool b))⟩
def jvNum (q : Rat) : JV D := ⟨.inj 2 (.num q), .json (.inj rfl (.num q))⟩
def jvStr (s : String) : JV D := ⟨.inj 3 (.str s), .json (.inj rfl (.str s))⟩
def jvArr (xs : List (JV D)) : JV D := ⟨.inj 4 (ofListV xs).1, .json (.inj rfl (ofListV xs).2)⟩

/-- Insert an entry in ascending key order, replacing an entry of an equal key. -/
def insertEntry {α β : Type} (key : α → Val) (k : α) (v : β) : List (α × β) → List (α × β)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    match Val.cmp (key k) (key k') with
    | .lt => (k, v) :: (k', v') :: rest
    | .eq => (k, v) :: rest
    | .gt => (k', v') :: insertEntry key k v rest

/-- An object from its members, in key order; a later member replaces an earlier one of its key. -/
def jvObj (es : List (String × JV D)) : JV D :=
  let m : Ty.denote D (.map .str .json) :=
    ofEntriesV (es.foldl (fun acc e =>
      insertEntry (fun x => x.1) (⟨.str e.1, .str e.1⟩ : Ty.denote D .str) e.2 acc) [])
  ⟨.inj 5 m.1, .json (.inj rfl m.2)⟩

mutual
/-- Any value as JSON: a JSON value is itself, any other value `null`. -/
def normJ : Val → JV D
  | .inj 1 (.bool b) => jvBool b
  | .inj 2 (.num q) => jvNum q
  | .inj 3 (.str s) => jvStr s
  | .inj 4 (.list xs) => jvArr (normJs xs)
  | .inj 5 (.map kvs) => jvObj (normJo kvs)
  | _ => jvNull

def normJs : Vals → List (JV D)
  | .nil => []
  | .cons v vs => normJ v :: normJs vs

def normJo : Vals → List (String × JV D)
  | .nil => []
  | .cons (.rcd (.cons (.str k) (.cons v .nil))) vs => (k, normJ v) :: normJo vs
  | .cons _ vs => normJo vs
end

/-- A type with its declared names unfolded, at most `k` times. -/
def resolve (D : List Ty) : Nat → Ty → Ty
  | 0, t => t
  | k + 1, .named i =>
    match D[i]? with
    | some u => resolve D k u
    | none => .named i
  | _ + 1, t => t

/-- The exact number of a decimal mantissa at scale `s`. -/
def decRat (s : Nat) (m : Int) : Rat := (m : Rat) / ((10 : Rat) ^ s)

mutual
/-- A value of type `t` as JSON (the form in the header). -/
def toJ (t : Ty) (v : Val) : JV D :=
  match resolve D (D.length + 1) t, v with
  | .json, v => normJ v
  | .bool, .bool b => jvBool b
  | .int _ _, .int z => jvNum z
  | .num, .num q => jvNum q
  | .dec s, .dec m => jvNum (decRat s m)
  | .str, .str s => jvStr s
  | .list a, .list xs => jvArr (toJs a xs)
  | .option a, .some x => toJ a x
  | .result a _, .ok x => jvObj [("Ok", toJ a x)]
  | .result _ e, .err x => jvObj [("Err", toJ e x)]
  | .record fs, .rcd xs => jvObj (toJF fs xs)
  | .sum vs, .inj i x =>
    match vs.get? i, x with
    | some (.record .nil), _ => jvStr ((vs.name? i).getD "")
    | some (.record (.cons "" q .nil)), .rcd (.cons y .nil) => jvObj [((vs.name? i).getD "", toJ q y)]
    | some p, x => jvObj [((vs.name? i).getD "", toJ p x)]
    | none, _ => jvNull
  | .map k w, .map kvs =>
    match resolve D (D.length + 1) k with
    | .str => jvObj (toJMo w true kvs)
    | .int _ _ => jvObj (toJMo w false kvs)
    | _ => jvArr (toJMp k w kvs)
  | _, _ => jvNull

def toJs (a : Ty) : Vals → List (JV D)
  | .nil => []
  | .cons x xs => toJ a x :: toJs a xs

def toJF : TyFields → Vals → List (String × JV D)
  | .cons n t fs, .cons x xs => (n, toJ t x) :: toJF fs xs
  | _, _ => []

/-- Map entries as object members: string keys as they are, integer keys as decimal text. -/
def toJMo (w : Ty) (strKeys : Bool) : Vals → List (String × JV D)
  | .nil => []
  | .cons (.rcd (.cons k (.cons x .nil))) rest =>
    ((if strKeys then strVal k else toString (intVal k)), toJ w x) :: toJMo w strKeys rest
  | .cons _ rest => toJMo w strKeys rest

def toJMp (k w : Ty) : Vals → List (JV D)
  | .nil => []
  | .cons (.rcd (.cons a (.cons x .nil))) rest => jvArr [toJ k a, toJ w x] :: toJMp k w rest
  | .cons _ rest => toJMp k w rest
end

/-- The position of the variant or field named `n`. -/
def TyFields.indexOf? : TyFields → String → Option Nat
  | .nil, _ => none
  | .cons m _ r, n => if m = n then some 0 else (r.indexOf? n).map (· + 1)

/-- The member of an object's entries named `n`, or `null`. -/
def member (es : List (Val × Val)) (n : String) : Val :=
  match es.find? (fun e => e.1 = .str n) with
  | some e => e.2
  | none => .inj 0 .unit

/-- What a value of a type is expected to be, for the reason a JSON value is not one. -/
def expected : Ty → String
  | .unit => "null"
  | .bool => "a boolean"
  | .num => "a number"
  | .int lo hi => s!"an integer in {lo}..{hi}"
  | .dec s => s!"a decimal with {s} places"
  | .str => "a string"
  | .list _ => "an array"
  | .result _ _ => "an object of Ok or Err"
  | .record _ => "an object"
  | .sum _ => "a variant"
  | _ => "a value of the type"

/-- The JSON value an object key stands for: the text, or the integer it writes. -/
def keyJson (strKeys : Bool) (name : String) : Val :=
  if strKeys then .inj 3 (.str name) else
    match name.toInt? with
    | some z => .inj 2 (.num z)
    | none => .inj 3 (.str name)

mutual
/-- Read a JSON value as a value of type `t`, or the reason it is not one (with the path of the
offending part). Fuel bounds the depth, as `decodeV` does. -/
def fromJ (D : List Ty) : Nat → (t : Ty) → Val → String → Except String (Ty.denote D t)
  | 0, _, _, p => .error s!"too deep at {p}"
  | _ + 1, .unit, .inj 0 _, _ => .ok ⟨.unit, .unit⟩
  | _ + 1, .bool, .inj 1 (.bool b), _ => .ok ⟨.bool b, .bool b⟩
  | _ + 1, .num, .inj 2 (.num q), _ => .ok ⟨.num q, .num q⟩
  | _ + 1, .int lo hi, .inj 2 (.num q), p =>
    if h : q.den = 1 ∧ lo ≤ q.num ∧ q.num ≤ hi then .ok ⟨.int q.num, .int h.2.1 h.2.2⟩
    else .error s!"expected an integer in {lo}..{hi} at {p}"
  | _ + 1, .dec s, .inj 2 (.num q), p =>
    let m := q * (10 : Rat) ^ s
    if m.den = 1 then .ok ⟨.dec m.num, .dec s _⟩ else .error s!"expected a decimal with {s} places at {p}"
  | _ + 1, .str, .inj 3 (.str s), _ => .ok ⟨.str s, .str s⟩
  | _ + 1, .json, j, _ => .ok (normJ j)
  | n + 1, .list a, .inj 4 (.list xs), p => do
    let vs ← fromJList D n a 0 xs p
    return ofListV vs
  | _ + 1, .option _, .inj 0 _, _ => .ok ⟨.none, .none⟩
  | n + 1, .option a, j, p => do
    let x ← fromJ D n a j p
    return ⟨.some x.1, .some x.2⟩
  | n + 1, .result a e, .inj 5 (.map kvs), p =>
    match (Val.map kvs).entries with
    | [(.str "Ok", x)] => do
      let v ← fromJ D n a x s!"{p}.Ok"
      return ⟨.ok v.1, .ok v.2⟩
    | [(.str "Err", x)] => do
      let v ← fromJ D n e x s!"{p}.Err"
      return ⟨.err v.1, .err v.2⟩
    | _ => .error s!"expected an object of Ok or Err at {p}"
  | n + 1, .record fs, .inj 5 (.map kvs), p => do
    let r ← fromJFields D n (Val.map kvs).entries p fs
    return ⟨.rcd r.1, .rcd r.2⟩
  | _ + 1, .sum vs, .inj 3 (.str name), p =>
    match vs.indexOf? name with
    | some i =>
      match h : vs.get? i with
      | some (.record .nil) => .ok ⟨.inj i (.rcd .nil), .inj h (.rcd .nil)⟩
      | _ => .error s!"expected a variant at {p}"
    | none => .error s!"expected a variant at {p}"
  | n + 1, .sum vs, .inj 5 (.map kvs), p =>
    match (Val.map kvs).entries with
    | [(.str name, x)] =>
      match vs.indexOf? name with
      | some i =>
        match h : vs.get? i with
        | some (.record (.cons "" q .nil)) => do
          let y ← fromJ D n q x s!"{p}.{name}"
          return ⟨.inj i (.rcd (.cons y.1 .nil)), .inj h (.rcd (.cons y.2 .nil))⟩
        | some pt => do
          let y ← fromJ D n pt x s!"{p}.{name}"
          return ⟨.inj i y.1, .inj h y.2⟩
        | none => .error s!"expected a variant at {p}"
      | none => .error s!"expected a variant at {p}"
    | _ => .error s!"expected a variant at {p}"
  | n + 1, .map k w, j, p =>
    match resolve D (D.length + 1) k, j with
    | .str, .inj 5 (.map kvs) => do
      let es ← fromJEntries D n k w true (Val.map kvs).entries p
      return ofEntriesV (es.foldl (fun acc e => insertEntry (fun x => x.1) e.1 e.2 acc) [])
    | .int _ _, .inj 5 (.map kvs) => do
      let es ← fromJEntries D n k w false (Val.map kvs).entries p
      return ofEntriesV (es.foldl (fun acc e => insertEntry (fun x => x.1) e.1 e.2 acc) [])
    | .str, _ => .error s!"expected an object at {p}"
    | .int _ _, _ => .error s!"expected an object at {p}"
    | _, .inj 4 (.list xs) => do
      let es ← fromJPairs D n k w 0 xs p
      return ofEntriesV (es.foldl (fun acc e => insertEntry (fun x => x.1) e.1 e.2 acc) [])
    | _, _ => .error s!"expected an array at {p}"
  | n + 1, .named i, j, p =>
    match h : D[i]? with
    | some u => do
      let x ← fromJ D n u j p
      return ⟨x.1, .named h x.2⟩
    | none => .error s!"no declared type {i} at {p}"
  | _ + 1, t, _, p => .error s!"expected {expected t} at {p}"

def fromJList (D : List Ty) : Nat → (a : Ty) → Nat → Vals → String →
    Except String (List (Ty.denote D a))
  | 0, _, _, _, p => .error s!"too deep at {p}"
  | _ + 1, _, _, .nil, _ => .ok []
  | n + 1, a, i, .cons x xs, p => do
    let v ← fromJ D n a x s!"{p}[{i}]"
    let rest ← fromJList D n a (i + 1) xs p
    return v :: rest

def fromJFields (D : List Ty) : Nat → List (Val × Val) → String → (fs : TyFields) →
    Except String { vs : Vals // HasFields D fs vs }
  | 0, _, p, _ => .error s!"too deep at {p}"
  | _ + 1, _, _, .nil => .ok ⟨.nil, .nil⟩
  | n + 1, es, p, .cons name t fs => do
    let x ← fromJ D n t (member es name) s!"{p}.{name}"
    let rest ← fromJFields D n es p fs
    return ⟨.cons x.1 rest.1, .cons x.2 rest.2⟩

/-- Object members as typed entries: the key text read as the key type (a string, or a decimal integer). -/
def fromJEntries (D : List Ty) : Nat → (k w : Ty) → Bool → List (Val × Val) → String →
    Except String (List (Ty.denote D k × Ty.denote D w))
  | 0, _, _, _, _, p => .error s!"too deep at {p}"
  | _ + 1, _, _, _, [], _ => .ok []
  | n + 1, k, w, strKeys, (key, x) :: rest, p => do
    let kv ← fromJ D n k (keyJson strKeys (strVal key)) s!"{p}.{strVal key}"
    let v ← fromJ D n w x s!"{p}.{strVal key}"
    let r ← fromJEntries D n k w strKeys rest p
    return (kv, v) :: r

def fromJPairs (D : List Ty) : Nat → (k w : Ty) → Nat → Vals → String →
    Except String (List (Ty.denote D k × Ty.denote D w))
  | 0, _, _, _, _, p => .error s!"too deep at {p}"
  | _ + 1, _, _, _, .nil, _ => .ok []
  | n + 1, k, w, i, .cons (.inj 4 (.list (.cons a (.cons x .nil)))) rest, p => do
    let kv ← fromJ D n k a s!"{p}[{i}][0]"
    let v ← fromJ D n w x s!"{p}[{i}][1]"
    let r ← fromJPairs D n k w (i + 1) rest p
    return (kv, v) :: r
  | _ + 1, _, _, i, .cons _ _, p => .error s!"expected a pair at {p}[{i}]"
end

/-- Read a JSON value as type `t`: `ok` the value, or `err` the reason. -/
def fromJson (t : Ty) (j : JV D) : Ty.denote D (.result t .str) :=
  match fromJ D 100000 t j.1 "$" with
  | .ok v => ⟨.ok v.1, .ok v.2⟩
  | .error m => ⟨.err (.str m), .err (.str m)⟩

end Exegra.Fn
