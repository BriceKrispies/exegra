import Exegra.Fn.Ty

/-!
Typed views of values: reading a typed value as the Lean structure its type stands for (a list, an
option, a record field, a variant) and building one back. Each view is an untyped accessor on
`Val` and a lemma that it keeps the typing, so the evaluator never needs a default for an
impossible shape: the typing proof rules it out.
-/

namespace Exegra.Fn

variable {D : List Ty}

/-! ### Lists -/

/-- The items of a list value. -/
def Val.items : Val → List Val
  | .list xs => xs.toList
  | _ => []

theorem HasList.mem {t : Ty} : {xs : Vals} → HasList D t xs → ∀ x ∈ xs.toList, Has D x t
  | .nil, _, x, hx => by simp [Vals.toList] at hx
  | .cons _ _, .cons hy hr, x, hx => by
    simp only [Vals.toList, List.mem_cons] at hx
    rcases hx with h | h
    · subst h; exact hy
    · exact hr.mem x h

theorem Has.items {v : Val} {t : Ty} (h : Has D v (.list t)) : ∀ x ∈ v.items, Has D x t := by
  cases h with
  | list hl => exact hl.mem

/-- A typed list value as a list of typed values. -/
def toListV {t : Ty} (v : Ty.denote D (.list t)) : List (Ty.denote D t) :=
  v.1.items.attach.map fun ⟨x, hx⟩ => ⟨x, v.2.items x hx⟩

theorem HasList.ofList {t : Ty} : (l : List (Ty.denote D t)) → HasList D t (Vals.ofList (l.map (·.1)))
  | [] => .nil
  | x :: l => .cons x.2 (HasList.ofList l)

/-- A list of typed values as a typed list value. -/
def ofListV {t : Ty} (l : List (Ty.denote D t)) : Ty.denote D (.list t) :=
  ⟨.list (Vals.ofList (l.map (·.1))), .list (HasList.ofList l)⟩

/-! ### Maps -/

/-- The entries of a map value, in their (key) order. -/
def Val.entries : Val → List (Val × Val)
  | .map kvs => kvs.toList.map fun e =>
      match e with
      | .rcd (.cons k (.cons v .nil)) => (k, v)
      | _ => (.unit, .unit)
  | _ => []

theorem HasMap.mem {k v : Ty} : {kvs : Vals} → HasMap D k v kvs →
    ∀ e ∈ (Val.map kvs).entries, Has D e.1 k ∧ Has D e.2 v
  | .nil, _, e, he => by simp [Val.entries, Vals.toList] at he
  | .cons _ _, .cons ha hb hr, e, he => by
    simp only [Val.entries, Vals.toList, List.map_cons, List.mem_cons] at he
    rcases he with h | h
    · subst h; exact ⟨ha, hb⟩
    · exact hr.mem e (by simpa [Val.entries] using h)

theorem Has.entries {m : Val} {k v : Ty} (h : Has D m (.map k v)) :
    ∀ e ∈ m.entries, Has D e.1 k ∧ Has D e.2 v := by
  cases h with
  | map hm => exact hm.mem

/-- A typed map value as its typed entries. -/
def toEntriesV {k v : Ty} (m : Ty.denote D (.map k v)) : List (Ty.denote D k × Ty.denote D v) :=
  m.1.entries.attach.map fun ⟨e, he⟩ => (⟨e.1, (m.2.entries e he).1⟩, ⟨e.2, (m.2.entries e he).2⟩)

/-- The value list of entries. -/
def entryVals : List (Val × Val) → Vals
  | [] => .nil
  | (a, b) :: es => .cons (.rcd (.cons a (.cons b .nil))) (entryVals es)

theorem HasMap.ofEntries {k v : Ty} : (es : List (Ty.denote D k × Ty.denote D v)) →
    HasMap D k v (entryVals (es.map fun e => (e.1.1, e.2.1)))
  | [] => .nil
  | e :: es => .cons e.1.2 e.2.2 (HasMap.ofEntries es)

/-- Typed entries as a typed map value. The caller keeps them in ascending key order. -/
def ofEntriesV {k v : Ty} (es : List (Ty.denote D k × Ty.denote D v)) : Ty.denote D (.map k v) :=
  ⟨.map (entryVals (es.map fun e => (e.1.1, e.2.1))), .map (HasMap.ofEntries es)⟩

/-! ### Records and sums -/

/-- The field at position `i` of a record value. -/
def Val.field (v : Val) (i : Nat) : Val :=
  match v with
  | .rcd vs => (vs.toList[i]?).getD .unit
  | _ => .unit

theorem Has.field {v : Val} {fs : TyFields} {i : Nat} {t : Ty} (h : Has D v (.record fs))
    (hi : fs.get? i = Option.some t) : Has D (v.field i) t := by
  cases h with
  | rcd hf =>
    obtain ⟨x, hx, hxt⟩ := hf.get hi
    simp only [Val.field, hx, Option.getD_some]; exact hxt

def projV {fs : TyFields} {t : Ty} (v : Ty.denote D (.record fs)) (i : Nat)
    (h : fs.get? i = some t) : Ty.denote D t :=
  ⟨v.1.field i, v.2.field h⟩

/-- The variant position of a sum value. -/
def Val.tagIdx : Val → Nat
  | .inj i _ => i
  | _ => 0

/-- The payload of a sum value. -/
def Val.payload : Val → Val
  | .inj _ x => x
  | _ => .unit

theorem Has.variant {v : Val} {vs : TyFields} (h : Has D v (.sum vs)) :
    ∃ p, vs.get? v.tagIdx = Option.some p ∧ Has D v.payload p := by
  cases h with
  | inj hg hx => exact ⟨_, hg, hx⟩

/-! ### Options, results, Booleans -/

def boolOf (v : Ty.denote D .bool) : Bool :=
  match v.1 with
  | .bool b => b
  | _ => false

def optView {t : Ty} (v : Ty.denote D (.option t)) : Option (Ty.denote D t) :=
  match h : v.1 with
  | .some x => some ⟨x, by have hv := v.2; rw [h] at hv; exact hv.some_inv⟩
  | _ => none

/-- Whether a result value is `ok`. -/
def Val.isOk : Val → Bool
  | .ok _ => true
  | _ => false

/-- The value inside an option, a result or a variant. -/
def Val.inner : Val → Val
  | .some x | .ok x | .err x => x
  | _ => .unit

theorem Has.res_view {v : Val} {t e : Ty} (h : Has D v (.result t e)) :
    (v.isOk = true → Has D v.inner t) ∧ (v.isOk = false → Has D v.inner e) := by
  cases h with
  | ok hx => exact ⟨fun _ => hx, fun h => by simp [Val.isOk] at h⟩
  | err hx => exact ⟨fun h => by simp [Val.isOk] at h, fun _ => hx⟩

def resView {t e : Ty} (v : Ty.denote D (.result t e)) : Ty.denote D t ⊕ Ty.denote D e :=
  if h : v.1.isOk = true then .inl ⟨v.1.inner, (v.2.res_view).1 h⟩
  else .inr ⟨v.1.inner, (v.2.res_view).2 (by simpa using h)⟩

end Exegra.Fn
