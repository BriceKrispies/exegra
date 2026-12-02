/-!
Types and values of the business-language core (docs/business-language.md, 4.1).

Values form one untyped domain, `Val`; a type means the values that have it (`Has`), so
`Ty.denote D t` is the subtype of the values of type `t` and a value carries its typing with it.
This is the inductive-family route 4.1 leaves open for recursive declared types: a declared type is
`named i`, unfolded through the table `D` of declared types, so a type that names itself (a union
whose variant holds a list of the union) needs no special treatment.

Numbers: `int lo hi` is a bounded integer (the format's integer types are instances), `num` the
body language's untyped number (and `f64`), computed on as an exact rational with the behaviour
calculus's checked arithmetic, and `dec s` a fixed-point decimal whose mantissa counts `10^-s`.
-/

namespace Exegra.Fn

mutual
/-- Types of the core. A record's fields and a sum's variants are named, in declaration order. -/
inductive Ty where
  | unit
  | bool
  | int (lo hi : Int)
  | num
  | dec (scale : Nat)
  | str
  | list (t : Ty)
  | map (k v : Ty)
  | option (t : Ty)
  | result (t e : Ty)
  | record (fs : TyFields)
  | sum (vs : TyFields)
  | named (i : Nat)
  /-- A JSON value: the built-in recursive sum `jsonFields`. -/
  | json

/-- Named fields or variants. -/
inductive TyFields where
  | nil
  | cons (name : String) (t : Ty) (rest : TyFields)
end

deriving instance DecidableEq, Repr for Ty
deriving instance DecidableEq, Repr for TyFields

/-- The type of the field or variant at position `i`. -/
def TyFields.get? : TyFields → Nat → Option Ty
  | .nil, _ => none
  | .cons _ t _, 0 => some t
  | .cons _ _ r, i + 1 => r.get? i

/-- The name of the field or variant at position `i`. -/
def TyFields.name? : TyFields → Nat → Option String
  | .nil, _ => none
  | .cons n _ _, 0 => some n
  | .cons _ _ r, i + 1 => r.name? i

def TyFields.length : TyFields → Nat
  | .nil => 0
  | .cons _ _ r => r.length + 1

/-- The variants of a JSON value, in this order: its tag is its kind. -/
def jsonFields : TyFields :=
  .cons "Null" .unit (.cons "Bool" .bool (.cons "Number" .num (.cons "String" .str
    (.cons "Array" (.list .json) (.cons "Object" (.map .str .json) .nil)))))

mutual
/-- The untyped value domain. A map is a list of entries `rcd [k, v]` in ascending key order. -/
inductive Val where
  | unit
  | bool (b : Bool)
  | int (z : Int)
  | num (q : Rat)
  | dec (m : Int)
  | str (s : String)
  | list (xs : Vals)
  | map (kvs : Vals)
  | rcd (fs : Vals)
  | inj (i : Nat) (v : Val)
  | none
  | some (v : Val)
  | ok (v : Val)
  | err (v : Val)

inductive Vals where
  | nil
  | cons (v : Val) (vs : Vals)
end

deriving instance DecidableEq, Repr for Val
deriving instance DecidableEq, Repr for Vals

instance : Inhabited Val := ⟨.unit⟩

def Vals.toList : Vals → List Val
  | .nil => []
  | .cons v vs => v :: vs.toList

def Vals.ofList : List Val → Vals
  | [] => .nil
  | v :: vs => .cons v (Vals.ofList vs)

def Vals.length : Vals → Nat
  | .nil => 0
  | .cons _ vs => vs.length + 1

mutual
/-- The size of a value: a strict sub-value (a field, an item, a payload) is smaller. It is the
measure of structural self-recursion (4.8). -/
def Val.size : Val → Nat
  | .list xs | .map xs | .rcd xs => xs.size + 1
  | .inj _ v | .some v | .ok v | .err v => v.size + 1
  | _ => 1

def Vals.size : Vals → Nat
  | .nil => 1
  | .cons v vs => v.size + vs.size + 1
end

mutual
/-- `Has D v t`: the value `v` has type `t`, where `named i` means the declared type `D[i]`. -/
inductive Has (D : List Ty) : Val → Ty → Prop
  | unit : Has D .unit .unit
  | bool (b : Bool) : Has D (.bool b) .bool
  | int {lo hi z : Int} : lo ≤ z → z ≤ hi → Has D (.int z) (.int lo hi)
  | num (q : Rat) : Has D (.num q) .num
  | dec (s : Nat) (m : Int) : Has D (.dec m) (.dec s)
  | str (s : String) : Has D (.str s) .str
  | list {t xs} : HasList D t xs → Has D (.list xs) (.list t)
  | map {k v kvs} : HasMap D k v kvs → Has D (.map kvs) (.map k v)
  | none {t} : Has D .none (.option t)
  | some {t x} : Has D x t → Has D (.some x) (.option t)
  | ok {t e x} : Has D x t → Has D (.ok x) (.result t e)
  | err {t e x} : Has D x e → Has D (.err x) (.result t e)
  | rcd {fs vs} : HasFields D fs vs → Has D (.rcd vs) (.record fs)
  | inj {vs i p x} : vs.get? i = some p → Has D x p → Has D (.inj i x) (.sum vs)
  | named {i t x} : D[i]? = some t → Has D x t → Has D x (.named i)
  | json {x} : Has D x (.sum jsonFields) → Has D x .json

inductive HasList (D : List Ty) : Ty → Vals → Prop
  | nil {t} : HasList D t .nil
  | cons {t x xs} : Has D x t → HasList D t xs → HasList D t (.cons x xs)

inductive HasMap (D : List Ty) : Ty → Ty → Vals → Prop
  | nil {k v} : HasMap D k v .nil
  | cons {k v a b kvs} : Has D a k → Has D b v → HasMap D k v kvs →
      HasMap D k v (.cons (.rcd (.cons a (.cons b .nil))) kvs)

inductive HasFields (D : List Ty) : TyFields → Vals → Prop
  | nil : HasFields D .nil .nil
  | cons {n t fs x xs} : Has D x t → HasFields D fs xs → HasFields D (.cons n t fs) (.cons x xs)
end

/-- The meaning of a type: the values that have it. -/
def Ty.denote (D : List Ty) (t : Ty) : Type := { v : Val // Has D v t }

/-- A function type: first-order argument types and a first-order result. Function values are
second class: they are parameters, let-bound or arguments, never data. -/
structure FTy where
  args : List Ty
  ret : Ty
  deriving DecidableEq, Repr

/-- A function signature. `dec` is the parameter a structural self-call decreases (4.8); `fps` are
the function parameters, apart from the data parameters `params`. -/
structure Sig where
  params : List Ty
  ret : Ty
  err : Option Ty := none
  dec : Option Nat := none
  fps : List FTy := []
  deriving DecidableEq, Repr

/-- What a call of the function gives: its return type, or a result of it and its errors. -/
def Sig.out (g : Sig) : Ty :=
  match g.err with
  | none => g.ret
  | some e => .result g.ret e

/-- The signature a lambda body is checked in: the enclosing function's parameters (so a self-call
inside a lambda is the enclosing function's), no declared error (a lambda cannot `fail`). -/
def Sig.lam (me : Sig) : Sig := { me with ret := me.out, err := none }

theorem Sig.lam_out (me : Sig) : me.lam.out = me.out := rfl

/-- A function variable: a position in the function context, with its type. -/
inductive FVar : List FTy → FTy → Type where
  | here {f Φ} : FVar (f :: Φ) f
  | there {g f Φ} : FVar Φ f → FVar (g :: Φ) f

/-- Values of the types of a context, in order. -/
inductive Env (D : List Ty) : List Ty → Type where
  | nil : Env D []
  | cons {t ts} : Ty.denote D t → Env D ts → Env D (t :: ts)

/-- A variable: a position in the context, with its type. -/
inductive Var : List Ty → Ty → Type where
  | here {t Γ} : Var (t :: Γ) t
  | there {s t Γ} : Var Γ t → Var (s :: Γ) t

def Env.get {D : List Ty} : {Γ : List Ty} → {t : Ty} → Env D Γ → Var Γ t → Ty.denote D t
  | _, _, .cons v _, .here => v
  | _, _, .cons _ ρ, .there x => ρ.get x

def Env.append {D : List Ty} : {as Γ : List Ty} → Env D as → Env D Γ → Env D (as ++ Γ)
  | _, _, .nil, ρ => ρ
  | _, _, .cons v r, ρ => .cons v (r.append ρ)

/-- The value at position `k` of an environment, untyped. -/
def Env.val? {D : List Ty} : {Γ : List Ty} → Env D Γ → Nat → Option Val
  | _, .nil, _ => none
  | _, .cons v _, 0 => some v.1
  | _, .cons _ ρ, k + 1 => ρ.val? k

/-! ### Inversions -/

theorem Has.list_inv {D : List Ty} {xs : Vals} {t : Ty} (h : Has D (.list xs) (.list t)) :
    HasList D t xs := by cases h; assumption

theorem Has.map_inv {D : List Ty} {kvs : Vals} {k v : Ty} (h : Has D (.map kvs) (.map k v)) :
    HasMap D k v kvs := by cases h; assumption

theorem Has.rec_inv {D : List Ty} {vs : Vals} {fs : TyFields} (h : Has D (.rcd vs) (.record fs)) :
    HasFields D fs vs := by cases h; assumption

theorem Has.some_inv {D : List Ty} {x : Val} {t : Ty} (h : Has D (.some x) (.option t)) :
    Has D x t := by cases h; assumption

theorem Has.ok_inv {D : List Ty} {x : Val} {t e : Ty} (h : Has D (.ok x) (.result t e)) :
    Has D x t := by cases h; assumption

theorem Has.err_inv {D : List Ty} {x : Val} {t e : Ty} (h : Has D (.err x) (.result t e)) :
    Has D x e := by cases h; assumption

theorem Has.inj_inv {D : List Ty} {i : Nat} {x : Val} {vs : TyFields} {p : Ty}
    (h : Has D (.inj i x) (.sum vs)) (hp : vs.get? i = Option.some p) : Has D x p := by
  cases h with
  | inj hg hx => rw [hp] at hg; cases hg; exact hx

theorem Has.named_inv {D : List Ty} {i : Nat} {x : Val} {t : Ty}
    (h : Has D x (.named i)) (ht : D[i]? = Option.some t) : Has D x t := by
  cases h with
  | named hg hx => rw [ht] at hg; cases hg; exact hx

theorem Has.json_inv {D : List Ty} {x : Val} (h : Has D x .json) : Has D x (.sum jsonFields) := by
  cases h; assumption

theorem HasFields.get {D : List Ty} : {fs : TyFields} → {vs : Vals} → HasFields D fs vs →
    ∀ {i : Nat} {t : Ty}, fs.get? i = some t → ∃ x, vs.toList[i]? = some x ∧ Has D x t
  | .nil, _, _, _, _, h => by simp [TyFields.get?] at h
  | .cons _ _ _, .cons x _, .cons hx _, 0, _, h => by
      simp [TyFields.get?] at h; subst h; exact ⟨x, rfl, hx⟩
  | .cons _ _ _, .cons _ _, .cons _ hr, i + 1, _, h => by
      simp only [TyFields.get?] at h
      obtain ⟨y, hy, hyt⟩ := hr.get h
      exact ⟨y, by simpa [Vals.toList] using hy, hyt⟩

end Exegra.Fn
