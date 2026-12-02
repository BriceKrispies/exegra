import Exegra.Fn.Tm

/-!
Evaluation of the business-language core (docs/business-language.md, 4.3).

`eval` is a total Lean function on intrinsically typed terms: Lean's structural recursion check is
the totality proof of the core, and its result carries the typing of the value (`Ty.denote` is the
subtype of values of the type), so a well-typed term cannot get stuck and evaluates to a value of
its type or to an error.

* **Order of evaluation** is fixed: arguments and fields left to right, a `let` before its body,
  the condition of an `ite` before one branch, a `fold` over its list from the first item after the
  list and then the initial accumulator.
* **Errors** are values: `Err` for arithmetic and conversions, `Fail.raised` for a function's
  declared error. At a call boundary a raised error becomes the `err` of the callee's result.
* **Calls.** A program (`Prog`) lists functions in an order where each body may call only the
  functions before it, so `Prog.calls` is defined by structural recursion on the program. A
  self-call (`Tm.self`) is evaluated by well-founded recursion on the size of the argument at the
  function's decreasing parameter (`Sig.dec`): a self-call on an argument that is not smaller is
  the error `recursion`, never a loop.
-/

namespace Exegra.Fn

variable {D : List Ty} {S : List Sig} {me : Sig}

/-- How evaluation inside a body can end without a value. -/
inductive Fail (D : List Ty) (me : Sig) where
  | err (e : Err)
  | raised (e : Ty) (h : me.err = some e) (v : Ty.denote D e)

abbrev M (D : List Ty) (me : Sig) (α : Type) := Except (Fail D me) α

/-- The functions a body may call. -/
def CallEnv (D : List Ty) (S : List Sig) : Type :=
  (f : Nat) → (g : Sig) → S[f]? = some g → Env D g.params → Except Err (Ty.denote D g.out)

/-- The function itself, for a self-call. -/
def SelfFn (D : List Ty) (me : Sig) : Type := Env D me.params → Except Err (Ty.denote D me.out)

def liftErr {α : Type} : Except Err α → M D me α
  | .ok a => .ok a
  | .error e => .error (.err e)

mutual
/-- Evaluate a term in an environment of its context. -/
def eval (calls : CallEnv D S) (self : SelfFn D me) :
    {Γ : List Ty} → {t : Ty} → Tm D S me Γ t → Env D Γ → M D me (Ty.denote D t)
  | _, _, .var x, ρ => .ok (ρ.get x)
  | _, _, .unit, _ => .ok ⟨.unit, .unit⟩
  | _, _, .bool b, _ => .ok ⟨.bool b, .bool b⟩
  | _, _, .int z h, _ => .ok ⟨.int z, .int h.1 h.2⟩
  | _, _, .num q, _ => .ok ⟨.num q, .num q⟩
  | _, _, .dec m, _ => .ok ⟨.dec m, .dec _ m⟩
  | _, _, .str s, _ => .ok ⟨.str s, .str s⟩
  | _, _, .let_ e b, ρ => do
    let x ← eval calls self e ρ
    eval calls self b (.cons x ρ)
  | _, _, .ite c a b, ρ => do
    let v ← eval calls self c ρ
    if boolOf v then eval calls self a ρ else eval calls self b ρ
  | _, _, .prim p as, ρ => do
    let xs ← evalArgs calls self as ρ
    liftErr (p.apply xs)
  | _, _, .nil, _ => .ok ⟨.list .nil, .list .nil⟩
  | _, _, .cons x xs, ρ => do
    let a ← eval calls self x ρ
    let l ← eval calls self xs ρ
    .ok (ofListV (a :: toListV l))
  | _, _, .none, _ => .ok ⟨.none, .none⟩
  | _, _, .some x, ρ => do
    let a ← eval calls self x ρ
    .ok ⟨.some a.1, .some a.2⟩
  | _, _, .ok x, ρ => do
    let a ← eval calls self x ρ
    .ok ⟨.ok a.1, .ok a.2⟩
  | _, _, .err x, ρ => do
    let a ← eval calls self x ρ
    .ok ⟨.err a.1, .err a.2⟩
  | _, _, .optCase e n s, ρ => do
    let v ← eval calls self e ρ
    match optView v with
    | none => eval calls self n ρ
    | some x => eval calls self s (.cons x ρ)
  | _, _, .resCase e okb errb, ρ => do
    let v ← eval calls self e ρ
    match resView v with
    | .inl x => eval calls self okb (.cons x ρ)
    | .inr y => eval calls self errb (.cons y ρ)
  | _, _, .record fs, ρ => do
    let vs ← evalFields calls self fs ρ
    .ok ⟨.rcd vs.1, .rcd vs.2⟩
  | _, _, .proj e i h, ρ => do
    let v ← eval calls self e ρ
    .ok (projV v i h)
  | _, _, .mk i h x, ρ => do
    let a ← eval calls self x ρ
    .ok ⟨.inj i a.1, .inj h a.2⟩
  | _, _, .case e alts, ρ => do
    let v ← eval calls self e ρ
    evalAlts calls self alts v ρ
  | _, _, .fold xs z f, ρ => do
    let l ← eval calls self xs ρ
    let a ← eval calls self z ρ
    (toListV l).foldlM (fun acc x => eval calls self f (.cons x (.cons acc ρ))) a
  | _, _, .roll h x, ρ => do
    let a ← eval calls self x ρ
    .ok ⟨a.1, .named h a.2⟩
  | _, _, .unroll h x, ρ => do
    let a ← eval calls self x ρ
    .ok ⟨a.1, a.2.named_inv h⟩
  | _, _, .fail h x, ρ => do
    let a ← eval calls self x ρ
    .error (.raised _ h a)
  | _, _, .call f h as, ρ => do
    let xs ← evalArgs calls self as ρ
    liftErr (calls f _ h xs)
  | _, _, .self as, ρ => do
    let xs ← evalArgs calls self as ρ
    liftErr (self xs)

def evalArgs (calls : CallEnv D S) (self : SelfFn D me) :
    {Γ ts : List Ty} → Args D S me Γ ts → Env D Γ → M D me (Env D ts)
  | _, _, .nil, _ => .ok .nil
  | _, _, .cons x xs, ρ => do
    let a ← eval calls self x ρ
    let rest ← evalArgs calls self xs ρ
    .ok (.cons a rest)

def evalFields (calls : CallEnv D S) (self : SelfFn D me) :
    {Γ : List Ty} → {fs : TyFields} → Fields D S me Γ fs → Env D Γ → M D me { vs : Vals // HasFields D fs vs }
  | _, _, .nil, _ => .ok ⟨.nil, .nil⟩
  | _, _, .cons x xs, ρ => do
    let a ← eval calls self x ρ
    let rest ← evalFields calls self xs ρ
    .ok ⟨.cons a.1 rest.1, .cons a.2 rest.2⟩

/-- The alternative of the variant a sum value holds, with its payload bound. -/
def evalAlts (calls : CallEnv D S) (self : SelfFn D me) :
    {Γ : List Ty} → {vs : TyFields} → {t : Ty} → Alts D S me Γ vs t → Ty.denote D (.sum vs) →
      Env D Γ → M D me (Ty.denote D t)
  | _, _, _, .nil, v, _ => False.elim (by
      obtain ⟨p, hp, _⟩ := v.2.variant
      simp [TyFields.get?] at hp)
  | _, _, _, .cons a rest, v, ρ =>
    match h : v.1.tagIdx with
    | 0 => eval calls self a (.cons ⟨v.1.payload, by
        obtain ⟨p', hp, hx⟩ := v.2.variant
        rw [h] at hp
        simp only [TyFields.get?, Option.some.injEq] at hp
        subst hp
        exact hx⟩ ρ)
    | i + 1 => evalAlts calls self rest ⟨.inj i v.1.payload, by
        obtain ⟨p', hp, hx⟩ := v.2.variant
        rw [h] at hp
        exact .inj hp hx⟩ ρ
end

/-- The result of a body as the result of a call: a raised error is the `err` of the result. -/
def finish : (me : Sig) → M D me (Ty.denote D me.ret) → Except Err (Ty.denote D me.out)
  | ⟨_, _, none, _⟩, .ok v => .ok v
  | ⟨_, _, none, _⟩, .error (.err e) => .error e
  | ⟨_, _, none, _⟩, .error (.raised _ h _) => nomatch h
  | ⟨_, _, some _, _⟩, .ok v => .ok ⟨.ok v.1, .ok v.2⟩
  | ⟨_, _, some _, _⟩, .error (.err e) => .error e
  | ⟨_, _, some _, _⟩, .error (.raised _ h v) => by
    simp only [Option.some.injEq] at h
    subst h
    exact .ok ⟨.err v.1, .err v.2⟩

/-- The size of the argument a self-call must decrease (`0` when the function declares none). -/
def decMeasure (me : Sig) (args : Env D me.params) : Nat :=
  match me.dec with
  | some k => ((args.val? k).map Val.size).getD 0
  | none => 0

/-- Run a function body, its self-calls on strictly smaller arguments at its decreasing parameter. -/
def runSelf (calls : CallEnv D S) (me : Sig) (body : Tm D S me me.params me.ret)
    (args : Env D me.params) : Except Err (Ty.denote D me.out) :=
  finish me (eval calls (fun args' =>
    if _h : decMeasure me args' < decMeasure me args then runSelf calls me body args'
    else .error .recursion) body args)
termination_by decMeasure me args

/-- A program: functions in an order in which each body calls only the functions before it. -/
inductive Prog (D : List Ty) : List Sig → Type where
  | nil : Prog D []
  | snoc {S : List Sig} : Prog D S → (me : Sig) → Tm D S me me.params me.ret → Prog D (S ++ [me])

/-- The functions of a program, by position. -/
def Prog.calls : {S : List Sig} → Prog D S → CallEnv D S
  | _, .nil => fun _ _ h _ => nomatch h
  | _, @Prog.snoc _ S p me body => fun f g h args =>
    if hf : f < S.length then
      p.calls f g (by rw [List.getElem?_append_left hf] at h; exact h) args
    else
      have hg : g = me := by
        rw [List.getElem?_append_right (by omega)] at h
        have : f - S.length = 0 := by
          rcases Nat.lt_or_ge (f - S.length) 1 with h1 | h1
          · omega
          · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
        rw [this] at h
        simp at h
        exact h.symm
      by subst hg; exact runSelf p.calls g body args

/-! ### What evaluation guarantees by construction -/

/-- **Type safety.** A value evaluation returns has the type of the term. -/
theorem eval_typed (calls : CallEnv D S) (self : SelfFn D me) {Γ : List Ty} {t : Ty}
    (e : Tm D S me Γ t) (ρ : Env D Γ) (v : Ty.denote D t) (_ : eval calls self e ρ = .ok v) :
    Has D v.1 t := v.2

/-- **Determinism.** One term and one environment give one outcome. -/
theorem eval_deterministic (calls : CallEnv D S) (self : SelfFn D me) {Γ : List Ty} {t : Ty}
    (e : Tm D S me Γ t) (ρ : Env D Γ) {a b : M D me (Ty.denote D t)}
    (ha : eval calls self e ρ = a) (hb : eval calls self e ρ = b) : a = b := ha ▸ hb

/-- **Totality.** Every function of a program returns a value of its result type or an error on
every argument: `Prog.calls` is a total definition (structural on the program, well-founded on
self-calls), so it has an outcome. -/
theorem Prog.calls_total {S : List Sig} (p : Prog D S) (f : Nat) (g : Sig) (h : S[f]? = some g)
    (args : Env D g.params) : ∃ r, p.calls f g h args = r := ⟨_, rfl⟩

end Exegra.Fn
