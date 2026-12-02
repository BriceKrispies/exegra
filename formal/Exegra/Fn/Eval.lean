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
* **Functions** are closures (`Clo`): a lambda is a Lean function over the evaluation of its body,
  so applying one is a call of `eval` on a subterm and needs no measure of its own.
* **Calls.** A program (`Prog`) lists functions in an order where each body may call only the
  functions before it, so `Prog.calls` is defined by structural recursion on the program. A
  self-call (`Tm.self`) is evaluated by well-founded recursion on the size of the argument at the
  function's decreasing parameter (`Sig.dec`): a self-call on an argument that is not smaller is
  the error `recursion`, never a loop.
-/

namespace Exegra.Fn

variable {D : List Ty} {S : List Sig}

/-- How evaluation inside a body can end without a value. -/
inductive Fail (D : List Ty) (me : Sig) where
  | err (e : Err)
  | raised (e : Ty) (h : me.err = some e) (v : Ty.denote D e)

abbrev M (D : List Ty) (me : Sig) (α : Type) := Except (Fail D me) α

/-- A function value: from arguments to a value of the result type, or an error. -/
def Clo (D : List Ty) (f : FTy) : Type := Env D f.args → Except Err (Ty.denote D f.ret)

/-- Values of the function variables. -/
inductive FEnv (D : List Ty) : List FTy → Type where
  | nil : FEnv D []
  | cons {f Φ} : Clo D f → FEnv D Φ → FEnv D (f :: Φ)

def FEnv.get : {Φ : List FTy} → {f : FTy} → FEnv D Φ → FVar Φ f → Clo D f
  | _, _, .cons c _, .here => c
  | _, _, .cons _ φ, .there x => φ.get x

/-- The functions a body may call. -/
def CallEnv (D : List Ty) (S : List Sig) : Type :=
  (f : Nat) → (g : Sig) → S[f]? = some g → Env D g.params → FEnv D g.fps →
    Except Err (Ty.denote D g.out)

/-- The function itself, for a self-call. -/
def SelfFn (D : List Ty) (me : Sig) : Type :=
  Env D me.params → FEnv D me.fps → Except Err (Ty.denote D me.out)

def liftErr {me : Sig} {α : Type} : Except Err α → M D me α
  | .ok a => .ok a
  | .error e => .error (.err e)

/-- The outcome of a lambda body as a closure's: a lambda cannot raise (`Sig.lam`). -/
def lamOut {me : Sig} {α : Type} : M D me.lam α → Except Err α
  | .ok a => .ok a
  | .error (.err e) => .error e
  | .error (.raised _ h _) => nomatch h

/-- The items of a list a predicate keeps, in order. -/
def filterClo {a : Ty} (c : Clo D ⟨[a], .bool⟩) : List (Ty.denote D a) → Except Err (List (Ty.denote D a))
  | [] => .ok []
  | x :: xs => do
    let b ← c (.cons x .nil)
    let rest ← filterClo c xs
    return if boolOf b then x :: rest else rest

mutual
/-- Evaluate a term in an environment of its function variables and of its data variables. -/
def eval (calls : CallEnv D S) : {me : Sig} → {Φ : List FTy} → {Γ : List Ty} → {t : Ty} →
    Tm D S me Φ Γ t → SelfFn D me → FEnv D Φ → Env D Γ → M D me (Ty.denote D t)
  | _, _, _, _, .var x, _, _, ρ => .ok (ρ.get x)
  | _, _, _, _, .unit, _, _, _ => .ok ⟨.unit, .unit⟩
  | _, _, _, _, .bool b, _, _, _ => .ok ⟨.bool b, .bool b⟩
  | _, _, _, _, .int z h, _, _, _ => .ok ⟨.int z, .int h.1 h.2⟩
  | _, _, _, _, .num q, _, _, _ => .ok ⟨.num q, .num q⟩
  | _, _, _, _, .dec m, _, _, _ => .ok ⟨.dec m, .dec _ m⟩
  | _, _, _, _, .str s, _, _, _ => .ok ⟨.str s, .str s⟩
  | _, _, _, _, .let_ e b, self, φ, ρ => do
    let x ← eval calls e self φ ρ
    eval calls b self φ (.cons x ρ)
  | _, _, _, _, .ite c a b, self, φ, ρ => do
    let v ← eval calls c self φ ρ
    if boolOf v then eval calls a self φ ρ else eval calls b self φ ρ
  | _, _, _, _, .prim p as, self, φ, ρ => do
    let xs ← evalArgs calls as self φ ρ
    liftErr (p.apply xs)
  | _, _, _, _, .nil, _, _, _ => .ok ⟨.list .nil, .list .nil⟩
  | _, _, _, _, .cons x xs, self, φ, ρ => do
    let a ← eval calls x self φ ρ
    let l ← eval calls xs self φ ρ
    .ok (ofListV (a :: toListV l))
  | _, _, _, _, .none, _, _, _ => .ok ⟨.none, .none⟩
  | _, _, _, _, .some x, self, φ, ρ => do
    let a ← eval calls x self φ ρ
    .ok ⟨.some a.1, .some a.2⟩
  | _, _, _, _, .ok x, self, φ, ρ => do
    let a ← eval calls x self φ ρ
    .ok ⟨.ok a.1, .ok a.2⟩
  | _, _, _, _, .err x, self, φ, ρ => do
    let a ← eval calls x self φ ρ
    .ok ⟨.err a.1, .err a.2⟩
  | _, _, _, _, .optCase e n s, self, φ, ρ => do
    let v ← eval calls e self φ ρ
    match optView v with
    | none => eval calls n self φ ρ
    | some x => eval calls s self φ (.cons x ρ)
  | _, _, _, _, .resCase e okb errb, self, φ, ρ => do
    let v ← eval calls e self φ ρ
    match resView v with
    | .inl x => eval calls okb self φ (.cons x ρ)
    | .inr y => eval calls errb self φ (.cons y ρ)
  | _, _, _, _, .record fs, self, φ, ρ => do
    let vs ← evalFields calls fs self φ ρ
    .ok ⟨.rcd vs.1, .rcd vs.2⟩
  | _, _, _, _, .proj e i h, self, φ, ρ => do
    let v ← eval calls e self φ ρ
    .ok (projV v i h)
  | _, _, _, _, .mk i h x, self, φ, ρ => do
    let a ← eval calls x self φ ρ
    .ok ⟨.inj i a.1, .inj h a.2⟩
  | _, _, _, _, .case e alts, self, φ, ρ => do
    let v ← eval calls e self φ ρ
    evalAlts calls alts v self φ ρ
  | _, _, _, _, .fold xs z f, self, φ, ρ => do
    let l ← eval calls xs self φ ρ
    let a ← eval calls z self φ ρ
    (toListV l).foldlM (fun acc x => eval calls f self φ (.cons x (.cons acc ρ))) a
  | _, _, _, _, .roll h x, self, φ, ρ => do
    let a ← eval calls x self φ ρ
    .ok ⟨a.1, .named h a.2⟩
  | _, _, _, _, .unroll h x, self, φ, ρ => do
    let a ← eval calls x self φ ρ
    .ok ⟨a.1, a.2.named_inv h⟩
  | _, _, _, _, .fail h x, self, φ, ρ => do
    let a ← eval calls x self φ ρ
    .error (.raised _ h a)
  | _, _, _, _, .call f h as fs, self, φ, ρ => do
    let xs ← evalArgs calls as self φ ρ
    liftErr (calls f _ h xs (evalFArgs calls fs self φ ρ))
  | _, _, _, _, .self as fs, self, φ, ρ => do
    let xs ← evalArgs calls as self φ ρ
    liftErr (self xs (evalFArgs calls fs self φ ρ))
  | _, _, _, _, .app x as, self, φ, ρ => do
    let xs ← evalArgs calls as self φ ρ
    liftErr (φ.get x xs)
  | _, _, _, _, .letFn f b, self, φ, ρ =>
    eval calls b self (.cons (evalFArg calls f self φ ρ) φ) ρ
  | _, _, _, _, .map f xs, self, φ, ρ => do
    let l ← eval calls xs self φ ρ
    let c := evalFArg calls f self φ ρ
    let ys ← liftErr ((toListV l).mapM fun x => c (.cons x .nil))
    .ok (ofListV ys)
  | _, _, _, _, .filter f xs, self, φ, ρ => do
    let l ← eval calls xs self φ ρ
    let ys ← liftErr (filterClo (evalFArg calls f self φ ρ) (toListV l))
    .ok (ofListV ys)
  | _, _, _, _, .foldl f xs z, self, φ, ρ => do
    let l ← eval calls xs self φ ρ
    let a ← eval calls z self φ ρ
    let c := evalFArg calls f self φ ρ
    liftErr ((toListV l).foldlM (fun acc x => c (.cons acc (.cons x .nil))) a)
  | _, _, _, _, .sortBy f xs, self, φ, ρ => do
    let l ← eval calls xs self φ ρ
    let c := evalFArg calls f self φ ρ
    let keyed ← liftErr ((toListV l).mapM fun x => do
      let k ← c (.cons x .nil)
      return (k.1, x))
    .ok (ofListV ((sortKeyed keyed).map (·.2)))

def evalArgs (calls : CallEnv D S) : {me : Sig} → {Φ : List FTy} → {Γ ts : List Ty} →
    Args D S me Φ Γ ts → SelfFn D me → FEnv D Φ → Env D Γ → M D me (Env D ts)
  | _, _, _, _, .nil, _, _, _ => .ok .nil
  | _, _, _, _, .cons x xs, self, φ, ρ => do
    let a ← eval calls x self φ ρ
    let rest ← evalArgs calls xs self φ ρ
    .ok (.cons a rest)

def evalFields (calls : CallEnv D S) : {me : Sig} → {Φ : List FTy} → {Γ : List Ty} → {fs : TyFields} →
    Fields D S me Φ Γ fs → SelfFn D me → FEnv D Φ → Env D Γ → M D me { vs : Vals // HasFields D fs vs }
  | _, _, _, _, .nil, _, _, _ => .ok ⟨.nil, .nil⟩
  | _, _, _, _, .cons x xs, self, φ, ρ => do
    let a ← eval calls x self φ ρ
    let rest ← evalFields calls xs self φ ρ
    .ok ⟨.cons a.1 rest.1, .cons a.2 rest.2⟩

/-- The alternative of the variant a sum value holds, with its payload bound. -/
def evalAlts (calls : CallEnv D S) : {me : Sig} → {Φ : List FTy} → {Γ : List Ty} → {vs : TyFields} →
    {t : Ty} → Alts D S me Φ Γ vs t → Ty.denote D (.sum vs) → SelfFn D me → FEnv D Φ →
      Env D Γ → M D me (Ty.denote D t)
  | _, _, _, _, _, .nil, v, _, _, _ => False.elim (by
      obtain ⟨p, hp, _⟩ := v.2.variant
      simp [TyFields.get?] at hp)
  | _, _, _, _, _, .cons a rest, v, self, φ, ρ =>
    match h : v.1.tagIdx with
    | 0 => eval calls a self φ (.cons ⟨v.1.payload, by
        obtain ⟨p', hp, hx⟩ := v.2.variant
        rw [h] at hp
        simp only [TyFields.get?, Option.some.injEq] at hp
        subst hp
        exact hx⟩ ρ)
    | i + 1 => evalAlts calls rest ⟨.inj i v.1.payload, by
        obtain ⟨p', hp, hx⟩ := v.2.variant
        rw [h] at hp
        exact .inj hp hx⟩ self φ ρ

/-- A function value as a closure: a lambda over its environment, or a function variable's value. -/
def evalFArg (calls : CallEnv D S) : {me : Sig} → {Φ : List FTy} → {Γ : List Ty} → {f : FTy} →
    FArg D S me Φ Γ f → SelfFn D me → FEnv D Φ → Env D Γ → Clo D f
  | _, _, _, _, .lam body, self, φ, ρ => fun xs => lamOut (eval calls body self φ (xs.append ρ))
  | _, _, _, _, .fvar x, _, φ, _ => φ.get x

def evalFArgs (calls : CallEnv D S) : {me : Sig} → {Φ : List FTy} → {Γ : List Ty} → {fs : List FTy} →
    FArgs D S me Φ Γ fs → SelfFn D me → FEnv D Φ → Env D Γ → FEnv D fs
  | _, _, _, _, .nil, _, _, _ => .nil
  | _, _, _, _, .cons f fs, self, φ, ρ => .cons (evalFArg calls f self φ ρ) (evalFArgs calls fs self φ ρ)
end

/-- The result of a body as the result of a call: a raised error is the `err` of the result. -/
def finish : (me : Sig) → M D me (Ty.denote D me.ret) → Except Err (Ty.denote D me.out)
  | ⟨_, _, none, _, _⟩, .ok v => .ok v
  | ⟨_, _, none, _, _⟩, .error (.err e) => .error e
  | ⟨_, _, none, _, _⟩, .error (.raised _ h _) => nomatch h
  | ⟨_, _, some _, _, _⟩, .ok v => .ok ⟨.ok v.1, .ok v.2⟩
  | ⟨_, _, some _, _, _⟩, .error (.err e) => .error e
  | ⟨_, _, some _, _, _⟩, .error (.raised _ h v) => by
    simp only [Option.some.injEq] at h
    subst h
    exact .ok ⟨.err v.1, .err v.2⟩

/-- The size of the argument a self-call must decrease (`0` when the function declares none). -/
def decMeasure (me : Sig) (args : Env D me.params) : Nat :=
  match me.dec with
  | some k => ((args.val? k).map Val.size).getD 0
  | none => 0

/-- Run a function body, its self-calls on strictly smaller arguments at its decreasing parameter. -/
def runSelf (calls : CallEnv D S) (me : Sig) (body : Tm D S me me.fps me.params me.ret)
    (args : Env D me.params) (fargs : FEnv D me.fps) : Except Err (Ty.denote D me.out) :=
  finish me (eval calls body (fun args' fargs' =>
    if _h : decMeasure me args' < decMeasure me args then runSelf calls me body args' fargs'
    else .error .recursion) fargs args)
termination_by decMeasure me args

/-- A program: functions in an order in which each body calls only the functions before it. -/
inductive Prog (D : List Ty) : List Sig → Type where
  | nil : Prog D []
  | snoc {S : List Sig} : Prog D S → (me : Sig) → Tm D S me me.fps me.params me.ret →
      Prog D (S ++ [me])

/-- The functions of a program, by position. -/
def Prog.calls : {S : List Sig} → Prog D S → CallEnv D S
  | _, .nil => fun _ _ h _ _ => nomatch h
  | _, @Prog.snoc _ S p me body => fun f g h args fargs =>
    if hf : f < S.length then
      p.calls f g (by rw [List.getElem?_append_left hf] at h; exact h) args fargs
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
      by subst hg; exact runSelf p.calls g body args fargs

/-! ### What evaluation guarantees by construction -/

/-- **Type safety.** A value evaluation returns has the type of the term. -/
theorem eval_typed {me : Sig} {Φ : List FTy} (calls : CallEnv D S) (self : SelfFn D me) {Γ : List Ty}
    {t : Ty} (e : Tm D S me Φ Γ t) (φ : FEnv D Φ) (ρ : Env D Γ) (v : Ty.denote D t)
    (_ : eval calls e self φ ρ = .ok v) : Has D v.1 t := v.2

/-- **Determinism.** One term and one environment give one outcome. -/
theorem eval_deterministic {me : Sig} {Φ : List FTy} (calls : CallEnv D S) (self : SelfFn D me)
    {Γ : List Ty} {t : Ty} (e : Tm D S me Φ Γ t) (φ : FEnv D Φ) (ρ : Env D Γ)
    {a b : M D me (Ty.denote D t)} (ha : eval calls e self φ ρ = a) (hb : eval calls e self φ ρ = b) :
    a = b := ha ▸ hb

/-- **Totality.** Every function of a program returns a value of its result type or an error on
every argument: `Prog.calls` is a total definition (structural on the program, well-founded on
self-calls), so it has an outcome. -/
theorem Prog.calls_total {S : List Sig} (p : Prog D S) (f : Nat) (g : Sig) (h : S[f]? = some g)
    (args : Env D g.params) (fargs : FEnv D g.fps) : ∃ r, p.calls f g h args fargs = r := ⟨_, rfl⟩

end Exegra.Fn
