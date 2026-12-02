import Exegra.Fn.Prim

/-!
Terms of the business-language core (docs/business-language.md, 4.2): intrinsically typed, with de
Bruijn variables, so a term that is ill typed or refers to a variable that does not exist cannot
be written.

A term `Tm D S me Φ Γ t` lives in a table `D` of declared types, may call the functions whose
signatures `S` lists (the functions declared before it, so the call graph is acyclic by
construction), is part of the body of a function of signature `me` (whose own parameters a
self-call takes and whose error type `fail` raises), has the function variables `Φ` and the data
variables `Γ` (`Γ[0]` is the innermost binder), and has type `t`.

Functions are second class (4.1, as built): a function value is a lambda, a function parameter or
a let-bound function (`FArg`), passed to a call, to `map`, `filter`, `foldl` and `sortBy`, or
applied (`app`). It is never stored in data, so values stay first order and every term still
terminates. A lambda body is checked in `me.lam`: it may call the enclosing function itself but
cannot `fail`.

`option` and `result` have their own constructors and eliminators; `find`, `any`, `all`, `try`,
`&&`, `||`, `is` and the surface `match` are lowered to these by elaboration.
-/

namespace Exegra.Fn

mutual
inductive Tm (D : List Ty) (S : List Sig) : Sig → List FTy → List Ty → Ty → Type where
  | var {me Φ Γ t} : Var Γ t → Tm D S me Φ Γ t
  | unit {me Φ Γ} : Tm D S me Φ Γ .unit
  | bool {me Φ Γ} (b : Bool) : Tm D S me Φ Γ .bool
  | int {me Φ Γ lo hi} (z : Int) (h : lo ≤ z ∧ z ≤ hi) : Tm D S me Φ Γ (.int lo hi)
  | num {me Φ Γ} (q : Rat) : Tm D S me Φ Γ .num
  | dec {me Φ Γ s} (m : Int) : Tm D S me Φ Γ (.dec s)
  | str {me Φ Γ} (s : String) : Tm D S me Φ Γ .str
  | let_ {me Φ Γ s t} : Tm D S me Φ Γ s → Tm D S me Φ (s :: Γ) t → Tm D S me Φ Γ t
  | ite {me Φ Γ t} : Tm D S me Φ Γ .bool → Tm D S me Φ Γ t → Tm D S me Φ Γ t → Tm D S me Φ Γ t
  | prim {me Φ Γ args r} : Prim args r → Args D S me Φ Γ args → Tm D S me Φ Γ r
  | nil {me Φ Γ a} : Tm D S me Φ Γ (.list a)
  | cons {me Φ Γ a} : Tm D S me Φ Γ a → Tm D S me Φ Γ (.list a) → Tm D S me Φ Γ (.list a)
  | none {me Φ Γ a} : Tm D S me Φ Γ (.option a)
  | some {me Φ Γ a} : Tm D S me Φ Γ a → Tm D S me Φ Γ (.option a)
  | ok {me Φ Γ a e} : Tm D S me Φ Γ a → Tm D S me Φ Γ (.result a e)
  | err {me Φ Γ a e} : Tm D S me Φ Γ e → Tm D S me Φ Γ (.result a e)
  /-- `optCase e n s`: `n` when `e` is `none`, `s` with the value bound when it is `some`. -/
  | optCase {me Φ Γ a t} : Tm D S me Φ Γ (.option a) → Tm D S me Φ Γ t → Tm D S me Φ (a :: Γ) t →
      Tm D S me Φ Γ t
  | resCase {me Φ Γ a e t} : Tm D S me Φ Γ (.result a e) → Tm D S me Φ (a :: Γ) t →
      Tm D S me Φ (e :: Γ) t → Tm D S me Φ Γ t
  | record {me Φ Γ fs} : Fields D S me Φ Γ fs → Tm D S me Φ Γ (.record fs)
  | proj {me Φ Γ fs t} : Tm D S me Φ Γ (.record fs) → (i : Nat) → fs.get? i = Option.some t →
      Tm D S me Φ Γ t
  | mk {me Φ Γ vs p} : (i : Nat) → vs.get? i = Option.some p → Tm D S me Φ Γ p → Tm D S me Φ Γ (.sum vs)
  /-- One alternative per variant, in declaration order: a case is exhaustive by construction. -/
  | case {me Φ Γ vs t} : Tm D S me Φ Γ (.sum vs) → Alts D S me Φ Γ vs t → Tm D S me Φ Γ t
  /-- `fold xs z f`: `f` sees the item (`Γ[0]`) and the accumulator (`Γ[1]`). -/
  | fold {me Φ Γ a b} : Tm D S me Φ Γ (.list a) → Tm D S me Φ Γ b → Tm D S me Φ (a :: b :: Γ) b →
      Tm D S me Φ Γ b
  | roll {me Φ Γ i t} : D[i]? = Option.some t → Tm D S me Φ Γ t → Tm D S me Φ Γ (.named i)
  | unroll {me Φ Γ i t} : D[i]? = Option.some t → Tm D S me Φ Γ (.named i) → Tm D S me Φ Γ t
  /-- Raise the function's declared error. -/
  | fail {me Φ Γ e t} : me.err = Option.some e → Tm D S me Φ Γ e → Tm D S me Φ Γ t
  /-- Call a function declared before this one. -/
  | call {me Φ Γ g} : (f : Nat) → S[f]? = Option.some g → Args D S me Φ Γ g.params →
      FArgs D S me Φ Γ g.fps → Tm D S me Φ Γ g.out
  /-- Call the function itself (structural recursion, 4.8). -/
  | self {me Φ Γ} : Args D S me Φ Γ me.params → FArgs D S me Φ Γ me.fps → Tm D S me Φ Γ me.out
  /-- Apply a function variable. -/
  | app {me Φ Γ f} : FVar Φ f → Args D S me Φ Γ f.args → Tm D S me Φ Γ f.ret
  /-- Bind a function value. -/
  | letFn {me Φ Γ f t} : FArg D S me Φ Γ f → Tm D S me (f :: Φ) Γ t → Tm D S me Φ Γ t
  | map {me Φ Γ a b} : FArg D S me Φ Γ ⟨[a], b⟩ → Tm D S me Φ Γ (.list a) → Tm D S me Φ Γ (.list b)
  | filter {me Φ Γ a} : FArg D S me Φ Γ ⟨[a], .bool⟩ → Tm D S me Φ Γ (.list a) → Tm D S me Φ Γ (.list a)
  /-- `foldl f xs z`: the list, then the initial accumulator; `f` takes the accumulator and the item. -/
  | foldl {me Φ Γ a b} : FArg D S me Φ Γ ⟨[b, a], b⟩ → Tm D S me Φ Γ (.list a) → Tm D S me Φ Γ b →
      Tm D S me Φ Γ b
  /-- A stable sort by the key a function gives, in the order of values (4.6). -/
  | sortBy {me Φ Γ a k} : FArg D S me Φ Γ ⟨[a], k⟩ → Tm D S me Φ Γ (.list a) → Tm D S me Φ Γ (.list a)

inductive Args (D : List Ty) (S : List Sig) : Sig → List FTy → List Ty → List Ty → Type where
  | nil {me Φ Γ} : Args D S me Φ Γ []
  | cons {me Φ Γ t ts} : Tm D S me Φ Γ t → Args D S me Φ Γ ts → Args D S me Φ Γ (t :: ts)

inductive Fields (D : List Ty) (S : List Sig) : Sig → List FTy → List Ty → TyFields → Type where
  | nil {me Φ Γ} : Fields D S me Φ Γ .nil
  | cons {me Φ Γ n t fs} : Tm D S me Φ Γ t → Fields D S me Φ Γ fs → Fields D S me Φ Γ (.cons n t fs)

inductive Alts (D : List Ty) (S : List Sig) : Sig → List FTy → List Ty → TyFields → Ty → Type where
  | nil {me Φ Γ t} : Alts D S me Φ Γ .nil t
  | cons {me Φ Γ n p vs t} : Tm D S me Φ (p :: Γ) t → Alts D S me Φ Γ vs t →
      Alts D S me Φ Γ (.cons n p vs) t

/-- A function value: a lambda (its arguments bound first, `Γ[0]` the first) or a function variable. -/
inductive FArg (D : List Ty) (S : List Sig) : Sig → List FTy → List Ty → FTy → Type where
  | lam {me Φ Γ f} : Tm D S me.lam Φ (f.args ++ Γ) f.ret → FArg D S me Φ Γ f
  | fvar {me Φ Γ f} : FVar Φ f → FArg D S me Φ Γ f

inductive FArgs (D : List Ty) (S : List Sig) : Sig → List FTy → List Ty → List FTy → Type where
  | nil {me Φ Γ} : FArgs D S me Φ Γ []
  | cons {me Φ Γ f fs} : FArg D S me Φ Γ f → FArgs D S me Φ Γ fs → FArgs D S me Φ Γ (f :: fs)
end

end Exegra.Fn
