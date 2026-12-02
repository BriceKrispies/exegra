import Exegra.Fn.Prim

/-!
Terms of the business-language core (docs/business-language.md, 4.2): intrinsically typed, with de
Bruijn variables, so a term that is ill typed or refers to a variable that does not exist cannot
be written.

A term `Tm D S me Γ t` lives in a table `D` of declared types, may call the functions whose
signatures `S` lists (the functions declared before it, so the call graph is acyclic by
construction), is the body (or part of the body) of a function of signature `me` (whose own
parameters a self-call takes and whose error type `fail` raises), and has type `t` in the context
`Γ` (`Γ[0]` is the innermost binder).

`option` and `result` have their own constructors and eliminators; `map`, `filter`, `find`, `any`,
`all`, `sortBy`, `try`, `&&`, `||` and the surface `match` are lowered to these by elaboration.
-/

namespace Exegra.Fn

mutual
inductive Tm (D : List Ty) (S : List Sig) (me : Sig) : List Ty → Ty → Type where
  | var {Γ t} : Var Γ t → Tm D S me Γ t
  | unit {Γ} : Tm D S me Γ .unit
  | bool {Γ} (b : Bool) : Tm D S me Γ .bool
  | int {Γ lo hi} (z : Int) (h : lo ≤ z ∧ z ≤ hi) : Tm D S me Γ (.int lo hi)
  | num {Γ} (q : Rat) : Tm D S me Γ .num
  | dec {Γ s} (m : Int) : Tm D S me Γ (.dec s)
  | str {Γ} (s : String) : Tm D S me Γ .str
  | let_ {Γ s t} : Tm D S me Γ s → Tm D S me (s :: Γ) t → Tm D S me Γ t
  | ite {Γ t} : Tm D S me Γ .bool → Tm D S me Γ t → Tm D S me Γ t → Tm D S me Γ t
  | prim {Γ args r} : Prim args r → Args D S me Γ args → Tm D S me Γ r
  | nil {Γ a} : Tm D S me Γ (.list a)
  | cons {Γ a} : Tm D S me Γ a → Tm D S me Γ (.list a) → Tm D S me Γ (.list a)
  | none {Γ a} : Tm D S me Γ (.option a)
  | some {Γ a} : Tm D S me Γ a → Tm D S me Γ (.option a)
  | ok {Γ a e} : Tm D S me Γ a → Tm D S me Γ (.result a e)
  | err {Γ a e} : Tm D S me Γ e → Tm D S me Γ (.result a e)
  /-- `optCase e n s`: `n` when `e` is `none`, `s` with the value bound when it is `some`. -/
  | optCase {Γ a t} : Tm D S me Γ (.option a) → Tm D S me Γ t → Tm D S me (a :: Γ) t → Tm D S me Γ t
  | resCase {Γ a e t} : Tm D S me Γ (.result a e) → Tm D S me (a :: Γ) t → Tm D S me (e :: Γ) t →
      Tm D S me Γ t
  | record {Γ fs} : Fields D S me Γ fs → Tm D S me Γ (.record fs)
  | proj {Γ fs t} : Tm D S me Γ (.record fs) → (i : Nat) → fs.get? i = Option.some t → Tm D S me Γ t
  | mk {Γ vs p} : (i : Nat) → vs.get? i = Option.some p → Tm D S me Γ p → Tm D S me Γ (.sum vs)
  /-- One alternative per variant, in declaration order: a case is exhaustive by construction. -/
  | case {Γ vs t} : Tm D S me Γ (.sum vs) → Alts D S me Γ vs t → Tm D S me Γ t
  /-- `fold xs z f`: `f` sees the item (`Γ[0]`) and the accumulator (`Γ[1]`). -/
  | fold {Γ a b} : Tm D S me Γ (.list a) → Tm D S me Γ b → Tm D S me (a :: b :: Γ) b → Tm D S me Γ b
  | roll {Γ i t} : D[i]? = Option.some t → Tm D S me Γ t → Tm D S me Γ (.named i)
  | unroll {Γ i t} : D[i]? = Option.some t → Tm D S me Γ (.named i) → Tm D S me Γ t
  /-- Raise the function's declared error. -/
  | fail {Γ e t} : me.err = Option.some e → Tm D S me Γ e → Tm D S me Γ t
  /-- Call a function declared before this one. -/
  | call {Γ g} : (f : Nat) → S[f]? = Option.some g → Args D S me Γ g.params → Tm D S me Γ g.out
  /-- Call the function itself (structural recursion, 4.8). -/
  | self {Γ} : Args D S me Γ me.params → Tm D S me Γ me.out

inductive Args (D : List Ty) (S : List Sig) (me : Sig) : List Ty → List Ty → Type where
  | nil {Γ} : Args D S me Γ []
  | cons {Γ t ts} : Tm D S me Γ t → Args D S me Γ ts → Args D S me Γ (t :: ts)

inductive Fields (D : List Ty) (S : List Sig) (me : Sig) : List Ty → TyFields → Type where
  | nil {Γ} : Fields D S me Γ .nil
  | cons {Γ n t fs} : Tm D S me Γ t → Fields D S me Γ fs → Fields D S me Γ (.cons n t fs)

inductive Alts (D : List Ty) (S : List Sig) (me : Sig) : List Ty → TyFields → Ty → Type where
  | nil {Γ t} : Alts D S me Γ .nil t
  | cons {Γ n p vs t} : Tm D S me (p :: Γ) t → Alts D S me Γ vs t → Alts D S me Γ (.cons n p vs) t
end

end Exegra.Fn
