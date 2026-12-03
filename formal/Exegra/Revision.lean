/-
The step semantics of model revisions (src/core/revisions.js): a schema maps uids to entries, a step changes it
or does not apply. Replaying a list of steps is determined by the list, and each step that applies is undone by
its inverse.
-/
namespace Exegra.Revision

structure Entry where
  kind : String
  parent : Option String
  name : String
  attrs : String → Option String

/-- A schema: the entry of each uid, if any. -/
abbrev Schema := String → Option Entry

inductive Step where
  | add (uid : String) (e : Entry)
  | remove (uid : String)
  | rename (uid fromName toName : String)
  | change (uid prop : String) (fromV toV : Option String)

/-- The schema with `uid` set to `v`. -/
def put (s : Schema) (uid : String) (v : Option Entry) : Schema :=
  fun k => if k = uid then v else s k

/-- Whether some entry of `s` has `uid` as its parent. -/
def HasChild (s : Schema) (uid : String) : Prop := ∃ k e, s k = some e ∧ e.parent = some uid

/-- One step, or none when it does not apply. Children are given as a predicate so the step stays decidable
for the caller that knows them. -/
noncomputable def applyStep (s : Schema) : Step → Option Schema
  | .add uid e =>
    open Classical in
    if s uid = none ∧ (∀ p, e.parent = some p → (s p).isSome) then some (put s uid (some e)) else none
  | .remove uid =>
    open Classical in
    match s uid with
    | some _ => if HasChild s uid then none else some (put s uid none)
    | none => none
  | .rename uid f t =>
    match s uid with
    | some e => if e.name = f ∧ f ≠ t then some (put s uid (some { e with name := t })) else none
    | none => none
  | .change uid p f t =>
    match s uid with
    | some e =>
      if e.attrs p = f ∧ f ≠ t then some (put s uid (some { e with attrs := fun q => if q = p then t else e.attrs q }))
      else none
    | none => none

/-- Replay steps in order; none as soon as one does not apply. -/
noncomputable def replay (s : Schema) : List Step → Option Schema
  | [] => some s
  | st :: rest => (applyStep s st).bind (fun s' => replay s' rest)

/-- The step that undoes `st` applied to `s`. -/
def inverse (s : Schema) : Step → Option Step
  | .add uid _ => some (.remove uid)
  | .remove uid => (s uid).map (fun e => .add uid e)
  | .rename uid f t => some (.rename uid t f)
  | .change uid p f t => some (.change uid p t f)

/-- Replay is determined by the steps: two replays of one list from one schema agree. -/
theorem replay_deterministic (s : Schema) (steps : List Step) (a b : Schema)
    (ha : replay s steps = some a) (hb : replay s steps = some b) : a = b := by
  rw [ha] at hb; exact Option.some.inj hb

/-- Replaying a concatenation is replaying the first part, then the second from where it ended. -/
theorem replay_append (s : Schema) (xs ys : List Step) :
    replay s (xs ++ ys) = (replay s xs).bind (fun s' => replay s' ys) := by
  induction xs generalizing s with
  | nil => simp [replay]
  | cons x xs ih =>
    simp only [List.cons_append, replay]
    cases h : applyStep s x with
    | none => simp
    | some s' => simp [ih]

theorem put_put_same (s : Schema) (u : String) (v w : Option Entry) : put (put s u v) u w = put s u w := by
  funext k; unfold put; split <;> simp_all

theorem put_self (s : Schema) (u : String) (v : Option Entry) (h : s u = v) : put s u v = s := by
  funext k; unfold put; split <;> simp_all

/-- A rename that applies is undone by the rename back. -/
theorem rename_inverse (s s' : Schema) (u f t : String)
    (h : applyStep s (.rename u f t) = some s') : applyStep s' (.rename u t f) = some s := by
  unfold applyStep at h ⊢
  cases hs : s u with
  | none => simp [hs] at h
  | some e =>
    simp only [hs] at h
    by_cases c : e.name = f ∧ f ≠ t
    · simp only [c, ne_eq, not_false_eq_true, and_self, ite_true, Option.some.injEq] at h
      subst h
      have hu : put s u (some { e with name := t }) u = some { e with name := t } := by simp [put]
      simp only [hu]
      have c2 : ({ e with name := t } : Entry).name = t ∧ t ≠ f := ⟨rfl, fun h => c.2 h.symm⟩
      simp only [c2, ne_eq, not_false_eq_true, and_self, ite_true, Option.some.injEq]
      rw [put_put_same]
      apply put_self
      rw [hs]; cases e; simp_all
    · simp [c] at h

/-- A change of a constraint that applies is undone by the change back. -/
theorem change_inverse (s s' : Schema) (u p : String) (f t : Option String)
    (h : applyStep s (.change u p f t) = some s') : applyStep s' (.change u p t f) = some s := by
  simp only [applyStep] at h ⊢
  cases hs : s u with
  | none => simp [hs] at h
  | some e =>
    simp only [hs] at h
    by_cases c : e.attrs p = f ∧ f ≠ t
    · rw [ite_eq_left c] at h
      cases h
      have hu : put s u (some { e with attrs := fun q => if q = p then t else e.attrs q }) u
          = some { e with attrs := fun q => if q = p then t else e.attrs q } := by simp [put]
      rw [hu]
      dsimp only
      have c2 : (if p = p then t else e.attrs p) = t ∧ t ≠ f := ⟨by simp, fun h => c.2 h.symm⟩
      rw [ite_eq_left c2, put_put_same]
      apply congrArg some
      apply put_self
      rw [hs]
      cases e with
      | mk kind parent name attrs =>
        simp only [Option.some.injEq, Entry.mk.injEq, true_and]
        funext q
        by_cases hq : q = p
        · subst hq; simpa using c.1
        · simp [hq]
    · rw [ite_eq_right c] at h; cases h

/-- An add that applies is undone by removing what it added, when no entry already names the uid as parent. -/
theorem add_inverse (s s' : Schema) (u : String) (e : Entry)
    (h : applyStep s (.add u e) = some s') (orphans : ¬ HasChild s u) (self : e.parent ≠ some u) :
    applyStep s' (.remove u) = some s := by
  simp only [applyStep] at h ⊢
  by_cases c : s u = none ∧ (∀ p, e.parent = some p → (s p).isSome)
  · rw [ite_eq_left c] at h
    cases h
    have hu : put s u (some e) u = some e := by simp [put]
    rw [hu]
    have nc : ¬ HasChild (put s u (some e)) u := by
      rintro ⟨k, e', hk, hp⟩
      unfold put at hk
      split at hk
      · cases hk; exact self hp
      · exact orphans ⟨k, e', hk, hp⟩
    simp only [nc, ite_false]
    rw [put_put_same]; exact congrArg some (put_self s u none c.1)
  · rw [ite_eq_right c] at h; cases h

/-- A remove that applies is undone by adding back the entry it removed, when that entry's parent is another
element of the schema. -/
theorem remove_inverse (s s' : Schema) (u : String) (e : Entry) (hs : s u = some e)
    (h : applyStep s (.remove u) = some s')
    (parentOk : ∀ p, e.parent = some p → p ≠ u ∧ (s p).isSome) :
    inverse s (.remove u) = some (.add u e) ∧ applyStep s' (.add u e) = some s := by
  refine ⟨by simp [inverse, hs], ?_⟩
  simp only [applyStep, hs] at h
  by_cases c : HasChild s u
  · rw [ite_eq_left c] at h; cases h
  · rw [ite_eq_right c] at h
    cases h
    simp only [applyStep]
    have c2 : put s u none u = none ∧ (∀ p, e.parent = some p → (put s u none p).isSome) := by
      refine ⟨by simp [put], fun p hp => ?_⟩
      have := parentOk p hp
      simp [put, this.1, this.2]
    rw [ite_eq_left c2, put_put_same]
    exact congrArg some (put_self s u (some e) hs)

/-- info: 'Exegra.Revision.replay_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_deterministic

/-- info: 'Exegra.Revision.replay_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replay_append

/-- info: 'Exegra.Revision.rename_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rename_inverse

/-- info: 'Exegra.Revision.change_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms change_inverse

/-- info: 'Exegra.Revision.add_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_inverse

/-- info: 'Exegra.Revision.remove_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms remove_inverse


end Exegra.Revision
