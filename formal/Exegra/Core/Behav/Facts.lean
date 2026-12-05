import Exegra.Core.Behav.Rel

/-! Basic facts of the behaviour calculus: what deciding routes changes and route draws. -/

namespace Exegra.Core.Behav

/-! ### Basic facts -/

/-- **Non-vacuity.** Every system has an initial state (the all-true fault mask, for one). -/
theorem lts_nonVacuous (sys : Sys) : (Sys.lts sys).NonVacuous :=
  ⟨.run (List.replicate sys.faults.length true) (sys.initCfg _), _, List.length_replicate, rfl⟩

/-- **The error state has no successor.** -/
theorem err_deadlocked (sys : Sys) (m : List Bool) (c : Cfg) : (Sys.lts sys).Deadlocked (.err m c) :=
  fun _ _ h => h

/-- A step delivers a ready entry, with draws in the supports. -/
theorem Step.ready {sys : Sys} {m : List Bool} {c : Cfg} {l : Label} {t : State}
    (h : Step sys m c l t) : DrawsOk sys l.draws ∧ Ready sys c l.entry := by
  cases h <;> exact ⟨‹_›, ‹_›⟩

/-- **The fault mask is constant along steps.** -/
theorem mask_const {sys : Sys} {m : List Bool} {c : Cfg} {l : Label} {t : State}
    (h : (Sys.lts sys).step (.run m c) l t) : t.mask = m := by
  have h' : Step sys m c l t := h
  cases h' <;> rfl

/-- Under the empty mask no fault is active, and the initial configuration is the scenario's. -/
theorem initCfg_nil (sys : Sys) : sys.initCfg [] = sys.init := by
  have hf : ∀ l : List (Nat × Fault), l.filter (fun _ => false) = [] := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.filter, ih]
  simp [Sys.initCfg, Sys.active, hf]

/-- A system with no faults has exactly one initial state. -/
theorem init_of_no_faults {sys : Sys} (hf : sys.faults = []) {s : State} (h : (Sys.lts sys).init s) :
    s = .run [] sys.init := by
  obtain ⟨m, hm, rfl⟩ := h
  rw [hf] at hm
  rw [List.length_eq_zero_iff.mp hm, initCfg_nil]

/-- Only an index into the pending list labels a step. -/
theorem deliver_none_of_length_le (sys : Sys) (m : List Bool) (c : Cfg) {k : Nat}
    (h : c.pending.length ≤ k) (wds : List Nat) : deliverAt sys m c k wds = none := by
  simp only [deliverAt_eq, deliverWith, List.getElem?_eq_none h]

/-- A configuration with nothing pending has no successor. -/
theorem deadlocked_of_pending_nil (sys : Sys) (m : List Bool) (c : Cfg) (h : c.pending = []) :
    (Sys.lts sys).Deadlocked (.run m c) := by
  intro l t hst
  have hr := (Step.ready (show Step sys m c l t from hst)).2.1
  rw [h] at hr
  cases hr

theorem idxOf?_facts : ∀ {l : List Entry} {e : Entry} {k : Nat}, l.idxOf? e = some k →
    l[k]? = some e ∧ l.eraseIdx k = l.erase e
  | [], e, k, h => by simp [List.idxOf?] at h
  | x :: xs, e, k, h => by
    by_cases hx : x = e
    · subst hx
      simp only [List.idxOf?_cons, beq_self_eq_true, if_true, Option.some.injEq] at h
      subst h
      simp [List.erase_cons]
    · have hb : (x == e) = false := by simpa using hx
      simp only [List.idxOf?_cons, hb, Bool.false_eq_true, if_false] at h
      cases hr : xs.idxOf? e with
      | none => rw [hr] at h; cases h
      | some j =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := idxOf?_facts hr
        refine ⟨by simpa using h1, ?_⟩
        simp [List.erase_cons, hb, h2]

theorem Cfg.pop_eq_popE {c : Cfg} {e : Entry} {k : Nat} (h : c.pending.idxOf? e = some k) :
    c.pop k e = c.popE e := by
  simp only [Cfg.pop, Cfg.popE, (idxOf?_facts h).2]

/-! ### What deciding routes changes -/

/-- The control state and variables of a machine (what a route decision leaves as it is). -/
def MState.core (x : MState) : Nat × List Val := (x.ctrl, x.vars)

/-- `c1` is `c` with only machines made live (keeping their control states and variables) and
counters changed: what a route decision does. -/
def Cfg.Frame (c c1 : Cfg) : Prop :=
  c1 = { c with machines := c1.machines, counters := c1.counters } ∧
    c1.machines.map MState.core = c.machines.map MState.core

theorem Cfg.Frame.refl (c : Cfg) : c.Frame c := ⟨rfl, rfl⟩

theorem Cfg.Frame.trans {c c1 c2 : Cfg} (h1 : c.Frame c1) (h2 : c1.Frame c2) : c.Frame c2 := by
  refine ⟨?_, h2.2.trans h1.2⟩
  rw [h2.1, h1.1]

theorem Cfg.Frame.pending {c c1 : Cfg} (h : c.Frame c1) : c1.pending = c.pending := by
  rw [h.1]
theorem Cfg.Frame.time {c c1 : Cfg} (h : c.Frame c1) : c1.time = c.time := by
  rw [h.1]
theorem Cfg.Frame.attempts {c c1 : Cfg} (h : c.Frame c1) : c1.attempts = c.attempts := by
  rw [h.1]
theorem Cfg.Frame.attCap {c c1 : Cfg} (h : c.Frame c1) : c1.attCap = c.attCap := by
  rw [h.1]
theorem Cfg.Frame.world {c c1 : Cfg} (h : c.Frame c1) : c1.world = c.world := by
  rw [h.1]
theorem Cfg.Frame.length {c c1 : Cfg} (h : c.Frame c1) : c1.machines.length = c.machines.length := by
  have := congrArg List.length h.2
  simpa using this

theorem routeDet_core {i : Nat} {r : Route} {e : Entry} {w : World} {st st' : RSt'} {p : Option Nat}
    (h : routeDet i r e w st = .ok (st', p)) : st'.1.map MState.core = st.1.map MState.core := by
  obtain ⟨ms, cs⟩ := st
  unfold routeDet at h
  dsimp only at h
  cases hb : r.by_ with
  | keyed f =>
    rw [hb] at h; dsimp only at h
    cases hv : lookupField f e.payload with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h; dsimp only at h
      cases hq : List.find? (fun m => (ms[m]?.bind fun x => x.key) == some v) (instsOf ms r.group) with
      | some m => rw [hq] at h; cases h; rfl
      | none =>
        rw [hq] at h; dsimp only at h
        -- `split`: a match written here would be a new matcher, not the one of `routeDet`.
        split at h
        · cases h
        · rename_i m x hx
          cases h
          obtain ⟨w', _, hx'⟩ := List.exists_of_findSome?_eq_some hx
          have hget : ms[m]? = some x := by
            cases hq : ms[w']? with
            | none => rw [hq] at hx'; cases hx'
            | some y =>
              rw [hq] at hx'; dsimp only at hx'
              split at hx'
              · cases hx'
              · simp only [Option.some.injEq, Prod.mk.injEq] at hx'
                obtain ⟨rfl, rfl⟩ := hx'; exact hq
          obtain ⟨hlt, hx2⟩ := List.getElem?_eq_some_iff.mp hget
          apply List.ext_getElem
          · simp
          · intro j h1 h2
            simp only [List.getElem_map, List.getElem_set]
            split
            · rename_i hj; subst hj; simp [MState.core, hx2]
            · rfl
  | key f hh =>
    rw [hb] at h; dsimp only at h
    cases hv : lookupField f e.payload with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; cases h; rfl
  | roundRobin =>
    rw [hb] at h; dsimp only at h
    split at h
    · cases h; rfl
    · cases h; rfl
  | leastBusy res => rw [hb] at h; cases h; rfl
  | random => rw [hb] at h; cases h; rfl

theorem routeOne_core {i : Nat} {r : Route} {e : Entry} {w : World} {st st' : RSt'} {ds ds' : List Nat}
    {p : Option Nat} (h : routeOne i r e w st ds = some (.ok (st', p, ds'))) :
    st'.1.map MState.core = st.1.map MState.core := by
  unfold routeOne at h
  split at h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · cases hd : routeDet i r e w st with
    | error err => rw [hd] at h; cases h
    | ok x =>
      rw [hd] at h
      simp only [Except.map, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact routeDet_core hd

theorem routesFrom_core {e : Entry} {w : World} : ∀ {rs : List (Nat × Route)} {st st' : RSt'}
    {acc acc' : List (List Nat × Nat)} {ds ds' : List Nat},
    routesFrom e w rs st acc ds = some (.ok (st', acc', ds')) → st'.1.map MState.core = st.1.map MState.core
  | [], st, st', acc, acc', ds, ds', h => by
    simp only [routesFrom, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h; rfl
  | (i, r) :: rest, st, st', acc, acc', ds, ds', h => by
    simp only [routesFrom] at h
    split at h
    · cases h
    · cases h
    · rename_i st1 p d1 h1
      exact (routesFrom_core h).trans (routeOne_core h1)

/-- **Deciding routes changes only liveness, keys and counters**, and gives the entry its routes. -/
theorem routeOf_frame {sys : Sys} {c c1 : Cfg} {e e1 : Entry} {ds ds' : List Nat}
    (h : routeOf sys c e ds = some (.ok (c1, e1, ds'))) : c.Frame c1 ∧ e1 = { e with routes := e1.routes } := by
  unfold routeOf at h
  split at h
  · split at h
    · cases h
    · cases h
    · rename_i st rs rest h2
      simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨rfl, routesFrom_core h2⟩, rfl⟩
  · simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Cfg.Frame.refl _, rfl⟩

/-- Deciding routes reads only the machines, counters and world: from configurations that agree on
these, it decides the same, changing nothing else. -/
theorem routeOf_congr {sys : Sys} {c c' : Cfg} (e : Entry) (ds : List Nat) (hm : c.machines = c'.machines)
    (hc : c.counters = c'.counters) (hw : c.world = c'.world) :
    (routeOf sys c e ds = none ↔ routeOf sys c' e ds = none) ∧
    (∀ x, routeOf sys c e ds = some (.error x) ↔ routeOf sys c' e ds = some (.error x)) ∧
    (∀ c1 e1 r, routeOf sys c e ds = some (.ok (c1, e1, r)) →
      ∃ c1', routeOf sys c' e ds = some (.ok (c1', e1, r)) ∧
        c1' = { c' with machines := c1.machines, counters := c1.counters } ∧
        c1 = { c with machines := c1.machines, counters := c1.counters }) := by
  have hrf : routesFrom e c.world (sys.routesOf e.event) (c.machines, c.counters) [] ds =
      routesFrom e c'.world (sys.routesOf e.event) (c'.machines, c'.counters) [] ds := by rw [hm, hc, hw]
  unfold routeOf
  rw [hrf]
  split
  · cases routesFrom e c'.world (sys.routesOf e.event) (c'.machines, c'.counters) [] ds with
    | none => simp
    | some r =>
      cases r with
      | error x => simp
      | ok x =>
        obtain ⟨st, rs, rest⟩ := x
        refine ⟨by simp, by simp, ?_⟩
        intro c1 e1 r h
        simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, rfl, rfl, rfl⟩
  · refine ⟨by simp, by simp, ?_⟩
    intro c1 e1 r h
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, rfl, ?_, rfl⟩
    rw [hm, hc]
/-! ### Route draws fit their program -/

/-- The draws a route decision left. -/
def RRes.rest : Except (Err × List Nat) (RSt' × List (List Nat × Nat) × List Nat) → List Nat
  | .ok (_, _, r) => r
  | .error (_, r) => r

theorem drawsFit_cons {d : Nat} {ds : List Nat} {h : (Nat × Nat × Nat) × Dist}
    {hs : List ((Nat × Nat × Nat) × Dist)} : DrawsFit (d :: ds) (h :: hs) ↔ d ∈ h.2.drawSupport ∧ DrawsFit ds hs := by
  simp only [DrawsFit, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons,
    forall_eq_or_imp]
  constructor
  · rintro ⟨hl, h1, h2⟩; exact ⟨h1, hl, h2⟩
  · rintro ⟨h1, hl, h2⟩; exact ⟨hl, h1, h2⟩

theorem mem_drawSupport_range {d n : Nat} (hn : 0 < n) : d ∈ (Dist.choice (List.range n)).drawSupport ↔ d < n := by
  have : (Dist.choice (List.range n)).drawSupport = List.range n := by
    unfold Dist.drawSupport Dist.support
    cases n with
    | zero => omega
    | succ k => simp [List.range_succ]
  rw [this, List.mem_range]

theorem routeDraws_pos {r : Route} {st : RSt'} (h : routeDraws r st = true) : 0 < (instsOf st.1 r.group).length := by
  unfold routeDraws at h
  split at h
  · cases hq : instsOf st.1 r.group with
    | nil => rw [hq] at h; cases h
    | cons _ _ => simp
  · cases h

/-- **Route draws fit their program**: a decision that used up its draws took one per hole, each a
position of an instance. -/
theorem routesFrom_fit {e : Entry} {w : World} : ∀ {rs : List (Nat × Route)} {st : RSt'}
    {acc : List (List Nat × Nat)} {ds : List Nat} {x}, routesFrom e w rs st acc ds = some x → RRes.rest x = [] →
      DrawsFit ds (routeHolesFrom e w rs st)
  | [], st, acc, ds, x, h, hr => by
    simp only [routesFrom, Option.some.injEq] at h
    subst h
    simp only [RRes.rest] at hr
    subst hr
    exact ⟨rfl, by simp⟩
  | (i, r) :: rest, st, acc, ds, x, h, hr => by
    simp only [routesFrom] at h
    unfold routeHolesFrom
    unfold routeOne at h
    by_cases hd : routeDraws r st = true
    · simp only [hd, if_true] at h ⊢
      cases ds with
      | nil => simp at h
      | cons d ds =>
        simp only [] at h
        by_cases hlt : d < (instsOf st.1 r.group).length
        · simp only [hlt, if_true] at h
          exact drawsFit_cons.mpr ⟨(mem_drawSupport_range (routeDraws_pos hd)).mpr hlt, routesFrom_fit h hr⟩
        · simp [hlt] at h
    · simp only [hd, Bool.false_eq_true, if_false] at h ⊢
      cases hq : routeDet i r e w st with
      | error err =>
        rw [hq] at h
        simp only [Except.map, Option.some.injEq] at h
        subst h
        simp only [RRes.rest] at hr
        subst hr
        exact ⟨rfl, by simp⟩
      | ok y =>
        rw [hq] at h
        simp only [Except.map] at h
        exact routesFrom_fit h hr

/-- **Route draws that fit their program decide**: the decision does not lack a draw and uses them
all. -/
theorem routesFrom_some {e : Entry} {w : World} : ∀ {rs : List (Nat × Route)} {st : RSt'}
    {acc : List (List Nat × Nat)} {ds : List Nat}, DrawsFit ds (routeHolesFrom e w rs st) →
      ∃ x, routesFrom e w rs st acc ds = some x ∧ RRes.rest x = []
  | [], st, acc, ds, h => by
    have : ds = [] := List.length_eq_zero_iff.mp (by simpa [routeHolesFrom] using h.1)
    subst this
    exact ⟨_, rfl, rfl⟩
  | (i, r) :: rest, st, acc, ds, h => by
    simp only [routesFrom]
    unfold routeHolesFrom at h
    unfold routeOne
    by_cases hd : routeDraws r st = true
    · simp only [hd, if_true] at h ⊢
      cases ds with
      | nil => exact absurd h.1 (by simp)
      | cons d ds =>
        obtain ⟨h1, h2⟩ := drawsFit_cons.mp h
        have hlt := (mem_drawSupport_range (routeDraws_pos hd)).mp h1
        simp only [hlt, if_true]
        exact routesFrom_some h2
    · simp only [hd, Bool.false_eq_true, if_false] at h ⊢
      cases hq : routeDet i r e w st with
      | error err =>
        rw [hq] at h
        have : ds = [] := List.length_eq_zero_iff.mp (by simpa using h.1)
        subst this
        exact ⟨_, rfl, rfl⟩
      | ok y =>
        rw [hq] at h
        simp only [Except.map]
        exact routesFrom_some h

/-- A route decision from a configuration takes exactly the route draws: every decision that is
not `none` and used its draws fits the program, and draws that fit it decide. -/
theorem routeOf_fit {sys : Sys} {c : Cfg} {e : Entry} {ds : List Nat} :
    ((∀ c1 e1, routeOf sys c e ds = some (.ok (c1, e1, [])) → DrawsFit ds (routeHoles sys c e)) ∧
     (∀ err, routeOf sys c e ds = some (.error (err, [])) → DrawsFit ds (routeHoles sys c e))) ∧
    (DrawsFit ds (routeHoles sys c e) →
      (∃ c1 e1, routeOf sys c e ds = some (.ok (c1, e1, []))) ∨ ∃ err, routeOf sys c e ds = some (.error (err, []))) := by
  unfold routeOf routeHoles
  by_cases ht : sys.toRoute e = true
  · simp only [ht, if_true]
    refine ⟨⟨fun c1 e1 h => ?_, fun err h => ?_⟩, fun hf => ?_⟩
    · split at h
      · cases h
      · cases h
      · rename_i st rs rest h2
        simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
        exact routesFrom_fit h2 h.2.2
    · split at h
      · cases h
      · rename_i y h2
        simp only [Option.some.injEq, Except.error.injEq] at h
        subst h
        exact routesFrom_fit h2 rfl
      · cases h
    · obtain ⟨x, hx, hr⟩ := routesFrom_some (acc := []) hf
      rw [hx]
      cases x with
      | ok y => obtain ⟨st, rs, rest⟩ := y; simp only [RRes.rest] at hr; subst hr; exact Or.inl ⟨_, _, rfl⟩
      | error y => obtain ⟨err, rest⟩ := y; simp only [RRes.rest] at hr; subst hr; exact Or.inr ⟨_, rfl⟩
  · simp only [ht, Bool.false_eq_true, if_false]
    refine ⟨⟨fun c1 e1 h => ?_, fun err h => ?_⟩, fun hf => ?_⟩
    · simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h; exact ⟨rfl, by simp⟩
    · cases h
    · have : ds = [] := List.length_eq_zero_iff.mp hf.1
      subst this
      exact Or.inl ⟨_, _, rfl⟩

/-- A system without routes decides none. -/
theorem routeOf_nil {sys : Sys} (h : sys.routes = []) (c : Cfg) (e : Entry) (ds : List Nat) :
    routeOf sys c e ds = some (.ok (c, e, ds)) := by
  have : sys.toRoute e = false := by
    simp [Sys.toRoute, Sys.routesOf, h]
  simp [routeOf, this]

/-- An entry with a target is not routed. -/
theorem routeOf_target {sys : Sys} {c : Cfg} {e : Entry} {ds : List Nat} (h : e.target.isSome) :
    routeOf sys c e ds = some (.ok (c, e, ds)) := by
  have : sys.toRoute e = false := by
    cases ht : e.target with
    | none => rw [ht] at h; cases h
    | some _ => simp [Sys.toRoute, ht]
  simp [routeOf, this]

/-- An entry whose routes are decided is not routed again. -/
theorem routeOf_routed {sys : Sys} {c : Cfg} {e : Entry} {ds : List Nat} (h : e.routes.isSome) :
    routeOf sys c e ds = some (.ok (c, e, ds)) := by
  have : sys.toRoute e = false := by
    cases ht : e.routes with
    | none => rw [ht] at h; cases h
    | some _ => simp [Sys.toRoute, ht]
  simp [routeOf, this]

theorem routeOf_nil_eq {sys : Sys} (h : sys.routes = []) {c c1 : Cfg} {e e1 : Entry} {ds r : List Nat}
    (hro : routeOf sys c e ds = some (.ok (c1, e1, r))) : c = c1 ∧ e = e1 ∧ ds = r := by
  rw [routeOf_nil h] at hro
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hro
  exact hro

/-- A system without routes takes no route draws. -/
theorem nR_nil {sys : Sys} (h : sys.routes = []) (c : Cfg) (e : Entry) : sys.nR c e = 0 := by
  have : sys.toRoute e = false := by simp [Sys.toRoute, Sys.routesOf, h]
  simp [Sys.nR, routeHoles, this]

theorem routeOf_nil' {sys : Sys} (h : sys.routes = []) (c : Cfg) (e : Entry) (ds : List Nat) :
    routeOf sys c e (ds.take (sys.nR c e)) = some (.ok (c, e, [])) := by
  rw [nR_nil h, List.take_zero]; exact routeOf_nil h c e []

@[simp] theorem resolve_routes (sys : Sys) (ds : List Nat) : (sys.resolve ds).routes = sys.routes := rfl

theorem routeOf_resolve (sys : Sys) (ds : List Nat) : routeOf (sys.resolve ds) = routeOf sys := rfl

theorem nR_resolve (sys : Sys) (ds : List Nat) : (sys.resolve ds).nR = sys.nR := rfl

/-- The route draws read only the machines, counters and world. -/
theorem routeHoles_congr {sys : Sys} {c c' : Cfg} {e : Entry} (hm : c.machines = c'.machines)
    (hc : c.counters = c'.counters) (hw : c.world = c'.world) : routeHoles sys c e = routeHoles sys c' e := by
  simp only [routeHoles, hm, hc, hw]

theorem routeHoles_resolve (sys : Sys) (ds : List Nat) : routeHoles (sys.resolve ds) = routeHoles sys := rfl

/-- Popping the delivered entry after deciding its routes. -/
theorem Frame.pop_eq_popE {c c1 : Cfg} {e e1 : Entry} {k : Nat} (hf : c.Frame c1)
    (he : e1 = { e with routes := e1.routes }) (hk : c.pending.idxOf? e = some k) :
    c1.pop k e1 = c1.popE e := by
  have h2 := (idxOf?_facts hk).2
  rw [he]
  simp only [Cfg.pop, Cfg.popE, hf.pending, h2, Cfg.bumpAttempts, Cfg.attemptsOf]

theorem popP_eq_popEP {c1 : Cfg} {e e1 : Entry} {k : Nat} (h : c1.pop k e1 = c1.popE e)
    (act : List (Nat × Fault)) (n : Nat) : c1.popP act n k e1 = c1.popEP act n e e1 := by
  unfold Cfg.popP Cfg.popEP; rw [h]

/-- A ready entry is at some index. -/
theorem Ready.idx {sys : Sys} {c : Cfg} {e : Entry} (h : Ready sys c e) :
    ∃ k, c.pending.idxOf? e = some k := by
  cases hk : c.pending.idxOf? e with
  | some k => exact ⟨k, rfl⟩
  | none => exact absurd h.1 (List.idxOf?_eq_none_iff.mp hk)

theorem ready_iff {sys : Sys} {c : Cfg} {e : Entry} :
    (c.pending.all (fun x => decide (e.time ≤ x.time)) && sys.stopAt.all (fun s => decide (e.time ≤ s))) = true ↔
      (∀ x ∈ c.pending, e.time ≤ x.time) ∧ ∀ s ∈ sys.stopAt, e.time ≤ s := by
  cases hs : sys.stopAt <;> simp [List.all_eq_true]


/-- **The executable delivery is proved against the relation**: a label delivers to `t` exactly
when it is a step of `Step`. -/
theorem deliver_eq_step {sys : Sys} {mask : List Bool} {c : Cfg} {l : Label} {t : State} :
    (deliver sys mask c l).map (outcome mask c) = some t ↔ Step sys mask c l t := by
  constructor
  · intro h
    unfold deliver at h
    split at h
    · rename_i hd
      split at h
      · cases h
      · rename_i k hk
        obtain ⟨hget, _⟩ := idxOf?_facts hk
        rw [deliverAt_eq] at h; unfold deliverWith at h
        rw [hget] at h
        simp only [] at h
        split at h
        · rename_i hc
          rw [ready_iff] at hc
          have hready : Ready sys c l.entry := ⟨List.mem_of_getElem? hget, hc⟩
          split at h
          · rename_i hkind
            rw [routeOf_resolve, nR_resolve] at h
            split at h
            · cases h
            · rename_i err rest hro
              split at h
              · rename_i hr0
                obtain ⟨rfl, hw0⟩ := hr0
                simp only [Option.map_some, Option.some.injEq] at h
                subst h
                exact Step.routeErr hd hready hkind hro hw0
              · cases h
            · rename_i c1 e1 wr hro
              split at h
              rotate_left
              · cases h
              rename_i hr0
              subst hr0
              obtain ⟨hfr, he1⟩ := routeOf_frame hro
              have hpop := Frame.pop_eq_popE hfr he1 hk
              have hpopP := popP_eq_popEP hpop
              unfold deliverEvent at h
              simp only [hpopP, hpop, resolve_active, resolve_sig] at h
              split at h
              · rename_i hdr
                split at h
                · rename_i hw0
                  simp only [Option.map_some, Option.some.injEq] at h
                  subst h
                  exact Step.drop hd hready hkind hro hw0 hdr
                · cases h
              · rename_i hdr
                split at h
                · rename_i i f hf
                  split at h
                  · rename_i hw0
                    simp only [Option.map_some, Option.some.injEq] at h
                    split at h
                    · rename_i err hl
                      subst h
                      exact Step.delayTimeErr hd hready hkind hro hw0 hdr hf hl
                    · rename_i cp hl
                      subst h
                      exact Step.delay hd hready hkind hro hw0 hdr hf hl
                  · cases h
                · rename_i hnone
                  split at h
                  · rename_i err hw
                    split at h
                    · rename_i hw0
                      simp only [Option.map_some, Option.some.injEq] at h
                      subst h
                      exact Step.deliverErr hd hready hkind hro hdr hnone (Fails.winners hw0 hw)
                    · cases h
                  · rename_i ws hw
                    split at h
                    · rename_i err hp
                      split at h
                      · rename_i hw0
                        simp only [Option.map_some, Option.some.injEq] at h
                        subst h
                        exact Step.deliverErr hd hready hkind hro hdr hnone (Fails.phase2 hw0 hw hp)
                      · cases h
                    · rename_i ms bs hp
                      unfold settleFill at h
                      split at h
                      · rename_i hfit
                        simp only [Option.map_some, Option.some.injEq] at h
                        unfold duplicate at h
                        split at h
                        · rename_i err hfill
                          simp only [outcome] at h
                          subst h
                          exact Step.deliverErr hd hready hkind hro hdr hnone (Fails.settle hw hp rfl hfit hfill)
                        · rename_i c2 hfill
                          split at h
                          · rename_i hdup
                            simp only [outcome] at h
                            subst h
                            exact Step.deliverOk hd hready hkind hro hdr hnone hw hp rfl hfit hfill (Dup.none hdup)
                          · rename_i i f hdup
                            split at h
                            · rename_i err hl
                              simp only [outcome] at h
                              subst h
                              exact Step.deliverErr hd hready hkind hro hdr hnone (Fails.dup hw hp rfl hfit hfill hdup hl)
                            · rename_i cp hl
                              simp only [outcome] at h
                              subst h
                              exact Step.deliverOk hd hready hkind hro hdr hnone hw hp rfl hfit hfill (Dup.some hdup hl)
                      · cases h
          · rename_i hne
            unfold worldFill at h
            split at h
            · rename_i hfit
              simp only [Option.map_some, Option.some.injEq] at h
              unfold outcome at h
              split at h
              · rename_i c2 hfill
                subst h
                exact Step.worldOk hd hready hne rfl hfit hfill
              · rename_i err hfill
                subst h
                exact Step.worldErr hd hready hne rfl hfit hfill
            · cases h
        · cases h
    · cases h
  · intro h
    obtain ⟨hd, hready⟩ := Step.ready h
    obtain ⟨k, hk⟩ := hready.idx
    obtain ⟨hget, _⟩ := idxOf?_facts hk
    have hc := (ready_iff (sys := sys) (c := c) (e := l.entry)).mpr hready.2
    unfold deliver
    rw [if_pos hd]
    simp only [hk]
    rw [deliverAt_eq]; unfold deliverWith
    rw [hget]
    simp only [resolve_active, resolve_stopAt, hc, if_true]
    cases h with
    | drop _ _ hkind hro hw0 hdr =>
      have hpop := Frame.pop_eq_popE (routeOf_frame hro).1 (routeOf_frame hro).2 hk
      have hpopP := popP_eq_popEP hpop
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, if_true]; unfold deliverEvent; simp only [hpopP, hpop, resolve_active, resolve_sig]
      unfold dropHit at hdr; rw [if_pos hdr, if_pos hw0]; rfl
    | delay _ _ hkind hro hw0 hdr hf hl =>
      have hpop := Frame.pop_eq_popE (routeOf_frame hro).1 (routeOf_frame hro).2 hk
      have hpopP := popP_eq_popEP hpop
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, if_true]; unfold deliverEvent; simp only [hpopP, hpop, resolve_active, resolve_sig]
      unfold dropHit at hdr; rw [if_neg hdr]; unfold delayFault at hf; rw [hf]; simp only [hw0, hl]; rfl
    | delayTimeErr _ _ hkind hro hw0 hdr hf hl =>
      have hpop := Frame.pop_eq_popE (routeOf_frame hro).1 (routeOf_frame hro).2 hk
      have hpopP := popP_eq_popEP hpop
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, if_true]; unfold deliverEvent; simp only [hpopP, hpop, resolve_active, resolve_sig]
      unfold dropHit at hdr; rw [if_neg hdr]; unfold delayFault at hf; rw [hf]; simp only [hw0, hl]; rfl
    | deliverOk _ _ hkind hro hdr hnone hw hp hs hfit hfill hdup =>
      have hpop := Frame.pop_eq_popE (routeOf_frame hro).1 (routeOf_frame hro).2 hk
      have hpopP := popP_eq_popEP hpop
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, if_true]; unfold deliverEvent; simp only [hpopP, hpop, resolve_active, resolve_sig]
      unfold dropHit at hdr; rw [if_neg hdr]; unfold delayFault at hnone; rw [hnone]; simp only [hw, hp]
      unfold settleFill
      simp only [settle_resolve, settleOut_resolve, resolve_sig, hs]
      rw [if_pos hfit]
      simp only [hfill, Option.map_some]
      cases hdup with
      | none h0 => unfold dupFault at h0; simp only [duplicate, h0]; rfl
      | some h0 hl => unfold dupFault at h0; simp only [duplicate, h0, hl]; rfl
    | deliverErr _ _ hkind hro hdr hnone hfail =>
      have hpop := Frame.pop_eq_popE (routeOf_frame hro).1 (routeOf_frame hro).2 hk
      have hpopP := popP_eq_popEP hpop
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, if_true]; unfold deliverEvent; simp only [hpopP, hpop, resolve_active, resolve_sig]
      unfold dropHit at hdr; rw [if_neg hdr]; unfold delayFault at hnone; rw [hnone]
      have hm : ∀ (x : Cfg) (a : List (Nat × Fault)) (n : Nat) (e' : Entry), (x.popEP a n l.entry e').machines = x.machines := fun _ _ _ _ => rfl
      cases hfail with
      | winners hw0 hw => simp only [hw, hw0]; rfl
      | phase2 hw0 hw hp =>
        rw [hm] at hp
        simp only [hw, hp, hw0]; rfl
      | settle hw hp hs hfit hfill =>
        rw [hm] at hp
        simp only [settle_resolve, settleOut_resolve, resolve_sig] at hs hfill
        simp only [hw, hp]
        unfold settleFill
        simp only [settle_resolve, settleOut_resolve, resolve_sig, hs]
        rw [if_pos hfit]
        simp only [hfill, Option.map_some, duplicate]; rfl
      | dup hw hp hs hfit hfill h0 hl =>
        rw [hm] at hp
        simp only [settle_resolve, settleOut_resolve, resolve_sig] at hs hfill
        simp only [hw, hp]
        unfold settleFill
        simp only [settle_resolve, settleOut_resolve, resolve_sig, hs]
        rw [if_pos hfit]
        unfold dupFault at h0
        simp only [hfill, Option.map_some, duplicate, h0, hl]; rfl
    | routeErr _ _ hkind hro hw0 =>
      rw [hkind]; simp only [routeOf_resolve, nR_resolve, hro, hw0, and_self, if_true]; rfl
    | worldOk _ _ hne hs hfit hfill =>
      split
      · rename_i heq; exact absurd heq hne
      · unfold worldFill
        simp only [worldStep_resolve, hs]
        rw [if_pos hfit]
        simp only [hfill, Option.map_some]; rfl
    | worldErr _ _ hne hs hfit hfill =>
      split
      · rename_i heq; exact absurd heq hne
      · unfold worldFill
        simp only [worldStep_resolve, hs]
        rw [if_pos hfit]
        simp only [hfill, Option.map_some]; rfl
/-- A step is a successful lookup in the executable delivery of the resolved system, at the index
of the entry. -/
theorem step_deliverAt {sys : Sys} {m : List Bool} {c : Cfg} {l : Label} {t : State}
    (h : Step sys m c l t) :
    ∃ k, (deliverAt (sys.resolve l.draws) m c k l.wdraws).map (outcome m c) = some t := by
  have h1 := (deliver_eq_step (sys := sys) (mask := m) (c := c) (l := l) (t := t)).mpr h
  unfold deliver at h1
  rw [if_pos (Step.ready h).1] at h1
  obtain ⟨k, hk⟩ := (Step.ready h).2.idx
  exact ⟨k, by simpa [hk] using h1⟩

/-- Inserting an entry into the queue only reorders: the result is a permutation of `e :: q`. -/
theorem insertByTime_perm (q : List Entry) (e : Entry) : (insertByTime q e).Perm (e :: q) := by
  induction q with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [insertByTime]
    split
    · exact List.Perm.refl _
    · exact ((ih.cons x).trans (List.Perm.swap e x xs))

end Exegra.Core.Behav
