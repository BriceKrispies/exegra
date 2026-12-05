import Exegra.V2.Encode

/-!
# The measured outputs, folded as a run goes

The measured outputs of a run are a function of its whole trace (`Encode.metrics`). A run whose
output is metrics only need not keep the trace: `MAcc` folds what the measured outputs read of each
step as the step is taken, and keeps no configuration but the latest. `metrics_fold` proves that
the fold gives exactly the measured outputs of the trace, for every input, initial configuration and
list of steps (claim `streamed-metrics-equal-trace-metrics`).

What the fold keeps grows with the run's requests and resource records, not with its configurations:

* each request class's lifecycle (`lifecycle` is a fold of `lifeStep` already);
* the firings of each transition in each window and bucket, counted (`Encode.Counter`), so that
  what they keep does not grow with the steps or the firings of a step;
* each step's resource records (the waiting times read them, and exact quantiles need every sample);
* each resource's signals over each window, integrated segment by segment (`SigCell`): the time and
  signals of the latest configuration, and the sums so far.
-/

namespace Exegra.V2.Stream

open Exegra.Res (ResourceDecl)

/-- A resource's signals over one window, integrated up to the latest step: that step's time and
signals `(held, waiting, capacity)`, and the sums so far. -/
structure SigCell where
  t : Nat
  sig : Nat × Nat × Nat
  acc : ResSignals
  deriving Inhabited

def SigCell.init (d : ResourceDecl) (initial : Conf) : SigCell := ⟨0, signalsAt d initial, {}⟩

/-- Add the segment from the latest point to the step's time; the step becomes the latest point. -/
def SigCell.push (d : ResourceDecl) (w h : Nat) (c : SigCell) (st : Step2) : SigCell :=
  ⟨st.time, signalsAt d st.config, addSeg w h c.t st.time c.sig c.acc⟩

/-- The last segment: the latest point's values hold to the horizon. -/
def SigCell.finish (w h : Nat) (c : SigCell) : ResSignals := addSeg w h c.t (max c.t h) c.sig c.acc

/-- Integrating the signals point by point is folding the cell step by step. -/
theorem integrate_fold (d : ResourceDecl) (w h : Nat) :
    ∀ (L : List Step2) (t : Nat) (c : Conf) (acc : ResSignals),
      integrate d w h ((t, c) :: L.map fun st => (st.time, st.config)) acc =
        SigCell.finish w h (L.foldl (SigCell.push d w h) ⟨t, signalsAt d c, acc⟩)
  | [], t, c, acc => by simp [integrate, addSegment, SigCell.finish]
  | st :: L, t, c, acc => by
    simp only [List.map_cons, List.foldl_cons]
    rw [integrate, integrate_fold d w h L st.time st.config]
    rfl

/-- The fold of the measured outputs. -/
structure MAcc where
  /-- The steps taken. -/
  n : Nat := 0
  classes : List (ReqClassIn × ClassAcc)
  /-- The firings of each transition in the main window. -/
  tmain : Encode.Counter
  /-- The firings of each transition in each bucket of the series. -/
  tseries : List ((Nat × Nat) × Encode.Counter)
  /-- Each step's resource records, newest first. -/
  recs : List (List ResRecord) := []
  /-- Each resource's signals over the main window. -/
  main : List (ResourceDecl × SigCell)
  /-- Each resource's signals and the firings of each transition over each extra window, in
  `metrics.windows` order. -/
  wins : List ((Nat × Nat) × (List (ResourceDecl × SigCell) × Encode.Counter))

/-- The main window `[warmup, horizon)`. -/
def mainWindow (i : Input) : Nat × Nat := (i.scenario.warmup.getD 0, i.scenario.horizon.getD 0)

def MAcc.init (i : Input) (initial : Conf) : MAcc :=
  { classes := i.requests.map fun c => (c, {}),
    tmain := Encode.Counter.init i,
    tseries := (Encode.buckets i).map fun b => (b, Encode.Counter.init i),
    main := i.resources.map fun d => (d, SigCell.init d initial),
    wins := i.windows.map fun win => (win, (i.resources.map fun d => (d, SigCell.init d initial), Encode.Counter.init i)) }

/-- Fold one step. -/
def MAcc.push (i : Input) (m : MAcc) (st : Step2) : MAcc :=
  { n := m.n + 1,
    classes := m.classes.map fun p => (p.1, lifeStep i p.1 p.2 st),
    tmain := Encode.Counter.push (mainWindow i).1 (mainWindow i).2 m.tmain (Encode.firings st),
    tseries := m.tseries.map fun q => (q.1, Encode.Counter.push q.1.1 q.1.2 q.2 (Encode.firings st)),
    recs := st.resources :: m.recs,
    main := m.main.map fun p => (p.1, p.2.push p.1 (mainWindow i).1 (mainWindow i).2 st),
    wins := m.wins.map fun q => (q.1, (q.2.1.map fun p => (p.1, p.2.push p.1 q.1.1 q.1.2 st),
                                       Encode.Counter.push q.1.1 q.1.2 q.2.2 (Encode.firings st))) }

/-- The measured outputs of the fold. -/
def metricsOf (i : Input) (m : MAcc) : Value :=
  Encode.metricsWith i m.classes m.tmain.value (m.tseries.map fun q => (q.1, q.2.value)) m.recs.reverse.flatten
    (m.main.map fun p => (p.1, p.2.finish (mainWindow i).1 (mainWindow i).2))
    (m.wins.map fun q => (q.1, q.2.1.map (fun p => (p.1, p.2.finish q.1.1 q.1.2)), q.2.2.value))

/-! ## The fold is the trace's measured outputs -/

/-- Folding a map over pairs is mapping the fold of each pair's second part. -/
theorem foldl_map_pairs {α β X : Type} (F : α → β → X → β) :
    ∀ (L : List X) (xs : List (α × β)),
      L.foldl (fun xs x => xs.map fun p => (p.1, F p.1 p.2 x)) xs = xs.map fun p => (p.1, L.foldl (F p.1) p.2)
  | [], xs => by simp
  | x :: L, xs => by
    simp only [List.foldl_cons]
    rw [foldl_map_pairs F L]
    simp [List.map_map, Function.comp_def]

/-- Folding a pair part by part is the pair of the folds. -/
theorem foldl_pair {α β X : Type} (f : α → X → α) (g : β → X → β) :
    ∀ (L : List X) (a : α) (b : β), L.foldl (fun p x => (f p.1 x, g p.2 x)) (a, b) = (L.foldl f a, L.foldl g b)
  | [], _, _ => rfl
  | x :: L, a, b => by simp only [List.foldl_cons]; exact foldl_pair f g L _ _

theorem push_n (i : Input) : ∀ (L : List Step2) (m : MAcc), (L.foldl (MAcc.push i) m).n = m.n + L.length
  | [], m => by simp
  | st :: L, m => by simp only [List.foldl_cons, push_n i L]; simp [MAcc.push]; omega

theorem push_classes (i : Input) (L : List Step2) (m : MAcc) :
    (L.foldl (MAcc.push i) m).classes = L.foldl (fun xs st => xs.map fun p => (p.1, lifeStep i p.1 p.2 st)) m.classes :=
  (List.foldl_hom (f := MAcc.classes) (fun _ _ => rfl)).symm

theorem push_tmain (i : Input) (L : List Step2) (m : MAcc) :
    (L.foldl (MAcc.push i) m).tmain =
      (L.map Encode.firings).foldl (Encode.Counter.push (mainWindow i).1 (mainWindow i).2) m.tmain := by
  rw [List.foldl_map]
  exact (List.foldl_hom (f := MAcc.tmain) (fun _ _ => rfl)).symm

theorem push_tseries (i : Input) (L : List Step2) (m : MAcc) :
    (L.foldl (MAcc.push i) m).tseries =
      L.foldl (fun xs st => xs.map fun q => (q.1, Encode.Counter.push q.1.1 q.1.2 q.2 (Encode.firings st))) m.tseries :=
  (List.foldl_hom (f := MAcc.tseries) (fun _ _ => rfl)).symm

theorem push_recs (i : Input) :
    ∀ (L : List Step2) (m : MAcc), (L.foldl (MAcc.push i) m).recs = (L.map (·.resources)).reverse ++ m.recs
  | [], m => by simp
  | st :: L, m => by simp [push_recs i L, MAcc.push]

theorem push_main (i : Input) (L : List Step2) (m : MAcc) :
    (L.foldl (MAcc.push i) m).main =
      L.foldl (fun xs st => xs.map fun p => (p.1, p.2.push p.1 (mainWindow i).1 (mainWindow i).2 st)) m.main :=
  (List.foldl_hom (f := MAcc.main) (fun _ _ => rfl)).symm

theorem push_wins (i : Input) (L : List Step2) (m : MAcc) :
    (L.foldl (MAcc.push i) m).wins =
      L.foldl (fun xs st => xs.map fun q => (q.1, (q.2.1.map fun p => (p.1, p.2.push p.1 q.1.1 q.1.2 st),
                                                   Encode.Counter.push q.1.1 q.1.2 q.2.2 (Encode.firings st)))) m.wins :=
  (List.foldl_hom (f := MAcc.wins) (fun _ _ => rfl)).symm

/-- The signals of every resource over `[w, h)`, folded, are the signals integrated over the trace. -/
theorem signals_fold (t : Trace2) (w h : Nat) :
    ((t.input.resources.map fun d => (d, SigCell.init d t.initial)).map fun p =>
        (p.1, (t.steps.foldl (SigCell.push p.1 w h) p.2).finish w h)) = Encode.signalsOver t w h := by
  unfold Encode.signalsOver signalPoints
  simp only [List.map_map, Function.comp_def, SigCell.init]
  congr 1; funext d
  rw [integrate_fold]

/-- The firings of each transition over `[lo, hi)`, counted as the run goes. -/
theorem counter_fold (t : Trace2) (lo hi : Nat) :
    (t.steps.foldl (fun c st => Encode.Counter.push lo hi c (Encode.firings st)) (Encode.Counter.init t.input)).value =
      Encode.transitionsOf t.input (t.steps.map Encode.firings) lo hi := by
  rw [← Encode.transitionsOf_fold, List.foldl_map]

/-- **The measured outputs folded as the run goes are the measured outputs of its trace** (claim
`streamed-metrics-equal-trace-metrics`). -/
theorem metrics_fold (t : Trace2) :
    metricsOf t.input (t.steps.foldl (MAcc.push t.input) (MAcc.init t.input t.initial)) = Encode.metrics t := by
  unfold metricsOf Encode.metrics
  rw [push_classes, push_tmain, push_tseries, push_recs, push_main, push_wins]
  simp only [MAcc.init, List.append_nil, List.reverse_reverse]
  rw [foldl_map_pairs (fun d c st => SigCell.push d (mainWindow t.input).1 (mainWindow t.input).2 c st),
      foldl_map_pairs (fun d acc st => lifeStep t.input d acc st),
      foldl_map_pairs (fun (b : Nat × Nat) c st => Encode.Counter.push b.1 b.2 c (Encode.firings st))]
  have hw := foldl_map_pairs (fun (win : Nat × Nat) (q : List (ResourceDecl × SigCell) × Encode.Counter) (st : Step2) =>
    (q.1.map fun p => (p.1, p.2.push p.1 win.1 win.2 st), Encode.Counter.push win.1 win.2 q.2 (Encode.firings st))) t.steps
    (t.input.windows.map fun win => (win, (t.input.resources.map fun d => (d, SigCell.init d t.initial), Encode.Counter.init t.input)))
  try simp only at hw
  rw [hw]
  simp only [List.map_map, Function.comp_def]
  have hm := signals_fold t (mainWindow t.input).1 (mainWindow t.input).2
  simp only [List.map_map, Function.comp_def] at hm
  have hr : (t.steps.map (·.resources)).flatten = t.steps.flatMap (·.resources) := by
    simp [List.flatMap]
  rw [hm, hr, Encode.transitionsOf_fold]
  simp only [counter_fold]
  congr 1
  congr 1; funext win
  have hp := foldl_pair (fun (row : List (ResourceDecl × SigCell)) (st : Step2) => row.map fun p => (p.1, p.2.push p.1 win.1 win.2 st))
    (fun c st => Encode.Counter.push win.1 win.2 c (Encode.firings st)) t.steps
    (t.input.resources.map fun d => (d, SigCell.init d t.initial)) (Encode.Counter.init t.input)
  try simp only at hp
  rw [hp]
  have hf := foldl_map_pairs (fun d c st => SigCell.push d win.1 win.2 c st) t.steps
    (t.input.resources.map fun d => (d, SigCell.init d t.initial))
  try simp only at hf
  rw [hf, counter_fold]
  have := signals_fold t win.1 win.2
  simp only [List.map_map, Function.comp_def] at this
  simp only [List.map_map, Function.comp_def, this]

end Exegra.V2.Stream
