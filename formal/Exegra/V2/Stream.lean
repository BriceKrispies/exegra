import Exegra.V2.Encode

/-!
# The measured outputs, folded as a run goes

The measured outputs of a run are a function of its whole trace (`Encode.metrics`). A run whose
output is metrics only need not keep the trace: `MAcc` folds what the measured outputs read of each
step as the step is taken, and keeps no configuration but the latest. `metrics_fold` proves that
the fold gives exactly the measured outputs of the trace, for every input, initial configuration and
list of steps (claim `streamed-metrics-equal-trace-metrics`).

What the fold keeps grows only with the run's steps and requests, and by a bounded amount each:

* each request class's lifecycle (`lifecycle` is a fold of `lifeStep` already);
* each step's firings as `(time, [(behavior, transition)])`, and its resource records;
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
  /-- Each step's firings, newest first. -/
  firings : List (Nat × List (String × String)) := []
  /-- Each step's resource records, newest first. -/
  recs : List (List ResRecord) := []
  /-- Each resource's signals over the main window. -/
  main : List (ResourceDecl × SigCell)
  /-- Each resource's signals over each extra window, in `metrics.windows` order. -/
  wins : List ((Nat × Nat) × List (ResourceDecl × SigCell))

/-- The main window `[warmup, horizon)`. -/
def mainWindow (i : Input) : Nat × Nat := (i.scenario.warmup.getD 0, i.scenario.horizon.getD 0)

def MAcc.init (i : Input) (initial : Conf) : MAcc :=
  { classes := i.requests.map fun c => (c, {}),
    main := i.resources.map fun d => (d, SigCell.init d initial),
    wins := i.windows.map fun win => (win, i.resources.map fun d => (d, SigCell.init d initial)) }

/-- Fold one step. -/
def MAcc.push (i : Input) (m : MAcc) (st : Step2) : MAcc :=
  { n := m.n + 1,
    classes := m.classes.map fun p => (p.1, lifeStep i p.1 p.2 st),
    firings := Encode.firings st :: m.firings,
    recs := st.resources :: m.recs,
    main := m.main.map fun p => (p.1, p.2.push p.1 (mainWindow i).1 (mainWindow i).2 st),
    wins := m.wins.map fun q => (q.1, q.2.map fun p => (p.1, p.2.push p.1 q.1.1 q.1.2 st)) }

/-- The measured outputs of the fold. -/
def metricsOf (i : Input) (m : MAcc) : Value :=
  Encode.metricsWith i m.classes m.firings.reverse m.recs.reverse.flatten
    (m.main.map fun p => (p.1, p.2.finish (mainWindow i).1 (mainWindow i).2))
    (m.wins.map fun q => (q.1, q.2.map fun p => (p.1, p.2.finish q.1.1 q.1.2)))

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

theorem push_n (i : Input) : ∀ (L : List Step2) (m : MAcc), (L.foldl (MAcc.push i) m).n = m.n + L.length
  | [], m => by simp
  | st :: L, m => by simp only [List.foldl_cons, push_n i L]; simp [MAcc.push]; omega

theorem push_classes (i : Input) (L : List Step2) (m : MAcc) :
    (L.foldl (MAcc.push i) m).classes = L.foldl (fun xs st => xs.map fun p => (p.1, lifeStep i p.1 p.2 st)) m.classes :=
  (List.foldl_hom (f := MAcc.classes) (fun _ _ => rfl)).symm

theorem push_firings (i : Input) :
    ∀ (L : List Step2) (m : MAcc), (L.foldl (MAcc.push i) m).firings = (L.map Encode.firings).reverse ++ m.firings
  | [], m => by simp
  | st :: L, m => by simp [push_firings i L, MAcc.push]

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
      L.foldl (fun xs st => xs.map fun q => (q.1, q.2.map fun p => (p.1, p.2.push p.1 q.1.1 q.1.2 st))) m.wins :=
  (List.foldl_hom (f := MAcc.wins) (fun _ _ => rfl)).symm

/-- The signals of every resource over `[w, h)`, folded, are the signals integrated over the trace. -/
theorem signals_fold (t : Trace2) (w h : Nat) :
    ((t.input.resources.map fun d => (d, SigCell.init d t.initial)).map fun p =>
        (p.1, (t.steps.foldl (SigCell.push p.1 w h) p.2).finish w h)) = Encode.signalsOver t w h := by
  unfold Encode.signalsOver signalPoints
  simp only [List.map_map, Function.comp_def, SigCell.init]
  congr 1; funext d
  rw [integrate_fold]

/-- **The measured outputs folded as the run goes are the measured outputs of its trace** (claim
`streamed-metrics-equal-trace-metrics`). -/
theorem metrics_fold (t : Trace2) :
    metricsOf t.input (t.steps.foldl (MAcc.push t.input) (MAcc.init t.input t.initial)) = Encode.metrics t := by
  unfold metricsOf Encode.metrics
  rw [push_classes, push_firings, push_recs, push_main, push_wins]
  simp only [MAcc.init, List.append_nil, List.reverse_reverse]
  rw [foldl_map_pairs (fun d c st => SigCell.push d (mainWindow t.input).1 (mainWindow t.input).2 c st),
      foldl_map_pairs (fun d acc st => lifeStep t.input d acc st)]
  have hw := foldl_map_pairs (fun (win : Nat × Nat) (row : List (ResourceDecl × SigCell)) (st : Step2) =>
    row.map fun p => (p.1, p.2.push p.1 win.1 win.2 st)) t.steps
    (t.input.windows.map fun win => (win, t.input.resources.map fun d => (d, SigCell.init d t.initial)))
  try simp only at hw
  rw [hw]
  simp only [List.map_map, Function.comp_def]
  have hm := signals_fold t (mainWindow t.input).1 (mainWindow t.input).2
  simp only [List.map_map, Function.comp_def] at hm
  have hr : (t.steps.map (·.resources)).flatten = t.steps.flatMap (·.resources) := by
    simp [List.flatMap]
  rw [hm, hr]
  congr 1
  congr 1; funext win
  have hf := foldl_map_pairs (fun d c st => SigCell.push d win.1 win.2 c st) t.steps
    (t.input.resources.map fun d => (d, SigCell.init d t.initial))
  try simp only at hf
  rw [hf]
  have := signals_fold t win.1 win.2
  simp only [List.map_map, Function.comp_def] at this
  simp only [List.map_map, Function.comp_def, this]

end Exegra.V2.Stream
