import Exegra.Req.Store

/-!
Relational query terms over the records of a specification (docs/request-simulation.md, section 14):
scan a record, join along a declared reference, filter, order and limit, then project or group with
aggregates. A term is evaluated against the request simulation's store through a visibility test
`vis`; the request step passes `visible`, the check its load phase applies, so the tenant scope, the
contract's row access and the record's row policies hold for every row a query reads (`evalQ_sound`).

The terms stay relational on purpose: each construct is one clause of SQL (`FROM`, `JOIN ... ON` the
reference and the target's key, `WHERE`, `ORDER BY`, `LIMIT`, `SELECT` or `GROUP BY` with `count`,
`sum`, `min` and `max`), so a backend can compile them to SQL.

A query is evaluated over tuples: one row per source, source 0 the scanned record and each join
adding one. A comparison with an absent value is false, as in SQL.
-/

namespace Exegra.Req

open Exegra.Fn

inductive QOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- A column of a source, a literal (decoded at the type of the column it is compared with) or an
input of the request. -/
inductive Operand where
  | col (src : Nat) (field : String)
  | lit (v : Val)
  | input (i : Nat)

inductive Pred where
  | all
  | cmp (op : QOp) (a b : Operand)
  | isNull (src : Nat) (field : String)
  | and (p q : Pred)
  | or (p q : Pred)
  | not (p : Pred)

inductive Query where
  | scan (record : String)
  /-- The rows of `target` whose key equals the reference `field` of source `src`. -/
  | join (q : Query) (src : Nat) (field : String) (target : String)
  | filter (q : Query) (p : Pred)
  /-- Ordered by columns, each ascending or (`true`) descending; stable. -/
  | order (q : Query) (keys : List (Nat × String × Bool))
  | limit (q : Query) (n : Nat)

inductive Agg where
  | count
  | sum (src : Nat) (field : String)
  | min (src : Nat) (field : String)
  | max (src : Nat) (field : String)
  deriving Repr

/-- A query with its output: named columns, or groups by columns with named aggregates. -/
structure Select where
  query : Query
  cols : List (String × Nat × String) := []
  groupBy : List (String × Nat × String) := []
  aggs : List (String × Agg) := []

/-- Where a query runs: the schema, which rows may be read, the store and the request's inputs. -/
structure QEnv where
  S : Schema
  vis : Row → Bool
  s : Store
  ins : List Val

variable (E : QEnv)

def colVal (t : List Row) (src : Nat) (f : String) : Option Val := t[src]? |>.bind (·.inner f)

/-- An operand's value; an absent input is no value. -/
def opnd (t : List Row) : Operand → Option Val
  | .col src f => colVal t src f
  | .lit v => some v
  | .input i => E.ins[i]? |>.bind fun v => match v with
    | .some x => some x
    | .none => none
    | x => some x

def QOp.holds : QOp → Ordering → Bool
  | .eq, o => o == .eq
  | .ne, o => o != .eq
  | .lt, o => o == .lt
  | .le, o => o != .gt
  | .gt, o => o == .gt
  | .ge, o => o != .lt

def Pred.holds (t : List Row) : Pred → Bool
  | .all => true
  | .cmp op a b =>
    match opnd E t a, opnd E t b with
    | some x, some y => op.holds (Val.cmp x y)
    | _, _ => false
  | .isNull src f => (colVal t src f).isNone
  | .and p q => p.holds t && q.holds t
  | .or p q => p.holds t || q.holds t
  | .not p => !p.holds t

/-- The key field of a record with a one-field key. -/
def keyField (S : Schema) (rec : String) : Option String :=
  match S.rec? rec with
  | some R => match R.key with
    | [k] => some k
    | _ => none
  | none => none

/-- `a` before or with `b` under the keys. -/
def tupleLe (keys : List (Nat × String × Bool)) (a b : List Row) : Bool :=
  let rec go : List (Nat × String × Bool) → Bool
    | [] => true
    | (src, f, desc) :: ks =>
      let o := match colVal a src f, colVal b src f with
        | none, none => Ordering.eq
        | none, some _ => .lt
        | some _, none => .gt
        | some x, some y => Val.cmp x y
      let o := if desc then o.swap else o
      match o with
      | .lt => true
      | .gt => false
      | .eq => go ks
  go keys

/-- Stable insertion: after every tuple not greater. -/
def insertT (keys : List (Nat × String × Bool)) (x : List Row) : List (List Row) → List (List Row)
  | [] => [x]
  | y :: ys => if tupleLe keys y x then y :: insertT keys x ys else x :: y :: ys

def sortT (keys : List (Nat × String × Bool)) (ts : List (List Row)) : List (List Row) :=
  ts.foldl (fun acc t => insertT keys t acc) []

/-- The tuples of a query, every row read through `vis`. -/
def evalQ : Query → List (List Row)
  | .scan rec => (E.s.filter fun r => r.record == rec && E.vis r).map fun r => [r]
  | .join q src f target =>
    (evalQ q).flatMap fun t =>
      match colVal t src f, keyField E.S target with
      | some v, some k =>
        (E.s.filter fun r => r.record == target && E.vis r && r.inner k == some v).map
          fun r => t ++ [r]
      | _, _ => []
  | .filter q p => (evalQ q).filter (p.holds E)
  | .order q keys => sortT keys (evalQ q)
  | .limit q n => (evalQ q).take n

theorem mem_insertT {keys : List (Nat × String × Bool)} {x : List Row} :
    ∀ {ys : List (List Row)} {t : List Row}, t ∈ insertT keys x ys → t = x ∨ t ∈ ys
  | [], t, h => by simp [insertT] at h; exact .inl h
  | y :: ys, t, h => by
    unfold insertT at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact .inr (by simp [h])
      · rcases mem_insertT h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
    · simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (by simp [h])
      · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_sortT {keys : List (Nat × String × Bool)} :
    ∀ {ts acc : List (List Row)} {t : List Row},
      t ∈ ts.foldl (fun acc t => insertT keys t acc) acc → t ∈ ts ∨ t ∈ acc
  | [], _, _, h => .inr h
  | x :: ts, acc, t, h => by
    simp only [List.foldl_cons] at h
    rcases mem_sortT h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases mem_insertT h with h | h
      · exact .inl (by simp [h])
      · exact .inr h

/-- **Query reads are visible reads.** Every row of every tuple a query term gives is a row of the
store that passes `vis`; joins and filters read no other row. -/
theorem evalQ_sound : ∀ (q : Query) (t : List Row), t ∈ evalQ E q → ∀ r ∈ t,
    r ∈ E.s ∧ E.vis r = true
  | .scan rec, t, ht, r, hr => by
    simp only [evalQ, List.mem_map, List.mem_filter, Bool.and_eq_true] at ht
    obtain ⟨r', ⟨hs, _, hv⟩, rfl⟩ := ht
    simp at hr; subst hr; exact ⟨hs, hv⟩
  | .join q src f target, t, ht, r, hr => by
    simp only [evalQ, List.mem_flatMap] at ht
    obtain ⟨t0, h0, ht⟩ := ht
    split at ht
    · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true] at ht
      obtain ⟨r', ⟨hs, ⟨_, hv⟩, _⟩, rfl⟩ := ht
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact evalQ_sound q t0 h0 r hr
      · exact ⟨hs, hv⟩
    · simp at ht
  | .filter q p, t, ht, r, hr => by
    simp only [evalQ, List.mem_filter] at ht
    exact evalQ_sound q t ht.1 r hr
  | .order q keys, t, ht, r, hr => by
    simp only [evalQ, sortT] at ht
    rcases mem_sortT ht with h | h
    · exact evalQ_sound q t h r hr
    · simp at h
  | .limit q n, t, ht, r, hr => by
    simp only [evalQ] at ht
    exact evalQ_sound q t (List.mem_of_mem_take ht) r hr

/-- The rows the query terms read, in store order and once each. -/
def queryRows (qs : List Query) : List Row :=
  E.s.filter fun r => qs.any fun q => (evalQ E q).any fun t => t.contains r

theorem queryRows_sound {qs : List Query} {r : Row} (h : r ∈ queryRows E qs) :
    r ∈ E.s ∧ E.vis r = true := by
  unfold queryRows at h
  rw [List.mem_filter, List.any_eq_true] at h
  obtain ⟨_, q, _, hq⟩ := h
  rw [List.any_eq_true] at hq
  obtain ⟨t, ht, hr⟩ := hq
  exact evalQ_sound E q t ht r (List.contains_iff_mem.mp hr)

/-! ### Output: projection and aggregates -/

def numOf : Val → Option Rat
  | .int z => some z
  | .num q => some q
  | _ => none

def aggVal (ts : List (List Row)) : Agg → Option Val
  | .count => some (.int ts.length)
  | .sum src f =>
    some (.num ((ts.filterMap fun t => (colVal t src f).bind numOf).foldl (· + ·) 0))
  | .min src f => (ts.filterMap fun t => colVal t src f).foldl (fun acc v => match acc with
      | none => some v
      | some m => if Val.cmp v m == .lt then some v else some m) none
  | .max src f => (ts.filterMap fun t => colVal t src f).foldl (fun acc v => match acc with
      | none => some v
      | some m => if Val.cmp v m == .gt then some v else some m) none

/-- Tuples grouped by the values of the group columns, groups in the order they first appear. -/
def groups (by_ : List (String × Nat × String)) (ts : List (List Row)) :
    List (List (Option Val) × List (List Row)) :=
  ts.foldl (fun acc t =>
    let k := by_.map fun (_, src, f) => colVal t src f
    if acc.any (·.1 == k) then acc.map fun (k', g) => if k' == k then (k', g ++ [t]) else (k', g)
    else acc ++ [(k, [t])]) []

/-- The output rows of a select: named values, `none` for an absent one. -/
def evalSelect (sel : Select) : List (List (String × Option Val)) :=
  let ts := evalQ E sel.query
  if sel.groupBy.isEmpty && sel.aggs.isEmpty then
    ts.map fun t => sel.cols.map fun (n, src, f) => (n, colVal t src f)
  else if sel.groupBy.isEmpty then
    [sel.aggs.map fun (n, a) => (n, aggVal ts a)]
  else
    (groups sel.groupBy ts).map fun (k, g) =>
      (sel.groupBy.zip k).map (fun ((n, _, _), v) => (n, v)) ++ sel.aggs.map fun (n, a) => (n, aggVal g a)

end Exegra.Req
