import Exegra.Core.Behav.Eval

/-! Effects, transitions, faults, resource faults and systems of the behaviour calculus. -/

namespace Exegra.Core.Behav

/-! ### Effects, transitions, faults, systems -/

/-- The bound on times: format 2 fails a step that schedules an entry at `2^53` or later
(Format2.lean:1320, 1449, 1532, 2131, 2283). -/
def timeLimit : Nat := 9007199254740992

/-- The delay of a timer: fixed, or an expression of a whole number of `scale` base units each,
evaluated when the timer is set (format 2's `{expr, scale}`). -/
inductive Delay (S : Sig) (me : Fin S.machines) where
  | fixed (n : Nat)
  | expr (x : Expr S me) (scale : Nat)

instance {S : Sig} {me : Fin S.machines} {n : Nat} : OfNat (Delay S me) n := ⟨.fixed n⟩

/-- A computed delay from its value (format 2's `delayOf`). -/
def delayVal (name scale : Nat) (v : Val) : Except Err Nat :=
  match v.num? with
  | some q =>
    if q.den == 1 && decide (0 ≤ q) then
      if q.num.toNat * scale < timeLimit then .ok (q.num.toNat * scale) else .error (.delayBound name)
    else .error (.delay name v)
  | none => .error (.delay name v)

/-- The delay of timer `name` in context `cx`. -/
def Delay.eval {S : Sig} {me : Fin S.machines} (cx : Ctx) (name : Nat) : Delay S me → Except Err Nat
  | .fixed n => .ok n
  | .expr x scale => match x.eval cx with
    | .error err => .error err
    | .ok v => delayVal name scale v

inductive Effect (S : Sig) (me : Fin S.machines) where
  /-- Set one of the machine's own variables. -/
  | set (v : Fin (S.vars me).length) (rhs : Expr S me)
  /-- Emit `event`, `after` time units from now, with the given payload fields. -/
  | emit (event : Nat) (after : Nat) (payload : List (Nat × Expr S me))
  /-- (Re)set the machine's timer `name`: drop its pending entry, if any, and queue `event`
  `after` time units from now, addressed to this machine (format 2's `timer` effect,
  Format2.lean:1527-1543). -/
  | timer (name : Nat) (after : Delay S me) (event : Nat) (payload : List (Nat × Expr S me))
  /-- Cancel the machine's timer `name` (Format2.lean:1544-1547). -/
  | cancel (name : Nat)
  /-- Emit `event` to the sender of the delivered entry (format 2's `emit` with `"target":
  "reply"`, Format2.lean:1444-1448). -/
  | reply (event : Nat) (after : Nat) (payload : List (Nat × Expr S me))
  /-- Request `units` units of class `cls` of resource `res` (format 2's `use` or `acquire`,
  Format2.lean:1491-1507): an operation of the step, applied to the world after phase 2. `site` is
  the transition and effect index, the draw site of a `use`'s demand. -/
  | request (res cls units : Nat) (ux : Option (Expr S me)) (kind : Res.ReqKind) (thenEv : Nat)
      (refused : Option Nat) (demand : Dist) (site : Nat × Nat) (payload : List (Nat × Expr S me))
  /-- Release `units` acquired units of class `cls` of resource `res` (format 2's `release`). With
  `ux = some x` the units are computed: `x` evaluated when the effect runs (`unitsOfE`), `units`
  unused (`docs/fidelity.md`, "Computed resource units"); the same holds for `request`. -/
  | release (res cls units : Nat) (ux : Option (Expr S me))
  /-- Send `event` over link `link` (format 2's `emit` with `via`, Format2.lean:1513-1549), with
  fan-out when `fan` (or when the link fans out), to the sender of the delivered entry when
  `reply`. The message's size is `size` (none: 0), checked to be an integer in `[0, 2^40)` when
  `checked` (an expression; a drawn size is not checked). The send is applied after phase 2, in
  effect order with the emits. -/
  | send (event link : Nat) (fan reply : Bool) (size : Option (Expr S me)) (checked : Bool)
      (payload : List (Nat × Expr S me))

/-- A transition of machine `me`: from control state `src`, on `event`, when `guard` holds, run
`effects` in order and move to `dst`. A `faultOnly` transition is a candidate only while an active
`enable` fault targets it (Format2.lean:1242-1244). -/
structure Trans (S : Sig) (me : Fin S.machines) where
  src : Fin (S.states me).length
  dst : Fin (S.states me).length
  event : Nat
  guard : Expr S me
  effects : List (Effect S me)
  faultOnly : Bool := false

/-- The fault kinds of format 2's event and transition faults (Format2.lean:2098-2140, 1231-1258,
2375-2376). `lose` acts as `drop`, `retry` as `delay`. -/
inductive FKind where
  | drop | lose | delay | retry | duplicate | enable | disable | inject
  /-- The resource faults (Format2.lean:179-180, 1594-1633): `set-capacity`, `set-class-limit`,
  `collapse-classes`, `scale-demand`, `replace-demand`. -/
  | setCapacity | setClassLimit | collapse | scaleDemand | replaceDemand
  /-- `crash-instance` and `crash-node` (its edge at `at_` stops the machines of `targets`), and
  `pause-instance` (the machine of `targets` handles nothing during `window`) (EX-3). -/
  | crash | pause
  deriving DecidableEq, Repr

/-- A resource fault kind. -/
def FKind.isRes : FKind → Bool
  | .setCapacity | .setClassLimit | .collapse | .scaleDemand | .replaceDemand => true
  | _ => false

/-- Which delivery attempts of the event a fault acts on (`Occurrence`, Input.lean:61-73). -/
inductive Occ where
  | any
  | exactly (n : Nat)
  | never
  deriving DecidableEq, Repr

def Occ.matches : Occ → Nat → Bool
  | .any, _ => true
  | .exactly n, k => n == k
  | .never, _ => false

/-- A fault. `event` is the event a delivery fault acts on or an `inject` fault injects; `targets`
the transitions (machine, index) an `enable`/`disable` fault acts on; `by_` the delay of a
`delay`, `retry` or `duplicate`; `window` the times of the delivered entry it acts at; `at_` and
`payload` the time and payload of an injected entry. -/
structure Fault where
  kind : FKind
  event : Nat := 0
  targets : List (Nat × Nat) := []
  occ : Occ := .any
  by_ : Nat := 0
  window : Option (Nat × Option Nat) := none
  at_ : Nat := 0
  payload : List (Nat × Val) := []
  /-- The resource a resource fault acts on, and the class of a `set-class-limit`. -/
  res : Nat := 0
  cls : Nat := 0
  /-- The capacity a `set-capacity` sets, the limit a `set-class-limit` sets. -/
  capacity : Nat := 0
  limit : Nat := 0
  /-- The factor `num / den` of a `scale-demand`. -/
  num : Nat := 1
  den : Nat := 1
  /-- The effect of the transitions `targets` whose demand a `replace-demand` replaces with
  `demand`. -/
  effect : Nat := 0
  demand : Dist := .fixed 0
  /-- A crash's restart delay, the event it broadcasts (with `payload`) when it stops one, and the
  initial state of each machine it stops, which a restart brings back. -/
  restart : Option Nat := none
  notify : Option Nat := none
  inits : List (Nat × MState) := []
  deriving DecidableEq, Repr

/-- The fault acts on an entry of time `t` (`FaultIn.actsAt`, Format2.lean:150-153). -/
def Fault.actsAt (f : Fault) (t : Nat) : Bool :=
  match f.window with
  | none => true
  | some (a, u) => decide (a ≤ t) && (u.all fun u => decide (t < u))

/-- The fault, of one of `kinds`, acts on attempt `att` of event `ev` delivered at time `t`
(`faultMatches`, Format2.lean:2098-2099). -/
def Fault.hits (f : Fault) (kinds : List FKind) (ev att t : Nat) : Bool :=
  decide (f.kind ∈ kinds) && f.event == ev && f.occ.matches att && f.actsAt t

/-- The fault, of kind `k`, targets transition `i` of machine `m` at time `t` (`targeting`,
Format2.lean:1231-1232). -/
def Fault.targets? (f : Fault) (k : FKind) (m i t : Nat) : Bool :=
  f.kind == k && decide ((m, i) ∈ f.targets) && f.actsAt t

/-! ### Resource faults (WG-5683)

The resource as the acting faults leave it (format 2's `effCapacity`, `effDecl`, `effScale`,
`effDemand`, Format2.lean:1594-1633): for `set-capacity`, `set-class-limit` (per class) and
`replace-demand` the last acting fault decides; `scale-demand` factors multiply; `collapse-classes`
collapses while any acts. -/

/-- The capacity of resource `ri` (declared as `d`) under the acting faults `fs`. -/
def effCap (fs : List Fault) (ri : Nat) (d : Res.ResourceDecl) : Nat :=
  ((fs.filter fun f => f.kind == .setCapacity && f.res == ri).getLast?.map (·.capacity)).getD d.capacity

/-- Resource `ri` (declared as `d`) as the acting faults `fs` leave it: class limits set, or
collapsed into one strict FIFO queue with no reservation, class limit or class bound. -/
def effDecl (fs : List Fault) (ri : Nat) (d : Res.ResourceDecl) : Res.ResourceDecl :=
  let classes := d.classes.mapIdx fun j cl =>
    match (fs.filter fun f => f.kind == .setClassLimit && f.res == ri && f.cls == j).getLast? with
    | some f => { cl with limit := some f.limit }
    | none => cl
  if fs.any (fun f => f.kind == .collapse && f.res == ri) then
    { d with byPriority := false, strict := true,
             classes := classes.map fun cl => { cl with reserved := 0, limit := none, queueBound := none } }
  else { d with classes }

/-- The combined `scale-demand` factor of resource `ri` under `fs`, in lowest terms; `none` when a
term reaches `2^32`. -/
def effScale (fs : List Fault) (ri : Nat) : Option (Nat × Nat) :=
  let p := fs.foldl (fun (p : Nat × Nat) f =>
    if f.kind == .scaleDemand && f.res == ri then (p.1 * f.num, p.2 * f.den) else p) (1, 1)
  let g := Nat.gcd p.1 p.2
  if p.1 / g ≥ 4294967296 || p.2 / g ≥ 4294967296 then none else some (p.1 / g, p.2 / g)

/-- The demand the `use` of machine `m` at draw site `site` (transition, effect) draws from: the
last acting `replace-demand` of the site, else its own demand `d`. -/
def effDemand (fs : List Fault) (m : Nat) (site : Nat × Nat) (d : Dist) : Dist :=
  ((fs.filter fun f => f.kind == .replaceDemand && decide ((m, site.1) ∈ f.targets) &&
      f.effect == site.2).getLast?.map (·.demand)).getD d

/-- The effect with its delay replaced (an `emit` or a `timer`; other effects are unchanged). -/
def Effect.withAfter {S : Sig} {me : Fin S.machines} (a : Nat) : Effect S me → Effect S me
  | .emit ev _ pl => .emit ev a pl
  | .timer n (.fixed _) ev pl => .timer n (.fixed a) ev pl
  | .reply ev _ pl => .reply ev a pl
  /- A sampled `set` (format 2's `sample`, WG-5683): an integer literal at a draw site is the drawn
  value. -/
  | .set v (.val (.int _)) => .set v (.val (.int a))
  /- A drawn size (format 2's `size` distribution, stream `size:{site}`). -/
  | .send ev l f r (some (.val (.int _))) false pl => .send ev l f r (some (.val (.int a))) false pl
  | e => e

/-- A system: a signature, the transitions of each machine in declaration order, the initial
configuration (the scenario's entries), the faults it may run with, and the time after which
nothing is delivered (`stopAt`). -/
structure Sys where
  sig : Sig
  trans : (m : Fin sig.machines) → List (Trans sig m)
  init : Cfg
  faults : List Fault := []
  stopAt : Option Nat := none
  /-- The sampled delays (M2.8): the `emit` or `timer` effect number `j` of transition `i` of
  machine `m` takes its `after` from a draw of the distribution given, instead of from the
  effect's own `after`. Draw slot `k` of a label belongs to the `k`-th entry of this list. -/
  samples : List (Nat × Nat × Nat × Dist) := []
  /-- The resources, in declaration order (WG-5683). -/
  resources : List Res.ResourceDecl := []
  /-- The routes, in format 2's decision order (WG-5683). -/
  routes : List Route := []
  /-- The links, in declaration order (WG-5683). -/
  links : List Link := []

/-- The distributions of a system's sampled delays, in draw-slot order. -/
def Sys.dists (sys : Sys) : List Dist := sys.samples.map (fun s => s.2.2.2)

/-- The draw of the sampled effect `j` of transition `i` of machine `m`, if it is one. -/
def Sys.siteDraw (sys : Sys) (ds : List Nat) (m i j : Nat) : Option Nat :=
  (sys.samples.findIdx? (fun s => s.1 == m && s.2.1 == i && s.2.2.1 == j)).bind (fun k => ds[k]?)

/-- The system with every sampled delay replaced by the draw `ds` gives it. The signature, the
initial configuration, the faults, `stopAt` and the shape of every transition are those of `sys`:
the delivery of a label with draws `ds` is the delivery in `sys.resolve ds`. -/
def Sys.resolve (sys : Sys) (ds : List Nat) : Sys :=
  { sys with
    trans := fun m => (sys.trans m).mapIdx (fun i t =>
      { t with effects := t.effects.mapIdx (fun j eff =>
          match sys.siteDraw ds m.val i j with
          | some a => eff.withAfter a
          | none => eff) }) }

/-- The faults active under `mask`, with their indices, in order. -/
def Sys.active (sys : Sys) (mask : List Bool) : List (Nat × Fault) :=
  ((List.range sys.faults.length).zip sys.faults).filter (fun p => mask.getD p.1 false)

/-- A transition chosen to fire in a step: the machine and the index of its transition. -/
structure Winner (sys : Sys) where
  mach : Fin sys.sig.machines
  idx : Fin (sys.trans mach).length

/-- What a winner's effects produce besides its new state: the entries it emitted, in emission
order, and the names of its timers it set or cancelled. -/
abbrev Out := List Entry × List Nat

/-- The output of phase 2, one block per winner that fired, tagged with its machine. -/
abbrev Emitted := List (Nat × Out)

end Exegra.Core.Behav
