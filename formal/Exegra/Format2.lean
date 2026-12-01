import Exegra.V2.Input
import Exegra.V2.Decode
import Exegra.V2.Conf
import Exegra.V2.Effects
import Exegra.V2.Interp
import Exegra.V2.Refuse
import Exegra.V2.Metrics
import Exegra.V2.Encode

/-
Format 2 of the engine input and trace, the WG-4664 part (`docs/simulation.md`, "Planned:
resources, workloads and performance"): integer time in a declared unit, instances (counted and
keyed, with routes), resources (`use`, `acquire`, `release`, class queues, bounds, overflow) and
seeded SplitMix64 streams. Since WG-5681 this is the legacy interpreter: `V2.runInput`
(`Exegra/Format2B.lean`) runs it only for inputs outside the behaviour calculus's fragment, and
`exegra-lean --legacy` runs it for the differential check. Version-1 inputs are refused (`Exegra.runAny`).

Not here yet (refused when present): meters and prices (WG-4715).

The step mirrors the step of the removed format 1: the head is taken, drop and delay
faults act (`lose-event` as a drop, `retry-event` as a delay, WG-4903), then phase 1 (choose, reading the configuration from before the step) and phase 2
(effects, writing the next configuration). New here:

* routes are decided when an entry is first taken as head, and kept by delayed copies;
* phase 1 visits behaviors in scenario order and each addressed instance in index (creation)
  order; a behavior addressed by no instance gets one `ignored` record with reason `no-instance`;
  a targeted entry addresses only its target behavior;
* resource effects are recorded in phase 2 and applied when the step settles, resource by
  resource in input order: releases, then enqueues (each request takes a sequence number, then its
  `wait-timeout` entry, if its class has `maxWait`, takes the next), then grants (each `service-done`
  or `then` entry takes a number), then bounds (each `refused` entry takes a number);
* every draw is recorded in the step's `draws`;
* after a delivery, a matching `duplicate-event` fault queues a copy of the head (`duplicateAfter`).

ORDER marks where an order decides an observable result.

The interpreter is split under `V2/`: `Input` (types), `Decode`, `Conf` (environment,
configuration, records, expressions), `Effects` (phases 1 and 2, links and timers, resource
faults, settling), `Interp` (routes, arrivals, the step, runs), `Refuse`, `Metrics`, `Encode`.
-/
