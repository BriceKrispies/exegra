# Simulating requests through the business logic (design)

Status: **proposed design**, not implemented. It depends on the function core of
[business-language.md](business-language.md) (its Lean semantics in particular) and extends the simulator
of [simulation.md](simulation.md). Nothing here changes the format until it is specified through
transactions and built.

## 1. What it is for

Given a request, the principal making it, the tenant it is made in and a state of the world's data,
Exegra should answer:

- **what happens**: whether the request is admitted, what it reads, which decisions apply (every function
  called, every decision-table row hit, every guard), what it changes, which events it raises, which state
  machines move, which further work it starts, and what the caller gets back;
- **why**: for any effect or output, the decisions and the data that produced it;
- **what if**: how the answer changes when a rule, a parameter or the starting data changes;
- **for all**: whether a property holds for every request of a class over every state within a bound,
  proved rather than sampled.

All of it is generic: it names records, contracts, functions and machines of the specification, never a
framework or a domain.

An example, on a small shop specification:

```
exegra simulate --project shop --contract place-order \
  --input '{"cart":"c-17","coupon":"SPRING"}' --as alice --tenant t-a --state before-sale
```

```
request place-order {cart: c-17, coupon: SPRING} as alice @ t-a
├─ admission  session · membership tenant ✓ · requires orders-write ✓ (role buyer)
├─ command place-order
│  ├─ needs   cart c-17, customer alice, coupon SPRING, stock ×3
│  ├─ load    6 rows from state before-sale (row access: own-tenant)
│  ├─ decide
│  │  ├─ price-lines(cart)            → 3 lines, subtotal 84.00
│  │  ├─ coupon-rules  row 2 hit      → percent 10, min 50.00 → −8.40
│  │  ├─ shipping      row 2 hit      → domestic → 4.95
│  │  └─ check-stock   all available  → ok
│  └─ commit  insert order o-301 · insert 3 order-lines · update stock ×3 · coupon uses 41→42
├─ events  order-placed{o-301}
│  ├─ machine order-lifecycle   new → awaiting-payment · timer payment-timeout 30 min
│  └─ contract send-confirmation  [stand-in: recorded exchange #88] → mail queued
└─ result  201 {order: o-301, total: 80.55}
```

## 2. What exists and what is missing

| Exists | Where |
|---|---|
| Machines, scenarios, faults, a timed queue, a trace | [simulation.md](simulation.md), `Core/Behav` in Lean |
| Contract events read as a request log, with conformance checks | simulation.md, "Contract events in a trace" |
| Read and command derivations (needs, load, decide, commit, retries) run against a supplied store | `runDerivation` in `src/core/derivation.js` |
| Pure functions with examples | model-and-format.md, "Functions"; their Lean core in business-language.md |
| Admission as data: schemes, membership, capabilities, roles, plans, flags, row access | model-and-format.md, "Contract exposure and auth" |
| Records with keys, constraints, references and row policies | model-and-format.md, "Data model" and "Relational storage" |
| Replay of recorded traces, bounded exhaustive exploration | simulation.md, "Replaying a trace", "Exhaustive exploration" |

Missing, and specified below:

1. a **world state**: record instances held as a store (section 3);
2. **effects as data**: a decision returns the changes it makes instead of making them (section 4);
3. the **request step**: admission, derivation, commit and dispatch as one semantics, in Lean (section 5);
4. **stand-ins** for hand-written code (section 6);
5. a **trace with provenance**, and the questions it answers (sections 7 and 8).

## 3. The world state

A **world state** is a named set of record instances: for each record of the specification, a list of
rows, each a value of the record's fields, grouped by tenant where the record's storage partition is per
tenant.

```jsonc
"worldStates": [
  { "id": "before-sale", "description": "One tenant, a cart of three lines, a coupon with uses left.",
    "basedOn": "empty",                        // optional: another world state this one extends
    "rows": {
      "customer":  [ { "tenant": "t-a", "id": "alice", "region": "Domestic" } ],
      "cart-line": [ { "tenant": "t-a", "cart": "c-17", "sku": "sku-1", "quantity": 2 }, ... ],
      "coupon":    [ { "tenant": "t-a", "code": "SPRING", "percent": 10, "min-total": "50.00", "uses": 41 } ]
    } }
]
```

- Every row is checked against its record: field types, required fields, keys, unique sets, references
  (a reference must resolve within the state, and within the row's tenant unless the record is shared),
  and structured constraints. A state that breaks them is refused before any simulation, so a trace never
  starts from data the specification itself forbids.
- A state may be written by hand, built from `exampleFixtures`, generated, or imported from a recorded
  database snapshot (a snapshot is data, so importing it is the importer's job, outside Exegra).
- `basedOn` plus `rows` gives small variations of one state, which is what what-if questions need.

The world state is part of the simulation's configuration: `(store, machines, queue, clock)`.

## 4. Effects as data

A command's `decide` function returns a **change set**, a value of a built-in type, instead of writing:

```
change-set = {
  writes: list<write>,           // insert, update (with the expected version when the record has one), delete
  events: list<event-out>,       // an event of the specification with its payload
  calls:  list<call-out>         // a contract to call, with its inputs, synchronously or after commit
}
write = Insert{record, row} | Update{record, key, set: map<field, value>, version?} | Delete{record, key}
```

- The commit of a derivation applies a change set. In the simulator the commit is generic: it applies the
  writes to the store atomically, checks every record rule on the result, and queues the events and calls.
  In generated code the commit is the target profile's implementation of the same operation, so the
  specification never states a database call.
- A function that returns a change set is still pure: it describes effects, it does not perform them.
  This settles the last open question of business-language.md in favour of effects as data.
- A derivation that today names a hand-written `commit` contract keeps it; the simulator then uses that
  contract's stand-in (section 6) instead of the generic commit.

## 5. The request step

A request is an entry of the queue: `{contract, inputs, principal, tenant, at}`. A scenario lists requests
among its steps, beside events. Delivering a request runs these phases, in order; the first phase that
refuses ends the request with that refusal and **changes nothing**.

1. **Admission.** The contract's `auth` is evaluated: each `anyOf` alternative in order, the first that
   admits wins. An alternative admits when its scheme matches the principal, its `membership` holds
   (authenticated, or a member of the request's tenant, the tenant found through `tenantInput`,
   `tenantFrom` or `suppliedBy`), and every capability in `requires` is held through the principal's roles,
   entitled by the tenant's plan and not gated off by a flag. A refusal records which alternative came
   closest and which condition failed.
2. **Inputs.** Every input is checked against its type and constraints. A failure is the contract's
   `invalid` error.
3. **Derivation.** The contract's derivation runs with the store as its load contract:
   - `needs` gives the rows to load; loading applies the tenant scope and every `rowAccess` entry of the
     contract and every row policy of the record, so a request reads only what the specification says it
     may;
   - `decide` is evaluated by the function core, recording every call (section 7);
   - the need loop and the retry loop are those `runDerivation` already defines, with their bounds.
4. **Commit.** The change set is applied atomically. A unique or reference violation, a failed check, or a
   version that does not match is the derivation's `conflict`, retried within `retries`; any other failure
   is the contract's error of that name. Nothing of a failed commit is kept.
5. **Response.** The contract's outputs are returned as its response event, so the existing request log
   and conformance checks read it unchanged.
6. **Dispatch.** The committed events and the calls marked after-commit are queued at the request's time
   (or with a declared delay). They are later steps of the same run, not part of the request: machines
   react to events through the behaviour calculus, and a contract triggered by an event or a call starts
   a request of its own, made by the service principal the relationship names. A synchronous call made
   during `decide` is a nested request whose response `decide` reads; its effects join the outer change
   set and commit with it.

The run continues until the queue is empty or a bound is reached (`maxSteps`, as today), so a cascade of
work is visible step by step and an unbounded cascade is reported, never hidden.

**Isolation.** Each request's phases 1 to 5 are one step: it sees the store as it was at the start of the
step and commits at its end. This is serializable execution, one request at a time. Interleavings of
concurrent requests are a separate question (section 8.3), answered by exploring orders of requests that
arrive at the same time, as `prove` explores orders of simultaneous events today.

## 6. Hand-written code: stand-ins

A contract whose `realisation` is `hand` cannot be evaluated. Rather than stopping or guessing, the
simulator uses a **stand-in**, and the trace marks it:

| Stand-in | What it gives | When |
|---|---|---|
| `examples` | The output of the contract's example whose inputs match | The input matches an example exactly |
| `recorded` | The response of a recorded exchange with the same inputs and the same rows read | A recording of the real system covers the input |
| `postcondition` | Any output and change set that satisfies the contract's postconditions | Postconditions are stated as expressions; a single simulation picks one solution and says it picked, exploration branches over a bounded set of them |
| `opaque` | Nothing: the path stops with the outcome `opaque` and the trace names the contract | No other stand-in applies |

A contract may state which stand-ins are acceptable and in what order. A trace that used any stand-in says
so in its summary, and a claim evaluated on such a trace is at most *supported*, never *verified*, because
part of the behaviour it relied on was not specified.

## 7. The trace and its provenance

A request trace is a tree of nodes, one per phase, function call, decision-table hit, guard, load, write,
event and nested request, each with its inputs and its result. Every effect carries **provenance**: the
node that produced it, and through it the decisions and the rows and fields that were read.

```jsonc
{ "step": 4, "request": { "contract": "place-order", "inputs": { ... }, "principal": "alice", "tenant": "t-a" },
  "admission": { "alternative": 0, "membership": "tenant", "capabilities": ["orders-write"], "via": ["role:buyer"] },
  "nodes": [
    { "id": "n7", "kind": "call", "function": "apply-coupon", "args": { ... }, "result": "-8.40",
      "reads": ["coupon[t-a,SPRING].percent", "coupon[t-a,SPRING].min-total"], "children": ["n8"] },
    { "id": "n8", "kind": "table", "table": "coupon-rules", "row": 2, "policy": "first" },
    { "id": "w3", "kind": "write", "op": "update", "record": "coupon", "key": ["t-a", "SPRING"],
      "set": { "uses": 42 }, "from": ["n12"] }
  ],
  "events": [ { "event": "order-placed", "payload": { "order": "o-301" }, "from": ["n15"] } ],
  "standIns": [ { "contract": "send-confirmation", "kind": "recorded", "exchange": 88 } ],
  "outcome": "ok", "response": { "order": "o-301", "total": "80.55" } }
```

- The evaluator of the function core produces the nodes. Instrumentation does not change the meaning:
  the result of an instrumented evaluation is the result of `eval` (a theorem, section 9).
- The trace is a value Exegra stores like any simulation result. `exegra simulate` prints the tree; the
  request log shows the request as one line that expands to the tree; the application shows the tree
  beside the scene, and the visualizer animates the dispatch steps as it animates message flows today.

## 8. The questions

### 8.1 Why

`exegra why --trace <file> <node or field>` walks provenance backwards from a write, an event or an output
field: the decisions that produced it, the rows and fields they read, and the requests that wrote those
rows earlier in the run. The answer is a slice of the trace, not a new simulation.

### 8.2 What if

`exegra simulate ... --compare <change>` runs the same request twice: once as specified and once with a
change applied (a function or table edited through a transaction that is not saved, a parameter, another
world state). The two traces are aligned by node path and the difference is reported: decisions that took
another branch or row, writes that differ, events that appear or disappear, a different outcome.

### 8.3 For all

A **request class** names a contract, a set of principals and tenants, and a domain for each input
(enumerated values, or a bounded range), over a set of world states (enumerated, or generated within
bounds: at most N rows per record). A claim over it states a property of every resulting trace or final
store:

- **store invariants**: no stock below zero, no coupon used past its limit, every order's total equals
  the sum of its lines;
- **isolation**: a request made in tenant `t` reads and writes only rows of `t` (unless its contract is
  platform-scoped);
- **admission**: a principal without a capability is refused, whatever the inputs;
- **effects**: every admitted request of the class raises the event, or never writes the record.

Evaluation enumerates the class in Lean, with the request step of section 9, when the class is finite and
small enough; otherwise it samples and the result is *supported* with the sample size in its scope.
Concurrent requests are explored by also permuting requests that arrive at the same time, so a lost
update or an overspent limit appears as a concrete counterexample trace.

## 9. The semantics in Lean

The request step is defined beside the function core (`formal/Exegra/Fn/`) and the behaviour calculus
(`Core/Behav`), reusing both:

```lean
structure World where
  store : Store                 -- rows per record, per tenant
  cfg   : Cfg                   -- the machines' configuration (Core/Behav)
  queue : Queue                 -- requests and events, ordered by (time, seq)
  clock : Int

inductive Outcome where
  | ok (response : Val) | refused (kind : String) (why : Refusal) | error (name : String)
  | opaque (contract : String)

/-- One request, phases 1 to 5: admission, inputs, derivation, commit, response. -/
def request (spec : Spec) (w : World) (r : Req) : Outcome × Store × List Entry × Trace := ...

/-- One step of the run: deliver the head of the queue (an event to the machines, or a request). -/
def step (spec : Spec) (w : World) : Option (World × StepTrace) := ...
```

The theorems that make the simulation trustworthy, all generic:

| Theorem | Statement |
|---|---|
| Refusal is inert | A request refused in phases 1 to 4 leaves the store unchanged and queues nothing |
| Atomic commit | The store after a request is either the store before it or the store with its whole change set applied |
| Rules preserved | If the store satisfies every record rule before a request, it does after it |
| Row access respected | Every row a request reads satisfies the tenant scope, the contract's row access and the record's row policies |
| Tenant isolation | A request scoped to tenant `t` writes only rows of `t` (from the above and the change-set check) |
| Instrumentation is faithful | The result of an instrumented evaluation equals `eval`'s result |
| Determinism | With deterministic stand-ins, a run is a function of its world state and its queue |
| Behaviour calculus unchanged | A run with no requests is a run of the behaviour calculus, step for step |

## 10. Relation to the performance simulation

The performance simulation (simulation.md, "Resources, workloads and performance") times requests through
resources; this design gives the same requests their meaning. They share the queue and the request
classes: a request step may later also hold resources and take time. Until then the business simulation
runs in logical time and the performance simulation abstracts what a request decides.

## 11. Limits

- A simulation is as complete as the specification. Where logic is hand-written, the trace shows a
  stand-in or stops `opaque`; it never invents behaviour.
- The store is a logical model of rows, constraints and policies, executed serializably. It is not a
  database: isolation levels weaker than serializable, locking and query plans are not represented.
  Concurrency bugs that need them are found by exploring orders of requests, which covers lost updates and
  write skew between whole requests, not anomalies inside one.
- Time is logical, as in the rest of the simulator.
- "For all" is bounded: a class and its world states are finite, and a result states its bounds.

## 12. Order of work

1. The function core in Lean (business-language.md, section 9, first steps).
2. The change-set type and the generic commit; derivations whose `decide` returns a change set.
3. World states: the kind, its checks, and a store in the simulator configuration.
4. The request step in Lean, phases 1 to 5, with the theorems on refusal, atomicity, rules and row access;
   requests as scenario steps; `exegra simulate --contract`.
5. The instrumented evaluator and the trace with provenance; `why`.
6. Dispatch to machines and triggered contracts; nested synchronous calls.
7. Stand-ins: examples and postconditions first, recorded exchanges once their construct exists.
8. What-if comparison.
9. Request classes and store claims; enumeration in Lean; permutation of simultaneous requests.

## 13. Open questions

- **Calls during `decide`.** Whether a synchronous call belongs inside a pure decision at all, or only in
  the derivation's load (a read) and after commit (a command). Allowing it inside `decide` makes `decide`
  depend on another contract's response, which the core would see as an input supplied by the derivation.
- **Generated world states.** How rows are generated within bounds so that references and constraints
  hold by construction (a small solver over the record rules, or enumeration with pruning).
- **Postcondition stand-ins.** How rich postconditions may be while a bounded set of solutions can still be
  computed.
- **Events from writes.** Whether a write to a record can raise an event by declaration (an outbox rule on
  the record), so that a decision does not have to emit it explicitly.
