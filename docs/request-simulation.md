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
write = Insert{record, row} | Update{record, key, set, version?} | Delete{record, key}
                                 // row, key and set are list<field-value>; a field-value is {field, value: cell}
```

(As built, section 14: the change-set types are declared by the specification under these ids and held to
this exact shape, and a field value is a `cell` rather than a value of the field's own type.)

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
   entitled by the tenant's plan and not gated off by a flag. A refusal records, for every alternative,
   the first condition that failed.
2. **Inputs.** Every input is checked against its type and constraints. A failure refuses the request at
   this phase (as built: a refusal, not a contract error, since a contract need not declare one).
3. **Derivation.** The contract's derivation runs with the store as its load contract:
   - `needs` gives the rows to load; loading applies the tenant scope and every `rowAccess` entry of the
     contract and every row policy of the record, so a request reads only what the specification says it
     may;
   - `decide` is evaluated by the function core, recording every call (section 7);
   - the need loop and the retry loop are those `runDerivation` already defines, with their bounds.
4. **Commit.** The change set is applied atomically. A key, unique or reference violation, a version that
   does not match, or a row no longer there is the derivation's `conflict`, retried within `retries`; any
   other broken rule (a type, a constraint such as a minimum, a tenant) is a change set that is wrong in
   itself, refused outright as the contract's `fault` without a retry. Nothing of a failed commit is kept.
   (Corrected as built: a failed check was listed as a conflict, but deciding again against a serializable
   store gives the same change set, so retrying it can never succeed.)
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
| Refusal is inert | A request that ends without a response (refused, or an error of its derivation or commit) leaves the store unchanged and queues nothing |
| Atomic commit | The store after a request is either the store before it or the store with its whole change set applied |
| Rules preserved | If the store satisfies every record rule before a request, it does after it |
| Row access respected | Every row a request reads satisfies the tenant scope, the contract's row access and the record's row policies |
| Tenant isolation | A request made in tenant `t` changes no row of another tenant and no shared row (as built: proved from the commit, which writes per-tenant records only in `t`, not from row access) |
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

## 14. As built (phase 1: steps 2 to 4)

Steps 2 to 4 of section 12 are built, without requests as scenario steps and without dispatch.

| Part | Where |
|---|---|
| Store, record rules, change sets, generic commit | `formal/Exegra/Req/Store.lean` |
| Request step (phases 1 to 5), `World` and `step` | `formal/Exegra/Req/Step.lean` |
| JSON format, `req.run` and `req.checkState` | `formal/Exegra/Req/Json.lean`, `formal/Exegra/Api/Req.lean` |
| Change-set types and store derivations (validation) | `src/core/change-set.js`, wired into `src/core/derivation.js` |
| World states (validation, conversion to the store) | `src/core/world-state.js` |
| Request simulator and phase tree | `src/core/request-sim.js`, `exegra simulate --contract` |
| Query terms: evaluation, `load` over them, `req.query` | `formal/Exegra/Req/Query.lean`, `Step.lean`, `Json.lean` |
| Query terms: checking and lowering, `simulate --query` | `src/core/query-term.js`, `src/core/request-sim.js` |
| Shop fixture and tests | `tests/fixtures/request-sim/shop/spec.jsonc`, `tests/core/request-sim.test.js` |

**Store derivations.** A derived read or command that names no `load` contract loads from the store; a
command then names no `commit` either and commits generically. `rows` maps each parameter of `decide` that
takes rows to a record; the parameter is `list<S>` for a struct `S` of fields of that record, with the same
names and types. `needs` reads inputs only and gives `list<need>`, where `need` is `{record, field, value:
cell}`: the rows of the record whose field has the value. A command's `decide` gives a `change-set`, or a
struct with `changes: change-set` beside exactly the contract's outputs; `conflict` names the contract error
a commit conflict becomes. Codes: `derivation.store`, `change-set.type`.

**Change sets.** The built-in types (`cell`, `field-value`, `write`, `event-out`, `call-out`,
`change-set`, `need`) are declared by the specification under those ids, because a function can only
name declared types, and `change-set.type` holds each to its built-in shape, field for field, since the
Lean step reads them by position. A written value is a `cell` (text, integer, number, bool or absent),
converted to the field's type at commit; a cell that does not convert is a type violation.

**World states.** `worldStates` holds `basedOn`, `rows` (record id to a list of rows, each with `tenant`
for a per-tenant record), `principals` (id, scheme, roles each in a tenant or platform-wide) and `tenants`
(id, plan, flags). `basedOn` replaces rows of the same record, tenant and key, and principals and tenants
of the same id. Codes: `world-state.based-on`, `world-state.row` (unknown record or field, a value not of
its type), `world-state.tenant` (an undeclared tenant or flag), `world-state.rule` (any broken record rule,
found by the Lean `violations` function, the one the commit uses). The simulator refuses a state with a
violation before any request runs.

**The request step.** Admission reads schemes, `membership`, `roles`, `requires` through roles held in
the tenant or platform-wide, plans (and `core` capabilities) and flags. Load applies, per row: the
request's tenant for a per-tenant record read by a contract with `tenantScope: request`, every `rowAccess`
entry of the contract for that record, and the record's row policies that govern reads (`for` absent,
`all` or `select`): with none every row passes, otherwise some permissive policy and every restrictive one
must hold. A row policy kind takes part only through its new `means` (`tenant` or `principal`): the
column equals the request's tenant or principal. A decide error variant becomes the contract error of the
same words; an evaluator fault, or a change set the commit refuses outright, is the contract's `fault`.

**Proved** (Lean 4, no `sorry`, no `native_decide`, no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`), for every system, store and request:

| Theorem | Statement |
|---|---|
| `request_refusal_inert` | `(request sy s rq).outcome.isOk = false → (request sy s rq).store = s ∧ (request sy s rq).queued = []` |
| `request_atomic` | `(request sy s rq).store = s ∨ ∃ x, (request sy s rq).committed = some x ∧ applyWrites sy.schema rq.tenant s x.writes = .ok (request sy s rq).store` |
| `request_rules_preserved` | `rulesOk sy.schema s = true → rulesOk sy.schema (request sy s rq).store = true` |
| `request_row_access` | `sy.contract? rq.contract = some c → ∀ r ∈ (request sy s rq).loaded, r ∈ s ∧ visible sy.schema (ctxOf c rq) c.rowAccess r = true` |
| `request_tenant_isolation` | `rq.tenant = some x → others x (request sy s rq).store = others x s` |
| `commit_rules`, `commit_applies`, `commit_others` | the same three facts for one commit |

How strong they are: rules preserved holds because the commit checks every rule on its result, so it
says the check is not bypassed on any path (retries included), not that a decision is correct. Row access
says every row loaded in every round and every retry passed `visible`; whether `visible` is the right
reading of the specification is tested, not proved. Atomicity and tenant isolation rest on lemmas about
`applyWrites` and are the substantive ones.

**Tested, not proved**: that the JavaScript translation (inputs, rows, the contract, error names) is
faithful; the shop scenarios (an admitted order, refusals at admission and inputs, row access hiding
another customer's cart and another tenant's rows, a conflict retried to its bound, a constraint violation
refused at commit, a broken world state reported and refused).

**Corrections to the design** (made in sections 4 and 5 above): a failed check is not a conflict; an
input failure is a refusal rather than an `invalid` error; admission records every alternative's reason;
tenant isolation is proved from the commit, not derived from row access.

**Limits of what is built.**

- Isolation is serializable and a conflict retry decides again against the same store, so within one
  simulated request a conflict always repeats until `retries` is spent. It becomes meaningful once
  several requests share a run.
- Dispatch (phase 6) is not built: committed events and calls are returned as the request's queued
  entries and nothing reacts to them. `World` holds the store, queue and clock, without the machines'
  configuration, and `step` delivers only requests (EX-56). Requests are not scenario steps yet (EX-57).
- The store holds text, integers, numbers, booleans and enum values; references to one-field keys only;
  every delete is a restrict; write-side row policies and parameterised row policy kinds are not applied
  (EX-59). Grants, delegations, token scopes and other tenant sources are not admitted (EX-60).
- `decide` is evaluated as one call: no provenance and no `why` (EX-53). Stand-ins (EX-54), what-if
  (EX-55) and request classes with for-all (EX-58) are not started.

```
$ exegra simulate --project shop --contract place-order --state before-sale --as alice --tenant t-a \
    --input '{"order":"o-301","cart":"c-17","coupon":"SPRING"}'
request place-order as alice in t-a on before-sale
|- 1 admission: admitted by alternative 0 via member of t-a, orders-write (role buyer)
|- 2 inputs: valid
|- 3 derivation: 3 rounds
...
|- 4 commit: 6 writes applied atomically
`- 5 response: ok order "o-301", total 7560
     queued event order-placed {order "o-301"} (not dispatched)
```

### 14.1 Query terms (phase 2)

A store derivation can state what it loads as **query terms** under `loads`, beside or instead of
`needs`. A term is relational: each construct is one clause of SQL, so a backend can compile it.

| Construct | Form | SQL |
|---|---|---|
| source | `from: "cart-line", as: "line"` | `FROM cart_line line` |
| join | `join: [{as: "product", along: "line.sku"}]`: the record `line.sku` refers to, on its one-field key | `JOIN product ON product.sku = line.sku` |
| filter | `where: [["line.cart", "=", {input: "cart"}]]`; a list is a conjunction, with `{and}`, `{or}`, `{not}` and `{isNull: column}`; an operand is a column, `{input: name}` or `{value: v}` at the type of the other side; `= != < <= > >=` | `WHERE` |
| order | `orderBy: ["product.price desc", "line.id"]`, stable | `ORDER BY` |
| limit | `limit: 10` | `LIMIT` |
| output | `select: {sku: "line.sku"}`, or `groupBy` with `aggregates: {n: "count", total: "sum line.price"}` (`count`, `sum`, `min`, `max`) | `SELECT`, `GROUP BY` |

A comparison with an absent value is false, as in SQL. A load states no output: every row of every
source of every tuple the term gives is loaded, once, in store order, and handed to `decide` through
`rows` like the rows a need names. Output is for `exegra simulate --query`. Code: `derivation.query`
(an unknown record, alias or field, a join along a field that is not a reference to a one-field key, two
sides that do not compare, an order on a type without one, `sum` of a non-number, an output in a load).

**In Lean** (`formal/Exegra/Req/Query.lean`): `Query` (`scan`, `join`, `filter`, `order`, `limit`),
`Pred`, `Operand`, `Agg` and `Select`; `evalQ` gives tuples and `evalSelect` the output rows. Every
read goes through a visibility test, and the request step passes `visible`, the test its load phase
already applied to needs. `load` now takes the request's inputs and the contract's query terms, and
`Deriv.needs` is optional.

| Theorem | Statement |
|---|---|
| `evalQ_sound` | `t ∈ evalQ E q → ∀ r ∈ t, r ∈ E.s ∧ E.vis r = true`: joins and filters read no row the test refuses |
| `request_query_reads` | `∀ t ∈ evalQ (qenv sy.schema (ctxOf c rq) c.rowAccess s ins) q, ∀ r ∈ t, r ∈ s ∧ visible sy.schema (ctxOf c rq) c.rowAccess r = true` |
| `request_row_access` | unchanged in statement; its proof now covers the rows query terms load |
| `request_tenant_reads` | `sy.contract? rq.contract = some c → c.tenantScoped = true → ∀ r ∈ (request sy s rq).loaded, ∀ R, sy.schema.rec? r.record = some R → R.perTenant = true → r.tenant = rq.tenant`: a request scoped to its tenant loads no row of a per-tenant record from another tenant, by needs or by query |

`request_tenant_isolation` is about writes and is unchanged; the new tenant theorem is its counterpart
for reads.

**CLI.** `exegra simulate --query JSON --state S [--as P] [--tenant T] [--contract C]` evaluates one term
with its output on the Lean core (`req.query`), reading as the principal in the tenant (with `--contract`,
through that contract's row access and tenant scope):

```
$ exegra simulate --project shop --state before-sale --as alice --tenant t-a --query \
    '{"from":"cart-line","as":"line","join":[{"as":"product","along":"line.sku"}],
      "groupBy":{"cart":"line.cart"},"aggregates":{"lines":"count","units":"sum line.quantity",
      "dearest":"max product.price"},"orderBy":["line.cart"]}'
query from cart-line line join product on line.sku order by line.cart
as alice in t-a on before-sale
read 5 rows, 2 results
  cart "c-17", lines 2, units 3, dearest 3400
  cart "c-18", lines 1, units 2, dearest 3400
```

The shop fixture's `cart-value` contract loads by a query term alone (no `needs`): lines of the cart joined
to the cart and to their products. For alice it answers 8400; for bob, whose row policy hides alice's
cart, the join drops every line and no row is loaded.

**Limits of query terms.** Inner joins only, along references to one-field keys; no `offset`, `having`,
`distinct`, subqueries, pattern matching, `in` lists or set operations; `sum` is exact over numbers and
`min`/`max` use the core's total order. Terms are evaluated naively over the store (no indexes). Their SQL
for SQLite and PostgreSQL, `exegra simulate --backend`, and the checks against the real engines are in
docs/store-sql.md.

