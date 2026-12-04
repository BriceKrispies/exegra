# The Spec IR (design)

Status: **proposed design, container version 1.1.0; the stored container's validator, the op
catalogues, binding packs as data, the tier classifier and the spelling sidecar schema are built**
(`src/core/spec-ir.js`, `src/core/spec-ir-catalogue.js`; sections 3, 9, 10 and 11). Version 1.1
closes the gaps a first lift of real code found (EX-76): exact `means` for host primitives, tiers
per outlined unit, an `unrepresented` tier, checked op catalogues and member references, packs as
data, per-capability opaque ops, a spelling profile with defaults and rules, and the ops the lift
needed. Everything else here (effects and handlers in Lean,
the type additions, the capability library, the structure dialects, the plugins) is design, tracked
under EX-68: effects and handlers EX-70, type additions EX-71, capability library EX-72, the
TypeScript plugin EX-73, the UI, view and style layer EX-74, the SQL plugin EX-75.

The Spec IR is the language-neutral representation between Exegra's surface (records, contracts,
functions, machines, screens) and target languages. A target-language **plugin** lifts existing code
into it and lowers it back out, byte for byte. The IR's meaning is Exegra's pure total core
([business-language.md](business-language.md)) extended with algebraic effects and handlers; its
stored form is one generic op container; its vocabulary for the outside world is a standard library
of **capabilities** with contracts; and everything about how a program is spelt in a particular
repository lives in a separate **spelling layer** that carries no meaning.

Examples use an invented shop (orders, lines, shipments) and a lending library (members, books,
loans).

## 1. Decisions

The design merges three candidates: an *effects-first* calculus (the core plus algebraic effects),
a *layered-dialects* design (one generic stored op form, dialects at several levels, a census per
dialect) and a *capability-first* design (a standard effect library with contracts, UI and style
declarations, a spelling layer). Where they disagreed:

| # | Question | Choice | Why |
|---|---|---|---|
| 1 | The IR's core | Direct-style `perform` / `handle` with row types, meaning given by interaction trees | One calculus. A monadic `Prog[E] T` value is the same free monad as an interaction tree; direct style is what source code looks like, so lift and lower stay close to the text |
| 2 | Stored format | One generic op container `{op, uid, args, attrs, regions, ty}` | Uids, provenance, diffing, rename, impact and spelling anchors are written once for every dialect. A new capability or structure kind is a new dialect, not a new storage format |
| 3 | A stored low imperative level | **None.** Low ops exist only inside a plugin's lifter | A stored low level is target code in JSON: counted as covered, means nothing. With `st`, `fail`, `div` and closures most of it has a neutral form; what cannot be raised becomes an explicit `foreign` item |
| 4 | First-class functions in Lean | Stored as closures; given meaning by defunctionalisation; fuel only where a closure crosses a binding or foreign boundary | Defunctionalisation plus strict positivity gives a first-order program the existing structural totality check accepts |
| 5 | Generics | Stored polymorphic; checked by instantiation at each use | One declaration per source declaration (byte-exact output, renames). Evaluation needs no types |
| 6 | Structure (routes, tables, views) | Declaration shapes stored as structure dialects, each elaborating to core and capability terms | Plugins and reviewers get something to point at; nothing structural needs new Lean semantics |
| 7 | UI components | Elm-style component (props, state, messages, `update`, `view`, keyed subscriptions); callback props are output ports | View purity and total `update` are provable; messages fit the defunctionalisation argument |
| 8 | Styles | Typed style sheets with identity (classes, tokens, themes) | A class or token rename reaches markup and sheet together; dead and misspelt classes are detectable |
| 9 | Untagged and nullable unions | Tagged sums in meaning; representation in spelling; a three-way sum where code tells `null` from absent | Meaning must not depend on a target's tagging scheme. Wire shape belongs to the `json` codec |
| 10 | Numbers | `f64` is a separate core type, kept out of business functions by a lint claim | Faithfulness needs IEEE where code uses it; every mainstream target has doubles |
| 11 | Effect vocabulary | The capabilities are the standard effect library; host-specific effects fold into plugin binding packs | One vocabulary, each entry with a contract and a Lean model or an explicit `assumed` marker |
| 12 | How targets lower effects | By handler resumption class; a profile chooses the spelling within the class | The class is the target-neutral fact; parameter versus dependency record versus ambient call is repository style |
| 13 | Library calls | Bindings in plugin packs, held as data. A binding with an `exact` `means` is lifted to the op it means (neutral); a `domain` means only where the lifter shows the argument is in the domain; one without stays a typed `lib` op (library-bound) | Tiers become mechanical and promotion is one-way: add `means`, re-lift, and the uses turn neutral |
| 14 | Hand-written residue | `foreign` items: typed, with a contract, an anchor and a reason from a closed list; the lifter outlines the smallest offending expression | Keeps the residue at expression size, not file size |
| 15 | Spelling and layout | A sidecar per module that records deviations only, against a repository profile: formatter-implied layout, per-project defaults, local context rules | It carries no meaning, so it is stored beside the module and meaning diffs stay clean; without defaults a sidecar restates every formatter-visible detail and becomes a second program |
| 16 | Identity below declarations | Every op has a uid derived from its parent's uid and its role path, recorded when moved | One rule for all ops; the store stays small and diffs stay quiet |
| 17 | Versioning | A container version plus a version per dialect; a dialect bump ships an upgrade function | Capabilities and structure kinds grow at different speeds |
| 18 | Lowering driver | Plugin sets with capability tables and precise refusals, plus generic legalisations between neutral dialects | A target with a small table still works where a neutral lowering exists, and refuses before generating anything where none does |
| 19 | Coverage measure | Four tiers (neutral, library-bound, foreign, unrepresented) computed from the stored IR per outlined unit (a declaration, closure, statement or record member) | One library-bound expression taints its smallest unit, not a whole factory. Section 9 |
| 20 | Concurrency | Structured operations (`par`, `race`, `timeout`) as `async` capability ops; interleaving exploration by a multi-shot handler in the simulator only | Targets get structured concurrency; exploring interleavings stays a spec-side tool |
| 21 | Errors | `fail<e>` (never resumes) for declared failures; `fault` for defects, handled only by `bracket` and entry points | |
| 22 | Op names | Every dialect declares a catalogue (name, arity, region shape, attributes, result type, the version that added it); the validator refuses an op outside it | Without it a misspelt or invented op validates and counts as neutral |
| 23 | Host primitives | Number parsing, URL parsing and serialisation, and a fixed subset of date strings are core or capability ops with exact meaning, so the bindings that spell them get `means` | Their behaviour is specified to the character by ECMA-262 and the WHATWG URL Standard; leaving them unbacked made ordinary code library-bound |
| 24 | Lifter gaps | An `unrepresented` tier, separate from `foreign` | Foreign is a reviewed escape with a contract; a gap is a lifter defect to be closed, and must not be hidden as either |

## 2. Layers

| Layer | Holds | Meaning from | Stored |
|---|---|---|---|
| L0 core | types, pure total terms, the primitive catalogue | Lean (`formal/Exegra/Fn/`), extended | yes |
| L1 effects | `perform`, `handle`, closures, `fix`, row-typed function types | Lean interaction trees and handler folds | yes |
| Capabilities | the standard effect library: effect signatures, capability types, contracts | a Lean model per capability, or `assumed` | yes, as dialects |
| L2 structure | modules, interfaces, records and schemas, routes, events, components, sheets, configs, resources, migrations | elaboration into L0, L1 and capability terms, plus declared invariants | yes, as dialects |
| Bindings | library packages a plugin knows: opaque types and typed operations | none (typed only), unless `means` maps an entry to a capability or core term | yes, as `lib` dialects |
| L3 spelling | a repository profile (formatter, defaults, local rules) and per-site deviations, layout facts, names and residue | the plugin; carries no meaning | the profile per area, the rest in a sidecar per module |
| Low | imperative and host-only ops (`low.imp`, `low.js`, ...) | the host language | **never**: only inside a plugin's lifter |

Two IR documents equal on everything but L3 are the same program. The semantic hash covers L0, L1,
capabilities, L2, bindings and dialect versions, never L3.

## 3. The stored container

Every construct at every layer is an op. A module is a header and a list of declarations. The
typed definition below is the normative shape; `src/core/spec-ir.js` checks it (`validateModule`).

```ts
type Uid = `u-${string}`;            // an Exegra uid: "u-" and 12 hex digits of SHA-256 of the birth site

type Module = {
  ir: string;                        // container version, semver ("1.1.0")
  uid: Uid;
  path: string;                      // logical module path; the plugin maps it to files
  dialects: Record<string, string>;  // every dialect the module uses, with its version (semver)
  imports: Array<{ module: Uid; names: Uid[] }>;  // names: declarations and the members (fields, variants) used here
  decls: Decl[];
  unrepresented?: Gap[];             // source the lifter could not represent (section 11.3)
};
type Gap = { uid: Uid; anchor: Anchor; construct: string; lines?: number; note?: string };

type Decl =
  | { kind: "type";    uid: Uid; params: TyParam[]; ty: Ty }
  | { kind: "effect";  uid: Uid; params: TyParam[]; ops: EffOp[] }
  | { kind: "fn";      uid: Uid; params: Param[]; ret: Ty; row: Row; scheme?: Scheme; body: Region }
  | { kind: "handler"; uid: Uid; handles: Uid | string; row: Row; clauses: Clause[] }
  | { kind: "const";   uid: Uid; ty: Ty; value: Op }
  | { kind: "struct";  uid: Uid; dialect: string; entity: string; body: Op[] }
  | { kind: "binding"; uid: Uid; pack: string; symbol: string; ty: Ty; row: Row; means?: Means }
  | { kind: "foreign"; uid: Uid; ty: Ty; row: Row; contract: Contract; anchor: Anchor; because: ForeignReason };

type Op = {
  op: `${string}.${string}`;         // dialect.name: core.fold, eff.perform, cap.persist.rel.load, struct.ui.el
  uid?: Uid;                         // omitted when derived from the parent uid and role path
  args?: Array<Op | { ref: string } | { lit: unknown }>;
  attrs?: Record<string, unknown>;
  regions?: Region[];                // nested bodies with binders: lambdas, handler clauses, branches
  ty?: Ty;
};
type Region = { params: Param[]; body: Op[] };
type Param  = { uid: Uid; ty: Ty };  // the binder's name is spelling
type Row    = { effects: string[]; tail?: string };
```

An op's dialect is everything before its last dot (`cap.persist.rel.load` is op `load` of dialect
`cap.persist.rel`).

**References.** `{ref}` names a declaration, a member or a binder by uid. Binders (parameters, region
parameters, `let` names) have uids like any other element, derived from their region's role path, so
a reference never depends on a name. Field access is an op (`core.get` with the field's uid in
`attrs.field`), not a dotted string. Member references are checked (section 3.6).

**Types in JSON.** A type (section 4) is an object with a kind `k`: an atom (`unit`, `bool`, `num`,
`f64`, `str`, `bytes`, `instant`, `date`, `duration`, `zone`, `uuid`, `dyn`); `{k: "int", lo?, hi?}`;
`{k: "dec", scale}`; `{k: "list" | "set" | "option", of}`; `{k: "map" | "omap", key, value}`;
`{k: "result", ok, err}`; `{k: "record", fields: [{uid, ty, optional?}]}`;
`{k: "sum", variants: [{uid, ty}]}`; `{k: "refine", of, pred}`; `{k: "named" | "abstract", ref, args?}`;
`{k: "var", name}`; `{k: "fn", params, ret, row}`; `{k: "foreign", binding: "package.Type"}`.

**Literals.** `{lit}` holds a JSON value. Decimals, instants and other values JSON cannot carry
exactly are written in the canonical text form of their type, with `ty` on the enclosing op.

**Dialect classes.** Dialects are registered with a class that decides what may be stored and how ops
count:

| Class | Examples | Stored | Tier of its ops |
|---|---|---|---|
| `core` | `core.let`, `core.case`, `core.fold`, `core.add`, `core.regex-match` | yes | neutral |
| `effect` | `eff.perform`, `eff.handle`, `eff.clo`, `eff.apply`, `eff.fix` | yes | neutral |
| `capability` | `cap.time.now`, `cap.persist.rel.load`, `cap.ui.host.focus` | yes | neutral, except ops its catalogue marks opaque (raw SQL text, a raw style declaration, `host`) |
| `structure` | `struct.http.route`, `struct.data.record`, `struct.ui.component`, `struct.style.rule` | yes | neutral |
| `binding` | `lib.ts.pdf-render.text`, `lib.ts.object-store.put` | yes | library-bound |
| `low` | `low.imp.while`, `low.js.typeof`, `low.js.proxy` | **no**: the store rejects it | never counted |

**The stored-form guard.** The validator rejects a module that contains a `low` op, an op of an
unregistered dialect, an op whose dialect is missing from the header, or an op its dialect's
catalogue does not declare (section 3.5). That rule is what keeps
coverage honest: nothing the lifter could not raise is ever stored as if it were meaning.

**Capability ops versus `perform`.** A capability op is written as itself (`cap.time.now`), so a
plugin's table and the tier classifier read it without looking inside attributes. `eff.perform`
is for effects declared in the program (`attrs.effect` and `attrs.op` are uids of an `effect`
declaration and its operation). Both are the same construct in meaning: a request to the innermost
handler of that effect.

**Row labels.** A row lists effects by name: a capability by its dialect name (`cap.persist.rel`), a
binding pack by its dialect name (`lib.ts.pdf-render`), a declared effect by its uid. A `tail` is a
row variable.

### 3.1 A small example

The shop's `order-total` folds an order's lines. Names are spelling, so none appear:

```json
{
  "ir": "1.1.0", "uid": "u-5d0c2a9e1b47", "path": "shop/pricing",
  "dialects": { "core": "1.0.0" },
  "imports": [{ "module": "u-8e7d6c5b4a39",
                "names": ["u-2e8a7b6c5d4f", "u-3c1d9e0f7a6b", "u-4f5e6d7c8b9a", "u-6a7b8c9d0e1f"] }],
  "decls": [{
    "kind": "fn", "uid": "u-7a13c0de5f21",
    "params": [{ "uid": "u-1f00a2b3c4d5", "ty": { "k": "named", "ref": "u-2e8a7b6c5d4f" } }],
    "ret": { "k": "dec", "scale": 2 }, "row": { "effects": [] },
    "body": { "params": [], "body": [
      { "op": "core.fold",
        "args": [ { "op": "core.get", "args": [{ "ref": "u-1f00a2b3c4d5" }], "attrs": { "field": "u-3c1d9e0f7a6b" } },
                  { "lit": "0.00" } ],
        "regions": [{ "params": [{ "uid": "u-9b2c3d4e5f60", "ty": { "k": "dec", "scale": 2 } },
                                 { "uid": "u-0a1b2c3d4e5f", "ty": { "k": "named", "ref": "u-4f5e6d7c8b9a" } }],
                      "body": [{ "op": "core.add", "args": [
                        { "ref": "u-9b2c3d4e5f60" },
                        { "op": "core.get", "args": [{ "ref": "u-0a1b2c3d4e5f" }], "attrs": { "field": "u-6a7b8c9d0e1f" } } ] }] }] }
    ] }
  }]
}
```

The sidecar holds `order-total`, `order`, `acc`, `line`, that the fold printed as `reduce` or as a
`for...of` loop, and where its comments sat.

### 3.2 Serialisation

- A module is one JSON document. Keys are written in the order of the typed definition above; arrays
  keep their order, which is meaning for `decls` only as far as declaration order is meaning in the
  target (it is recorded, so lowering reproduces it).
- Absent optional fields are omitted, never `null`. An op with no `args`, `attrs`, `regions` or `ty`
  is just `{ "op": ... }`.
- The semantic hash is SHA-256 over the canonical JSON (sorted keys, no whitespace) of the module
  with its spelling sidecar removed. A derived op uid is not written, so it does not enter the hash
  until it is recorded.
- The spelling sidecar is a second JSON document per module, keyed by op uid (section 10).

### 3.3 Identity

Declarations, members (fields, variants, parameters, effect operations, handler clauses), binders and
every op have uids, using Exegra's existing identity rule ([model-and-format.md, Identity and
spelling](model-and-format.md#identity-and-spelling)): a uid is derived from where an element was
born, and recorded once when it moves. For an op, the birth site is its parent's uid and its **role
path** within the parent (`body/2/args/0`). A derived uid is computed on read; it is written to the
op (and to the identity table) only when an edit or a raise moves the op, so an unedited module
carries uids only on its declarations, members and binders.

References are by uid; names are spellings. A field rename therefore reaches every use in every
module and every target file, including library-bound code, and is one step in a revision.

Inserting an op shifts the role paths of its later siblings. The store records the uids of shifted
siblings that are referenced from outside their declaration (by a spelling anchor, a claim, an
identity record); unreferenced ops keep deriving, which is safe because nothing points at them.

### 3.4 Versioning

The container has a semver (`ir`). Every dialect has its own semver: `core`, `eff`, each capability,
each structure kind and each binding pack. The module header lists the version of every dialect it
uses. A dialect bump ships an **upgrade function** from the previous version, which the store applies
on read, as revisions replay a schema. A minor version may only add ops or optional attributes; a
major version may change an op's meaning and must ship the upgrade. A plugin declares the container
and dialect ranges it accepts and refuses a newer version rather than guessing. Each catalogue entry
records the dialect version that added it, so a module that uses an op newer than the version its
header declares is refused (`spec-ir.version`).

Container 1.1.0 adds the optional `unrepresented` list; every 1.0.0 module is a valid 1.1.0 module
apart from the catalogue and member checks, which 1.0.0 did not make. The standard dialects are at
1.1.0 (catalogues written down, the additions of section 6.1) and `cap.url` starts at 1.0.0.

### 3.5 Op catalogues

Every dialect that may be stored declares a catalogue: the standard ones in
`src/core/spec-ir-catalogue.js`, a binding pack in its entries (section 9.3). An entry is one
signature line:

```
name/ARITY [{REGIONS}] [@attr:kind[?]]... [@*] [: result] [!]

fold/2 {2} : b                              two arguments, one region binding two parameters
get/1 @field:field : a                      one argument; attribute field is a field uid
date-trunc/1 @unit:day|month|year : instant an enumerated attribute
raw/0+ @* : dyn !                           any arguments, any attributes, opaque
```

- ARITY is `n`, `n+` (at least n) or `n-m`.
- REGIONS is a comma list with one parameter count per region (`*` for any count); `{*}` alone
  means any number of regions. Without braces the op has no regions.
- An attribute kind is `field`, `fields`, `variant`, `variants` (member uids, checked in 3.6),
  `uid`, `str`, `num`, `int`, `bool`, `type` (an IR type), `any`, or an enumeration `a|b|c`. `?`
  makes it optional; `@*` admits attributes the line does not name (structure declarations).
- The result is written in the type notation of section 4; it documents the op and is what the
  checker (EX-71) will use. `!` marks the op opaque (section 9.4).

The validator refuses an op whose name is not in the catalogue (`spec-ir.op-unknown`), whose
argument count is outside the arity (`spec-ir.op-arity`), whose regions differ in number or in
parameter count (`spec-ir.op-regions`), or whose attributes miss a required one, name one the line
does not declare, or hold a value of the wrong kind (`spec-ir.op-attrs`). A structure declaration's
`entity` must be an op of its dialect. A dialect registered without a catalogue accepts no ops.

### 3.6 Member references

An attribute of kind `field` or `fields` must name the uid of a field of a record type, and one of
kind `variant` or `variants` the uid of a variant of a sum type, declared somewhere in the module
(in a declaration, a parameter, a region parameter or an op's type) or listed in an import's
`names` (`spec-ir.field-unknown`, `spec-ir.variant-unknown`). That the member belongs to the type of
the op's argument is the checker's job (EX-71); the validator guarantees only that no reference
dangles, so a rename by uid always reaches every use.

## 4. Types

```
τ ::= unit | bool | int[lo,hi] | num | dec[s] | f64 | str | bytes
    | instant | date | duration | zone | uuid
    | list τ | set τ | map τ τ | omap τ τ                  map is key-ordered; omap is insertion-ordered
    | option τ | result τ τ
    | {l1: τ1, l2?: τ2, ...}                               record, declaration order, optional fields
    | [V1: τ1 | V2: τ2 | ...]                              tagged sum; unit variants carry unit
    | refine τ p                                           subset: a literal set, a range, a pattern
    | named u [τ...]                                       declared type by uid; generic; recursive only if strictly positive
    | α                                                    type variable
    | fn(τ...) -> τ with ε                                 first-class function with an effect row
    | abstract u [τ...]                                    opaque type owned by a capability (a response, a DOM ref)
    | foreign b.T                                          opaque type owned by a library binding
    | dyn                                                  an unknown value: json plus Host(abstract) values

ε ::= <ℓ1, ..., ℓn>  |  <ℓ1, ..., ℓn | ρ>                 effect row with an optional row variable
σ ::= forall α... ρ... . τ                                 prenex schemes, Hindley-Milner with rows
```

- **Records and sums** are as in the core. A sum's runtime representation (tagged by a field,
  untagged and told apart by shape, a string enum, nullable) is spelling; the elaborator refuses an
  untagged representation whose variants overlap.
- **Nothing.** `option τ` covers "may be absent". Where code tells `null` from absent, the lift uses
  a three-way sum (`absent | null | present τ`), never a lossy option. Which of `null`, `undefined` or
  a missing key prints is spelling.
- **Subset enums (refinements).** `refine τ p` covers literal subsets, ranges and patterns, so a
  branch that narrows a loan's state to `{active, overdue}` and a branch that returns the full state
  meet at the parent type. `widen` is an explicit coercion the elaborator inserts.
- **Generics** are stored as schemes on the declaration. The checker instantiates at each use;
  evaluation is untyped (the Lean core gives each type its meaning as a subset of one value domain),
  so polymorphism adds a typing rule and no evaluator change.
- **Functions** are first class and carry an effect row. A function that does not escape (passed
  downward only, the common case) elaborates to the core's second-class `lam`. Escaping closures are
  defunctionalised for the proof (section 7).
- **`dyn`** is JSON with insertion-ordered objects, plus `Host(abstract u)` for values code cannot
  look into. It is read only by `decode<τ>` (giving a `result`) or by a type test that narrows.
- **Opaque types.** `abstract u` belongs to a capability (an HTTP response, an element ref, a blob
  handle): its operations are capability ops, so code using it stays neutral. `foreign b.T` belongs
  to a binding pack: code that carries one in its signature is library-bound (section 9).
- **`f64`** has its own primitives (section 6.2). **Strings** are sequences of Unicode scalar
  values; code-unit views (`length16`, `slice16`, `code-unit-at`) are separate primitives the lift
  uses when the code indexes by code unit. The IR never guesses which.
- **Narrowing is elaboration, not core.** Tag tests, `== null`, `typeof` on `dyn`, key presence,
  discriminant equality, truthiness and `instanceof` on an error sum become `case`, option
  elimination or a `dyn` view with the name rebound in the branch. Truthiness has a definition per
  type (`str`: non-empty; `f64`: not zero and not NaN; `option τ`: present and truthy) and the source
  spelling is kept as a form.

## 5. Terms, effects and handlers

### 5.1 Terms

L0 is the core's term language (`let`, `ite`, `case`, `fold`, `map`, `filter`, `sortBy`, `call`,
`self`, records, sums, options, results, the primitive catalogue). L1 adds:

```
e ::= ...
    | perform ℓ.op(e...)                 request an operation of an effect in the row
    | handle e with H                    run e, answering ℓ's operations with H
    | clo(x: τ...) with ε => e           closure; the second-class lam stays for non-escaping lambdas
    | e(e...)                            apply a closure
    | fix f(x...) => e                   general recursion: typable only when div ∈ ε
    | widen e | decode τ e

H ::= { return x => e, op1(x...; k) => e, ... }    k is the continuation
```

Surface sugar elaborates to these: `try ... catch` is a `fail` handler; `let mut`, assignment, `for`,
`while` and `break` run under a local `st` handler, so a function whose mutation does not escape has
no `st` in its own row; `while` adds `div` unless it iterates a finite collection. Loops are held as
loops, not rewritten into folds the printer would have to undo.

### 5.2 Rows, purity, totality, divergence

A function's type states its row. Rows are polymorphic, so

```
map: forall a b ρ. (list a, fn(a) -> b with ρ) -> list b with ρ
```

needs no effectful twin. A pure business function has the empty row, or `<fail<e>>`: exactly the
core as it is today.

In Lean, evaluating a term with row ε yields an **interaction tree**:

```lean
inductive Itree (E : Sig) (α : Type) where
  | ret : α → Itree E α
  | op  : (o : E.Op) → E.Arg o → (E.Res o → Itree E α) → Itree E α
```

`Itree` is strictly positive, so it is well founded, and a handler is a fold over it that Lean
accepts as total. Building a computation performs nothing; a handler interprets it. For the empty
row `Itree ∅ α ≅ α`, and for `<fail<e>>` it is `Except e α`, which is how existing theorems carry
over. **Divergence** is the effect `div`: `fix`, unbounded `while` and `loop` are typable only with
it, Lean runs such code under a fuel handler, and claims about it are partial correctness.

### 5.3 Handler resumption classes

The checker classifies each handler clause by how it uses `k`. The class, not the effect, decides
how a target lowers it:

| Class | Use of `k` | Typical capabilities | Lowering family |
|---|---|---|---|
| tail-once | resumes exactly once, in tail position | time, random, config, observe, persist, http.client, messaging, ui.host | capability passing: a parameter, a dependency record, or an ambient call |
| never | never resumes | fail, early return, abort | exceptions or returned errors |
| at-most-once | resumes at most once, not in tail position | async suspension, transactions, `bracket`, generators | async/await, try/finally, generators, scoped resources |
| many | may resume more than once | choice, interleaving exploration | **spec-only**: Lean and the simulator run it; every plugin refuses it |

No mainstream target has multi-shot continuations, and production code does not need them. A
capability op states the class of its native handler; a handler written in the IR gets its class
from the checker; a plugin's capability table maps each class to a lowering family, and the profile
picks the spelling inside the family.

### 5.4 Errors and faults

`fail<e>` is the declared-failure effect (class never). `e` is a declared error sum; an error class
in the source is a record type whose class spelling is a form. `fault` covers defects (overflow,
division by zero, out of range, an invariant broken). Business code cannot handle `fault`; only
`bracket` (to release a resource) and an entry point's handler can.

### 5.5 An effectful example

The shop marks an order shipped: it reads the clock, updates a row and fails if the order is gone.

```
fn mark-shipped(id: uuid) -> order with <cap.persist.rel, cap.time, fail<ship-error>> {
  let at = cap.time.now()
  match cap.persist.rel.update-returning(orders, where id == id, set {status: shipped, shipped-at: at}) {
    none      => fail.raise(ship-error.not-found)
    some(row) => row
  }
}
```

`cap.time.now` and `update-returning` are tail-once (a parameter or ambient call in the target);
`fail.raise` is never (a `throw` or a returned error, per profile). In TypeScript the row has no
suspending effect unless the profile binds `persist.rel` as asynchronous, in which case the function
is `async` and each store op is awaited: colour is derived, never written.

## 6. Capabilities: the standard effect library

A capability is a dialect `{id, version, types, ops, laws, model, fidelity}`: types and op
signatures in the IR's type language, laws the provider must respect, and either a Lean model or the
marker `assumed`. Each op also states the resumption class of its native handler. Two rules keep the
library honest:

1. **Two providers.** An op is added only when at least two targets could provide it; everything
   else is a binding.
2. **One meaning.** An op whose meaning differs between targets is split (`text.lower-ascii` versus
   `i18n.lower-locale`) or carries a fidelity note in each plugin's table.

| Capability | Types | Representative ops | Contract (excerpt) | Lean |
|---|---|---|---|---|
| `json` | `json`, `schema<τ>` | `decode`, `encode`, `parse-text`, `print-text` | `decode(encode x) = ok x` | proved in part |
| `time` | `instant`, `date`, `duration`, `zone` | pure: `to-iso`, `parse-iso`, `add-months`, `in-zone`, epoch milliseconds, UTC parts; effect: `now`, `sleep`, `local-zone` | `now` monotone within a run | pure proved; `now` modelled |
| `random` | `uuid` | `uuid-v4`, `bytes(n)` | distinct with overwhelming probability | oracle |
| `crypto` | `key`, `digest` | `sha256`, `hmac`, `sign`, `verify`, `hash-password` | `verify(k, m, sign(k, m))` | **assumed** |
| `st` | `ref τ` | `new`, `get`, `set` | get after set; a local `st` is discharged by its handler | proved |
| `div` | | (marker) | none: partial correctness | fuel |
| `fail`, `fault` | error sums | `raise`, `catch`, `bracket` | `bracket` releases on every exit | proved |
| `async` | `signal`, `fiber`, `abort-controller` | `par`, `race`, `timeout`, `cancel`, `retry(policy)`; abort signals: `abort`, `aborted`, `abort-reason`, `timeout-signal`, `any-signal`, `on-abort` | structured: children end before parents | sequential model; interleavings explored by a many-class handler |
| `persist.rel` | `row<R>`, `query<τ>`, `pred<R>`, `change-set` | `load`, `first`, `exists`, `commit`, `tx(isolation, body)`, `lock`, `set-context(key, value)` (row-level security), `raw` (opaque) | read set, tenant and row-access theorems; atomic commit | modelled and proved (`formal/Exegra/Req/`) |
| `persist.schema` | `record`, `constraint`, `index`, `policy`, `trigger`, `migration` | declarations | constraints are `pred<R>` over row and session | proved where pure |
| `persist.blob` | `object-key` | `put`, `get`, `delete`, `presign` | get after put | modelled |
| `messaging` | `topic<τ>`, `queue<τ>`, `envelope<τ>`, `mail` | `publish`, `send`, `receive`, `ack`, `defer` | at-least-once; outbox law | modelled |
| `http.serve` | `route`, `request`, `response` | (route declarations, section 8) | admission, then the handler | modelled (`Req/`) |
| `http.client` | `request`, `response`, `headers` | `fetch`, `status`, `ok`, `headers`, `header`, `body-stream`, `read-text(max)`, `read-bytes(max)`, `discard` | redirects and timeouts explicit | oracle |
| `identity` | `principal`, `session`, `token` | `current-principal`, `issue`, `verify` | admission rules | proved (`Req/`) |
| `observe` | `span`, `scope`, `counter`, `histogram`, `gauge` | `log`, `span(name, body)`, `span-open`/`span-close`, `attr`, `span-attrs`, `span-status`; instruments: `counter`, `histogram`, `gauge`, `count`, `measure` | observationally inert: erasing it preserves results | proved (erasure) |
| `config` | `env<τ>`, `secret<τ>` | `read` (decoded, typed) | constant within a process | modelled |
| `stream` | `stream<τ>` | `pull`, `map`, `chunk`, `fold` | finite streams fold totally | modelled |
| `i18n` | `message<Args>`, `locale` | `format`, `plural`, `format-number`, `format-date`, `lower-locale` | catalogue complete per locale | checked |
| `ui.host` | `ref`, `storage`, `history`, `layer` | `focus`, `measure`, `observe`, `navigate`, `storage.get/set`, `clipboard`, `define-element` | performed only from `update` and subscriptions | modelled |
| `ui.context` | `context<τ>` | `ask`, `provide` (a reader) | constant below a provider | proved |
| `url` | `url` | `parse`, `serialize`, component reads and `with`, form-urlencoded `form-parse` / `form-serialize`, search parameters | the WHATWG URL Standard, exactly (section 6.2) | **assumed** until modelled |
| `fs`, `process` | `path`, `exit-code` | `read`, `write`, `spawn` | tooling only | oracle |

**Model status.** A model is a state transformer (store, queue, blob), an oracle fed by recorded
answers (clock, random, http.client), or a labelled transition system (async). A claim evaluated on
a run that used only modelled capabilities is *verified*; one that crossed an oracle or an `assumed`
capability is *supported*, the rule request simulation already applies to stand-ins
([claims-and-evidence.md](claims-and-evidence.md)).

Every capability catalogue except `st`, `div`, `fail` and `fault` also has the opaque op `host`
(`@feature` names the feature): the escape for a capability-specific host feature the catalogue
lacks, counted as library-bound (section 9.4).

### 6.1 Catalogue additions in 1.1

The first lift of real code used ops inside capabilities the library already named, and primitives
the core relied on without listing. They are added by family; the full lines are in the catalogue.

| Family | Ops | Notes |
|---|---|---|
| `http.client` response | `status`, `ok`, `redirected`, `url`, `headers`, `header`, `header-all`, `header-entries`, `body-stream`, `read-bytes`, `read-json` | header names compare case-insensitively; `header` joins repeated values with `, ` as the Fetch Standard does |
| `observe` instruments | `scope`, `counter`, `up-down-counter`, `histogram`, `gauge`, `count`, `measure`, `record-gauge`, `span-open`, `span-close`, `span-attrs`, `span-status`, `span-event` | observationally inert like the rest of `observe`; an instrument is created once per scope and name |
| `time` epoch and UTC parts | `to-epoch-ms`, `from-epoch-ms`, `utc-year` to `utc-ms`, `utc-weekday`, `from-utc-parts`, `add`, `diff`, `local-zone`, `parse-iso-local` | the epoch is 1970-01-01T00:00:00Z, proleptic Gregorian, no leap seconds; months are 1 to 12 (a lowering applies the host's offset) |
| `async` abort | `abort-controller`, `signal-of`, `abort`, `abort-reason`, `timeout-signal`, `any-signal`, `on-abort`, `off-abort`, `throw-if-aborted`, `abort-error`, `deferred` | a signal aborts once; `any-signal` aborts with the reason of the first input to abort |
| UTF-16 text views (core) | `length16`, `slice16`, `code-unit-at`, `index-of16`, `from-code-units` | section 6.2 |
| bytes, utf8, base64 (core) | `bytes-length`, `bytes-slice`, `bytes-concat`, `bytes-at`, `bytes-eq`, `bytes-from-list`, `bytes-to-list`, `utf8-encode`, `utf8-decode`, `utf8-decode-lossy`, `base64-encode`, `base64-decode`, `base64url-encode`, `base64url-decode`, `hex-encode`, `hex-decode` | section 6.2 |
| `f64` (core) | arithmetic, `rem`, `pow`, `sqrt`, rounding, `min` and `max`, comparisons, `same`, the `is-*` tests, `from-int`, `to-int`, `parse`, `to-text`, `to-fixed` | section 6.2 |
| other capabilities | `random.int`, `crypto.digest`, `verify-password`, `timing-safe-eq`, `stream.reader`, `stream.cancel`, `fs.list`, `exists`, `remove`, `process.exit`, `args`, `cwd`, `i18n.upper-locale` | |
| `eff` loops | `while`, `for-each`, `break`, `continue`, `return` | loops are held as loops (section 5.1) |

### 6.2 Exactly specified host primitives

Some host operations are specified to the character by a public standard. They are ops with exact
meaning, so a binding that spells one gets an `exact` `means` (section 9.3) and code that uses it
stays neutral. Each op's meaning is the cited algorithm, pinned to an edition; conformance runs check
a plugin's native handler against it.

**Number parsing.** `core.f64-parse(s: str) -> f64` is ECMA-262 StringToNumber (the `Number(s)`
conversion of a string, edition 2024): surrounding white space and line terminators are trimmed; an
empty result is `+0`; `Infinity` with an optional sign, decimal literals with an optional exponent,
and the prefixed `0x`, `0o`, `0b` integer forms (without a sign) are accepted; numeric separators
are not; the value is rounded to nearest, ties to even; anything else is NaN. `core.f64-to-text` is
Number::toString (the shortest text that round-trips). `core.parse-int` and `core.parse-dec` stay
the strict business parsers.

**URL parsing and serialisation.** `cap.url` is the WHATWG URL Standard (the living standard, pinned
by revision in the conformance suite). `parse(input, base?)` is the basic URL parser with no state
override, giving `err(url-error)` where the parser returns failure; `serialize` is the URL
serializer (`href`); the component reads are the getters of the `URL` interface (`protocol` keeps
its `:`, `search` its `?`, `hash` its `#`, and an empty component is the empty string); `with` runs
the named component's setter; `form-parse` and `form-serialize` are the
application/x-www-form-urlencoded parser and serializer, and the `params-*` ops are the
`URLSearchParams` methods over a list of pairs. A host whose URL parser follows another
specification provides these through a prelude that implements the standard, with a fidelity note.

**Date strings.** `cap.time.parse-iso(s: str) -> option instant` accepts exactly these forms of the
ECMA-262 Date Time String Format (21.4.1.32) and is `none` on every other string:

- date only: `YYYY`, `YYYY-MM`, `YYYY-MM-DD`, read as UTC midnight;
- date and time with an offset: a date form, `T`, then `HH:mm`, `HH:mm:ss` or `HH:mm:ss.sss`, then
  `Z`, `+HH:mm` or `-HH:mm`;
- the expanded year `+YYYYYY` or `-YYYYYY` in place of `YYYY` (`-000000` is refused);
- fields in range (month 1 to 12, a day valid for its month, hour 0 to 23 or `24:00:00.000`,
  minute and second 0 to 59) and a result within 8.64e15 ms of the epoch.

`cap.time.parse-iso-local(s, zone)` adds the date-time forms without an offset, read in `zone`. A
host's local reading is `parse-iso-local(s, local-zone())`, so the dependence on the machine's zone
shows in the row. Strings outside these forms (`Tue Mar 5 2024`, `2024/03/05`, RFC 2822 dates) fall
to the host's implementation-defined fallback, which no op means. `Date.parse` and
`new Date(string)` therefore carry a `domain` means (section 9.3): a use stays library-bound unless
the lifter shows its argument is in the domain, for example because it came from `to-iso` or was
decoded through a schema whose refinement is the ISO pattern, in which case it stores the meant op.

**UTF-16 views.** `length16` is the number of UTF-16 code units. `slice16(s, start, end?)` and
`code-unit-at` index by code unit with the clamping of `String.prototype.slice` (negative indices
count from the end). A slice that splits a surrogate pair yields a lone surrogate; `utf8-encode`
writes a lone surrogate as U+FFFD. `index-of16` returns a code-unit index.

**Bytes, utf8 and base64.** `utf8-encode` is UTF-8 encode of the scalar values. `utf8-decode` is
UTF-8 decode without BOM handling, failing on invalid input; `utf8-decode-lossy` replaces each
maximal invalid subsequence with U+FFFD (the decoder of the WHATWG Encoding Standard).
`base64-encode` is RFC 4648 section 4 with padding; `base64-decode` is the WHATWG forgiving-base64
decode (ASCII white space removed, padding optional, `none` on any other character or a bad length);
`base64url-*` use RFC 4648 section 5, unpadded unless `pad` is set.

**`f64` edge semantics** (IEEE 754 binary64, round to nearest, ties to even):

- NaN is unequal to everything under `f64-eq`, `f64-lt` and `f64-le`; `f64-eq(-0, +0)` is true;
  `f64-same` is SameValue (NaN equals NaN, `-0` differs from `+0`).
- `f64-min` and `f64-max` return NaN if any argument is NaN and order `-0` below `+0`, as
  `Math.min` and `Math.max` do.
- `f64-rem` truncates (the result has the dividend's sign, as `%` and `fmod`); `f64-div` by zero
  gives an infinity or NaN, never a fault.
- `f64-round` rounds half toward +∞ (`Math.round`: `-2.5` gives `-2`, `-0.4` gives `-0`); `floor`,
  `ceil` and `trunc` keep the sign of zero.
- `f64-to-int` is `some` only for a finite integral value (`-0` gives `0`); `f64-is-safe-integer`
  holds for integral values with magnitude at most 2^53 − 1; `f64-to-fixed(digits)` is
  Number::toFixed.
- A lint claim still keeps `f64` out of business functions (decision 10).

## 7. The proof story

| Statement | Status |
|---|---|
| Type safety and determinism of evaluation | kept, now for `Itree` results |
| Totality of L0 and second-class functions | kept unchanged through `eval_pure_agrees`: for a term whose row is empty or `<fail<e>>`, the new evaluator is the old one under the trivial handler. Every existing theorem (decimal, order, text, JSON, fusion) is stated on L0 and carries over |
| Totality of escaping closures | **proved through defunctionalisation**: closures become variants of a closed sum per function type, `apply` functions are ordered by type nesting depth, strict positivity forbids self-application; the result is a first-order program the existing structural check accepts. Fuel only for closures handed to a binding or a foreign item |
| Totality of handlers written in the IR | proved for the tail-once, never and at-most-once classes (a fold over a well-founded tree) |
| Laws of capability models | proved per model (`st` get after set, `config` constant, `fail` short-circuit, `observe` erasure, `bracket` release) |
| Tenant isolation and row access | **strengthened**: theorems about the `persist.rel` model, so they hold for every program whose store access goes through it, whatever its control flow, and about the real policy predicates rather than policy names |
| Component `view` pure, `update` total | by construction |
| Style tokens resolve in every theme; every class used exists | checked |
| A plugin's native handler implements the capability model; a binding's `means` is right | **assumed**, checked by conformance: the same programs run under the Lean model and under the native handler with recorded answers, and every `means` entry carries differential tests against the real library |
| `assumed` capabilities, unbacked bindings, foreign items | signatures only; claims through them are at most supported |
| Code with `div` | partial correctness |
| Concurrency beyond the serial model (isolation levels, skip-locked queues, at-least-once delivery) | assumed |

Everything provable today stays proved. What becomes assumed is exactly the set of effect
implementations and binding meanings, and each is named in the row or the binding of every
declaration that depends on it.

## 8. Structure

Each structure kind is a dialect whose ops are declarations. Each declaration elaborates to core and
capability terms (so it needs no new Lean semantics) plus declared invariants. A plugin may print
from the declaration (idiomatic output) or from its elaboration (a fallback where it has no idiom).

| Dialect | Declarations | Elaborates to | Invariants |
|---|---|---|---|
| `struct.data` | `record` (fields, key, references, constraints as `pred<R>`, defaults, generated columns, indexes with predicates, policies, triggers), `revision`, `migration` (a schema hash pair, DDL derived from the pair, data steps as functions with row `<cap.persist.rel>`) | `persist.schema` values; a trigger is `fn(old: option row<R>, new: option row<R>) -> option row<R> with <cap.persist.rel, fail>` | constraints hold after every commit (model); policy predicates are what the tenant theorems quantify over |
| `struct.query` | named queries in the extended query algebra: joins along references, outer joins, `exists`, `in`, `distinct`, grouping, windows, recursive queries over a declared well-founded relation, set operations, offset, locks, JSON and array operators, upsert, and database-side scalar functions (below) | `persist.rel.query<τ>` values | `evalQ_sound` re-proved per construct |
| `struct.http` | `contract` (input and output schemas, errors), `route` (method, path, contract, admission, handler), `middleware` (a function from handler to handler) | a handler `fn(input, principal) -> output with ε` registered under `http.serve` | admission precedes the handler |
| `struct.event` | event types, payload constructors, topics, outbox entries, subscriptions | `messaging` values and functions | outbox law: published at least once after commit |
| `struct.ui` | `component<P, S, M>`: props, state, messages, `init`, `update: (S, M) -> (S, unit with UiE)`, `view: (P, S) -> node<M>`, `subscriptions: (P, S) -> list sub`; `component-hook` (a component whose view is its result); the screens and forms of Exegra's UI kernel elaborate to components | pure functions plus a `ui.host` program per message | view pure, update total |
| `struct.style` | `sheet`: tokens, themes, rules (selector, declarations), at-rules (media, container, layer, keyframes); a declaration it cannot type is held as a raw node (an opaque op) | data | every token resolves in every theme; every class used by a component exists |
| `struct.config` | env and secret schemas | `config` reads | read once, typed |
| `struct.mach` | Exegra's state machines (the behaviour calculus) | unchanged | refinement claims |
| `struct.i18n` | message catalogues | `i18n` values | complete per locale |
| `struct.infra` | `resource<Kind>` with typed arguments and outputs | data | the graph is acyclic; outputs are typed |

**Schemas and SQL.** A `struct.data.record` is the same thing as an Exegra record with storage
(`docs/model-and-format.md`), held in the container so a plugin can print it as an ORM table builder,
as DDL, or both. A migration is the pair of schema hashes it moves between, the DDL derived from the
pair, and data steps written as functions. Unlifted SQL fragments in a record (a check, a partial
index condition, a default expression) are held as `cap.persist.rel.raw` opaque ops, the stored form
of today's unlifted markers.

**Database-side scalar functions** (`struct.query`, 1.1). Expressions the database evaluates
inside a query, so a statement that uses them stays inside the algebra instead of becoming raw text:

| Group | Ops | Meaning |
|---|---|---|
| null and choice | `coalesce`, `nullif`, `greatest`, `least`, `cond` (searched case: condition and value pairs, then an optional default) | SQL semantics: `greatest` and `least` ignore nulls |
| casts | `cast @to` | to an IR type; a failing cast is a query error, mapped to `fail` |
| string | `lower`, `upper`, `length`, `substr`, `concat`, `trim`, `like @insensitive`, `position`, `replace`, `split-part` | over characters under the column's collation; `lower`/`upper` are locale-dependent unless the collation is binary, which the SQL plugin states as a fidelity note |
| numeric | `abs`, `round`, `floor`, `ceil`, `mod` | on `int` and `dec`; `round` is half away from zero, as SQL defines it, not the core's `rescale` default |
| date and time | `now-tx` (transaction start), `now-stmt` (the wall clock when the expression is evaluated), `interval @unit`, `ts-add`, `ts-sub`, `ts-diff`, `date-trunc @unit @zone?`, `extract @part` | `now-tx` is the `time` model's transaction clock; `now-stmt` reads the clock oracle each evaluation, so a claim through it is at most supported |
| session context | `context(key)` | the value set by `cap.persist.rel.set-context` in this transaction or session, or none |

**Session context for row-level security.** `cap.persist.rel.set-context(key, value) @scope`
sets a session variable that row-level security policies read through `struct.query.context`.
`scope: "tx"` lasts to the end of the transaction (a transaction-local setting) and is the only
form the tenant theorems accept without an extra assumption, because the setting cannot leak to the
next transaction on a pooled connection; `scope: "session"` lasts for the connection. It is a
store operation, not a query, so it sits in `persist.rel` beside `tx` and `lock`, and a policy
predicate that reads a context key is a `pred<R>` over the row and the session.

**Routes and events.** A route names its contract, its admission (the identity rules that run
first) and its handler function by uid. An event subscription names a topic and a handler function;
the outbox is a structure-level fact the SQL and messaging plugins both read.

**Views and components.** Element trees are `el`, `text`, `when`, `each` (with a required key) and
`use` (another component, with slots for children). A class attribute is a set of class uids, not a
string. Event attributes are messages (`on click => next-page`), and a callback prop is an **output
port** the parent wires to one of its own messages, so no closure lives in a view and the
defunctionalisation argument covers views.

React idioms map as follows: `useState` is a state field with a setter message; `useReducer` is
`update`; `useEffect` with dependencies is a subscription keyed by them, its cleanup the
subscription's release; `useMemo` and `useCallback` are pure lets with a memo form; `useContext` is
`ui.context.ask`; a DOM `useRef` is `ui.host.ref`; `useSyncExternalStore` is a subscription to a
`ui.host` source; a custom element class is `ui.host.define-element`. Code that depends on
render-phase timing (refs read during render, layout effects whose order matters) lifts to `ui.host`
operations in `update` when the order can be stated, and is outlined as `foreign` when it cannot.

**Styles.** A sheet is a typed tree: tokens (with a value per theme), rules whose selectors refer to
class uids, and at-rules. Renaming a class renames it in the sheet and in every component's class
set. A declaration whose property or value the dialect cannot type is a raw node, counted as opaque.

**Infrastructure.** A `resource<Kind>` has typed arguments and outputs; references between resources
are uid references, so the dependency graph is checked acyclic and an output used before it exists
is a type error.

**Interfaces.** `interface u = {f: fn(...) -> τ with ε, ...}` is a record type of functions. A
factory that returns an object literal over a dependency record lifts to a record of closures; when
the dependency record is a set of capabilities with platform fallbacks (`options.fetch ?? fetch`),
the lift recognises handler installation and the closures' rows name the capabilities instead.

## 9. Coverage tiers

### 9.1 Definitions

Every stored unit (section 9.2) has exactly one **local tier**, computed from its own ops and
signature alone (`classifyUnits` and `classifyDecl` in `src/core/spec-ir.js`):

| Tier | Definition | What the spec can do with it |
|---|---|---|
| **neutral** | uses only core, effect, capability and structure ops and binding ops whose entry has an `exact` `means`; no opaque op; no `foreign b.T` type in its signature; no `lib.*` effect in its row that its ops do not account for | regenerate, rename, type-check, simulate, lower through any plugin set whose tables provide its capabilities, and carry claims. Sub-share **modelled**: every capability it uses (through a `means`, the meant op's) has a Lean model (otherwise it leans on an `oracle` or `assumed` contract) |
| **library-bound** | meaningful IR (its control flow, data and types are IR) that also uses at least one binding op without an `exact` `means`, carries a `foreign b.T` in its signature, has an unexplained `lib.*` effect in its row, or uses an opaque op (raw SQL text, a raw style declaration, a capability's `host` escape) | regenerate, rename and type-check; lower only through the plugin that owns the binding; claims through the library are at most supported. Sub-share **thin wrapper**: more than half of its ops are binding or opaque ops |
| **foreign** | a `foreign` item: target text held by an anchor, with a type, a row, a contract and a reason | type its uses and check its contract by tests; nothing else |
| **unrepresented** | source the lifter could not represent at all, listed in the module's `unrepresented` (section 11.3) | nothing: it is a lifter defect, counted so it cannot hide |

Calling a `foreign` item or a library-bound function is an ordinary `core.call` by uid, so it does
not change the caller's local tier. Two **transitive** measures sit beside the local tier, from the
call graph: **portable** (the declaration and everything it calls are neutral) and **provable**
(portable and modelled, with no `div`). A neutral function that calls a library-bound helper is
neutral code but not portable.

### 9.2 Outlined units and how lines are attributed

Tiers attach to **units**, not only to whole declarations, so one library-bound expression taints
the smallest unit that holds it rather than a whole factory. A unit is:

- a declaration;
- a **closure**: an `eff.clo` op anywhere in a body;
- a **statement**: an op directly in a region's body (a function body, a branch, a loop body, a
  handler clause);
- a **member**: an argument of `core.record`, such as each method of an object a factory returns;

and, for a closure, statement or member, only when its op has a recorded uid **and** a line count
from the spelling layer. Outlining is therefore the lifter's choice: it records a uid and a span for
the sub-terms it wants scored apart (typically every closure and member, and the statements of long
bodies), and nothing else changes. Without sub-unit line counts the census is exactly the
whole-declaration census.

Each op counts toward its innermost enclosing unit. A unit's tier is computed from the ops it counts,
as in 9.1. Its signature and row stay with the declaration: a `foreign b.T` in the declaration's
signature makes the declaration's own remainder library-bound; a `lib.*` row label does so only
when no op of the declaration accounts for it (rows are derived from bodies, so a label explained by
a library-bound closure must not taint the code around the closure). The same rule applies to the
modelled signal for capability labels.

**Lines.** The spelling layer gives each unit its source span, as non-blank, non-comment lines. A
unit **owns** its lines minus the lines of its direct child units; the census adds owned lines, so
every line is counted once and the tiers sum to the total. A unit's span normally contains its
children's spans; if a lifter reports a child larger than its parent, the parent owns zero lines.

The shop's `make-order-service` returns a record of three closures: `quote` (40 lines, neutral),
`ship` (30 lines, calls an unbacked carrier library) and `cancel` (20 lines, neutral), inside a
factory of 100 lines. Whole-declaration scoring makes all 100 lines library-bound; unit scoring
gives `ship` 30 library-bound lines, and `quote`, `cancel` and the factory's own 10 lines neutral
(70).

### 9.3 Binding packs as data

A binding pack is a dialect owned by a plugin, `lib.<plugin>.<package>`, held as data: the plugin
generates its entries from the package's declaration files, and `means` entries are written by hand.
`registerPack` validates a pack (`validatePack`, code `spec-ir.pack`) and registers it as a binding
dialect whose catalogue is its entries; the classifier reads the entries to decide each use's tier.

```ts
type BindingPack = {
  pack: string;                         // lib.<plugin>.<package>
  version: string;                      // the pack's semver, pinned in a module header
  plugin: string;                       // must equal the second segment of pack
  package: { name: string; range: string };   // the library and the versions the entries were generated from
  types?: string[];                     // opaque types the pack owns (foreign <package>.<Type>)
  entries: Array<{ sig: string; symbol: string; means?: Means }>;   // sig: a catalogue line (section 3.5)
};
type Means = {
  op: string;                           // a core, effect, capability or structure op in the catalogue
  fidelity: "exact" | "domain";         // agrees on every input, or only on a named input domain
  domain?: string;                      // required for "domain": the refinement the argument must satisfy
  args?: number[];                      // per argument of the meant op, the binding argument it takes
  chain?: boolean;                      // the entry heads a call chain matched as a whole
  spec?: string;                        // the standard or document that defines the agreement
};
```

The ECMAScript and web pack, as a TypeScript plugin would ship it (shortened):

```json
{
  "pack": "lib.ts.es", "version": "1.1.0", "plugin": "ts",
  "package": { "name": "ecmascript-and-web", "range": ">=2024" },
  "types": ["Date", "URL"],
  "entries": [
    { "sig": "number/1 : f64", "symbol": "Number",
      "means": { "op": "core.f64-parse", "fidelity": "exact", "spec": "ECMA-262 StringToNumber" } },
    { "sig": "url-new/1-2 : foreign es.URL", "symbol": "URL",
      "means": { "op": "cap.url.parse", "fidelity": "exact", "spec": "WHATWG URL Standard, basic URL parser" } },
    { "sig": "url-href/1 : str", "symbol": "URL.prototype.href",
      "means": { "op": "cap.url.serialize", "fidelity": "exact", "spec": "WHATWG URL Standard, URL serializer" } },
    { "sig": "search-params-new/1 : foreign es.URLSearchParams", "symbol": "URLSearchParams",
      "means": { "op": "cap.url.form-parse", "fidelity": "exact", "spec": "application/x-www-form-urlencoded parser" } },
    { "sig": "date-parse/1 : f64", "symbol": "Date.parse",
      "means": { "op": "cap.time.parse-iso", "fidelity": "domain", "domain": "iso-instant-text",
                 "spec": "ECMA-262 21.4.1.32; the fallback is implementation-defined" } },
    { "sig": "date-new-string/1 : foreign es.Date", "symbol": "Date(string)",
      "means": { "op": "cap.time.parse-iso", "fidelity": "domain", "domain": "iso-instant-text" } },
    { "sig": "date-get-time/1 : f64", "symbol": "Date.prototype.getTime",
      "means": { "op": "cap.time.to-epoch-ms", "fidelity": "exact" } },
    { "sig": "text-encode/1 : bytes", "symbol": "TextEncoder.prototype.encode",
      "means": { "op": "core.utf8-encode", "fidelity": "exact", "args": [0] } },
    { "sig": "structured-clone/1-2 : dyn", "symbol": "structuredClone" }
  ]
}
```

- An entry with an **exact** `means` is capability-backed. The lifter stores the meant op; the fact
  that the source spelt it through that library, and in which call shape, goes to the spelling
  layer. A stored `lib` op whose entry has an exact `means` (lifted before the `means` was added)
  is classified as the meant op, so promotion takes effect before the re-lift.
- An entry with a **domain** `means` agrees with the library only on the named domain. Where the
  lifter can show the argument is in it, it stores the meant op, with `attrs.domain` naming the
  evidence in the spelling layer; elsewhere it stores the `lib` op, which is library-bound.
- `chain` marks an idiom over a call chain: the lifter matches the whole chain
  (`db.update(t).set(...).where(...)`) and stores one op whose arguments come from the links; the
  chain shape is a form. The arity check against the meant op is skipped for a chain.
- An entry without `means` is **unbacked**: the lifter stores a `lib` op typed from the declaration
  file, and every use is library-bound.
- The validator refuses a `means` whose op is not in a non-binding catalogue, a `domain` means
  without a domain, an exact means with one, and argument counts the meant op cannot take.

**Versioning.** A pack's semver follows the container rules: adding an entry or a `means` is a minor
version (it can only turn uses neutral); changing or removing a `means`, or an entry's signature, is
a major version and ships an upgrade. `package.range` is the library range the entries were
generated from; regenerating for a new library major is a new pack major.

**Promotion is one-way and cheap**: add `means` to an entry, with differential tests against the
real library, and every use turns neutral. `means` is an assumption of the same kind as a native
handler implementing a capability, and it is checked the same way (section 7).

### 9.4 Opaque ops

An opaque op is a catalogue entry marked `!`: the op is stored and typed, but its meaning is text
the IR does not look into, so a unit that uses one is library-bound. The standard opaque ops are
`cap.persist.rel.raw` (SQL text), `struct.style.raw` (an untyped declaration) and each capability's
`host` (a capability-specific host feature the catalogue lacks, named by `@feature`). A plugin adds
named opaque ops to a capability with `addOpaqueOp(registry, "cap.observe", "span-link/2 : unit")`
for features such as a vendor's span links; they land in that capability's catalogue, keep the
capability in the row (so its tables, models and claims still see the effect) and count as
library-bound.

### 9.5 Measurement

Three censuses, each with a different job:

1. **Lift census**: over the target source, assign every syntax node to the lowest low-stage
   dialect that holds it. It measures the lifter's reach and finds host-only constructs. A
   precondition, never a headline.
2. **Store census** (`census` in `src/core/spec-ir.js`): over the stored IR, owned lines per tier
   and unit (9.2), with the modelled and thin-wrapper sub-shares, plus the `unrepresented` gaps.
   `granularity: "decl"` gives the whole-declaration census for comparison. **The headline coverage
   number is the neutral share**, always shown beside library-bound, foreign and unrepresented.
3. **Portability census**: the transitive measures of 9.1.

A ratchet refuses a regression in any area's neutral, foreign or unrepresented share.

## 10. The spelling layer

**Spelling (L3)** carries no meaning: dropping it changes no semantic hash, no tier and no claim.
It has one obligation, **byte-exact output**: lowering a module with its sidecar and printing
through the pinned formatter reproduces the original file byte for byte, checked by regenerating
and comparing. It is split in two so that the per-module part records **choices**, not every
formatter-visible detail:

- a **profile**, one per repository area and owned by the repository, holding what is true of
  most code there;
- a **sidecar** per module, holding only what departs from the profile at one site.

`validateProfile` and `validateSpelling` in `src/core/spec-ir.js` check both (codes
`spelling.profile`, `spelling.format`, `spelling.anchor`, `spelling.redundant`).

### 10.1 The profile

```ts
type Profile = {
  profile: "1.0.0";                    // schema version
  id: string; version: string;         // a sidecar names its profile as id@version
  plugin: string;
  formatter: { name: string; version: string; config?: string };   // pinned; config is a hash of its settings
  layout?: Record<string, string>;     // policy per layout fact kind: what the formatter implies
  defaults?: Record<Form, Json>;       // per-project default for each syntactic form
  rules?: Array<{ when: When; form: Form; value: Json }>;          // local context rules
  naming?: unknown; effects?: unknown; representations?: unknown;  // naming rules, effect families, representations
  ext?: Record<string, unknown>;       // namespaced extensions ("plugin:key")
};
type When = { op?: string; dialect?: string; kind?: string; parent?: string; role?: string; in?: string };
type Form = string;                    // "fold", "arrow", "quote", or namespaced "ts:optional-chain"
```

- **Formatter-implied layout.** The pinned formatter decides most layout; `layout` says, per kind
  of layout fact, what the sidecar must still record. `"expanded": "formatter"` means literals are
  broken across lines only where the formatter breaks them, so a sidecar records an `expanded`
  fact only where the author broke one the formatter would have joined (and the formatter keeps
  it). `"blank": "between-declarations"` means blank lines between declarations are implied.
- **Defaults** give each form its project-wide value: `"fold": "reduce"`, `"fn.decl": "arrow"`,
  `"quote": "double"`, `"param.annotation": "when-not-inferred"`.
- **Local rules** refine a default by context. A rule matches a site when every key of `when`
  equals the site's value (`op`, `dialect`, `kind` of the declaration, `parent` op, `role` in the
  parent: `args`, `body` or `value`), and `in` names an op among the site's ancestors. The most
  specific matching rule wins (most keys; the later one on a tie), then the default; with neither,
  the formatter decides. `resolveForm(profile, form, site)` computes it.

### 10.2 The sidecar

```ts
type Sidecar = {
  spelling: "1.0.0";
  module: Uid;
  profile: string;                     // "id@version"
  names?: Record<Uid, string>;         // names the spelling rules cannot derive (binders, mostly)
  deviations?: Array<Site & { form: Form; value: Json }>;
  layout?: Array<Site & { kind: "comment" | "blank" | "expanded" | "collapsed"; text?: string; count?: number; edge?: "before" | "after" | "inside" }>;
  residue?: Array<Site & { text: string; hash: string }>;          // text the formatter cannot derive (hand-file hunks)
  ext?: Record<string, unknown>;
};
type Site = { at: Uid; path?: string };   // a recorded uid, then a role path below it (body/0/args/1)
```

A site is a recorded uid (a declaration, a clause or an op with a written uid) and an optional role
path, so an op whose uid is still derived is reached without recording it. With the module, every
site must resolve (`spelling.anchor`); with the profile too, a deviation whose value is what the
profile already resolves at that site is refused (`spelling.redundant`), so a sidecar holds
deviations only. Unknown keys are refused at both levels; extensions go under `ext`, which is how
new fact kinds are tried before they join the schema in a minor version.

For the example of 3.1, under a profile that folds with `reduce` except inside closures:

```json
{
  "profile": "1.0.0", "id": "shop-ts", "version": "1.0.0", "plugin": "ts",
  "formatter": { "name": "biome", "version": "2.0.0" },
  "layout": { "expanded": "formatter", "blank": "between-declarations" },
  "defaults": { "fold": "reduce", "fn.decl": "function", "quote": "double" },
  "rules": [ { "when": { "op": "core.fold", "in": "eff.clo" }, "form": "fold", "value": "for-of" } ]
}
```

```json
{
  "spelling": "1.0.0", "module": "u-5d0c2a9e1b47", "profile": "shop-ts@1.0.0",
  "names": { "u-7a13c0de5f21": "orderTotal", "u-1f00a2b3c4d5": "order", "u-9b2c3d4e5f60": "acc", "u-0a1b2c3d4e5f": "line" },
  "deviations": [ { "at": "u-7a13c0de5f21", "path": "body/0", "form": "fold", "value": "for-of" } ],
  "layout": [ { "at": "u-7a13c0de5f21", "kind": "comment", "edge": "before", "text": "// Lines are already rescaled." } ]
}
```

The fold here is not inside a closure, so the profile gives `reduce`, and the author's `for...of`
loop is one deviation. A sidecar that also recorded `"fold": "reduce"` for another fold would be
refused as redundant.

**Density.** `spellingFacts` counts names, deviations, layout facts and residue; facts per thousand
lines are reported per area. A profile whose sidecars keep growing has become a second program: the
remedy is a better default or rule, not a larger sidecar.

Names are spelling too. Exegra's spelling rules ([model-and-format.md, Identity and
spelling](model-and-format.md#identity-and-spelling)) derive each element's spelling per target;
the sidecar records only the overrides.

## 11. Foreign items and the low stage

### 11.1 Foreign items

A `foreign` declaration is the only hand-written escape:

```ts
type Foreign = {
  kind: "foreign"; uid: Uid;
  ty: Ty;                     // its type, usually a function type
  row: Row;                   // the effects it may perform
  contract: Contract;         // pre and post conditions, examples, the tests that check them
  anchor: Anchor;             // { path, locator, hash }: the target text it stands for
  because: ForeignReason;
};
type ForeignReason =
  | "meta-object-protocol"    // property interception, reflection on prototypes
  | "dynamic-code"            // eval, code built at run time
  | "host-object-model"       // hidden properties on host objects
  | "frame-timing"            // order that depends on render or frame phases
  | "dynamic-sql"             // statement text computed at run time
  | "other-with-review";      // anything else, with a reviewer's note
```

The reason list is closed: a new reason is a change to this document. The anchor's hash makes a
changed target text visible, as a hand file's hash does.

### 11.2 Low ops are lifter-internal

```
source --parse with the checker--> low stage (low.imp, low.js ops, with trivia)   plugin-private
       --raise passes-->            stored IR + spelling + foreign items
```

Raise passes, in order: symbol resolution to uids; types (literal subsets, three-way nothing,
generics); narrowing and truthiness; local mutation and loops to `st` (plus `div` where a loop is
unbounded); exceptions to `fail` and handlers; `async`/`await` and injected dependencies to
`perform` and handler installation; binding matching (a call or chain matching an entry with
`means` becomes the capability op, one without becomes a `lib` op); structure matching (route
registrations, table builders, components, sheets); defunctionalisable messages for event handlers.
Each raise is accepted only if the declaration's differential cases agree (translation validation).

After raising, any low op left in a declaration is **outlined**: the smallest enclosing expression
or statement becomes a synthetic `foreign` item with an inferred type, row and anchor, and the
declaration calls it. The low stage never leaves the plugin, and **the store rejects any `low` op**
(section 3). Lowering may use a private low stage too; neither side exposes it.

### 11.3 Unrepresented source

A lifter that meets source it can neither raise nor outline (a construct its parser accepts but no
raiser handles yet) records a **gap** in the module's `unrepresented` list: a uid, the anchor of the
source text, the construct's name and its line count. A gap is not a declaration: it has no type,
row or contract, nothing may call it, and lowering prints its anchored text verbatim, as it prints
residue. It counts in the `unrepresented` tier.

The difference from `foreign` is who decided. A foreign item is a reviewed decision that this code
stays target text, with a reason from the closed list and a contract tests check; it can stay
forever. A gap is a defect of the lifter, with no review and no contract; the remedy is a lifter
rule, after which it becomes IR or a foreign item. Counting gaps as foreign would hide lifter defects
as reviewed decisions; counting them as library-bound would claim meaning the store does not hold.

## 12. Plugin interface

### 12.1 What a plugin provides

```ts
interface TargetPlugin<Ast, Profile> {
  id: string;                                         // "ts", "ts-react", "ts-orm", "pg", "css", "cs"
  irRange: string;                                    // container versions it accepts
  dialects: Record<string, string>;                   // dialect ranges it understands
  requires?: string[];                                // a library plugin needs its language plugin

  capabilities: CapabilityTable;                      // per op: native | prelude | refused, fidelity, family
  types: TypeBindings;                                // IR type -> target type, with the representations offered
  structure: StructurePrinters;                       // struct.* declarations -> target idioms
  bindingPacks: BindingPack[];                        // lib.<id>.* dialects: generated entries, means by hand
  profile: ProfileSchema<Profile>;                    // the spelling profile it reads, with defaults

  lift?(file: SourceFile, ctx: LiftCtx): LiftResult;  // target -> stored IR + spelling; may use a private low stage
  lower(m: Module, ctx: LowerCtx): Ast[];             // stored IR -> target AST, no layout
  print(ast: Ast, spelling: Spelling): Uint8Array;    // byte-exact, through the repository's formatter

  runtime: { files: Record<string, string> };         // native handlers and prelude, once per plugin
  conform?: {
    run(fn: Uid, inputs: Value[], handlers: HandlerSet): Promise<Outcome[]>;  // differential runs
    capture?(testCommand: string): Trace[];           // op/answer traces recorded while the target's tests run
    checks?: ConformCheck[];                          // api, schema, wire, tests, traces
  };
}

type CapabilityTable = Record<OpId, {
  status: "native" | "prelude" | "refused";
  fidelity?: string;
  family?: "param" | "dependency" | "ambient" | "throw" | "result" | "async" | "scoped";
}>;
type LiftResult = { module: Module; spelling: Spelling; foreign: Foreign[]; refusals: Refusal[] };
```

- **Lift** turns target files into a stored module, its sidecar and its foreign items, and lists
  what it refused.
- **Lower** turns a module into a target AST with no layout; **print** applies the spelling and the
  formatter.
- **Spelling profile**: the profile schema the plugin reads, with its defaults.
- **Capability table**: per capability op, whether the plugin provides it natively, through a
  prelude it ships, or refuses it, with a fidelity note and, for effects, the lowering family per
  resumption class.
- **Binding packs**: generated from the libraries' declaration files; `means` entries are written by
  hand and each carries differential tests.
- **Test and conform hooks**: differential runs of one function under the Lean model and under the
  native handlers, trace capture from the target's own tests, and checks (API surface, schema dump,
  wire format, tests).

### 12.2 Targets and the lowering driver

A **target** for a part of a codebase is a plugin set (`ts + ts-react + css`, `ts + ts-orm + pg`).
Before generating anything, the driver checks every op the module uses against the set's tables.
If an op is not provided, the driver first tries Exegra's **generic legalisations**, which lower
neutral ops into other neutral ops (a structure declaration into its elaboration, a query into a
fold over a scan, a `par` into sequential code where the table allows it). If no legalisation
applies, it refuses with the op and the plugins it asked. The refusal is precise and fixable by
adding the op to a plugin or a binding.

### 12.3 A TypeScript plugin

| IR | TypeScript |
|---|---|
| record, sum | object type; discriminated union, or untagged / string-literal per representation |
| `option τ` | `T \| null`, `T \| undefined` or `T?` per representation; coercions (`?? null`) where two meet |
| `instant` | `Date` or an ISO `string` per representation |
| `dec[s]` | the profile's decimal representation |
| `case` | `switch`, an `if` chain or a ternary per form |
| `st` loop or `fold` | `for...of` with `let`, or `reduce`, per form |
| closure | arrow function |
| row with a suspending effect | `async` function, `await` at each suspending `perform` |
| tail-once, family `param` / `dependency` / `ambient` | a parameter, a field of a dependency record, or a global call |
| `fail<e>`, family `throw` | `throw new XError(...)`; `handle` is `try/catch` with `instanceof` dispatch |
| `fail<e>`, family `result` | a returned union |
| `async.par`, `race`, `timeout` | `Promise.all`, `Promise.race`, `AbortSignal.timeout` with `AbortSignal.any` |
| `persist.rel.tx(body)` | the ORM's transaction callback, with the handle rebound inside |
| `observe.span(n, body)` | the tracing library's span wrapper |
| `struct.data.record` | the ORM's table builder (`ts-orm`) and DDL (`pg`) |
| `struct.http.route` | the server framework's route registration |
| `struct.ui.component` | a function component with hooks (`ts-react`) |
| `struct.style.sheet` | `.css` files (`css`) and `className` strings |
| `dyn` | `unknown`; `decode` through the profile's validator (zod, for example) |
| class many | refused |

### 12.4 A SQL plugin (Postgres), sketch

- **Provides** `persist.schema` (DDL for records, constraints, indexes, policies, triggers, roles,
  grants), `persist.rel` (queries to `SELECT`, change sets to `INSERT/UPDATE/DELETE ... RETURNING`,
  upserts, locks), the SQL-agreeing subset of the core (integer and decimal arithmetic, comparison
  under a binary collation, `case`, `coalesce`; `trim` only as a prelude with a fidelity note),
  `json` operators, the scalar functions of `struct.query`, `set-context` as a transaction-local
  setting, pure `time` and `now()` as the transaction clock, `fail` as `RAISE ... USING
  ERRCODE`, `st` and `div` inside PL/pgSQL. **Refuses** escaping closures, `http.*`, `ui.*`,
  `i18n.lower-locale` (collation-dependent) and every capability but the store's.
- **Lifts** migrations and SQL templates with a Postgres parser into `struct.data`, `struct.query`
  and trigger functions. A statement it cannot lift stays a `persist.rel.raw` op (library-bound by
  9.1); a statement whose text is computed at run time is foreign (`dynamic-sql`).
- **Conform** runs case tables on Postgres and compares them with the Lean query evaluator, plus a
  schema-dump comparison.
- One query term can be lowered twice: by `pg` as the statement and by `ts-orm` as the builder call.

### 12.5 A C# plugin, sketch (a neutrality check)

| IR | C# |
|---|---|
| sum | `abstract record` with `sealed record` cases; `case` as a `switch` expression |
| `option τ` | `T?` |
| `fail<e>` | an exception per error sum, or `Result<T, E>` per profile |
| tail-once capabilities | constructor-injected interfaces (`IClock`, `IStore<S>`); `handle` swaps the instance in a scope |
| suspending row | `async Task<T>`; `async.par` is `Task.WhenAll` |
| `struct.query` | LINQ over an ORM, or SQL text through a micro-ORM, per binding pack |
| `struct.http.route` | a minimal API registration |
| `st` loops | `foreach` with locals |
| `text.slice16` | native (UTF-16 strings); `i18n.lower-locale` is a prelude with a mapping table |

Nothing in this table needs a construct the TypeScript table does not. Every neutral declaration
lowers here; library-bound declarations do not, which is exactly what the tier says. A Python plugin
has the same shape (dataclasses and `match`, exceptions, `asyncio.TaskGroup`, an expression-tree SQL
library), checks `int` bounds in its prelude, and, without an event model, refuses
`struct.ui.component` with a named capability.

## 13. What lives in Exegra and what lives in a repository

| Exegra (generic, generic examples only) | A repository's profile |
|---|---|
| the container, dialect registry, validator, census and tier classifier | the spec itself (modules, declarations) |
| Lean: core, `Itree`, handlers, resumption classes, defunctionalisation, capability models and laws | the style profile: names, effect families per capability, helper names, representations, formatter version |
| the capability library and the structure dialects | spelling sidecars: forms, layout records, residue |
| the elaborator, checker, generic legalisations and lowering driver | binding packs for the repository's own packages, and the choice of which public bindings get `means` first |
| the plugin interface; plugins for TypeScript, React, an ORM, Postgres, CSS, C#; binding packs for public libraries | foreign items and their contracts |
| the lifter framework and its low stage; generic raisers | conformance configuration, ratchet thresholds |

## 14. Order of work

By dependency, not by size:

1. Container, dialect registry, validator, tier classifier, spelling sidecar format; the core's JSON
   encoding adapts as the `core` dialect (EX-69: the validator and classifier are built; EX-76:
   catalogues, member checks, packs as data, unit tiers, the unrepresented tier and the sidecar
   schema).
2. Lean: `Itree`, `perform` / `handle`, rows in signatures, resumption classes, `eval_pure_agrees`;
   `fail` and `fault` as effects (EX-70).
3. Lean and checker: schemes, closures with the defunctionalisation proof, `dyn` with ordered
   objects and `Host`, `f64`, `bytes`, refinements, the positivity check (EX-71).
4. Capability library v1 with models: `fail`, `st`, `div`, `time`, `random`, `config`, `observe`,
   `async` (sequential), `persist.rel` (reusing `Req/`), `http.client` (oracle), `http.serve`
   (EX-72).
5. TypeScript plugin: lift to the low stage with a byte-exact round trip, lower and print through
   the formatter, capability tables, the binding generator; then raisers and differential testing
   over recorded traces, and the first binding packs with `means` (EX-73).
6. `persist.schema`, `struct.data`, `struct.query` and the SQL plugin (EX-75); `struct.ui`,
   `ui.host`, `struct.style` with React and CSS plugins (EX-74). Independent of each other once 5 is
   in.
7. Remaining capabilities (`messaging`, `persist.blob`, `stream`, `i18n`, `identity`), a second
   language plugin on one area, and `struct.infra`.

## 15. Open questions

1. **Raw SQL as library-bound.** Counting unlifted SQL text as library-bound is honest but makes
   database-heavy areas look worse than their meaning warrants. The scalar functions and
   `set-context` of 1.1 bring most statements inside the algebra; SQL the SQL plugin parses but
   cannot raise might still deserve its own state.
2. **Where `means` stops.** An ORM chain with no query-term equivalent (a vendor-specific operator)
   could get a capability op or stay unbacked. The two-provider rule decides in principle.
3. **Transitive portability as a headline.** Local tiers reward wrapping libraries in neutral
   helpers; if that pattern appears, portability should join the headline.
4. **`f64` and code-unit strings in business functions.** A lint claim keeps them out; whether that
   holds once UI code is in the spec is open.
5. **Concurrency.** Skip-locked relays and at-least-once consumers depend on properties the serial
   model treats as assumptions. Bounded interleaving exploration finds races; it does not rule them
   out.
6. **Styles as spec.** Identity and checking, not abstraction; whether large sheets are worth holding
   before a second styling target exists is a value judgement.
7. **Foreign by outlining.** Outlining an expression keeps residue small but can produce awkward
   synthetic signatures; reviewers may prefer whole-declaration foreign items.
8. **Proving a domain.** A `domain` means turns a use neutral only where the lifter shows the
   argument is in the domain. Which evidence counts (a refinement on the argument's type, a
   producer such as `to-iso`, a guard in the same unit) is lifter policy today; whether it should be
   a checked judgement of the checker is open.
9. **Spelling density.** The profile and sidecar split is designed to hold profile, defaults, local
   rules and deviations; how far defaults and rules bring facts per thousand lines down is being
   measured. New fact kinds go under `ext` first.
10. **Unit granularity in the headline.** Unit scoring is the default census. Whether statements of
   long bodies should be outlined by default, or only closures and members, changes the number and
   is to be fixed per plugin before a ratchet is set.
11. **Uid recording under insertion.** Section 3.3 records shifted siblings only when something
   outside the declaration refers to them. Whether that keeps diffs quiet enough under heavy editing
   is to be measured once a lifter writes real modules.
