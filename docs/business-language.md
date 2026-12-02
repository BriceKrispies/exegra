# A business language for functions (design)

Status: **phase 1 built** (section 9, steps 1 to 3): the core, its evaluator and its theorems in Lean
(`formal/Exegra/Fn/`), an elaborator from the body language (`src/core/function-core.js`) and a case table
that holds the JavaScript evaluator to the Lean one (`tests/fixtures/fn-cases.json`). Section 4.0 says what
was built and where it departs from the sketches below; the rest of the document (decimals in the surface,
decision tables, comprehensions, backends) is still a proposed design. It describes where the function body
language ([model-and-format.md, Functions](model-and-format.md#functions)) should go so that the decision
logic of any specified system can live in the specification, be checked and proved by Exegra, and be
compiled to several target languages.

## 1. Purpose and scope

A specification states what a system decides, not how a framework carries it out. The decisions are the
part worth stating: what a price is, whether a request is admitted, which state a workflow moves to, what
a report row holds. Today Exegra states them as functions in the body language, evaluates their examples
in JavaScript and leaves them out of Lean, so a claim about a function is *checked*, never *proved*.

The business language is the body language made into a language with:

- **one meaning, defined in Lean**, that every target reproduces;
- **no effects**: no clock, randomness, I/O, mutation or exceptions;
- **totality**: every function terminates on every input;
- **exact arithmetic** with stated rounding;
- **targets**: TypeScript, Rust, SQL for its query subset, and Lean itself.

It is not a general-purpose language. It does not render, call services, read files or hold state. Those
belong to the constructs around a function (read and command derivations, state machines, contracts, the
UI kernel) and to the generator profile of each target, which lives outside Exegra. Code that cannot be
stated in the language stays hand-written behind a contract (a hole, `realisation: "hand"`); the language
should never grow to absorb it.

### Where it sits among Exegra's languages

| Language | Today | In this design |
|---|---|---|
| Guard and effect expressions (`src/core/expr.js`, `formal/Exegra/Expr.lean`, `Core/Behav`) | Mirrored in Lean as the behaviour calculus | A fragment of the core: guards are core expressions of type `bool` over a machine's variables |
| Function body language (`src/core/function-syntax.js`) | Pure, typed, structural recursion only, evaluated in JavaScript | The surface syntax of the business language, elaborated to the core |
| `language` entities | A specified system's own expression language, checked in JavaScript | Unchanged; a language's evaluator may later be written as core functions |

## 2. Requirements

1. **Agnostic.** Nothing in the language knows a framework, a database product or a domain.
2. **Pure and total.** A function is a mathematical function from its parameters to a value or a declared
   error. It always terminates.
3. **Typed.** Algebraic data types, exhaustive matching, no null (only `option`), errors as values (only
   `result` and a declared error union).
4. **Deterministic across targets.** Numbers, strings, ordering, map iteration and time mean the same in
   every target, bit for bit in their printed form.
5. **Small core.** The surface language lowers to a core of a few constructs. A backend implements only
   the core and the primitive catalogue.
6. **Code as data.** A function body is held in the specification as a typed abstract syntax tree in
   JSON. The surface syntax is a printer and a parser over it, so Exegra can analyse, transform and diff
   functions as it does the rest of a model.
7. **Checkable.** Every construct gives Exegra something to check: types, exhaustiveness, totality,
   examples, decision-table completeness and overlap, claims proved in Lean.

## 3. Architecture

```
surface syntax ──parse──▶ AST (JSON in the spec) ──elaborate──▶ core term (typed)
                                  ▲                                  │
                                  └──────────── print ◀──────────────┤
                                                                     ├─▶ Lean definitions (meaning, proofs)
                                                                     ├─▶ TypeScript
                                                                     ├─▶ Rust
                                                                     └─▶ SQL (query subset only)
```

- **Surface syntax**: the current body language, extended (section 6).
- **AST**: what the specification stores. Each node carries its source span for messages.
- **Elaboration**: name resolution, type inference within a function (parameters and returns are
  declared), desugaring of the extensions in section 6, and the totality check. Its output is a core term.
  As built, the elaborator is JavaScript (`src/core/function-core.js`): it reuses the typing the shell
  already does (`src/core/function.js`) and emits the core term as JSON, which Lean checks into an
  intrinsically typed term (`Exegra.Fn.checkProgram`). The elaborator is therefore untrusted: a term it
  gets wrong is refused by Lean or caught by the examples and the case table, but its faithfulness is not
  proved (4.9).
- **Core**: defined in Lean (section 4). The JavaScript implementation in `src/core/` is the shell's
  copy, held equal to the Lean definition by a shared case table and by running the Lean evaluator
  (compiled to WebAssembly, as the behaviour calculus is today) on the same cases.
- **Backends**: each translates core terms and implements the primitive catalogue in its target. A
  backend is correct when it agrees with the Lean evaluator on the conformance suite (section 7).

## 4. The core, with its semantics in Lean

The core is defined once, in `formal/Exegra/Fn/`, in the style the behaviour calculus already uses
(`Core/Behav`): intrinsically typed syntax, so an ill-typed term cannot be written; an evaluator that Lean
accepts as a total function; errors as values, never defaults.

The Lean blocks in 4.1 to 4.8 are the design sketches the implementation started from. Section 4.0 states
what Lean now checks and where the implementation departs from them.

### 4.0 As built

| Module | What it holds |
|---|---|
| `Fn/Ty.lean` | `Ty`, the value domain `Val`, the typing `Has D v t`, `Ty.denote`, signatures `Sig` and environments |
| `Fn/Tm.lean` | intrinsically typed terms `Tm D S me Φ Γ t` with de Bruijn variables, data in `Γ` and functions in `Φ` |
| `Fn/Eval.lean` | `eval`, self-calls (`runSelf`), programs (`Prog`, `Prog.calls`) and the by-construction theorems |
| `Fn/Prim.lean` | the primitive catalogue and `Prim.apply` |
| `Fn/JsonV.lean` | JSON values, encoding a value of any type (`toJ`) and total decoding to a type (`fromJ`) |
| `Fn/Laws.lean` | map fusion and the scalar JSON round trip (4.9) |
| `Fn/Text.lean` | ASCII case, trim, split, slice, literal replace, integers and decimals as text, and their laws |
| `Fn/Regex.lean` | the regular-expression subset, its compiler and the Pike VM that runs it |
| `Fn/Time.lean` | day numbers, instants, ISO 8601 and offsets from UTC |
| `Fn/Decimal.lean` | rounding modes, `roundDiv`, `roundTo`, decimal multiplication, division and rescaling, and their laws |
| `Fn/Order.lean` | the total order of values `Val.cmp` and its laws |
| `Fn/Check.lean` | the JSON checker of programs and the value codec; `Api/Fn.lean` registers `fn.run` and `fn.check` |

Where the implementation departs from the sketches, and why:

- **Types (4.1).** `Ty` is `unit | bool | int lo hi | num | dec s | str | list | map | option | result |
  record | sum | named i`. `num` is new: an untyped exact rational for the surface's `number` and `f64`,
  which still compute today (it goes when step 4 retires `f64`, EX-52). `instant` and `duration` are not
  built: time stays a number, as in the surface. `named i` indexes the program's table of declared types
  rather than naming a type, and record and sum fields are an inductive list (`TyFields`) so that `Ty`
  derives `DecidableEq`.
- **Meaning of a type (4.1, 4.8).** `Ty.denote D t` is not a structural Lean type but the subtype
  `{v : Val // Has D v t}` of one untyped value domain. A named type is unfolded by the typing rule
  `D[i]? = some t → Has D v t → Has D v (.named i)`, so a recursive declared union needs no generated
  inductive, and type safety still holds by construction (`eval` returns a `Ty.denote`).
- **Terms (4.2).** As sketched, plus `option` and `result` constructors with their eliminators (`optCase`,
  `resCase`), `roll` and `unroll` for named types and `self` for a self-call. A term is also indexed by
  the declared types `D`, the signatures `S` of the functions declared before its function (so the call
  graph is acyclic by construction) and its own function's signature `me` (whose error type `fail` raises).
  `mk` and `proj` take an index with a proof instead of a `Fin`.
- **Errors (4.3, 4.5).** `Err` is `overflow | operand | divZero | outOfRange | recursion`: integer
  arithmetic keeps the behaviour calculus's `overflow` and `operand` (it is `AOp.apply`,
  `arith_is_behav`), and `outOfRange` is a failed conversion (a fraction or a value outside the target
  range). A declared error is not an `Err`: `fail` raises it inside the body and the call returns it as the
  `err` of the callee's result.
- **Calls and recursion (4.3, 4.8).** A program lists its functions so that each calls only those before
  it; `Prog.calls` is structural on that list. A self-call is evaluated by well-founded recursion on the
  size of the argument at the function's decreasing parameter; a self-call whose argument is not smaller
  is the error `recursion`. This replaces the generated inductive of 4.8, and the price is that the
  structural check is not proved: that a self-call the surface accepts never reaches `recursion` is only
  tested (EX-47).
- **Order (4.6).** `Val.cmp` is one order on the value domain, defined by structure (sum values by
  variant position, then payload; `none` before `some`; lists item by item, the shorter first). The
  sketched `cmp_total` says nothing for a function into `Ordering` (every `Ordering` is one of three), so
  the laws proved are agreement with equality (`Val.cmp_eq_iff`) and antisymmetry (`Val.cmp_swap`).
  Transitivity, and that `sortByKey` is a sorted and stable permutation, are not proved yet (EX-46).
- **Decimals (4.5).** As sketched, with `roundTo_mono` stated as `q ≤ q' → roundTo r u q ≤ roundTo r u q'`
  (there is no Mathlib for `Monotone`), plus `roundDiv_scale` (rounding depends only on the fraction)
  and `rescale_spec` (the rescaling primitive is `roundTo` of the exact value). The surface has no decimal
  type yet, so decimals are reached only from core programs (the core cases of the case table).
- **Functions as arguments (EX-61).** Functions are second class: a term has a function context `Φ`
  apart from its data context `Γ`, with function types `FTy` (data arguments to a data result). A
  function value is a lambda `lam` (its body checked in `Sig.lam me`, which keeps self-calls but has no
  error type, so a lambda cannot `fail`) or a function variable `fvar`; `letFn` binds one, `app` applies
  one, and `map`, `filter`, `foldl` and `sortBy` take one. A function's signature lists its function
  parameters (`fps`) and calls pass them after the data arguments. Closures are Lean functions of the
  environment, so `eval` stays structural and total, and no value of the domain is a function: lists,
  records, results and JSON never hold one. The surface writes `fn(x, y: T) => e`; a parameter of type
  `fn(A, B) -> R`; `map(xs, f)`, `filter(xs, f)`, `find`, `any`, `all`, `sortBy(xs, f)` and
  `fold(xs, init, f)` beside the binder forms; `let f = fn(x: T) => e in ...` and `f(a)`. `find`, `any`
  and `all` lower to a `fold` over a `letFn`-bound predicate. `try` and `fail` inside a lambda are refused.
- **Union tests (EX-61).** `e is V` tests the case of a union, option, result, enum or JSON value. On a
  plain name in the condition of `if` or on the left of `&&`, it narrows: in the branch where it holds the
  name is the variant's payload (a union variant's record, the value of `Some`, `Ok` or `Err`, or the
  payload of a JSON kind), and a narrowed union value still stands for its union. It lowers to the
  eliminator of the type (`case`, `optCase`, `resCase`), so matching stays total and exhaustive.
- **JSON (EX-61).** `json` is a built-in type whose values are the sum `Null | Bool | Number | String |
  Array (list json) | Object (map str json)`, numbers exact rationals. `jsonView` and `jsonOf` convert
  between a JSON value and that sum, so `match j { String(s) => ..., _ => ... }` and the accessors
  (`jsonGet`, `jsonAt`, `asString`, `asNumber`, `asBool`, `asArray`, `asObject`, `isNull`, each total and
  giving an option) are cases on it. `toJson(e)` writes any data value in serde's external form (a unit
  variant is its name, a newtype variant `{"V": x}`, any other `{"V": {...}}`, an absent optional field
  `null`; a newtype variant is marked in the core by its one field being named `""`); `decode(j, "T")`
  reads a JSON value as the declared type `T` and gives `result<T, string>`, the error naming where the
  value is wrong (`expected an integer in 0..255 at $.lines[2].qty`). Decoding runs on a fuel bound
  (100000 steps), past which it reports `too deep`. A missing field reads as `null`, so it is accepted for
  an optional field and reported as the field's type otherwise. A string-keyed map is a JSON object; a
  map with other keys is a list of pairs.
- **Primitives (4.4).** The catalogue is `Prim` in `Fn/Prim.lean`: checked integer arithmetic, exact
  `num` arithmetic (the calculus's untyped `arithVals`), conversions, `eq` and `cmp` by `Val.cmp`,
  decimal addition, subtraction, multiplication, division and rescaling, strings by scalar value (`trim` with
  Rust's White_Space set, `snakeCase`, ASCII classes), list and map operations and `sortByKey`. The
  primitives EX-62 added sit in a second inductive, `XPrim`, reached through `Prim.ext`: one inductive
  with all of them overflowed Lean's stack while compiling, as did integer indices fixed at
  `±maxSafe`, so the date primitives take their integer bounds as parameters.
- **Text (EX-62).** `toLowerAscii` and `toUpperAscii` change only `A`-`Z` and `a`-`z`; every other
  character, `É` and `ß` included, is kept, so the result is the same in every target and needs no
  Unicode version. Full Unicode case mapping is not in the core. `split(s, sep)` splits at every
  separator (an empty separator gives the characters), `join(xs, sep)`, `slice(s, i, j)` takes
  characters `i` to `j` by scalar value and clamps to the string, `replace(s, pat, by)` replaces every
  literal occurrence from the left (an empty pattern changes nothing), alongside the existing `trim`,
  `startsWith` and `endsWith`.
- **Numbers as text (EX-62).** `parseInt(s)` gives `result<i64, string>`: an optional `-` or `+` and
  at least one digit, nothing else, and the value inside the safe range. `parseNumber(s)` reads a decimal
  (`-12.50`) exactly as a rational; there is no exponent form. `isInteger(n)` tests a number,
  `formatFixed(n, k)` writes it with `k` places (a literal, 0 to 20), rounding half to even.
- **Regular expressions (EX-62).** `matches(s, p)`, `regexFind(s, p)` (the first match or null),
  `captures(s, p)` (the groups of the first match, each optional) and `replaceRegex(s, p, by)` (every
  match, by literal text). The pattern must be a literal and is checked when the function is: an RE2-style
  subset of literals, `.`, classes and their negation, `\d \w \s` and their negations (ASCII), anchors
  `^` and `$` of the whole string, capturing and non-capturing groups, alternation, and the quantifiers
  `* + ? {n} {n,} {n,m}` (at most 100), each optionally lazy. Matching is leftmost-first, as RE2 and Perl,
  and runs on a Pike VM, so it is linear in the input and total. Backreferences, lookaround, flags and
  Unicode classes are refused. The JavaScript copy runs its own Pike VM rather than `RegExp`, whose
  semantics differ.
- **Dates (EX-62).** A calendar date is an `i64` day number (days since 1970-01-01, proleptic Gregorian),
  an instant a `timestamp` in milliseconds since the epoch; a duration is milliseconds, added with `+`.
  `parseDate` and `formatDate` read and write `YYYY-MM-DD`; `parseInstant` reads
  `YYYY-MM-DDTHH:MM[:SS[.fff]]` with `Z` or `±HH:MM` (a bare date is its UTC midnight) and
  `formatInstant` writes `YYYY-MM-DDTHH:MM:SS.sssZ`, a year outside 0..9999 with a sign and six digits as
  JavaScript does. `year`, `month`, `dayOfMonth` and `weekday` (ISO, Monday 1) take a day number,
  `addMonths(d, n)` clamps to the month's last day, and dates compare as integers. A time zone is an
  explicit offset in minutes: `parseOffset("-03:30")`, `dateOf(t, offset)` and `startOfDate(d, offset)`.
  The core has no time-zone database and no `now`, so the offset in force on a day (daylight saving
  included) and the current time are inputs the caller supplies.

The core program and its values cross the call boundary as JSON. A program is `{types, fns: [{params,
ret, err?, dec?, fps?, body}]}` (`fps` the function parameters, each `{"fn": [[args], ret]}`); a type is `"unit"`, `"bool"`, `"num"`, `"str"`, `"json"`, `{"int": [lo, hi]}`, `{"dec": s}`,
`{"list": T}`, `{"map": [K, V]}`, `{"option": T}`, `{"result": [T, E]}`, `{"record": [[name, T], ...]}`,
`{"sum": [[name, T], ...]}` or `{"named": i}`; a term is an array headed by its constructor (`["var", i]`,
`["prim", [name, ...params], [args]]`, `["fold", list, init, step]`, `["ann", T, term]` where an inferring
position needs a type, `["lam", [args], ret, body]` and `["fvar", i]` as function arguments, `["letFn", f,
body]`, `["app", i, [args]]`, `["map", f, list]`, and so on; `Fn/Check.lean` lists them all). A JSON value
is `[kind, payload]` with kind 0 to 5 in the order above, a number as `"n/d"` and an object as its
members in key order.

### 4.1 Types

```lean
inductive Ty where
  | unit | bool
  | int  (lo hi : Int)            -- a bounded integer; the declared integer types are instances
  | dec  (scale : Nat)            -- a fixed-point decimal: an integer count of 10^-scale
  | str                           -- a sequence of Unicode scalar values
  | instant | duration            -- milliseconds since the epoch, and a signed span in milliseconds
  | list (t : Ty)
  | map  (k v : Ty)               -- ordered by the key's total order (4.6)
  | option (t : Ty)
  | result (t e : Ty)
  | record (fs : List (String × Ty))    -- fields in declaration order
  | sum    (vs : List (String × Ty))    -- variants; a unit variant has payload `unit`
  | named  (id : String)                -- a declared type, unfolded by the environment
deriving DecidableEq, Repr
```

Choices, each deliberate:

- **No floating point.** `f64` stays a representation type of the format for data that arrives as a
  double, but no core operation computes on it. Business arithmetic is integer or fixed-point decimal.
- **Bounded integers.** The bounds of the declared integer types are those the format already fixes
  (`u64` and `i64` limited to `±(2^53 - 1)`, [semantics.md](semantics.md#values-numbers-and-time)), so the
  core agrees with the behaviour calculus and with JavaScript targets without big integers. A wider type
  is a future decision, not a default.
- **Decimals carry their scale in the type.** `dec 2` holds money in cents. Mixing scales needs an
  explicit conversion with a rounding mode (4.5).
- **Second-class functions.** A function can be passed (a lambda, a function parameter or a let-bound
  function) but never stored or returned: function types take and give data, and no value holds a
  function. The combinators (`map`, `filter`, `fold`, `sortBy`, `find`, `any`, `all`) take a binder
  (`map(x in xs, e)`) or a function (`map(xs, fn(x) => e)`). This keeps every term translatable to SQL
  where its operations allow, keeps closures inlinable in every backend, and keeps totality structural
  (4.0, "Functions as arguments"; it was first order before EX-61).

The meaning of a type is a Lean type:

```lean
def Ty.denote : Ty → Type
  | .unit => Unit | .bool => Bool
  | .int lo hi => { z : Int // lo ≤ z ∧ z ≤ hi }
  | .dec _ => Int                      -- the mantissa; the scale is in the type
  | .str => List Char                  -- Char is a Unicode scalar value in Lean
  | .instant => Int | .duration => Int
  | .list t => List t.denote
  | .map k v => SortedMap k.denote v.denote   -- keys strictly ascending, no duplicates
  | .option t => Option t.denote
  | .result t e => Except e.denote t.denote
  | .record fs => HList (fs.map (·.2.denote))
  | .sum vs => Sigma (fun i : Fin vs.length => (vs.get i).2.denote)
  | .named _ => Empty                  -- unfolded before evaluation; never reached
```

`named` types are unfolded by elaboration against the specification's `types`, so the core sees only
structural types. A recursive declared type (a union that names itself through a variant, which the format
allows) needs an inductive family rather than this structural `denote`; section 4.8 states how. (As built,
neither: named types stay in the core and are unfolded by the typing of one value domain, 4.0.)

### 4.2 Terms

Terms are indexed by a context of variable types and by their own type, with de Bruijn indices, so scoping
and typing are by construction:

```lean
abbrev Ctx := List Ty

inductive Var : Ctx → Ty → Type where
  | here  : Var (t :: Γ) t
  | there : Var Γ t → Var (s :: Γ) t

inductive Tm : Ctx → Ty → Type where
  | var    : Var Γ t → Tm Γ t
  | lit    : Lit t → Tm Γ t
  | prim   : Prim args r → Args Γ args → Tm Γ r          -- the catalogue (4.4)
  | let_   : Tm Γ s → Tm (s :: Γ) t → Tm Γ t
  | ite    : Tm Γ .bool → Tm Γ t → Tm Γ t → Tm Γ t
  | mk     : (i : Fin vs.length) → Tm Γ (vs.get i).2 → Tm Γ (.sum vs)
  | case   : Tm Γ (.sum vs) → Alts Γ vs t → Tm Γ t         -- one alternative per variant: exhaustive
  | record : Fields Γ fs → Tm Γ (.record fs)
  | proj   : Tm Γ (.record fs) → (i : Fin fs.length) → Tm Γ (fs.get i).2
  | fold   : Tm Γ (.list a) → Tm Γ b → Tm (a :: b :: Γ) b → Tm Γ b
  | fail   : Tm Γ e → Tm Γ t                                -- only where e is the function's error type
  | call   : FnRef args r → Args Γ args → Tm Γ r            -- another declared function
```

`option`, `result`, `map`, `filter`, `find`, `any`, `all`, `sortBy`, `groupBy` and the decision tables of
section 6 are not core constructs: elaboration lowers them to `case`, `fold` and primitives. `try` lowers
to a `case` on a `result` that re-raises with `fail`.

### 4.3 Evaluation

Evaluation is a Lean function, so it is deterministic by definition and Lean's termination checker is the
totality proof for the core:

```lean
inductive Err where
  | overflow | divZero | outOfRange
  | failed (e : Σ t : Ty, t.denote)    -- a declared error, carried with its type

abbrev Env (Γ : Ctx) := HList (Γ.map Ty.denote)

def eval (fns : FnEnv) : Tm Γ t → Env Γ → Except Err t.denote
  | .var v,      ρ => .ok (ρ.get v)
  | .lit l,      _ => .ok l.denote
  | .prim p as,  ρ => do let xs ← evalArgs fns as ρ; p.apply xs
  | .let_ e b,   ρ => do let x ← eval fns e ρ; eval fns b (x ::ₕ ρ)
  | .ite c a b,  ρ => do if (← eval fns c ρ) then eval fns a ρ else eval fns b ρ
  | .fold xs z f, ρ => do
      let l ← eval fns xs ρ
      l.foldlM (fun acc x => eval fns f (x ::ₕ acc ::ₕ ρ)) (← eval fns z ρ)
  | .fail e,     ρ => do throw (.failed ⟨_, ← eval fns e ρ⟩)
  | .call f as,  ρ => do let xs ← evalArgs fns as ρ; fns.apply f xs
  | ...
```

- **Order of evaluation** is fixed: arguments left to right, `let` before its body, the condition of an
  `ite` before one branch, a `fold` over the list from the first element. It is observable only through
  which error is reported when two would be; the order is part of the meaning, and every backend follows
  it (the behaviour calculus already fixes the same kind of order, marked `ORDER` in `Expr.lean`).
- **Calls.** `FnEnv` holds the specification's functions. The call graph is acyclic apart from structural
  recursion (4.8), so `fns.apply` is defined by well-founded recursion on the position of the function in
  a topological order of the call graph, plus the structural measure of a self-call. Elaboration refuses a
  specification whose call graph has another cycle, as the body language does today.
- **Errors** are values of `Except`. No primitive returns a default on failure: overflow, division by zero
  and an out-of-range conversion are errors, as in the behaviour calculus.

### 4.4 The primitive catalogue

Each primitive is a Lean definition with its type in the index, so a backend has one specification per
primitive:

```lean
inductive Prim : List Ty → Ty → Type where
  | addInt (lo hi) : Prim [.int lo hi, .int lo hi] (.int lo hi)    -- checked: outOfRange
  | divInt (lo hi) : Prim [.int lo hi, .int lo hi] (.int lo hi)    -- truncates toward zero; divZero
  | addDec (s)     : Prim [.dec s, .dec s] (.dec s)
  | mulDec (s t u) (r : Rounding) : Prim [.dec s, .dec t] (.dec u) -- exact product, then rounded to u
  | rescale (s u) (r : Rounding)  : Prim [.dec s] (.dec u)
  | cmp (t) (o : Ord3) : Prim [t, t] .bool                         -- the total order of 4.6
  | eq  (t) : Prim [t, t] .bool                                    -- structural equality
  | strLen : Prim [.str] (.int 0 maxLen)                           -- scalar values, not bytes
  | concat : Prim [.str, .str] .str                                -- checked against maxLen
  | ...
```

The catalogue is closed: a specification cannot add a primitive, as a `language` cannot today. A new
primitive is a change to Exegra (its Lean definition, its JavaScript copy, each backend and the
conformance cases) made together. The catalogue is the place where the language meets the targets, so
every primitive states, next to its definition, the target behaviour it must match and the cases that
show it.

### 4.5 Numbers

- **Integers** are Lean `Int` in the type's bounds. `+ - *` are exact, then checked; a result outside the
  bounds is `outOfRange`. Division truncates toward zero and the remainder has the sign of the dividend,
  as `divIn` and `Int.tdiv`/`Int.tmod` already define it for the behaviour calculus; the same definitions
  are reused, not restated.
- **Decimals** are an integer mantissa at the type's scale. Addition and subtraction need equal scales.
  Multiplication and division compute the exact rational result and round it to the result scale with a
  rounding mode that the term states. There is no default rounding mode.

```lean
inductive Rounding where
  | down | up | halfUp | halfDown | halfEven | ceiling | floor

/-- Round an exact rational to an integer count of 10^-u. -/
def roundTo (r : Rounding) (u : Nat) (q : Rat) : Int := ...

theorem roundTo_exact (r : Rounding) (u : Nat) (z : Int) :
    roundTo r u ((z : Rat) / 10 ^ u) = z := ...       -- exact values are never changed
theorem roundTo_mono (r u) : Monotone (roundTo r u) := ...
```

  These are the properties a reviewer relies on when money is computed, and they are proved once.
- **Conversions** between integers, decimals and their text forms are primitives with stated failure:
  parsing a malformed text is an error value, never zero.

### 4.6 Strings, ordering and maps

- A string is a list of Unicode scalar values (`List Char` in Lean). Length counts scalar values.
  Comparison is lexicographic by scalar value, as the existing expression language compares strings.
  Case mapping, if added, names its Unicode version, since case tables change between versions. As built,
  case is ASCII-exact (4.0, "Text") and needs no version.
- **Every type has one total order**, defined in Lean by structure: numbers by value, strings by scalar,
  `false < true`, lists lexicographically, records field by field in declaration order, sums by variant
  position and then payload, `none` before any `some`. `sortBy` is stable and uses this order, so a sort
  gives the same list in every target.
- **Maps** are sorted by that order. Iteration, printing and equality of maps are in key order, never in
  insertion or hash order, so a map means the same everywhere.

```lean
def Ty.cmp : (t : Ty) → t.denote → t.denote → Ordering := ...
theorem Ty.cmp_total (t) : ∀ a b, t.cmp a b = .lt ∨ t.cmp a b = .eq ∨ t.cmp a b = .gt := ...
theorem Ty.cmp_eq_iff (t) : ∀ a b, t.cmp a b = .eq ↔ a = b := ...      -- order agrees with equality
theorem Ty.cmp_trans (t) : ... := ...
```

### 4.7 Time

As built (4.0, "Dates"): instants and day numbers, with a fixed offset in minutes in place of the
zone-rules value sketched below; a named tz database is not in the core yet.

An `instant` is an integer count of milliseconds since the Unix epoch, a `duration` a signed count. The
core has no clock: the current time is a parameter, given by the derivation or the machine that calls the
function. Calendar operations (start of day, add a month, the weekday) need a time zone and its rules;
they take a zone-rules value as a parameter, built from a named rules version by the generator profile, so
the function itself stays pure and its result depends only on its inputs.

### 4.8 Totality and recursion

The core's only iteration is `fold` over a finite list, and its only recursion is structural recursion on a
recursive declared union (the body language already allows exactly this, WG-4957). For the latter the
types need an inductive family rather than the structural `denote` of 4.1: a recursive declared type is
given as a signature functor, and its meaning is the least fixed point of that functor as a Lean
inductive, generated per specification by the elaborator (the same way `Exegra.Elab` lays out a
specification's machines today). A self-call is accepted when it passes a strict sub-value at one fixed
parameter, which Lean's structural recursion on that inductive then accepts without a separate proof.

What this excludes on purpose: unbounded loops, general recursion, `while`, fixed points of functions.
Business decisions do not need them; when one seems to, the iteration belongs to the surrounding
construct (a state machine steps, a derivation's need loop rounds), which already has its own bound.

### 4.9 The theorems the core comes with

| Theorem | What it gives | How | Status |
|---|---|---|---|
| Type safety | A well-typed term never gets stuck | By construction: `Tm` is intrinsically typed and `eval` is total on it | `eval_typed`, proved; it reads back the typing `eval`'s result type carries |
| Determinism | One input, one output | `eval` is a function | `eval_deterministic`, proved; trivial for the same reason |
| Totality | Every function terminates | Lean accepts `eval` and `fns.apply` (4.3, 4.8) | `Prog.calls_total`, proved; the content is that Lean accepts `eval`, `runSelf` and `Prog.calls` as total definitions |
| Elaboration is faithful | Each surface form means its documented lowering | One lemma per sugar form: `eval (lower s) = evalSurface s` against a small reference semantics of the surface form, or, more cheaply, the lowering *is* the definition of the form | Not proved: the elaborator is JavaScript, checked on the case table and every fixture example (EX-47) |
| Decimal laws | Rounding never changes an exact value, is monotone | 4.5 | `roundTo_exact`, `roundTo_mono`, `roundDiv_scale`, `rescale_spec`, proved |
| Order laws | `sortBy` and maps are deterministic | 4.6 | `Val.cmp_eq_iff`, `Val.cmp_swap`, proved; transitivity and `sortByKey` sortedness and stability not yet (EX-46) |
| Integer arithmetic is the calculus's | One definition of overflow, division and remainder | 4.10 | `arith_is_behav`, proved (by `rfl`) |
| Fusion laws | `map f ∘ map g = map (f ∘ g)`, filter before map, fold of append | Backends may optimise only by a proved law | Map fusion proved where the inner function cannot fail (`mapM_fusion`, `eval_map_map`); `mapM_fusion_needs_total` shows the side condition is needed, since errors are ordered. Filter and fold laws not yet |
| JSON round trip | Decoding what `toJson` wrote gives the value back | 4.0 | Proved for strings, Booleans, numbers and integers in range (`fromJ_toJ_str`, `_bool`, `_num`, `_int`) and for the kind view (`jsonOf_jsonView`); for records, unions and lists only tested on the case table |
| Text laws | Parse after format is the identity; trim and case conversion are idempotent | 4.0 | `parseZ_showZ`, `trimWS_idem`, `asciiLower_idem`, `asciiUpper_idem`, proved |
| Examples | Every example holds | `decide` or `native_decide` on the closed term `eval f args = expected` | Run, not proved: every example goes through `fn.run` |

Each proved theorem is a `lean-theorem` claim of Exegra's self-specification (`fn-core-*`), so a `sorry`, a
partial or opaque definition, or a changed statement shows up as a violated claim.

Beyond the core's own theorems, a claim about a specified function becomes a Lean statement about its
generated definition, proved in the specification's proof file as behaviour claims are today. Two kinds
are common and can often be closed automatically:

- **finite-domain claims** (every combination of enum inputs, a decision table) by `decide`;
- **algebraic claims** (a discount never exceeds the price, a total is the sum of its lines) by `simp`,
  `omega` and the decimal lemmas, falling back to a hand proof.

### 4.10 Relation to the behaviour calculus

The guard and effect expressions of machines (`Core/Behav`) share the core's values and arithmetic:
integers, exact rationals for untyped numbers, booleans and strings, with the same checked operations. The
design makes this sharing explicit instead of parallel:

- the core reuses `AOp.apply`, the checked range and the division rules of `Core/Behav`, and adds
  decimals, structured values and the combinators;
- a guard is a core term of type `bool` in the context of the machine's variables and the event's
  payload, and an effect's right-hand side a core term of the variable's type;
- a machine may call a declared function from a guard or an effect, and the behaviour calculus evaluates
  the call with the core's `eval`. The existing theorems about machines then hold for machines that call
  functions, provided the function cannot fail where the machine would not (a function's error is a step
  error, as an evaluation error is today).

## 5. Representation in the specification

A function keeps its current shape (`params`, `returns`, `errors`, `let`, `examples`). Its `body` may be
written as surface text, as today, or held as the AST:

```jsonc
{ "id": "line-total",
  "params": [{"name": "line", "type": "order-line"}],
  "returns": "money",                                // a declared scalar over dec 2
  "body": "rescale(line.unit-price * line.quantity, 2, half-even)",
  "ast": { "op": "rescale", "scale": 2, "rounding": "half-even",
           "args": [{ "op": "mul", "args": [{"path": ["line", "unit-price"]}, {"path": ["line", "quantity"]}] }] } }
```

The canonical form is the AST; the text is its printing. Exegra prints the AST to text deterministically,
so an edit in either form is stored as the AST and shown as the text. Diffs, renames and impact analysis
work on the AST.

## 6. Surface syntax and its extensions

The surface language is the current body language: ML-style expressions, `let`, `if`, `match`,
constructors, `fail` and `try`, and the binder combinators. It has the property a modern Lisp has (an
expression language whose programs are data) without the parenthesised syntax: the data is the AST, and
the syntax is chosen for reading. The extensions:

**Pipes.** `xs |> filter(x in _, x.active) |> map(x in _, x.price)`: sugar for nested calls, lowered
before typing.

**Record update.** `line with { quantity: line.quantity + 1 }`: lowered to a record construction that
copies the other fields.

**Decision tables.** A table of conditions and results, the form business rules are most often given in:

```
decide shipping(order) by
  | order.total >= 100.00 & order.region == Region.Domestic  => 0.00
  | order.region == Region.Domestic                         => 4.95
  | order.region == Region.Abroad                           => 14.50
```

A table states its hit policy: `first` (the first matching row, lowered to nested `ite`) or `unique` (at
most one row matches). Exegra checks, where the conditions range over finite types (enums, booleans,
comparisons of one variable with constants):

- **completeness**: every input matches some row, or the table ends with a default row;
- **overlap** for `unique`: no input matches two rows;
- **unreachable rows** for `first`: no row is shadowed by the rows above it.

These checks are decidable on that fragment and are proved, not sampled: the elaborator emits the
statement and Lean decides it. Conditions outside the fragment are allowed; the table is then checked only
for the parts that are in it, and the result says so.

**Comprehensions.** A query over lists, written once:

```
from l in order.lines
where l.quantity > 0
group by l.category
select { category: key, total: sum(l.price) }
```

It lowers to `filter`, `groupBy` and `fold`, so it has the core's meaning in every target. When the list is
the rows of a record the derivation loads (the `load` contract of a read or command derivation), the SQL
backend may instead translate the comprehension into the query that loads it. That translation is correct
only if the SQL meaning equals the core meaning on every input, which is not true in general (SQL's null
logic, collation and numeric rules differ). The SQL backend therefore accepts only a stated subset
(section 7.2), and its agreement with the core is checked on the conformance suite.

## 7. Backends and conformance

### 7.1 TypeScript and Rust

Each backend emits one module per element with functions, translating core terms directly: `let` to a
constant, `case` to a switch on a discriminant, `fold` to a loop over the list, `fail` to an error result
(never a thrown exception), decimals to an integer mantissa (`bigint` in TypeScript, `i128` in Rust) with
the catalogue's rounding functions. Bounded integers are checked after each operation, as the catalogue
says. The generated code has no dependency beyond a small runtime of the catalogue per target.

### 7.2 SQL (query subset)

Comprehensions over loaded records, with `where` conditions, projections, grouping and aggregates over
integers and decimals, comparisons of strings in a binary collation, and no calls of other functions. The
backend refuses anything outside the subset, and the derivation then loads the rows and runs the core
function in the host language instead. The subset is small on purpose: it grows only with conformance
cases that show SQL agreeing with the core.

### 7.3 Conformance

- **One case table** of functions, inputs and expected outputs or errors, like
  `tests/fixtures/expr-cases.json` for the expression language. The expected values come from the Lean
  evaluator, not from any backend. Built: `tests/fixtures/fn-cases.json`, filled by
  `node tools/fn-cases.js --write`, run by `tests/core/fn-core.test.js` on the JavaScript evaluator and the
  Lean core.
- **Every example** of every function in a specification becomes a test in each generated target.
- **Differential testing**: generated inputs (from the parameter types) run through the Lean evaluator,
  compiled to WebAssembly as the behaviour calculus is today, and through each backend; any difference is
  a backend bug.
- A backend is accepted for a specification when the case table, the examples and the differential run
  agree.

## 8. What stays outside the language

- **Effects**: loading and saving records, sending messages, reading the clock. They are stated by
  derivations (load, decide, commit), machines (transitions that emit) and contracts.
- **Presentation**: rendering, layout, styling. The UI kernel calls functions for the values it shows.
- **Framework code**: routing, authentication plumbing, persistence mapping. It is the generator profile of
  each target.
- **Code nobody has stated as a decision**: it stays hand-written behind a contract with postconditions.
  Transliterating it into the language would make the specification longer without making it more
  checked.

## 9. Moving from the current body language

The current body language is already pure, typed, first-order and limited to structural recursion, so the
change is mostly underneath it:

1. **Built.** Define the core types, terms, evaluator and primitive catalogue in Lean, reusing the
   arithmetic of `Core/Behav` (4.0).
2. **Built.** Write the elaborator from the existing AST to core terms, and run every function example of
   the self-specification and the fixtures through the Lean evaluator; differences between the JavaScript
   and Lean evaluators are resolved in favour of Lean and recorded.
3. **Built.** Make the Lean evaluator normative: the JavaScript evaluator becomes the shell's copy, held to
   it by the case table.
4. Add decimals and rounding to the surface, retire `f64` from computation (EX-52). The core has decimals.
5. Add decision tables with their checks (EX-49), then comprehensions, pipes and record update (EX-50).
6. Backends: TypeScript first, then Rust, then the SQL subset (EX-51).
7. Claims about functions: allow a `lean-theorem` claim to name a function, and generate its Lean
   definition into the proof environment.

What steps 2 and 3 found. The self-specification has no functions yet, so the examples are those of the
fixture specifications (functions, derivations, format gaps): 142 examples of the functions the elaborator
accepts agree on both evaluators. It refuses the functions that use `eval`, `check` or `print` of a
language, `parseTime`, `format` with `{:?}` or `{:json}` or of a number, and every function that calls one
(EX-48; the `json` type was refused too until EX-61 added it to the core). The case table adds 68 surface cases chosen where the evaluators could
part (bounds, division, short-circuits, ordering, strings, maps, matching, errors, recursion) and 24 core
cases (decimal rounding in every mode, the recursion check, a refused body). The differences:

- **Enum order.** The JavaScript evaluator ordered enum values by name in `sortBy`, `keys` and `values`;
  the core, like Rust's derived `Ord`, orders them by declaration position. Resolved in favour of Lean: the
  JavaScript evaluator now orders enums by position.
- **Number arithmetic.** `0.1 + 0.2` is `0.3` in the core and `0.30000000000000004` in JavaScript, which
  computes `number` and `f64` in doubles. Not resolved yet: recorded in the case table as a known
  difference until step 4 removes `f64` from computation (EX-52).
- **Fault kinds.** A fraction added to an integer is `outOfRange` in the core and an overflow in
  JavaScript; the table counts both as the same kind of fault.

EX-61 added 38 surface cases (lambdas, function parameters, `is` narrowing, JSON encoding, decoding and
access) and 4 core cases (a `letFn` lambda, a lambda that tries to `fail`, an unbound function variable,
a decoding error with its path); both evaluators agree on all of them. It took over from EX-48 the `json`
type (the `blank-view` and `empty-block` fixtures now elaborate) and from EX-50 the function arguments of
the combinators; EX-48 keeps `eval`, `check`, `print`, `parseTime` and `format`, EX-50 keeps
comprehensions, pipes and record update.

EX-62 added 41 surface cases (case, split, slice, replace, integer and decimal parsing, `formatFixed`,
each regular-expression operation, dates, instants and offsets) and 2 core cases (a pattern outside the
subset is refused, `formatFixed` of a third); both evaluators agree on all of them.

Writing the case table also found a bug in the core itself: reading `sortKeyed` for the stability case
showed it did not keep equal keys in order. It was fixed before the table was filled, so no case records
it as a difference.

## 10. Open questions

- **Wider integers.** Whether a type wider than `±(2^53 - 1)` is needed, and what it costs the
  JavaScript targets (`bigint` everywhere it appears).
- **Recursive types in the core.** Phase 1 avoided generated inductives with one untyped value domain
  and a typing relation (4.0). Whether to prove the structural check of self-calls on that domain, or to
  move to generated inductives so that Lean's structural recursion is the proof (EX-47).
- **Decision-table fragment.** How far the decidable fragment can go (linear arithmetic over one variable,
  through `omega`) before the checks become slow.
- **Text.** Which Unicode operations belong in the catalogue (normalisation, full case mapping, grapheme
  counting), each pinned to a Unicode version; case is ASCII-only today.
- **Time zones.** Whether to carry a pinned tz database as a primitive's data, or keep offsets as inputs.
- **Effects as data.** Whether functions should be able to *return* a description of an effect (a command
  value the surrounding construct carries out, as the UI kernel's `update` does), which keeps them pure
  and lets more of a command's logic move into the language.
