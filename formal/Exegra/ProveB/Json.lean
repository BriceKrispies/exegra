import Exegra.ProveB.Core

/-!
The JSON protocols of `exegra prove` on the behaviour calculus (`exegra-lean explore` and
`temporal`, `engine.explore`, `engine.temporal`) and the live view's claim checks, over the
explorer of `ProveB.lean`.
-/

namespace Exegra.V2.ProveB

open Exegra
open Exegra.V2.B

/-! ### The protocols -/

def fieldOr (o : List (String × Value)) (k : String) : Value := (objGet? o k).getD .undef

def activeIds (I : Info) (mask : List Bool) : List String :=
  ((I.env.faults.zip mask).filter (·.2)).map (·.1.id)

open Encode in
/-- A counterexample as `exegra prove` shows it: the fault mask, the search picks, the positions
of the delivered entries in their queues, the active faults, the initial configuration and the
replayed steps. -/
def cexJson (I : Info) (sys : Core.Behav.Sys) (id : String) (root : State) (picks : List Nat) : Value :=
  let mask := root.mask
  let (pairs, seq) := initPairs I sys mask
  let metas := alignMetas root.cfg.pending pairs
  let (steps, positions) := replay I sys [] [] [] 0 root metas seq picks
  o [("id", s id), ("verdict", s "counterexample"),
     ("mask", a (mask.map Value.bool)), ("picks", a (picks.map nat)), ("positions", a (positions.map nat)),
     ("faults", strings (activeIds I mask)),
     ("initial", configuration I.input (toConf I root.cfg metas {})),
     ("steps", a (steps.map (Encode.step I.input)))]

open Encode in
def verdictJson (I : Info) (sys : Core.Behav.Sys) (id : String) (r : Gen.Result State) : Value :=
  match r with
  | .holds k => o [("id", s id), ("verdict", s "holds"), ("states", nat k)]
  | .incomplete why k => o [("id", s id), ("verdict", s "incomplete"), ("reason", s why.name), ("states", nat k)]
  | .counterexample p => cexJson I sys id p.root p.picks

open Encode in
def tverdictJson (I : Info) (sys : Core.Behav.Sys) (id : String) (r : Gen.Result TNode) : Value :=
  match r with
  | .holds k => o [("id", s id), ("verdict", s "holds"), ("states", nat k)]
  | .incomplete why k => o [("id", s id), ("verdict", s "incomplete"), ("reason", s why.name), ("states", nat k)]
  | .counterexample p => cexJson I sys id p.root.1 p.picks

def natField (root : List (String × Value)) (k what : String) : Except String Nat :=
  match fieldOr root k with
  | .num x => pure x.floor.toNat
  | _ => throw s!"{what}: \"{k}\" must be a number"

/-- `{input, claims: [{id, expr}], bound, maxStates}`: the explorer's result per claim. -/
def exploreValue (req : Value) : Except String String := do
  let root ← match req with
    | .obj _ fs => pure fs
    | _ => throw "explore: the request must be an object"
  let (_, sys, I) ← prepare (fieldOr root "input")
  let bound ← natField root "bound" "explore"
  let cap ← natField root "maxStates" "explore"
  let claims ← match fieldOr root "claims" with
    | .arr _ xs => xs.mapM fun c => match c with
      | .obj _ fs => match fieldOr fs "id", fieldOr fs "expr" with
        | .str id, .str e => pure (id, e)
        | _, _ => throw "explore: a claim needs \"id\" and \"expr\" strings"
      | _ => throw "explore: a claim must be an object"
    | _ => throw "explore: \"claims\" must be an array"
  let results := claims.map fun (id, e) => verdictJson I sys id (exploreClaim sys I e bound cap)
  pure (Json.write (Encode.o [("faults", Encode.strings (I.env.faults.map (·.id))), ("results", Encode.a results)]))

def decodeMatcher (v : Value) : Except String Matcher :=
  match v with
  | .obj _ fs =>
    match fieldOr fs "event", fieldOr fs "transition" with
    | .str e, _ => pure (.event e)
    | _, .str t => pure (.transition t)
    | _, _ => throw "temporal: a matcher needs an \"event\" or a \"transition\" string"
  | _ => throw "temporal: a matcher must be an object"

def decodeForm (v : Value) : Except String Form :=
  match v with
  | .obj _ fs =>
    match fieldOr fs "method" with
    | .str "never" => do pure (.never (← decodeMatcher (fieldOr fs "occurs")))
    | .str "precedes" => do pure (.precedes (← decodeMatcher (fieldOr fs "first")) (← decodeMatcher (fieldOr fs "then")))
    | .str "within" => do
      pure (.within (← decodeMatcher (fieldOr fs "trigger")) (← decodeMatcher (fieldOr fs "response"))
        (← natField fs "bound" "temporal"))
    | .str "quiet-after" => do
      pure (.quietAfter (← decodeMatcher (fieldOr fs "trigger")) (← decodeMatcher (fieldOr fs "forbidden"))
        (← natField fs "bound" "temporal"))
    | .str "eventually" => do
      let o ← match fieldOr fs "occurs" with
        | .undef => pure none
        | m => do pure (some (← decodeMatcher m))
      let e ← match fieldOr fs "expr" with
        | .undef => pure none
        | .str x => pure (some x)
        | _ => throw "temporal: \"expr\" must be a string"
      pure (.eventually o e)
    | _ => throw "temporal: \"method\" must be never, precedes, eventually, within or quiet-after"
  | _ => throw "temporal: a claim form must be an object"

/-- `{input, claims: [{id, evaluate}], bound, maxStates}`: the temporal check's result per claim. -/
def temporalValue (req : Value) : Except String String := do
  let root ← match req with
    | .obj _ fs => pure fs
    | _ => throw "temporal: the request must be an object"
  let (_, sys, I) ← prepare (fieldOr root "input")
  let bound ← natField root "bound" "temporal"
  let cap ← natField root "maxStates" "temporal"
  let claims ← match fieldOr root "claims" with
    | .arr _ xs => xs.mapM fun c => match c with
      | .obj _ fs => match fieldOr fs "id" with
        | .str id => do pure (id, ← decodeForm (fieldOr fs "evaluate"))
        | _ => throw "temporal: a claim needs an \"id\" string"
      | _ => throw "temporal: a claim must be an object"
    | _ => throw "temporal: \"claims\" must be an array"
  let results := claims.map fun (id, f) => tverdictJson I sys id (tcheckB I sys f bound cap)
  pure (Json.write (Encode.o [("faults", Encode.strings (I.env.faults.map (·.id))), ("results", Encode.a results)]))

def runExplore (text : String) : Except String String := do exploreValue (← Json.parse text)
def runTemporal (text : String) : Except String String := do temporalValue (← Json.parse text)

/-! ### The live view's claim checks, by the same evaluator -/

/-- What a step of a trace shows to a matcher (`occurrences` of `src/core/claims.js`): the event it
delivers when its kind is `deliver`, and the transitions that fired in it. -/
def occOfStep (step : Value) : Occ :=
  let delivered := match fieldOf? step "kind", fieldOf? step "event" >>= (fieldOf? · "id") with
    | some (.str "deliver"), some (.str e) => some e
    | _, _ => none
  let fired := match fieldOf? step "fired" with
    | some (.arr _ fs) => fs.filterMap fun f => match fieldOf? f "transition" with
      | some (.str t) => some t
      | _ => none
    | _ => []
  let time := match fieldOf? step "time" with
    | some (.num x) => x.floor.toNat
    | _ => 0
  { delivered, fired, time }

open Encode in
/-- `{expr, configs: [config]}`: per configuration `{value: b}` or `{error: message}` (`claimTruth`). -/
def exprOnConfigsValue (args : Value) : Except String String := do
  let src ← match fieldOf? args "expr" with
    | some (.str x) => pure x
    | _ => throw "claims.exprOnConfigs: \"expr\" must be a string"
  let cfgs ← match fieldOf? args "configs" with
    | some (.arr _ xs) => pure xs
    | _ => throw "claims.exprOnConfigs: \"configs\" must be an array"
  let out := match parseExpr src with
    | .error e => cfgs.map fun _ => o [("error", s s!"The expression does not parse: {e}")]
    | .ok ast => cfgs.map fun c => match claimTruthAst (configResolve c) ast with
      | .ok b => o [("value", .bool b)]
      | .error e => o [("error", s e)]
  pure (Json.write (a out))

/-- `{matcher, steps: [step]}`: whether each step has the occurrence (`Matcher.hit`). -/
def matcherHitsValue (args : Value) : Except String String := do
  let m ← decodeMatcher ((fieldOf? args "matcher").getD .undef)
  let steps ← match fieldOf? args "steps" with
    | some (.arr _ xs) => pure xs
    | _ => throw "claims.matcherHits: \"steps\" must be an array"
  pure (Json.write (Encode.a (steps.map fun st => .bool (m.hit (occOfStep st)))))

/-- `{form, steps: [step]}`: the monitor of a temporal form (`Form.step`) over the steps: the index of
the first step after which the run violates the form (or `null`), whether the watched occurrence
was seen, and whether a `within` trigger is still unanswered at the end of the steps. -/
def formViolationValue (args : Value) : Except String String := do
  let f ← decodeForm ((fieldOf? args "form").getD .undef)
  let steps ← match fieldOf? args "steps" with
    | some (.arr _ xs) => pure xs
    | _ => throw "claims.formViolation: \"steps\" must be an array"
  let (mo, at_) := steps.zipIdx.foldl (fun (acc : Mon × Option Nat) (st, i) =>
    let mo' := f.step acc.1 (occOfStep st)
    (mo', match acc.2 with | some k => some k | none => if mo'.viol then some i else none)) ({}, none)
  pure (Json.write (Encode.o [("violatedAt", match at_ with | some k => Encode.nat k | none => .null),
    ("seen", .bool mo.seen), ("pending", .bool mo.pending.isSome)]))

end Exegra.V2.ProveB
