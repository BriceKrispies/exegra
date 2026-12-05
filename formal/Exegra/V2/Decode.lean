import Exegra.V2.Input

/-!
Decoding a version-2 engine input from parsed JSON (`V2.Decode.input`). Only the dispatch
(`V2/Dispatch.lean`) calls it; nothing else in the interpreter depends on it.
-/

namespace Exegra.V2

open Exegra.Res (ResourceDecl ClassDecl Req Hold RState)

/-! ## Decoding -/

namespace Decode

open Exegra.Decode (R field object string array arrayOrEmpty payloadOrEmpty mapIdx)

def two53 : Nat := 9007199254740992
def two32 : Nat := 4294967296

/-- An integer in `[lo, hi]`. -/
def intIn (v : Value) (path : String) (lo hi : Nat) : R Nat :=
  let err := s!"Field \"{path}\" must be an integer in [{lo}, {hi}]."
  match v with
  | .num x =>
    if Num.isInteger x && x ≥ (↑lo : Rat) && x ≤ (↑hi : Rat) then .ok x.floor.toNat else .error err
  | _ => .error err

def optInt (o : List (String × Value)) (key path : String) (lo hi : Nat) : R (Option Nat) :=
  match field o key with
  | .undef | .null => .ok none
  | v => (intIn v path lo hi).map some

def intOr (o : List (String × Value)) (key path : String) (lo hi d : Nat) : R Nat :=
  (optInt o key path lo hi).map (·.getD d)

def optStr (o : List (String × Value)) (key what : String) : R (Option String) :=
  match field o key with
  | .undef | .null => .ok none
  | .str s => .ok (some s)
  | _ => .error s!"{what}: \"{key}\" must be a string."

def payloadObj (o : List (String × Value)) (what : String) : R (List (String × Value)) :=
  match field o "payload" with
  | .obj _ fs => .ok fs
  | x => if x.isNullish then .ok [] else .error s!"{what}: \"payload\" must be an object."

/-- A duration: an integer, or a distribution object. -/
def dist (v : Value) (path : String) : R Dist :=
  match v with
  | .num _ => (intIn v path 0 (two53 - 1)).map .fixed
  | .obj _ o =>
    match field o "kind" with
    | .str "fixed" => (intIn (field o "value") s!"{path}.value" 0 (two53 - 1)).map .fixed
    | .str "uniform" => do
      let lo ← intIn (field o "lo") s!"{path}.lo" 0 (two53 - 1)
      let hi ← intIn (field o "hi") s!"{path}.hi" lo (two53 - 1)
      pure (.uniform lo hi)
    | .str "table" => do
      let pts ← match field o "points" with
        | .arr _ xs => mapIdx (fun i p => match p with
            | .arr _ [u, x] => do
              let u ← intIn u s!"{path}.points[{i}][0]" 0 two32
              let x ← intIn x s!"{path}.points[{i}][1]" 0 (two53 - 1)
              pure (u, x)
            | _ => throw s!"Distribution \"{path}\" has a malformed table.") xs
        | _ => throw s!"Distribution \"{path}\" has a malformed table."
      -- `u` strictly increasing from 0 to 2^32, `x` non-decreasing.
      let us := pts.map (·.1)
      let xs := pts.map (·.2)
      let incr := (us.zip us.tail).all (fun (a, b) => a < b)
      let nondec := (xs.zip xs.tail).all (fun (a, b) => a ≤ b)
      if us.head? != some 0 || us.getLast? != some two32 || !incr || !nondec then
        throw s!"Distribution \"{path}\" has a malformed table."
      pure (.table pts)
    | .str "choice" => do
      let vs ← match field o "values" with
        | .arr _ xs => mapIdx (fun i x => intIn x s!"{path}.values[{i}]" 0 (two53 - 1)) xs
        | _ => throw s!"Distribution \"{path}\" must have \"values\"."
      if vs.isEmpty then throw s!"Distribution \"{path}\" must have \"values\"."
      pure (.choice vs)
    | _ => .error s!"Distribution \"{path}\" has an unknown kind."
  | _ => .error s!"Field \"{path}\" must be an integer or a distribution."

/-- The `units` of a `use`, `acquire` or `release`: a literal integer in `[1, 2^32)` (default 1), or
`{"expr": "<expression>"}`, evaluated when the effect runs (`docs/fidelity.md`, "Computed resource
units"). -/
def unitsIn (fx : List (String × Value)) (what : String) : R UnitsIn :=
  match field fx "units" with
  | .obj _ o =>
    if objHas o "expr" then (string o "expr" s!"{what}.units").map .expr
    else .error s!"Field \"{what}.units\" must be an integer in [1, {two32 - 1}] or an object with \"expr\"."
  | _ => (intOr fx "units" s!"{what}.units" 1 (two32 - 1) 1).map .lit

def effect (v : Value) (what : String) : R Effect :=
  match v with
  | .obj _ fx =>
    if objHas fx "set" then do
      let varName ← string fx "set" what
      match field fx "to" with
      | .obj _ o =>
        if objHas o "sample" then pure (.sample varName (← dist (field o "sample") s!"{what}.to.sample"))
        else pure (.set varName (some (field fx "to")))
      | .undef => pure (.set varName none)
      | other => pure (.set varName (some other))
    else if objHas fx "emit" && objHas fx "via" then do
      let event ← string fx "emit" what
      let via ← string fx "via" what
      if !(field fx "after").isNullish then throw s!"{what}: \"via\" cannot be combined with \"after\"."
      let size ← match field fx "size" with
        | .undef | .null => pure SizeIn.none
        | .str src => pure (.expr src)
        | x => (dist x s!"{what}.size").map .dist
      let payload ← payloadObj fx what
      let reply ← match field fx "target" with
        | .undef | .null => pure false
        | .str "reply" => pure true
        | _ => throw s!"{what}: \"target\" must be \"reply\"."
      let fanout := field fx "fanout" matches .bool true
      pure (.send event size payload reply via fanout)
    else if objHas fx "timer" then do
      let name ← string fx "timer" what
      let after ← match field fx "after" with
        | .obj _ a =>
          if objHas a "expr" then do
            let src ← string a "expr" s!"{what}.after"
            let scale ← intOr a "scale" s!"{what}.after.scale" 1 (two32 - 1) 1
            pure (DelayIn.expr src scale)
          else (dist (field fx "after") s!"{what}.after").map .dist
        | x => (dist x s!"{what}.after").map .dist
      let event ← string fx "emit" what
      let payload ← payloadObj fx what
      pure (.timer name after event payload)
    else if objHas fx "cancel" then do
      pure (.cancel (← string fx "cancel" what))
    else if objHas fx "emit" then do
      let after ← match field fx "after" with
        | .undef | .null => pure (.fixed 0)
        | x => dist x s!"{what}.after"
      let payload ← payloadObj fx what
      let event ← string fx "emit" what
      let reply ← match field fx "target" with
        | .undef | .null => pure false
        | .str "reply" => pure true
        | _ => throw s!"{what}: \"target\" must be \"reply\"."
      pure (.emit event after payload reply)
    else if objHas fx "use" || objHas fx "acquire" then do
      let kind := if objHas fx "use" then Res.ReqKind.use else .acquire
      let res ← string fx (if kind == .use then "use" else "acquire") what
      let cls ← optStr fx "class" what
      let units ← unitsIn fx what
      let demand ← if kind == .use then dist (field fx "demand") s!"{what}.demand" else pure (.fixed 0)
      let thenEv ← string fx "then" what
      let refused ← optStr fx "refused" what
      let payload ← payloadObj fx what
      pure (.request kind res cls units demand thenEv refused payload)
    else if objHas fx "release" then do
      let res ← string fx "release" what
      let cls ← optStr fx "class" what
      let units ← unitsIn fx what
      pure (.release res cls units)
    else .ok .malformed
  | _ => .ok .malformed

def transition (v : Value) (what : String) : R TransitionIn := do
  let t ← object v what
  let effects ← mapIdx (fun k fx => effect fx s!"{what}.effects[{k}]") (arrayOrEmpty t "effects")
  let id ← string t "id" what
  let source ← string t "from" what
  let target ← string t "to" what
  let on ← string t "on" what
  let guard := match field t "guard" with
    | .str s => some s
    | _ => none
  let faultOnly := match field t "faultOnly" with
    | .bool true => true
    | _ => false
  pure { id, source, target, on, guard, effects, faultOnly }

def behavior (v : Value) (i : Nat) : R BehaviorIn := do
  let what := s!"behaviors[{i}]"
  let b ← object v what
  let id ← string b "id" what
  let variables ← mapIdx (fun j var => do
      let vw := s!"{what}.variables[{j}]"
      let o ← object var vw
      let name ← string o "name" vw
      pure { name, initial := field o "initial" : VariableIn })
    (arrayOrEmpty b "variables")
  let transitions ← mapIdx (fun j t => transition t s!"{what}.transitions[{j}]")
    (arrayOrEmpty b "transitions")
  let subject := (field b "subject").asString?
  let initial ← string b "initial" what
  let instances ← match field b "instances" with
    | .undef | .null => pure Instances.single
    | .obj _ o =>
      if objHas o "key" then do
        let key ← string o "key" s!"{what}.instances"
        let max ← intIn (field o "max") s!"{what}.instances.max" 0 (two32 - 1)
        pure (.keyed key max)
      else (intIn (field o "count") s!"{what}.instances.count" 0 (two32 - 1)).map .count
    | _ => throw s!"{what}: \"instances\" must be an object."
  pure { id, subject, initial, variables, transitions, instances,
         types := tysOfValue (field b "types") }

def fault (v : Value) (i : Nat) : R FaultIn := do
  let what := s!"faults[{i}]"
  let f ← object v what
  let kind ← optStr f "kind" what
  let crash := kind == some "crash-instance"
  let crashNode := kind == some "crash-node"
  if (crash || crashNode) && !(field f "window").isNullish then
    throw s!"{what}: a {kind.getD ""} fault takes no window; use restartAfter."
  let window ← match field f "window" with
    | .undef | .null => pure none
    | w => do
      let wo ← object w s!"{what}.window"
      let a ← intIn (field wo "at") s!"{what}.window.at" 0 (two53 - 1)
      let u ← optInt wo "until" s!"{what}.window.until" 0 (two53 - 1)
      pure (some (a, u))
  let occurrence := match field f "occurrence" with
    | .undef => Occurrence.any
    | .num n => .exactly n
    | _ => .never
  -- `by` of a delay; of a retry (the shell computes it from the retry policy and `attempts`); of a
  -- duplicate's second delivery, 0 when left out (WG-4903).
  let delayBy ← if kind == some "delay-event" || kind == some "retry-event" then intIn (field f "by") s!"{what}.by" 0 (two53 - 1)
    else if kind == some "duplicate-event" then intOr f "by" s!"{what}.by" 0 (two53 - 1) 0
    else pure 0
  let injectAt ← if kind == some "inject-event" then intIn (field f "at") s!"{what}.at" 0 (two53 - 1) else pure 0
  let resource ← optStr f "resource" what
  let cls ← optStr f "class" what
  let capacity ← if kind == some "set-capacity" then intIn (field f "capacity") s!"{what}.capacity" 1 (two32 - 1) else pure 0
  let limit ← if kind == some "set-class-limit" then intIn (field f "limit") s!"{what}.limit" 1 (two32 - 1) else pure 0
  let num ← if kind == some "scale-demand" then intIn (field f "num") s!"{what}.num" 0 (two32 - 1) else pure 1
  let den ← if kind == some "scale-demand" then intIn (field f "den") s!"{what}.den" 1 (two32 - 1) else pure 1
  let behavior ← optStr f "behavior" what
  let effect ← if kind == some "replace-demand" then intIn (field f "effect") s!"{what}.effect" 0 (two32 - 1) else pure 0
  let demand ← if kind == some "replace-demand" then dist (field f "demand") s!"{what}.demand" else pure (.fixed 0)
  let id ← string f "id" what
  let event ← optStr f "event" what
  let transition ← optStr f "transition" what
  let (inst, crashAt, restartAfter, notify) ← if crash then do
      if behavior.isNone then throw s!"{what}: a crash-instance fault names a \"behavior\"."
      let inst := field f "instance"
      if inst.isNullish then throw s!"{what}: a crash-instance fault names an \"instance\"."
      let ca ← intIn (field f "at") s!"{what}.at" 0 (two53 - 1)
      let ra ← match field f "restartAfter" with
        | .undef | .null => pure none
        | x => (dist x s!"{what}.restartAfter").map some
      pure (inst, ca, ra, ← optStr f "notify" what)
    else if crashNode then do
      let ca ← intIn (field f "at") s!"{what}.at" 0 (two53 - 1)
      let ra ← match field f "restartAfter" with
        | .undef | .null => pure none
        | x => (dist x s!"{what}.restartAfter").map some
      pure (Value.null, ca, ra, ← optStr f "notify" what)
    else pure (Value.null, 0, none, none)
  if kind == some "pause-instance" then
    if behavior.isNone then throw s!"{what}: a pause-instance fault names a \"behavior\"."
    if (field f "instance").isNullish then throw s!"{what}: a pause-instance fault names an \"instance\"."
    if !(window.any fun w => w.2.isSome) then throw s!"{what}: a pause-instance fault needs a window with until."
  let inst := if kind == some "pause-instance" || kind == some "clock-skew" then field f "instance" else inst
  let skew := kind == some "clock-skew"
  if skew then
    if behavior.isNone then throw s!"{what}: a clock-skew fault names a \"behavior\"."
    if (field f "instance").isNullish then throw s!"{what}: a clock-skew fault names an \"instance\"."
  let offset ← if skew then
      match field f "offset" with
      | .undef | .null => pure (0 : Int)
      | .num x =>
        if Num.isInteger x && -9007199254740992 < x && x < 9007199254740992 then pure x.floor
        else throw s!"Field \"{what}.offset\" must be an integer in [-9007199254740991, 9007199254740991]."
      | _ => throw s!"Field \"{what}.offset\" must be an integer in [-9007199254740991, 9007199254740991]."
    else pure 0
  let (num, den) ← if skew then
      match field f "rate" with
      | .undef | .null => pure (1, 1)
      | r => do
        let ro ← object r s!"{what}.rate"
        pure (← intIn (field ro "num") s!"{what}.rate.num" 1 (two32 - 1), ← intIn (field ro "den") s!"{what}.rate.den" 1 (two32 - 1))
    else pure (num, den)
  let (node, members) ← if crashNode then do
      let node ← string f "node" what
      let ms ← mapIdx (fun j mv => do
          let mo ← object mv s!"{what}.members[{j}]"
          let b ← string mo "behavior" s!"{what}.members[{j}]"
          let iv := field mo "instance"
          pure (b, if iv.isNullish then none else some iv)) (← array f "members" what)
      pure (some node, ms)
    else pure (none, [])
  pure { id, kind, event, transition, occurrence, delayBy, injectAt,
         payload := payloadOrEmpty (field f "payload"), window, resource, cls, capacity, limit, num, den,
         behavior, effect, demand, inst, crashAt, restartAfter, notify, node, members, offset }

def link (v : Value) (i : Nat) : R LinkIn := do
  let what := s!"links[{i}]"
  let o ← object v what
  let id ← string o "id" what
  let source := ((field o "from").asString?).getD ""
  let target := ((field o "to").asString?).getD ""
  let latency ← match field o "latency" with
    | .undef | .null => pure (Dist.fixed 0)
    | x => dist x s!"{what}.latency"
  let bandwidth ← optInt o "bandwidth" s!"{what}.bandwidth" 1 (2 ^ 40 - 1)
  let queueBound ← optInt o "queueBound" s!"{what}.queueBound" 0 (two32 - 1)
  let ordered := field o "ordered" matches .bool true
  let fanout := field o "fanout" matches .bool true
  pure { id, source, target, latency, bandwidth, queueBound, ordered, fanout }

def route (v : Value) (i : Nat) : R RouteIn := do
  let what := s!"routes[{i}]"
  let o ← object v what
  let event ← string o "event" what
  let behavior ← string o "behavior" what
  let by_ ← string o "by" what
  if !["key", "round-robin", "random", "any", "least-busy"].contains by_ then
    throw s!"{what}: \"by\" must be key, round-robin, random, any or least-busy."
  let field ← optStr o "field" what
  let resource ← optStr o "resource" what
  pure { event, behavior, rby := by_, field, resource }

def resource (v : Value) (i : Nat) : R (ResourceDecl × Option Dist) := do
  let what := s!"resources[{i}]"
  let o ← object v what
  let id ← string o "id" what
  let kind := ((field o "kind").asString?).getD "pool"
  let capacity ← intIn (field o "capacity") s!"{what}.capacity" 1 (two32 - 1)
  let byPriority ← match field o "discipline" with
    | .undef | .null | .str "fifo" => pure false
    | .str "priority" => pure true
    | _ => throw s!"{what}: \"discipline\" must be fifo or priority."
  let queueBound ← optInt o "queueBound" s!"{what}.queueBound" 0 (two32 - 1)
  let overflow ← match field o "overflow" with
    | .undef | .null | .str "refuse" => pure Res.Overflow.refuse
    | .str "drop" => pure .drop
    | .str "shed-oldest" => pure .shedOldest
    | _ => throw s!"{what}: \"overflow\" must be refuse, drop or shed-oldest."
  let demandFactor ← match field o "demandFactor" with
    | .undef | .null => pure Res.DemandFactor.none
    | .arr _ rows => do
      let rs ← mapIdx (fun j r => match r with
        | .arr _ [n, num, den] => do
          let p := s!"{what}.demandFactor[{j}]"
          pure (← intIn n s!"{p}[0]" 0 (two32 - 1), ← intIn num s!"{p}[1]" 0 (two32 - 1),
                ← intIn den s!"{p}[2]" 1 (two32 - 1))
        | _ => throw s!"{what}: malformed \"demandFactor\".") rows
      let ns := rs.map (·.1)
      if ns.head? != some 0 || !(ns.zip ns.tail).all (fun (a, b) => a < b) then
        throw s!"{what}: malformed \"demandFactor\"."
      pure (.table rs)
    | .obj _ u =>
      match field u "usl" with
      | .obj _ p =>
        let rat (k : String) : R (Nat × Nat) := match field p k with
          | .arr _ [a, b] => do
            pure (← intIn a s!"{what}.demandFactor.usl.{k}[0]" 0 (two32 - 1),
                  ← intIn b s!"{what}.demandFactor.usl.{k}[1]" 1 (two32 - 1))
          | _ => throw s!"{what}: malformed \"demandFactor\"."
        do
          let (an, ad) ← rat "alpha"
          let (bn, bd) ← rat "beta"
          pure (.usl an ad bn bd)
      | _ => throw s!"{what}: malformed \"demandFactor\"."
    | _ => throw s!"{what}: malformed \"demandFactor\"."
  let classes ← match field o "classes" with
    | .arr _ (c :: cs) => mapIdx (fun j c => do
        let cw := s!"{what}.classes[{j}]"
        let co ← object c cw
        let cid ← string co "id" cw
        let priority ← match field co "priority" with
          | .undef | .null => pure (0 : Int)
          | .num x =>
            if Num.isInteger x && -4294967296 < x && x < 4294967296 then
              pure x.floor
            else throw s!"Field \"{cw}.priority\" must be an integer in [-4294967295, 4294967295]."
          | _ => throw s!"Field \"{cw}.priority\" must be an integer in [-4294967295, 4294967295]."
        let reserved ← intOr co "reserved" s!"{cw}.reserved" 0 (two32 - 1) 0
        let limit ← optInt co "limit" s!"{cw}.limit" 1 (two32 - 1)
        let qb ← optInt co "queueBound" s!"{cw}.queueBound" 0 (two32 - 1)
        let maxWait ← optInt co "maxWait" s!"{cw}.maxWait" 0 (two53 - 1)
        pure { id := cid, priority, reserved, limit, queueBound := qb, maxWait : ClassDecl }) (c :: cs)
    | _ => pure [{ id := "default", priority := 0, reserved := 0, limit := none, queueBound := none,
                   maxWait := none }]
  let wake ← match field o "handoff" with
    | .undef | .null => pure none
    | .obj _ h =>
      match field h "wake" with
      | .undef | .null => pure none
      | w => do
        if byPriority then throw s!"{what}: \"handoff.wake\" needs discipline fifo."
        pure (some (← dist w s!"{what}.handoff.wake"))
    | _ => throw s!"{what}: malformed \"handoff\"."
  pure ({ id, kind, capacity, byPriority, queueBound, overflow, demandFactor, classes }, wake)

/-- A natural number written as a JSON number or as a decimal string, in `[0, hi]`. -/
def bigNat (v : Value) (path : String) (hi : Nat) : R Nat :=
  let err := s!"Field \"{path}\" must be an integer in [0, {hi}]."
  match v with
  | .num _ => intIn v path 0 (min hi (two53 - 1))
  | .str s =>
    let cs := s.toList
    if cs.isEmpty || !cs.all Char.isDigit || (cs.length > 1 && cs.head? == some '0') then .error err
    else
      let n := cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
      if n ≤ hi then .ok n else .error err
  | _ => .error err

/-- The pinned unit-mean exponential table: `[[u, x]]`, `u` strictly increasing from 0 to 2^32,
`x` non-decreasing below 2^72, numbers or decimal strings. -/
def unitExp (v : Value) : R (List (Nat × Nat)) :=
  match v with
  | .undef | .null => .ok []
  | .arr _ xs => do
    let pts ← mapIdx (fun i p => match p with
        | .arr _ [u, x] => do
          let u ← bigNat u s!"unitExponential[{i}][0]" two32
          let x ← bigNat x s!"unitExponential[{i}][1]" (2 ^ 72 - 1)
          pure (u, x)
        | _ => throw "Distribution \"unitExponential\" has a malformed table.") xs
    let us := pts.map (·.1)
    let ys := pts.map (·.2)
    if us.head? != some 0 || us.getLast? != some two32 || !(us.zip us.tail).all (fun (a, b) => a < b)
        || !(ys.zip ys.tail).all (fun (a, b) => a ≤ b) then
      throw "Distribution \"unitExponential\" has a malformed table."
    pure pts
  | _ => .error "Distribution \"unitExponential\" has a malformed table."

def rateOf (v : Value) (path : String) : R (Nat × Nat) := do
  let o ← object v path
  let num ← intIn (field o "num") s!"{path}.num" 0 (two32 - 1)
  let den ← intIn (field o "den") s!"{path}.den" 1 (two32 - 1)
  pure (num, den)

def pfield (what : String) : String × Value → R (String × PField)
  | (k, x) =>
    let pw := s!"{what}.payload.{k}"
    match x with
    | .obj _ xo =>
      if objHas xo "sample" then do
        let d ← dist (field xo "sample") s!"{pw}.sample"
        pure (k, PField.sample d)
      else if objHas xo "choose" then do
        let vs ← array xo "choose" pw
        let ws ← mapIdx (fun j w => intIn w s!"{pw}.weights[{j}]" 0 (two32 - 1)) (← array xo "weights" pw)
        let total := ws.foldl (· + ·) 0
        if vs.length != ws.length || total == 0 || total ≥ two53 then
          throw s!"Field \"{pw}\" must have one weight per value, with a sum in [1, 2^53)."
        pure (k, PField.choose vs ws)
      else if field xo "counter" matches .bool true then pure (k, PField.counter)
      else pure (k, PField.lit x)
    | _ => pure (k, PField.lit x)

def clientsOf (o : List (String × Value)) (what : String) (count : Option Nat) :
    R (Option ClientsIn × Option Dist) :=
  match field o "clients" with
  | .undef | .null => pure (none, none)
  | c => do
    let co ← object c s!"{what}.clients"
    let count ← match count with
      | some n => pure n
      | none => intIn (field co "count") s!"{what}.clients.count" 1 (two32 - 1)
    let roundRobin ← match field co "pick" with
      | .undef | .null | .str "uniform" => pure false
      | .str "round-robin" => pure true
      | _ => throw s!"{what}.clients: \"pick\" must be uniform or round-robin."
    let groupSize ← match field co "addresses" with
      | .undef | .null => pure none
      | a => do
        let ao ← object a s!"{what}.clients.addresses"
        pure (some (← dist (field ao "groupSize") s!"{what}.clients.addresses.groupSize"))
    pure (some { count, roundRobin : ClientsIn }, groupSize)

def workload (v : Value) (i : Nat) : R WorkloadIn := do
  let what := s!"workloads[{i}]"
  let o ← object v what
  let id ← string o "id" what
  let kind ← string o "kind" what
  let legitimate := match field o "legitimate" with
    | .bool false => false
    | _ => true
  let payload ← match field o "payload" with
    | .obj _ fs => fs.mapM (pfield what)
    | x => if x.isNullish then pure [] else throw s!"{what}: \"payload\" must be an object."
  let fname (k d : String) : String := match field o k with
    | .str x => x
    | _ => d
  let base : WorkloadIn :=
    { id, event := "", poisson := false, phases := [], period := none, batch := .fixed 1, clients := none,
      legitimate, maxArrivals := none, payload,
      requestField := fname "requestField" "request", clientField := fname "clientField" "client",
      addressField := fname "addressField" "address" }
  if kind == "closed" then
    let event ← string o "event" what
    let population ← intIn (field o "population") s!"{what}.population" 0 (two32 - 1)
    let think ← match field o "think" with
      | .undef | .null => pure (Dist.fixed 0)
      | x => dist x s!"{what}.think"
    let start ← match field o "start" with
      | .undef | .null => pure (Dist.fixed 0)
      | x => dist x s!"{what}.start"
    let reply ← string o "reply" what
    let timeout ← optInt o "timeout" s!"{what}.timeout" 1 (two53 - 1)
    return { base with kind := .closed, event, population, think, start, reply, timeout,
                       clients := some { count := population, roundRobin := true } }
  if kind == "population" then
    let behavior ← string o "behavior" what
    let count ← intIn (field o "count") s!"{what}.count" 0 (two32 - 1)
    let so ← object (field o "start") s!"{what}.start"
    let event ← string so "event" s!"{what}.start"
    let start ← match field so "at" with
      | .undef | .null => pure (Dist.fixed 0)
      | x => dist x s!"{what}.start.at"
    let (_, groupSize) ← clientsOf o what (some count)
    return { base with kind := .population, event, population := count, start, behavior, groupSize,
                       clients := some { count, roundRobin := true } }
  if kind != "open" then throw s!"{what}: \"kind\" must be open, closed or population."
  let event ← string o "event" what
  let poisson ← match field o "process" with
    | .str "poisson" => pure true
    | .str "constant" => pure false
    | _ => throw s!"{what}: \"process\" must be poisson or constant."
  let phases ← mapIdx (fun k p => do
      let pw := s!"{what}.phases[{k}]"
      let po ← object p pw
      let start ← intIn (field po "from") s!"{pw}.from" 0 (two53 - 1)
      let stop ← intIn (field po "until") s!"{pw}.until" 0 (two53 - 1)
      let ro ← object (field po "rate") s!"{pw}.rate"
      let rate ← match field ro "from", field ro "to" with
        | .undef, .undef => do
          let (a, b) ← rateOf (field po "rate") s!"{pw}.rate"
          pure (Work.Rate.const a b)
        | f, t => do
          let (a0, b0) ← rateOf f s!"{pw}.rate.from"
          let (a1, b1) ← rateOf t s!"{pw}.rate.to"
          pure (Work.Rate.ramp a0 b0 a1 b1)
      pure { start, stop, rate : Work.Phase }) (← array o "phases" what)
  let period ← optInt o "repeat" s!"{what}.repeat" 1 (two53 - 1)
  let batch ← match field o "batch" with
    | .undef | .null => pure (Dist.fixed 1)
    | b => dist b s!"{what}.batch"
  let (clients, groupSize) ← clientsOf o what none
  let maxArrivals ← optInt o "maxArrivals" s!"{what}.maxArrivals" 0 (two32 - 1)
  pure { base with event, poisson, phases, period, batch, clients, maxArrivals, groupSize }

/-- An exact decimal in (0, 1]: `"1"` or `"0.<digits>"`, as `(num, den)`. -/
def quantile (v : Value) (path : String) : R (String × Nat × Nat) :=
  let err := s!"Field \"{path}\" must be an exact decimal in (0, 1]."
  match v with
  | .str "1" => .ok ("1", 1, 1)
  | .str q =>
    match q.toList with
    | '0' :: '.' :: ds =>
      if ds.isEmpty || !ds.all Char.isDigit then .error err else
      let n := ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
      if n == 0 then .error err else .ok (q, n, 10 ^ ds.length)
    | _ => .error err
  | _ => .error err

def metricsSpec (v : Value) : R (Option (List (String × Nat × Nat))) :=
  match v with
  | .undef | .null => .ok none
  | .obj _ o =>
    match field o "quantiles" with
    | .undef | .null => .ok (some [("0.5", 1, 2), ("0.9", 9, 10), ("0.99", 99, 100)])
    | .arr _ qs => (mapIdx (fun i q => quantile q s!"metrics.quantiles[{i}]") qs).map some
    | _ => .error "Field \"metrics.quantiles\" must be an array."
  | _ => .error "Field \"metrics\" must be an object."

def reqClass (v : Value) (i : Nat) : R ReqClassIn := do
  let what := s!"requests[{i}]"
  let o ← object v what
  let id ← string o "id" what
  let so ← object (field o "start") s!"{what}.start"
  let startEvent ← string so "event" s!"{what}.start"
  let startWorkload ← optStr so "workload" s!"{what}.start"
  let key ← string o "key" what
  let ends ← mapIdx (fun j e => do
      let ew := s!"{what}.ends[{j}]"
      let eo ← object e ew
      let ev ← string eo "event" ew
      let out ← string eo "outcome" ew
      if !["ok", "refused", "timeout", "error"].contains out then
        throw s!"Request class \"{id}\": outcome must be ok, refused, timeout or error."
      pure (ev, out)) (arrayOrEmpty o "ends")
  pure { id, startEvent, startWorkload, key, ends }

def seriesOf (v : Value) : R (Option Nat) :=
  match v with
  | .obj _ o => match field o "series" with
    | .undef | .null => .ok none
    | s => do
      let so ← object s "metrics.series"
      pure (some (← intIn (field so "bucket") "metrics.series.bucket" 1 (two53 - 1)))
  | _ => .ok none

/-- `metrics.windows`: extra `[from, until)` windows of the same run. -/
def windowsOf (v : Value) : R (List (Nat × Nat)) :=
  match v with
  | .obj _ o => match field o "windows" with
    | .undef | .null => .ok []
    | .arr _ ws => mapIdx (fun i w => do
        let wo ← object w s!"metrics.windows[{i}]"
        let lo ← intIn (field wo "from") s!"metrics.windows[{i}].from" 0 (two53 - 1)
        let hi ← intIn (field wo "until") s!"metrics.windows[{i}].until" 0 (two53 - 1)
        pure (lo, hi)) ws
    | _ => .error "Field \"metrics.windows\" must be an array."
  | _ => .ok []

def units : List (String × Option Nat) :=
  [("tick", none), ("s", some 1), ("ms", some 1000), ("us", some 1000000), ("ns", some 1000000000)]

/-- A decimal seed: digits only, no leading zeros, below 2^64. -/
def seed (v : Value) : R (Option UInt64) :=
  let err := "Field \"scenario.seed\" must be a decimal string in [0, 18446744073709551615]."
  match v with
  | .undef | .null => .ok none
  | .str s =>
    let cs := s.toList
    if cs.isEmpty || !cs.all Char.isDigit || (cs.length > 1 && cs.head? == some '0') then .error err
    else
      let n := cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
      if n < 2 ^ 64 then .ok (some n.toUInt64) else .error err
  | _ => .error err

/-- Decode a parsed version-2 engine input (format and version already checked). -/
def input (root : List (String × Value)) : R Input := do
  let (unit, perSecond) ← match field root "time" with
    | .obj _ t =>
      match field t "unit" with
      | .str u => match units.find? (·.1 == u) with
        | some (_, ps) => pure (u, ps)
        | none => throw s!"Unknown time unit \"{u}\"."
      | _ => throw "Unknown time unit \"undefined\"."
    | _ => throw "Unknown time unit \"undefined\"."
  for k in ["meters", "prices"] do
    match field root k with
    | .arr _ (_ :: _) => throw s!"Input field \"{k}\" is not implemented by this engine (WG-4715)."
    | _ => pure ()
  let events ← mapIdx (fun i e => do
      let o ← object e s!"events[{i}]"
      string o "id" s!"events[{i}]")
    (← array root "events" "input")
  let behaviors ← mapIdx (fun i b => behavior b i) (← array root "behaviors" "input")
  let faults ← mapIdx (fun i f => fault f i) (← array root "faults" "input")
  let routes ← mapIdx (fun i r => route r i) (arrayOrEmpty root "routes")
  let declared ← mapIdx (fun i r => resource r i) (arrayOrEmpty root "resources")
  let resources := declared.map (·.1)
  let wakes := declared.filterMap fun (d, w) => w.map (d.id, ·)
  let links ← mapIdx (fun i l => link l i) (arrayOrEmpty root "links")
  let workloads ← mapIdx (fun i w => workload w i) (arrayOrEmpty root "workloads")
  let unitExp ← unitExp (field root "unitExponential")
  let metrics ← metricsSpec (field root "metrics")
  let series ← seriesOf (field root "metrics")
  let windows ← windowsOf (field root "metrics")
  let requests ← mapIdx (fun i r => reqClass r i) (arrayOrEmpty root "requests")
  let sc ← object (field root "scenario") "scenario"
  let id ← string sc "id" "scenario"
  let steps ← mapIdx (fun i st => do
      let what := s!"scenario.steps[{i}]"
      let o ← object st what
      let time ← intIn (field o "at") s!"{what}.at" 0 (two53 - 1)
      let event ← string o "event" what
      let target ← match field o "target" with
        | .obj _ t => do
          let b ← string t "behavior" s!"{what}.target"
          pure (some (b, field t "instance"))
        | _ => pure none
      pure { time, event, payload := payloadOrEmpty (field o "payload"), target : StepIn })
    (← array sc "steps" "scenario")
  let faultIds ← match field sc "faults" with
    | .arr _ xs => xs.mapM fun
        | .str s => pure s
        | _ => throw "scenario.faults must hold strings."
    | x => if x.isNullish then pure [] else throw "scenario: \"faults\" must be an array."
  let stepLimit ← intOr sc "stepLimit" "scenario.stepLimit" 1 (two53 - 1) 1000
  let seed ← seed (field sc "seed")
  let horizon ← optInt sc "horizon" "scenario.horizon" 0 (two53 - 1)
  let warmup ← optInt sc "warmup" "scenario.warmup" 0 (two53 - 1)
  let stopAt ← optInt sc "stopAt" "scenario.stopAt" 0 (two53 - 1)
  let output := ((field sc "output").asString?).getD "trace"
  pure { unit, perSecond, behaviors, events, faults, routes, resources, links, workloads, unitExp, metrics,
         series, windows, requests, wakes,
         scenario := { id, steps, faults := faultIds, stepLimit, seed, horizon, warmup, stopAt, output } }

end Decode

end Exegra.V2
