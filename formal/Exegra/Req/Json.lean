import Exegra.Req.Step

/-!
The request simulation as JSON, the format `src/core/request-sim.js` writes: the program of the
specification's functions (checked by `Exegra.Fn.checkProgram`), the store's records with core
field types, the access model, the derived contracts, the world state's rows and one request.
Values are in the core's JSON value format (`Exegra.Fn.decodeV`).
-/

namespace Exegra.Req

open Exegra.Fn
open Exegra (Value objGet?)

abbrev J := Except String

def get (fs : List (String × Value)) (k : String) : Value := (objGet? fs k).getD .null

def jObj : Value → J (List (String × Value))
  | .obj _ fs => .ok fs
  | _ => .error "an object is expected"

def jBool : Value → J Bool
  | .bool b => .ok b
  | .null => .ok false
  | _ => .error "a boolean is expected"

def jStrs (v : Value) : J (List String) := do (← jArr v).mapM jStr

def jOptStr : Value → J (Option String)
  | .null => .ok none
  | .str s => .ok (some s)
  | _ => .error "a string or null is expected"

def jOptNat : Value → J (Option Nat)
  | .null => .ok none
  | v => some <$> jNat v

def jOptRat : Value → J (Option Rat)
  | .null => .ok none
  | v => some <$> jRat v

def jMeans : Value → J Means
  | .str "tenant" => .ok .tenant
  | .str "principal" => .ok .principal
  | _ => .error "means is tenant or principal"

def parseField (v : Value) : J FieldDef := do
  let fs ← jObj v
  return { name := ← jStr (get fs "name"), ty := ← parseTy 64 (get fs "ty"),
           optional := ← jBool (get fs "optional"), refersTo := ← jOptStr (get fs "refersTo"),
           min := ← jOptRat (get fs "min"), max := ← jOptRat (get fs "max"),
           minLength := ← jOptNat (get fs "minLength"), maxLength := ← jOptNat (get fs "maxLength") }

def parsePol (v : Value) : J Pol := do
  let fs ← jObj v
  return { name := ← jStr (get fs "name"), field := ← jStr (get fs "field"),
           means := ← jMeans (get fs "means"), restrictive := ← jBool (get fs "restrictive") }

def parseRec (v : Value) : J RecDef := do
  let fs ← jObj v
  return { id := ← jStr (get fs "id"), perTenant := ← jBool (get fs "perTenant"),
           fields := ← (← jArr (get fs "fields")).mapM parseField,
           key := ← jStrs (get fs "key"),
           unique := ← (← jArr ((objGet? fs "unique").getD (.arr 0 []))).mapM jStrs,
           version := ← jOptStr (get fs "version"),
           policies := ← (← jArr ((objGet? fs "policies").getD (.arr 0 []))).mapM parsePol }

def arrOr (fs : List (String × Value)) (k : String) : J (List Value) := jArr ((objGet? fs k).getD (.arr 0 []))

def parseAccess (v : Value) : J Access := do
  let fs ← jObj v
  let roles ← (← arrOr fs "roles").mapM fun r => do
    let o ← jObj r
    return ({ id := ← jStr (get o "id"), caps := ← jStrs (get o "caps") } : RoleDef)
  let plans ← (← arrOr fs "plans").mapM fun r => do
    let o ← jObj r
    return (← jStr (get o "id"), ← jStrs (get o "caps"))
  let flags ← (← arrOr fs "flags").mapM fun r => do
    let o ← jObj r
    return ({ id := ← jStr (get o "id"), gates := ← jStrs (get o "gates"), defaultOn := ← jBool (get o "default") } : FlagDef)
  let tenants ← (← arrOr fs "tenants").mapM fun r => do
    let o ← jObj r
    let fl ← (← arrOr o "flags").mapM fun p => match p with
      | .arr _ [k, b] => do return (← jStr k, ← jBool b)
      | _ => throw "a tenant flag is [id, on]"
    return ({ id := ← jStr (get o "id"), plan := ← jOptStr (get o "plan"), flags := fl } : TenantDef)
  let principals ← (← arrOr fs "principals").mapM fun r => do
    let o ← jObj r
    let rs ← (← arrOr o "roles").mapM fun p => match p with
      | .arr _ [k, t] => do return (← jStr k, ← jOptStr t)
      | _ => throw "a principal's role is [role, tenant or null]"
    return ({ id := ← jStr (get o "id"), scheme := ← jStr (get o "scheme"), roles := rs } : PrincipalDef)
  return { roles, plans, core := ← jStrs ((objGet? fs "core").getD (.arr 0 [])), flags, tenants, principals }

def parseMembership : Value → J Membership
  | .null => .ok .unset
  | .str "none" => .ok .none
  | .str "authenticated" => .ok .authenticated
  | .str "tenant" => .ok .tenant
  | _ => .error "membership is none, authenticated or tenant"

def parseAlt (v : Value) : J Alt := do
  let fs ← jObj v
  return { scheme := ← jStr (get fs "scheme"), membership := ← parseMembership (get fs "membership"),
           requires := ← jStrs ((objGet? fs "requires").getD (.arr 0 [])),
           roles := ← jStrs ((objGet? fs "roles").getD (.arr 0 [])) }

def parseSrc : Value → J Src
  | .arr _ [.str "input", i] => do return .input (← jNat i)
  | .arr _ [.str "rows", k] => do return .rows (← jNat k)
  | _ => .error "an argument source is [\"input\", i] or [\"rows\", k]"

def parseOuts (v : Value) : J (List (String × Nat)) := do
  (← jArr v).mapM fun p => match p with
    | .arr _ [n, j] => do return (← jStr n, ← jNat j)
    | _ => throw "an output is [name, field index]"

def parseShape : Value → J Shape
  | .arr _ [.str "changes"] => .ok .changes
  | .arr _ [.str "struct", k, outs] => do return .struct (← jNat k) (← parseOuts outs)
  | .arr _ [.str "value", .str o] => .ok (.value o)
  | .arr _ [.str "fields", outs] => do return .fields (← parseOuts outs)
  | _ => .error "unknown shape of decide's result"

def jOptStrs : Value → J (Option (List String))
  | .null => .ok none
  | v => some <$> jStrs v

def parseDeriv (v : Value) : J Deriv := do
  let fs ← jObj v
  let rowParams ← (← arrOr fs "rowParams").mapM fun r => do
    let o ← jObj r
    return ({ record := ← jStr (get o "record"), fields := ← jStrs (get o "fields") } : RowParam)
  return { command := ← jBool (get fs "command"), needs := ← jNat (get fs "needs"),
           needsArgs := ← (← arrOr fs "needsArgs").mapM parseSrc, needsErrs := ← jOptStrs (get fs "needsErrs"),
           decide := ← jNat (get fs "decide"), decideArgs := ← (← arrOr fs "decideArgs").mapM parseSrc,
           decideErrs := ← jOptStrs (get fs "decideErrs"), rowParams,
           insufficient := ← jOptNat (get fs "insufficient"),
           needRounds := (← jOptNat (get fs "needRounds")).getD 0, retries := (← jOptNat (get fs "retries")).getD 0,
           shape := ← parseShape (get fs "shape"),
           conflict := (← jOptStr (get fs "conflict")).getD "conflict",
           fault := (← jOptStr (get fs "fault")).getD "fault" }

def parseContract (v : Value) : J Contract := do
  let fs ← jObj v
  let ra ← (← arrOr fs "rowAccess").mapM fun r => do
    let o ← jObj r
    return ({ record := ← jStr (get o "record"), field := ← jStr (get o "field"), means := ← jMeans (get o "means") } : RowAccess)
  return { id := ← jStr (get fs "id"), alts := ← (← arrOr fs "alts").mapM parseAlt,
           inputs := ← (← arrOr fs "inputs").mapM parseField, tenantScoped := ← jBool (get fs "tenantScoped"),
           rowAccess := ra, deriv := ← parseDeriv (get fs "deriv") }

/-- A row of the world state. A field the record does not declare is kept as a unit value, so the
rules report it; a value that is not of its field's type is refused here. -/
def parseRow (S : Schema) (i : Nat) (v : Value) : J Row := do
  let fs ← jObj v
  let rec_ ← jStr (get fs "record")
  let tenant ← jOptStr (get fs "tenant")
  let vals ← (← arrOr fs "values").mapM fun p => match p with
    | .arr _ [n, x] => do
      let n ← jStr n
      match (S.rec? rec_).bind (·.field? n) with
      | some f => do
        let d ← (decodeV S.D 100000 f.storedTy x).mapError (s!"row {i} of {rec_}, field {n}: " ++ ·)
        return (n, d.1)
      | none => return (n, Val.unit)
    | _ => throw "a row value is [field, value]"
  return { record := rec_, tenant, vals }

structure Input where
  sys : Sys
  store : Store

def parseInput (v : Value) : J Input := do
  let fs ← jObj v
  let prog ← checkProgram (get fs "program")
  let recs ← (← arrOr fs "records").mapM parseRec
  let S : Schema := { D := prog.D, recs }
  let access ← parseAccess ((objGet? fs "access").getD (.obj 0 []))
  let contracts ← (← arrOr fs "contracts").mapM parseContract
  let store ← (← arrOr fs "store").zipIdx.mapM fun (r, i) => parseRow S i r
  return { sys := { prog, schema := S, access, contracts }, store }

def parseReq (v : Value) : J Req := do
  let fs ← jObj v
  return { contract := ← jStr (get fs "contract"), principal := ← jOptStr (get fs "principal"),
           tenant := ← jOptStr (get fs "tenant"), inputs := ← arrOr fs "inputs" }

/-! ### Writing results -/

def jsonCell : Cell → Value
  | .text s => .obj 0 [("Text", .str s)]
  | .int z => .obj 0 [("Int", .num z)]
  | .num q => .obj 0 [("Num", .str (ratText q))]
  | .bool b => .obj 0 [("Bool", .bool b)]
  | .absent => .str "Absent"

def jsonCells (cs : List (String × Cell)) : Value := .arr 0 (cs.map fun (n, c) => .arr 0 [.str n, jsonCell c])

def jsonRow (r : Row) : Value :=
  .obj 0 [("record", .str r.record), ("tenant", match r.tenant with | some t => .str t | none => .null),
          ("values", .arr 0 (r.vals.map fun (n, v) => .arr 0 [.str n, encodeV v]))]

def jsonWrite : Write → Value
  | .insert r row => .obj 0 [("op", .str "insert"), ("record", .str r), ("row", jsonCells row)]
  | .update r k s v => .obj 0 [("op", .str "update"), ("record", .str r), ("key", jsonCells k), ("set", jsonCells s),
      ("version", match v with | some n => .num n | none => .null)]
  | .delete r k => .obj 0 [("op", .str "delete"), ("record", .str r), ("key", jsonCells k)]

def jsonChangeSet (cs : ChangeSet) : Value :=
  .obj 0 [("writes", .arr 0 (cs.writes.map jsonWrite)),
          ("events", .arr 0 (cs.events.map fun e => .obj 0 [("event", .str e.event), ("payload", jsonCells e.payload)])),
          ("calls", .arr 0 (cs.calls.map fun c => .obj 0 [("contract", .str c.contract), ("inputs", jsonCells c.inputs)]))]

def jsonOpt {α : Type} (f : α → Value) : Option α → Value
  | some a => f a
  | none => .null

def jsonNeed (n : Need) : Value :=
  .obj 0 [("record", .str n.record), ("field", .str n.field), ("value", jsonCell n.value)]

def jsonViolation (v : Violation) : Value :=
  .obj 0 [("rule", .str v.rule), ("record", .str v.record), ("field", .str v.field), ("row", .str v.row),
          ("detail", .str v.detail)]

def jsonOut (o : Out) (before : Store) : Value :=
  let outcome := match o.outcome with
    | .ok resp => .obj 0 [("kind", .str "ok"), ("response", .arr 0 (resp.map fun (n, v) => .arr 0 [.str n, encodeV v]))]
    | .refused ph why => .obj 0 [("kind", .str "refused"), ("phase", .str ph), ("why", .str why)]
    | .error n why => .obj 0 [("kind", .str "error"), ("name", .str n), ("why", .str why)]
  let admission := match o.admission with
    | .ok a => .obj 0 [("admitted", .bool true), ("alternative", .num (a.alt : Int)), ("via", .arr 0 (a.via.map .str))]
    | .error rs => .obj 0 [("admitted", .bool false),
        ("refusals", .arr 0 (rs.map fun (i, w) => .arr 0 [.num (i : Int), .str w]))]
  .obj 0 [
    ("outcome", outcome), ("admission", admission),
    ("rounds", .arr 0 (o.rounds.map fun rd => .obj 0 [
      ("needs", .arr 0 (rd.needs.map jsonNeed)), ("loaded", .arr 0 (rd.loaded.map jsonRow)),
      ("note", .str rd.note), ("decided", jsonOpt encodeV rd.decided)])),
    ("conflicts", .num (o.conflicts : Int)),
    ("proposed", jsonOpt jsonChangeSet o.proposed), ("committed", jsonOpt jsonChangeSet o.committed),
    ("commitError", jsonOpt .str o.commitError),
    ("queued", .arr 0 (o.queued.map fun e => .obj 0 [("kind", .str e.kind), ("name", .str e.name), ("payload", jsonCells e.payload)])),
    ("storeChanged", .bool (o.store != before)),
    ("store", .arr 0 (o.store.map jsonRow))]

/-- `req.checkState`: every broken record rule of a world state. -/
def checkStateValue (v : Value) : Except String String := do
  let i ← parseInput v
  pure (Json.write (.obj 0 [("violations", .arr 0 ((violations i.sys.schema i.store).map jsonViolation))]))

/-- `req.run`: one request against a world state that satisfies every record rule. -/
def runValue (v : Value) : Except String String := do
  let i ← parseInput v
  let fs ← jObj v
  let rq ← parseReq (get fs "request")
  match violations i.sys.schema i.store with
  | v :: _ => throw s!"the world state breaks a record rule, so no request runs on it: {v.detail}"
  | [] => pure (Json.write (jsonOut (request i.sys i.store rq) i.store))

end Exegra.Req
