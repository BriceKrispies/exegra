import Exegra.Api.Basic
import Exegra.Req.Json

/-!
Request simulation at the call boundary (docs/request-simulation.md): `src/core/request-sim.js`
sends the specification's functions as a core program, its records, access model and derived
contracts, a world state and a request; Lean checks the program, refuses a world state that breaks
a record rule and runs the request step (`Exegra.Req.request`).
-/

namespace Exegra.Api.ReqPort

def entries : List Entry := [
  { name := "req.run",
    doc := "{program, records, access, contracts, store, request}: run one request through admission, inputs, the derivation and the generic commit (formal/Exegra/Req/Step.lean): {outcome, admission, rounds, conflicts, proposed, committed, commitError, queued, storeChanged, store}; refused when the world state breaks a record rule.",
    fn := Exegra.Req.runValue },
  { name := "req.query",
    doc := "{program, records, store, query, principal, tenant, tenantScoped, rowAccess, inputs?, inputValues?}: one query term (inputs: the fields of the inputs it compares with, as a contract states them; inputValues: their values) (formal/Exegra/Req/Query.lean) evaluated against a world state, every row read through the load phase's visibility: {rows: [[[name, value or null]]], read: [row]}.",
    fn := Exegra.Req.queryValue },
  { name := "req.checkState",
    doc := "{program, records, store}: every broken record rule of a world state (formal/Exegra/Req/Store.lean, violations): {violations: [{rule, record, field, row, detail}]}.",
    fn := Exegra.Req.checkStateValue }
]

end Exegra.Api.ReqPort
