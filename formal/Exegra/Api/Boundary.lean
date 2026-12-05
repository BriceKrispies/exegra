import Exegra.Api.Basic
import Exegra.Boundary
import Exegra.BoundaryExplore

/-!
The boundary functions at the call boundary (docs/composition.md): the projection of a trace onto a
boundary (`engine.boundary`) and the comparison of an abstract run with a concrete run
(`engine.refineBoundary`), both defined in `Exegra/Boundary.lean`, and the exploration of both systems over
every interleaving (`engine.refineExplore`, `Exegra/BoundaryExplore.lean`).
-/

namespace Exegra.Api.BoundaryPort

def entries : List Entry := [
  { name := "engine.boundary",
    doc := "{trace, hidden: [event]} to {steps, hidden}: the boundary trace, the steps whose event is not hidden (docs/composition.md).",
    fn := Boundary.boundaryValue },
  { name := "engine.refineBoundary",
    doc := "{abstract, concrete, hidden, timeScale, environment, independent?, quantities?}: run both engine inputs and compare their boundary traces: a step correspondence (certificate) or the first boundary counterexample (docs/composition.md). quantities [{resource, members, relation: equals|bounds}]: on a certificate, the units the abstract run holds of resource and the sum the concrete run holds of members are compared at the initial configurations and at every corresponding pair (Quantity.qcheck); a failing point is a counterexample with reason quantity (resource, members, relation, abstractValue, memberSum, at), otherwise the certificate lists quantities [{resource, members, relation, points, maxAbstract, maxMemberSum}] (docs/fidelity.md, section 5).",
    fn := Boundary.refineValue },
  { name := "engine.refineExplore",
    doc := "{abstract, concrete, hidden, timeScale, bound, maxStates}: explore both engine inputs over every interleaving, fault mask and draw and check trace inclusion on the boundary: a certificate (explore_holds), a counterexample run of the members, or incomplete (docs/composition.md).",
    fn := Boundary.exploreValue }
]

end Exegra.Api.BoundaryPort
