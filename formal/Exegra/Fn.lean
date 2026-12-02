import Exegra.Fn.Ty
import Exegra.Fn.Order
import Exegra.Fn.Views
import Exegra.Fn.Decimal
import Exegra.Fn.Prim
import Exegra.Fn.Tm
import Exegra.Fn.Eval
import Exegra.Fn.Check

/-!
The core of the business language (docs/business-language.md, section 4): types with their meaning
(`Fn/Ty`), the total order of values (`Fn/Order`), decimals and rounding (`Fn/Decimal`), the
primitive catalogue (`Fn/Prim`), intrinsically typed terms (`Fn/Tm`), the total evaluator and
programs with an acyclic call graph and structural self-recursion (`Fn/Eval`), and the checker
from JSON (`Fn/Check`).
-/
