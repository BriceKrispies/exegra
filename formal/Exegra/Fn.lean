import Exegra.Fn.Ty
import Exegra.Fn.Order
import Exegra.Fn.Views
import Exegra.Fn.Decimal
import Exegra.Fn.JsonV
import Exegra.Fn.Text
import Exegra.Fn.Regex
import Exegra.Fn.Time
import Exegra.Fn.Prim
import Exegra.Fn.Tm
import Exegra.Fn.Eval
import Exegra.Fn.Check
import Exegra.Fn.Laws

/-!
The core of the business language (docs/business-language.md, section 4): types with their meaning
(`Fn/Ty`), the total order of values (`Fn/Order`), decimals and rounding (`Fn/Decimal`), the
JSON values, their encoding and total decoding to a declared type (`Fn/JsonV`), text and decimal
numbers with their laws (`Fn/Text`), regular expressions on a Pike VM (`Fn/Regex`), dates and
instants (`Fn/Time`), the primitive
catalogue (`Fn/Prim`), intrinsically typed terms with second-class functions (`Fn/Tm`), the total
evaluator and programs with an acyclic call graph and structural self-recursion (`Fn/Eval`), the
checker from JSON (`Fn/Check`), and laws such as map fusion and the scalar JSON round trip
(`Fn/Laws`).
-/
