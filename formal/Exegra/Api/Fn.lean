import Exegra.Api.Basic
import Exegra.Fn.Check

/-!
The business-language core at the call boundary (docs/business-language.md): the shell's
elaborator (`src/core/function-core.js`) sends a program of core terms as JSON, Lean checks every
body into an intrinsically typed term (`Exegra.Fn.checkProgram`) and evaluates one function on
arguments (`Exegra.Fn.Prog.calls`). The evaluator is the normative meaning of the body language;
the JavaScript evaluator (`src/core/function.js`) is held to it by `tests/fixtures/fn-cases.json`.
-/

namespace Exegra.Api.FnPort

open Exegra.Fn

/-- `{program: {types, fns}, fn, args}`: check the program and run function `fn` on `args`. -/
def runValue (v : Value) : Except String String := do
  let fs ← match v with
    | .obj _ fs => pure fs
    | _ => throw "fn.run takes {program, fn, args}"
  let c ← checkProgram ((objGet? fs "program").getD .null)
  let fn ← jNat ((objGet? fs "fn").getD .null)
  let args ← jArr ((objGet? fs "args").getD (.arr 0 []))
  let out ← runChecked c fn args
  pure (Json.write out)

/-- `{types, fns}`: check the program; the number of functions, or why a body is refused. -/
def checkValue (v : Value) : Except String String := do
  let c ← checkProgram v
  pure (Json.write (.obj 0 [("functions", .num (c.S.length : Int))]))

def entries : List Entry := [
  { name := "fn.run",
    doc := "{program: {types, fns: [{params, ret, err?, dec?, fps?, body}]}, fn, args}: check every body of the program as a typed core term and evaluate function fn (which takes no function parameters) on args: {value} or {error: overflow | operand | divZero | outOfRange | recursion} (formal/Exegra/Fn).",
    fn := runValue },
  { name := "fn.check",
    doc := "{types, fns}: check every body of a core program; {functions: n}, or the reason a body is refused (formal/Exegra/Fn/Check.lean).",
    fn := checkValue }
]

end Exegra.Api.FnPort
