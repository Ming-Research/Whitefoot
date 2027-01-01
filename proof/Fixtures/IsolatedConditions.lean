import Whitefoot.Render
import Fixtures.ProgramCalls

/-! The syntax failure must disappear when the one offending token is
repaired. Placement is judged only on a complete const declaration. -/

namespace Kernel.ReadProgram.Fixtures.IsolatedConditions

private def canonical (text : String) : Bool :=
  match judgeRecord .source (bytesOf text) with
  | .derived tree _ => bytesOf (rendering tree) == bytesOf text
  | _ => false

private def missing := include_str "../../tests/conformance/cases/form5-neg-missing-suffix.wf"
private def suffixed := include_str "../../tests/conformance/cases/form5-pos-suffixed-literal.wf"
private def emptyArray := include_str "../../tests/conformance/cases/const2-neg-fielded-opaque-zero-array.wf"

#guard !canonical missing
#guard canonical (missing.replace "42;" "42_i32;")
#guard canonical suffixed
#guard !(judgeRecord .source (bytesOf emptyArray) matches .derived ..)

private def placement (text : String) (reject : Bool) : IO Unit := do
  unless canonical text do throw (IO.userError "invalid const syntax")
  let src := processBundle text
  let p := ReadRecords.readProgram src
  let .ok unit := Modules.boundUnit p | throw (IO.userError "unbound unit")
  let issues := unit.modules.filterMap (Kernel.Modules.Fixtures.verdict6Of p)
  let ok := match issues with
    | [] => !reject
    | [issue] => reject && issue.rule == "CONST-2" && issue.payload.head? == some "const item" &&
        lineAt src issue.site == "const empty: Option<Hidden> = None<Hidden>();"
    | _ => false
  unless ok do throw (IO.userError s!"unexpected placement verdict {reprStr issues}")

#eval placement (include_str "../../tests/conformance/cases/const2-neg-opaque-part-of-none.wf") true
#eval placement (include_str "../../tests/conformance/cases/const2-pos-ordinary-part-of-none.wf") false

end Kernel.ReadProgram.Fixtures.IsolatedConditions
