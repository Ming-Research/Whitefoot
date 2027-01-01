import Fixtures.ProgramCalls

/-! The five REL-3 sources. A declaration can owe a bound even if
every constructor in the program supplies a safe index. -/

namespace Kernel.ReadProgram.Fixtures.ConstantInvariants

private def check (label text : String) (negative : Bool) : IO Unit := do
  let src := processBundle text
  let failures := refused src
  unless failures.isEmpty != negative do
    throw (IO.userError s!"{label}: state failures {failures}")

#eval check "field named len"
  (include_str "../../tests/conformance/cases/inv1-neg-len-field-factor.wf") false
#eval check "constant at bound"
  (include_str "../../tests/conformance/cases/inv2-pos-a-constant-owes-an-invariant-over-another-constant-s-element.wf") false
#eval check "constant above bound"
  (include_str "../../tests/conformance/cases/inv2-neg-a-constant-owes-an-invariant-over-another-constant-s-element.wf") true
#eval check "earlier bound"
  (include_str "../../tests/conformance/cases/rel4-pos-a-type-invariant-reads-an-element-by-a-field.wf") false
#eval check "later bound"
  (include_str "../../tests/conformance/cases/rel4-neg-a-type-invariant-reads-an-element-by-a-field.wf") true

end Kernel.ReadProgram.Fixtures.ConstantInvariants
