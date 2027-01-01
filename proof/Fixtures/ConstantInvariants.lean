import Whitefoot.InvariantDomains
import Fixtures.ProgramCalls

/-! The five REL-3 sources. A declaration can owe a bound even if
every constructor in the program supplies a safe index. -/

namespace Kernel.ReadProgram.Fixtures.ConstantInvariants

private def check (label text : String) (expected : List Nat) (count : Nat) (constructionFails : Bool := false) : IO Unit := do
  let src := processBundle text
  let failures := refused src
  let b := builtOf given src
  let c := b.carrying
  let domains := c.table.flatMap fun (id, _) =>
    let t := Ty.named id [] [] []
    (InvariantDomains.failures b.relationInput.chapterSetting (.owned t) (c.declared t)).map Prod.fst
  let counts := c.table.map fun (_, d) => d.invariants.length
  unless b.unreadInvariants.isEmpty && counts.sum == count && failures.isEmpty != constructionFails && domains == expected do
    throw (IO.userError s!"{label}: clauses {counts}, missing reads {domains}, state failures {failures}")

#eval check "field named len"
  (include_str "../../tests/conformance/cases/inv1-neg-len-field-factor.wf") [] 0
#eval check "constant at bound"
  (include_str "../../tests/conformance/cases/inv2-pos-a-constant-owes-an-invariant-over-another-constant-s-element.wf") [] 1
#eval check "constant above bound"
  (include_str "../../tests/conformance/cases/inv2-neg-a-constant-owes-an-invariant-over-another-constant-s-element.wf") [] 1 true
#eval check "earlier bound"
  (include_str "../../tests/conformance/cases/rel4-pos-a-type-invariant-reads-an-element-by-a-field.wf") [] 2
#eval check "later bound"
  (include_str "../../tests/conformance/cases/rel4-neg-a-type-invariant-reads-an-element-by-a-field.wf") [0] 2

end Kernel.ReadProgram.Fixtures.ConstantInvariants
