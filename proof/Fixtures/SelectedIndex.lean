import Fixtures.StateJudgments

/-! # An invariant reads the element named in a requirement [DER-1]. -/

namespace SelectedIndex

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

private def source := include_str "SelectedIndex.wf"

private def check (what text : String) (expected : Nat) : IO Unit := do
  let some tree := treeOf text | throw (IO.userError s!"{what}: no tree")
  let src := readSource tree
  let d := typeDeclsOf tree
  let d := { d with enums := ("Option", [("None", []), ("Some", [("value", .int .u64)])]) :: d.enums }
  let sp := sourceParams src (fnInfos tree src d) d
  let prm := paramsFor []
  let c := Kernel.srcCode prm sp src
  let got := refusalsOf sp src c srcDerives
  let bad := codeProblems prm src c srcDerives
  unless bad.isEmpty && got == { invariant := expected } do
    throw (IO.userError s!"{what}: {repr got}, {bad}")

#eval check "another element" (source.replace "let j = i + 1_u64" "let j = i + 2_u64") 1
#eval check "the named element" (source.replace "v^[j]" "v^[k]") 0
#eval check "whole observation" (source.replace "pure contract" "reads(v) contract") 0
#eval check "the same element" source 0

end SelectedIndex
