import Fixtures.SuppliedCallTesting
import Fixtures.HeldSubscriptsTesting
import Fixtures.SelectedIndex

/-! Temporary: print the texts the fixtures judge, for the comparison with the compiler. -/

def comparedInputs : List (String × String) :=
  let noK := fun (s : String) => s.replace "  requires v^[k] is Some;\n" ""
  let noI := fun (s : String) => s.replace "  requires v^[i] is Some;\n" ""
  [("sum", SelectedIndex.source),
   ("sum-other", SelectedIndex.source.replace "let j = i + 1_u64" "let j = i + 2_u64"),
   ("sum-named", SelectedIndex.source.replace "v^[j]" "v^[k]"),
   ("sum-reads", SelectedIndex.source.replace "pure contract" "reads(v) contract"),
   ("chosen", SelectedIndex.chosen), ("chosen-no-k", noK SelectedIndex.chosen), ("chosen-no-i", noI SelectedIndex.chosen),
   ("later", SelectedIndex.later), ("later-no-k", noK SelectedIndex.later), ("later-no-i", noI SelectedIndex.later)] ++
  [SuppliedCallTesting.cycle, SuppliedCallTesting.byVariable, SuppliedCallTesting.twoSlots].map (fun p => (p.what, p.text)) ++
  SuppliedCallTesting.claims.map (fun (p, claim, _) =>
    ((SuppliedCallTesting.claiming p claim).what, (SuppliedCallTesting.claiming p claim).text)) ++
  HeldSubscriptsTesting.cases.map (fun (call, _) => (call, HeldSubscriptsTesting.text call)) ++
  ["s.k", "s.token.number"].map fun offset => ("offsets equal: " ++ offset, HeldSubscriptsTesting.beside offset)

#eval show IO Unit from do
  for (name, text) in comparedInputs do
    IO.println s!"INPUT {repr name} {repr text}"
