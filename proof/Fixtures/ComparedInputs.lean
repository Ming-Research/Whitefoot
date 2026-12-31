import Fixtures.SuppliedCallTesting
import Fixtures.HeldSubscriptsTesting

/-! Temporary: print the texts the fixtures judge, for the comparison with the compiler. -/

private def source := include_str "SelectedIndex.wf"
private def chosen := include_str "SelectedJoin.wf"
private def later := chosen.replace "  invariant present" "  let after = b;\n  invariant present"

def comparedInputs : List (String × String) :=
  let noK := fun (s : String) => s.replace "  requires v^[k] is Some;\n" ""
  let noI := fun (s : String) => s.replace "  requires v^[i] is Some;\n" ""
  [("sum", source),
   ("sum-other", source.replace "let j = i + 1_u64" "let j = i + 2_u64"),
   ("sum-named", source.replace "v^[j]" "v^[k]"),
   ("sum-reads", source.replace "pure contract" "reads(v) contract"),
   ("chosen", chosen), ("chosen-no-k", noK chosen), ("chosen-no-i", noI chosen),
   ("later", later), ("later-no-k", noK later), ("later-no-i", noI later)] ++
  ([SuppliedCallTesting.cycle, SuppliedCallTesting.byVariable, SuppliedCallTesting.twoSlots,
    SuppliedCallTesting.allTaken false, SuppliedCallTesting.allTaken true] ++ SuppliedCallTesting.outOfRoom).map
      (fun p => (p.what, p.text)) ++
  SuppliedCallTesting.claims.map (fun (p, claim, _) =>
    ((SuppliedCallTesting.claiming p claim).what, (SuppliedCallTesting.claiming p claim).text)) ++
  HeldSubscriptsTesting.cases.map (fun (call, _) => (call, HeldSubscriptsTesting.text call)) ++
  ["s.k", "s.token.number"].map fun offset => ("offsets equal: " ++ offset, HeldSubscriptsTesting.beside offset)

#eval show IO Unit from do
  for (name, text) in comparedInputs do
    IO.println s!"INPUT {repr name} {repr text}"
