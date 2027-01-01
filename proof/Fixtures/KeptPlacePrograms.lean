import Fixtures.ProgramCalls

/-! Source controls for the conditional calls of #2445. -/

namespace Kernel.ReadProgram.Fixtures.KeptPlacePrograms

private def explain : Obligation → String
  | .holds .requirement i _ _ => s!"requirement {i}"
  | .holds .typeInvariant i _ _ => s!"invariant {i}"
  | .holds k i _ _ => s!"{reprStr k} {i}"
  | .defined k i _ => s!"defined {reprStr k} {i}"
  | .scopedDefined k i _ _ => s!"scoped {reprStr k} {i}"
  | .routed i j _ => s!"routed {i} {j}"
  | .entails .. => "entails"

private def calls (label text : String) (requirement later : Bool) : IO Unit := do
  let run := fun s =>
    let src := processBundle s
    ((refusalsWith (fun _ _ => ObligationProblem.derives) src id true explain).map fun (why, site) =>
      (why, (site.map (lineAt src)).getD "missing site")).eraseDups
  let asked := ("requirement 0", "need(v: ws);")
  let five := run text
  let four := run (text.replace "v^[k].lo <= 5_u64" "v^[k].lo <= 4_u64")
  let rest := five.filter (· != asked)
  unless five.contains asked == requirement && !rest.isEmpty == later &&
      rest.all (fun f => f.1.startsWith "invariant " && f.2 == "return unit;") && four.contains asked do
    let plain := run (text.replace "  invariant ordered(pair): pair.lo <= pair.hi;\n" "")
    throw (IO.userError s!"{label}: five {five}, four {four}, without ordered {plain}")

#eval calls "4a" (include_str "../../research/investigations/kept-place-facts/programs/4a-two-ifs.wf") true true
#eval calls "4e" (include_str "../../research/investigations/kept-place-facts/programs/4e-two-bool-parameters.wf") true true
#eval calls "4n" (include_str "../../research/investigations/kept-place-facts/programs/4n-helper-with-ensures.wf") false false
#eval calls "4q" (include_str "../../research/investigations/kept-place-facts/programs/4q-arms-fixed-by-one-item.wf") false true

end Kernel.ReadProgram.Fixtures.KeptPlacePrograms
