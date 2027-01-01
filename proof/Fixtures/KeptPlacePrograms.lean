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

private def two := (include_str "../../tests/conformance/cases/der1-neg-bound-after-two-conditional-calls.wf")
private def case4e := two
  |>.replace "a: u64, b: u64)" "a: u64, b: u64, s: Bool, t: Bool)"
  |>.replace "if a < 10_u64" "if s"
  |>.replace "if b < 10_u64" "if t"

private def case4q := two.replace "  if a < 10_u64 {
    bump(p: &ws^[i]);
  }
  if b < 10_u64 {
    bump(p: &ws^[i]);
  }
  need(v: ws);" "  let one = a < 10_u64;
  let other = b < 10_u64;
  let odd = bxor(one, other);
  if odd {
    if one {
      bump(p: &ws^[i]);
    }
    if other {
      bump(p: &ws^[i]);
    }
    need(v: ws);
  }"

#eval calls "4a" two true true
#eval calls "4e" case4e true true
#eval calls "4n" (include_str "../../tests/conformance/cases/der1-pos-promised-after-two-conditional-calls.wf") false false
#eval calls "4q" case4q false true

end Kernel.ReadProgram.Fixtures.KeptPlacePrograms
