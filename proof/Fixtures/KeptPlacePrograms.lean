import Fixtures.ProgramCalls
import Whitefoot.ReadProgram.Parallel.Defs

/-! Source controls for OWN-7, REF-1 and the conditional calls of #2445.
State failures and ownership failures are checked separately. -/

namespace Kernel.ReadProgram.Fixtures.KeptPlacePrograms

private def held := [("state", "invariant held: v[0_u64] is Held;")]

#eval judged "1a" (processBundle (include_str "../../research/investigations/kept-place-facts/programs/1a-original.wf")) held
#eval judged "1c" (processBundle (include_str "../../research/investigations/kept-place-facts/programs/1c-join-no-nesting.wf")) []
#eval judged "1e" (processBundle (include_str "../../research/investigations/kept-place-facts/programs/1e-one-range-element.wf")) held

private def payload := include_str "../../research/investigations/kept-place-facts/programs/3d-direct-payload-write.wf"

local instance : DecidableEq Ty := Ty.decEq

private def reselected (text : String) : IO Unit := do
  let src := processBundle text
  let b := builtOf given src
  let o := outerOf b
  let ps ← IO.ofExcept ((readPointsChecked b o (programSites b o)).mapError reprStr)
  let inputs := ps.inputs b o (chapterInput b o ps.code.base.params)
  let some bodies := b.source.fns.mapM (prepareFunction ps b inputs) |
    throw (IO.userError "incomplete reference analysis")
  let issues := bodies.flatMap fun a => a.failures.map fun (issue, pt) =>
    let line : Option String := do
      let loc ← pt
      let f ← b.source.fn? loc.fn
      let stmt ← stmtAt f.body loc.pos
      return lineAt src (← b.siteOf stmt)
    (issue.rule, line, issue.payload)
  let states := refused src
  let unread := unreadSource given src ++ b.unread o (selectedOf b)
  unless issues.map (·.1) == ["REF-1"] &&
      issues.all (fun x => x.2.1 == some "let last = &b.side.Held.cells[2_u64];") &&
      states.isEmpty && unread.isEmpty do
    throw (IO.userError s!"3d: {reprStr issues}, {states}, {reprStr unread}")

private def saved (text : String) : IO Unit := do
  let src := processBundle text
  let r ← IO.ofExcept ((readParallel given src).mapError fun forms =>
    s!"unread payload body: {reprStr forms}")
  let ps := r.calls.points
  letI := r.built.typeSys
  let answers : Nat → Nat → Query Ty → Bool := fun k j q =>
    let name := (ps.bodies.parts[k]?.map Prod.fst).getD ""
    (r.calls.functions.fn? name).any fun f =>
      ((r.calls.nodeStates name j).withRow f.boundary).pr q
  let issues := checkOwnership r.calls.cells answers ps.bodies.prog
  let states := refused src
  unless r.unread.isEmpty && issues.isEmpty && states.isEmpty do
    throw (IO.userError s!"3d: {reprStr (r.unread.map (·.form))} {reprStr issues} {states}")

#eval reselected payload
#eval saved (payload.replace "&b.side.Held.cells[2_u64]" "&p^[2_u64]")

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
