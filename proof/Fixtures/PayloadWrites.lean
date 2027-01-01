import Fixtures.ProgramCalls
import Whitefoot.ReadProgram.Parallel.Defs
import Whitefoot.ReadProgram.PayloadWrites

namespace Kernel.ReadProgram.Fixtures.PayloadWrites

private def payload := include_str "../../research/investigations/kept-place-facts/programs/3d-direct-payload-write.wf"

local instance : DecidableEq Ty := Ty.decEq

private def reselected (text written expectedLine : String) (cascade : Option String) : IO Unit := do
  let src := processBundle text
  let b := builtOf given src
  let o := outerOf b
  let ps ← IO.ofExcept ((readPointsChecked b o (programSites b o)).mapError reprStr)
  let inputs := ps.inputs b o (chapterInput b o ps.code.base.params)
  let some bodies := b.source.fns.mapM (prepareFunction ps b inputs) |
    throw (IO.userError "incomplete reference analysis")
  let line (pt : Option SourcePt) : Option String := do
    let loc ← pt
    let f ← b.source.fn? loc.fn
    let stmt ← stmtAt f.body loc.pos
    return lineAt src (← b.siteOf stmt)
  let issues := bodies.flatMap fun a => a.failures.map fun (issue, pt) =>
    (issue.rule, line pt)
  let some histories := bodies.mapM (fun a => a.payloadWrites.map fun hits =>
    hits.map fun h => (h.rejection.rule, line (ps.sourcePoint a.number h.write.1),
      line (ps.sourcePoint a.number h.rejection.node))) |
    throw (IO.userError "incomplete write projection")
  let expected := match cascade with
    | some useLine => [("REF-1", some expectedLine), ("REF-2", some useLine)]
    | none => []
  let states := refused src
  let unread := unreadSource given src ++ b.unread o (selectedOf b)
  unless issues == expected && histories.flatten == [("REF-1", some written, some expectedLine)] &&
      states.isEmpty && unread.isEmpty do
    throw (IO.userError s!"payload: {reprStr histories} {reprStr issues}, {states}, {reprStr unread}")

private def saved (text : String) : IO Unit := do
  let src := processBundle text
  let r ← IO.ofExcept ((readParallel given src).mapError fun forms =>
    s!"unread payload body: {reprStr forms}")
  let ps := r.calls.points
  let inputs := ps.inputs r.built r.outer r.input
  let some histories := r.built.source.fns.mapM (fun f =>
      (prepareFunction ps r.built inputs f).bind FunctionInput.payloadWrites) |
    throw (IO.userError "incomplete saved-reference analysis")
  unless histories.flatten.isEmpty do throw (IO.userError "saved payload was selected again")
  letI := r.built.typeSys
  let answers : Nat → Nat → Query Ty → Bool := fun k j q =>
    let name := (ps.bodies.parts[k]?.map Prod.fst).getD ""
    (r.calls.functions.fn? name).any fun f =>
      ((r.calls.nodeStates name j).withRow f.boundary).pr q
  let issues := checkOwnership r.calls.cells answers ps.bodies.prog
  let states := refused src
  unless r.unread.isEmpty && issues.isEmpty && states.isEmpty do
    throw (IO.userError s!"3d: {reprStr (r.unread.map (·.form))} {reprStr issues} {states}")

#eval reselected payload "set b.side.Held.cells[0_u64].left = 9_u64;"
  "let last = &b.side.Held.cells[2_u64];" (some "set last^.right = 4_u64;")
#eval saved (payload.replace "&b.side.Held.cells[2_u64]" "&p^[2_u64]")

-- Writing through the selected binder leaves the binder usable, but
-- does not authorize selecting the same payload again from the root.
private def overwritten := include_str "../../tests/conformance/cases/ref1-neg-body-payload-field-written.wf"

#eval reselected overwritten "set inner^ = 41_u64;" "let direct = cell^.Some.value;" none
#eval saved (overwritten.replace "let direct = cell^.Some.value;" "let direct = inner^;")

#eval reselected (include_str "../../tests/conformance/cases/ref1-neg-reselect-after-joined-write.wf")
  "set x^[0_u64].left = 9_u64;" "let last = &b.side.Held.cells[2_u64];" (some "set last^.right = 4_u64;")
#eval saved (include_str "../../tests/conformance/cases/ref1-pos-reuse-after-joined-write.wf")

end Kernel.ReadProgram.Fixtures.PayloadWrites
