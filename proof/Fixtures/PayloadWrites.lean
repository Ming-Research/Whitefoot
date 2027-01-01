import Fixtures.ProgramCalls
import Whitefoot.ReadProgram.Parallel.Defs
import Whitefoot.ReadProgram.PayloadWrites

namespace Kernel.ReadProgram.Fixtures.PayloadWrites

private def joined := include_str "../../tests/conformance/cases/ref1-neg-reselect-after-joined-write.wf"
private def payload := joined.replace "      let part = &p^[0_u64..3_u64];
      let x = &part^[0_u64..1_u64];
      if a == 1_u64 {
        set x = &part^[1_u64..2_u64];
      }
      set x^[0_u64].left = 9_u64;" "      set b.side.Held.cells[0_u64].left = 9_u64;"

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
  let histories ← IO.ofExcept (bodies.mapM fun a => (a.firstPayloadWrite.mapError fun why => s!"{why}: {issues}").map fun hit =>
    hit.map fun h => (h.rejection.rule, line (ps.sourcePoint a.number h.write.1),
      line (ps.sourcePoint a.number h.rejection.node)))
  let expected := match cascade with
    | some useLine => [("REF-1", some expectedLine), ("REF-2", some useLine)]
    | none => []
  let states := refused src
  let unread := unreadSource given src ++ b.unread o (selectedOf b)
  unless issues == expected && histories.filterMap id == [("REF-1", some written, some expectedLine)] &&
      states.isEmpty && unread.isEmpty do
    throw (IO.userError s!"payload: {reprStr histories} {reprStr issues}, {states}, {reprStr unread}")

private def saved (text : String) : IO Unit := do
  let src := processBundle text
  let r ← IO.ofExcept ((readParallel given src).mapError fun forms =>
    s!"unread payload body: {reprStr forms}")
  let ps := r.calls.points
  let inputs := ps.inputs r.built r.outer r.input
  let some bodies := r.built.source.fns.mapM (prepareFunction ps r.built inputs) |
    throw (IO.userError "incomplete saved-reference analysis")
  let histories ← IO.ofExcept (bodies.mapM FunctionInput.firstPayloadWrite)
  unless histories.all Option.isNone do throw (IO.userError "saved payload was selected again")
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

#eval reselected joined
  "set x^[0_u64].left = 9_u64;" "let last = &b.side.Held.cells[2_u64];" (some "set last^.right = 4_u64;")


-- The second range is relative to part, even when the backing array
-- has room for an additional element.
private def sliced := include_str "../../tests/conformance/cases/ref1-pos-reuse-after-joined-write.wf"

#eval saved sliced

private def rangeCheck (text : String) (bad : Option String) : IO Unit := do
  let src := processBundle text
  let b := builtOf given src
  let o := outerOf b
  let ps ← IO.ofExcept ((readPointsChecked b o (programSites b o)).mapError reprStr)
  let inputs := ps.inputs b o (chapterInput b o ps.code.base.params)
  let some bodies := b.source.fns.mapM (prepareFunction ps b inputs) |
    throw (IO.userError "incomplete range analysis")
  let issues := bodies.flatMap fun a => a.failures.map fun (issue, pt) =>
    let loc := pt.bind fun p => do
      let f ← b.source.fn? p.fn
      let stmt ← stmtAt f.body p.pos
      return lineAt src (← b.siteOf stmt)
    (issue.rule, loc, issue.payload)
  let first := issues.head?.map fun x => (x.1, x.2.1)
  unless first == bad.map (fun stmt => ("REF-4", some stmt)) do
    throw (IO.userError s!"range formation: {reprStr issues}")

#eval rangeCheck sliced none
#eval rangeCheck (sliced.replace "&p^[0_u64..3_u64]" "&p^[0_u64..4_u64]")
  (some "let part = &p^[0_u64..4_u64];")
#eval rangeCheck (sliced.replace "&p^[0_u64..3_u64]" "&p^[1_u64..3_u64]") none
#eval rangeCheck ((sliced.replace "&p^[0_u64..3_u64]" "&p^[1_u64..3_u64]").replace
  "&part^[1_u64..2_u64]" "&part^[1_u64..3_u64]") (some "set x = &part^[1_u64..3_u64];")

end Kernel.ReadProgram.Fixtures.PayloadWrites
