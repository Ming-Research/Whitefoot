import Fixtures.Modules
import Whitefoot.TypeProof.Execution

/-!
# Short walks of part L13 (#1062)

A fuel too short for the execution-closure walk or for the walk of a type's
parts must not make the model accept a program the specification rejects. The two
programs are `stor8-neg-entry-closure-allocates` and
`stor8-neg-entry-closure-holds-heap-layout` with `wipe`'s value four
`Option`s deep. At fuel 64 each is rejected by MOD-17.
-/

namespace Kernel.Modules.Fixtures.ClosureCounterexamples

open Kernel.Modules
open Kernel.Modules.Fixtures

def reportsHeap (v : Verdict) (fn : String) : Bool :=
  match v with
  | .reject r => r.rule == "MOD-17" && r.payload == ["main", fn]
  | _ => false

-- main, boxed and exit_status each consume one closure step.
#guard runProbeAt 0 closureAllocates == .unfinished
#guard runProbeAt 2 closureAllocates == .unfinished
#guard reportsHeap (runProbeAt 3 closureAllocates) "boxed"
#guard reportsHeap (runProbeAt 64 closureAllocates) "boxed"

def deep : TyRef := List.replicate 4 (TyTok.head "Option" 1) ++ boxOf (prim "u8")

/-- `stor8-neg-entry-closure-holds-heap-layout` with `wipe`'s value four
`Option`s deep. -/
def deepLayout : Program :=
  let payload := tyN "Option" [tyN "Option" [tyN "Option" [tyN "Box" [tyP "u8"]]]]
  wipeProgram (wipeDef payload)

-- The closure has ended at three. The fifth part is the first on the heap.
#guard (derivedTypes deepLayout rootMod rootMain "wipe").contains deep
#guard closureEnds fixtureParams 3 (deepLayout.typed fixtureParams l3Fixture) (.decl rootMod "main")
#guard holdsHeap fixtureParams 3 deep == none
#guard runProbeAt 3 deepLayout == .unfinished
#guard runProbeAt 4 deepLayout == .unfinished
#guard reportsHeap (runProbeAt 5 deepLayout) "wipe"
#guard reportsHeap (runProbeAt 64 deepLayout) "wipe"
#guard runProbeAt 3 (withEntries deepLayout [entryOf "small" ["main"] false]) == .accept
#guard runProbeAt 3 (withEntries deepLayout
  [entryOf "tool" ["main"] false, entryOf "small" ["main"] true]) == .unfinished

-- A heap part suffices even with another argument still on the queue.
#guard holdsHeap fixtureParams 2 (.head "Result" 2 :: (boxOf (prim "u8") ++ deep)) == some true
#guard holdsHeap fixtureParams 1 (prim "u8") == some false

-- Test usesHeapOnOwn directly on its two inputs. In particular, isolate
-- an allocating call from the Box result that typing would also record.
private def layoutWith (types : List TyRef) (calls : List CallView) : Program :=
  wipeProgram { fnDef "wipe" rootMain 93 123 [] with typing := [(rootMod, { types, calls })] }

#guard
  let box := boxOf (prim "u8")
  let boxNew : CallView := ⟨.op .construction (boxOf [.param 0]), mainAt 138 165⟩
  let answer := fun ts cs => usesHeapOnOwn fixtureParams 3 (layoutWith ts cs)
    ⟨.decl rootMod "wipe", [], []⟩
  answer [deep, box] [] == some true &&
    answer [box, deep] [] == some true &&
    answer [deep] [boxNew] == some true &&
    answer [deep, prim "u8"] [] == none

#guard runProbeAt 0 (withEntries closureAllocates []) == .accept
#guard runProbeAt 64 noHeapProgram == .accept

-- MOD-9 resolution precedes all entry walks.
#guard match runProbeAt 0 privateEntry with
  | .reject r => r.rule == "MOD-9"
  | _ => false

-- A known heap rejection must not mask an unfinished nominal schedule.
#guard
  let p := closureAllocates
  let checks := Kernel.L3.entryChecks (fun _ _ _ _ _ => (#[], false)) fixtureParams l3Fixture p
  check fixtureParams 64 (selectFor p) (Kernel.chapter6Judgments fixtureParams l3Fixture)
    checks fixtureSupplied (p.typed fixtureParams l3Fixture) == .unfinished

private def ordinaryEntry : Program :=
  withEntries closureAllocates [entryOf "small" ["main"] false]

private def fault : Rejection := rej "CONST-1" default []

-- Only the scheduled nominal visit reports a fault. Its presence in a
-- partial schedule does not authorize selection of that report.
private def taskVerdict (p : Program) (done : Bool) : Verdict :=
  let checks : InstanceChecks Unit := {
    schedule := fun _ _ _ => (#[[()]], done)
    inspect := fun _ _ _ _ task => if task.isSome then [fault] else [] }
  check fixtureParams 3 (selectFor p) (Kernel.chapter6Judgments fixtureParams l3Fixture)
    checks fixtureSupplied (p.typed fixtureParams l3Fixture)

#guard taskVerdict ordinaryEntry false == .unfinished
#guard taskVerdict ordinaryEntry true == .reject fault

-- The tool alone reports the fault. Adding a no-heap entry whose heap
-- walk is unfinished defers the verdict in either entry order.
#guard
  let tool := entryOf "tool" ["main"] false
  let es := [tool, entryOf "small" ["main"] true]
  taskVerdict (withEntries deepLayout [tool]) true == .reject fault &&
    [es, es.reverse].all fun entries =>
      taskVerdict (withEntries deepLayout entries) true == .unfinished

-- Single-entry composition must wait for the same walks as the program
-- check, even when the inspections already have a report.
private def composeAt (fuel : Nat) (p : Program) (scheduled : Bool)
    (reports : List Rejection) : Verdict :=
  let typed := p.typed fixtureParams l3Fixture
  let checks := perFunction fun _ _ => reports
  match boundUnit typed, namedEntries typed with
  | .ok u, [e] =>
    composes fixtureParams fuel (selectFor p) (Kernel.chapter6Judgments fixtureParams l3Fixture)
      { checks with schedule := fun _ _ _ => (#[], scheduled) } fixtureSupplied typed u e
  | _, _ => .input "expected one entry in a bound unit"

#guard composeAt 64 ordinaryEntry true [] == .accept
#guard composeAt 64 ordinaryEntry true [fault] == .reject fault
#guard composeAt 64 ordinaryEntry false [] == .unfinished
#guard composeAt 64 ordinaryEntry false [fault] == .unfinished
#guard composeAt 0 ordinaryEntry true [] == .unfinished
#guard composeAt 3 deepLayout true [] == .unfinished
#guard reportsHeap (composeAt 5 deepLayout true []) "wipe"

end Kernel.Modules.Fixtures.ClosureCounterexamples
