import Fixtures.Modules
import Whitefoot.TypeProof.Execution

/-!
# Short walks of part L13 (#1062)

A fuel too short for the execution-closure walk or for the walk of a type's
parts must not make the model accept a program the draft rejects. The two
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

def deep : TyRef := optionOf (optionOf (optionOf (optionOf (boxOf (prim "u8")))))

/-- `stor8-neg-entry-closure-holds-heap-layout` with `wipe`'s value four
`Option`s deep. -/
def deepLayout : Program :=
  moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "small" true)
    [(rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (fnDef "wipe" rootMain 93 123 [call rootMain (.op .construction (optionOf [.param 0])) 291 307]
          [deep, prim "u8"]),
        .decl (mainDef rootMain 326 364 [fnCall "wipe" rootMain 378 384, exitCall rootMain 395 419])] }),
     (rootIface, rootInterface rootIface)]

-- The closure has ended at three. The fifth part is the first on the heap.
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

end Kernel.Modules.Fixtures.ClosureCounterexamples
