import Fixtures.FirstCaseExecution
import Fixtures.TypedWalks
import Whitefoot.FirstCaseSchedules
import Whitefoot.DescribeProof.Expressions.Guards
import Whitefoot.SecondCaseState

/-!
# A guard reads its binding at entry and on a retry (#2182)

The child of the first whole program waits for the parent to write a one.
It reads through the reference named by the atomic statement. Only the
block reading finds the binding and types this occurrence of the guard.
-/

namespace GuardEntry

open Kernel Fixture FirstCaseProbe

private def entry := sp "wait_until_set" [0]

private def reading (pt : SourcePt) : Option (List (Bool × Bool)) := do
  let f ← firstCaseSource.fn? pt.fn
  let g ← atomicGuard? (← stmtAt f.body pt.pos)
  let rs := rowReads firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) firstCaseSource f pt
  return rs.map fun (_, rd, _, q, w) =>
    (rd.names.lookup "value" == some (binderName "value" [0, 0]), TypedWalks.typed f q (w g))

#guard reading entry == some [(false, false), (true, true)]

-- On the way out only the statement's own reading is left, and it does not
-- find the block's binding (#2201).
#guard reading { entry with phase := 7 } == some [(false, false)]
#guard reading { entry with phase := 8 } == some [(false, false)]

private def testAt (m : Machine SourcePt) (answer : Bool) : Bool :=
  match m.strand? [0] with
  | some st =>
    match st.mode, st.frames with
    | .atomic _ _ _ _, f :: _ =>
      f.point == entry && guardValue m [0] == some answer &&
        reading f.point == some [(false, false), (true, true)] &&
        (stepBy firstCaseCode firstCaseEnv m [0]).isSome == answer
    | _, _ => false
  | none => false

-- There is no step at the false test. After the parent releases the
-- object the very same child can enter its block.
#guard firstMachines.any (fun m => testAt m false) &&
  ((firstMachines.dropWhile fun m => !testAt m false).drop 1).any (fun m => testAt m true)

private def branches (phase : Nat) : Option (Bool × Bool) := do
  let f ← firstCaseSource.fn? entry.fn
  let edges := symEdgesOf firstCaseParams (stateParamsOf firstCaseParams firstCaseSource)
    firstCaseSource f { entry with phase }
  return (!edges.isEmpty, edges.any fun e => e.acts.any fun
    | .branch .. => true
    | _ => false)

#guard branches 0 == some (true, true)
#guard branches 7 == some (true, false)
#guard branches 8 == some (true, false)

open Kernel.DescribeProof

theorem first_positions : GuardPositions firstCaseSource :=
  guardPositions_of_check (by decide +kernel)

theorem second_positions : GuardPositions secondCaseSource :=
  guardPositions_of_check (by decide +kernel)

#print axioms Kernel.DescribeProof.guards_taken

end GuardEntry
