import Whitefoot.WaitingForm
import Fixtures.OwnershipHeldFit

/-!
# Programs the waiting judgment admits and refuses (#1943)

`WaitsFormed` (`Whitefoot/WaitingForm.lean`) judges an assignment of the
functions that wait. A program is refused when no assignment fits it, which
is decided here over every assignment to its functions. Each refused program
fits some assignment once one clause is left out, so that clause is what
refuses it. The nested programs also run, and stop at the inner begin.
-/

namespace OwnCounter.Waiting

open Kernel OwnFixture

/-- Every assignment to the first `n` functions. -/
private def assignments : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (assignments n).flatMap fun l => [false :: l, true :: l]

/-- Whether some assignment to the program's functions passes `judge`. -/
private def fitsSome (l : Lowered) (judge : (Nat → Bool) → OwnProgram T → Bool) : Bool :=
  (assignments l.prog.length).any fun w => judge (fun f => w.getD f false) l.prog

/-- Whether some assignment fits by all three clauses, and by the three pairs
that leave out the first, the second and the third. -/
private def verdicts (l : Lowered) : Bool × Bool × Bool × Bool :=
  (fitsSome l fun w p => decide (WaitsFormed w p),
    fitsSome l fun w p => callsInWaiting w p && callsOutsideStatements w p,
    fitsSome l fun w p => atomicsWait w p && callsOutsideStatements w p,
    fitsSome l fun w p => atomicsWait w p && callsInWaiting w p)

/-- A function that takes a handle, begins a statement on it and ends it. -/
private def begins : Body T :=
  { params := [("cell", "Shared", .own)], locals := [("w", "u64", .ref)],
    nodes := [
      nd [.atomicBegin "w" (B "cell") {}] [1],
      nd [.atomicEnd "w"] [2],
      nd [.scopeExit [["w"], ["cell"]]] [3],
      nd [retUnit] []] }

/-- A function that passes its handle on to function `f`. -/
private def passesOn (f : Nat) : Body T :=
  { params := [("cell", "Shared", .own)],
    nodes := [
      nd [.call f [.own (mv (B "cell"))] [] none false] [1],
      nd [.scopeExit [["cell"]]] [2],
      nd [retUnit] []] }

/-- The entry calls function 1 inside its statement. -/
private def callsInside : Body T :=
  { locals := [("h", "Shared", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.call 1 [.own (mv (B "h"))] [] none false] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"], ["h"]]] [5],
      nd [retStatus 0] []] }

/-- The entry ends its statement and then calls function 1. -/
private def callsAfter : Body T :=
  { locals := [("h", "Shared", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.atomicEnd "v"] [3],
      nd [.scopeExit [["v"]]] [4],
      nd [.call 1 [.own (mv (B "h"))] [] none false] [5],
      nd [.scopeExit [["h"]]] [6],
      nd [retStatus 0] []] }

/-- The entry calls function 1 and begins no statement. -/
private def callsAlone : Body T :=
  { locals := [("h", "Shared", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.call 1 [.own (mv (B "h"))] [] none false] [2],
      nd [.scopeExit [["h"]]] [3],
      nd [retStatus 0] []] }

/-- A statement calls a function that begins another. -/
def nestedDirect : Lowered := { prog := [callsInside, begins] }

/-- The same through a function between them that begins none. -/
def nestedThrough : Lowered := { prog := [callsInside, passesOn 2, begins] }

/-- The statement ends before the call. -/
def endsFirst : Lowered := { prog := [callsAfter, begins] }

/-- Waiting calls outside any statement. -/
def waitingChain : Lowered := { prog := [callsAlone, passesOn 2, begins] }

/-! ## Refused -/

-- The direct call needs the clause on begins and the clause on open
-- statements; the call through a function between also needs the clause that
-- makes that function wait.
#eval expectEq "nested statements, each clause left out in turn"
  ([nestedDirect, nestedThrough].map verdicts)
  [(false, true, false, true), (false, true, true, true)]

-- A helper that begins a statement of its own while it holds a reference to
-- the state its caller holds, one binding being the caller's statement's and
-- the other its own.
#eval expectEq "a helper's own statement on the caller's state"
  ([stateOverField 0 false, shadowStateType false].map verdicts)
  (List.replicate 2 (false, true, false, true))

-- Everything else chapter 7 asks of a program admits them, and the machine
-- stops at the inner begin: the waiting judgment alone excludes that stop.
#eval expectEq "nested statements stop the machine"
  ([(nestedDirect, (1, 0)), (nestedThrough, (2, 0))].map fun (l, pt) =>
    let r := checkRun l
    (premisesHold l, r.stuck l, (stepAt l pt).any fun (m, _, res) =>
      (rootFrame m).any (fun (st, _) => !st.holding.isEmpty) &&
        match res with
        | .ok _ _ (.atomicBegin ..) => true
        | _ => false))
  (List.replicate 2 (true, true, true))

-- A begin inside a block of the same body is `atomicsFormed`'s to refuse:
-- the waiting judgment admits it.
#guard !nestedStatements.atomicsFormed && fitsSome { prog := [nestedStatements] } fun w p => decide (WaitsFormed w p)

/-! ## Admitted -/

-- Helpers that read and write the caller's state, a statement ended before
-- the call, a statement begun again after its end, and waiting calls outside
-- any statement fit an assignment, meet the other premises, and run to their
-- end with nothing found.
#eval expectEq "programs that fit an assignment"
  ([readPassedState, calleeWritesState, stateOverSlot, endsFirst, CompareOrigins.stateReopen false,
      waitingChain].map fun l =>
    let r := checkRun l
    ((verdicts l).1, premisesHold l, r.findings, r.exit))
  (List.replicate 6 (true, true, [], some 0))

-- A function that waits may be called by none that does not: the assignment
-- must give the whole chain.
#eval expectEq "the assignments that fit the chain"
  ((assignments 3).filter fun w => decide (WaitsFormed (fun f => w.getD f false) waitingChain.prog))
  [[true, true, true]]

end OwnCounter.Waiting
