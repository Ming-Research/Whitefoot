import Fixtures.OwnershipAtomic
import Fixtures.OwnershipCounterexamples

/-!
# A handle kept in the state of its own object (#1798)

SHARE-1 refuses a state type that holds a handle to itself only where the
state is linear. A droppable one is accepted, as the conformance case
`share1-pos-droppable-generic-state-holds-its-own-handle` states, so an
atomic statement can store a handle of an object in that object's state.
After every binding's handle has ended the stored one is left, so the
object's life never ends [EXEC-2] and the execution returns with a handle
that has not ended. `HandlesEndedOrKept` counts exactly that handle. With the
state left empty every handle ends, and a trace that loses a handle no state
holds is refused.

A state can hold a handle of a frozen object as well, whose value holds one of
another. The cycle keeps both, and the count of what is kept takes in the
values of frozen objects as it does the states of shared ones (#1899).
-/

namespace OwnFixture

open Kernel

/-- The state `None`, and the further handle `g` stored in the state of the
object `h` names, or left to its scope's end. -/
def handleCycle (stored : Bool) : Lowered := { prog := [
  { locals := [("h", "Shared<Link>", .own), ("g", "Shared<Link>", .own), ("x", "Link", .own),
      ("v", "Link", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (.agg false 0 .nil))) "Link"] [1],
      nd [.handle "g" (B "h")] [2],
      nd [.init "x" (if stored then .agg false 1 [mv (B "g")] else .leaf (lit (.agg false 0 .nil)))] [3],
      nd [.atomicBegin "v" (B "h") []] [4],
      nd [.swap (via "v") (B "x")] [5],
      nd [.atomicEnd "v"] [6],
      nd [.scopeExit [["v"]]] [7],
      nd [.scopeExit [["h", "g", "x"]]] [8],
      nd [retStatus 0] []] }] }

/-- The premises of `ReleasedExactlyOnce` a run can be checked for, its end,
its findings, the handles given and ended of its one object, and those the
object's own state holds at the end. -/
def cycleReport (stored : Bool) : Bool × Option Nat × List Finding × Nat × Nat × Nat :=
  let L := handleCycle stored
  let r := checkRun L
  let o : ObjId := ([], 0)
  (OwnCounter.premisesHold L && programReleasesOwners cells L.pr L.prog, r.exit, r.findings,
    handlesGiven r.machine.trace o, handlesEnded r.machine.trace o,
    ((r.machine.store.root? (.state o)).map (·.handleList.count o)).getD 0)

#eval expectEq "a handle kept in its own object's state" (cycleReport true) (true, some 0, [], 3, 2, 1)
#eval expectEq "the state left empty" (cycleReport false) (true, some 0, [], 3, 3, 0)
#guard (checkRun (handleCycle true)).releasedOnce
#guard (checkRun (handleCycle false)).releasedOnce

/-- The run with the state left empty, without the last end of a handle in
its trace: the handle no state holds is lost. -/
def lostHandle : Report :=
  let r := checkRun (handleCycle false)
  let isEnd := fun (e : Event) => e.kind matches .handleEnd _
  let t := r.machine.trace.toList
  let kept := (t.reverse.dropWhile (fun e => !isEnd e)).drop 1
  let after := t.reverse.takeWhile fun e => !isEnd e
  { r with machine := { r.machine with trace := (kept.reverse ++ after.reverse).toArray } }

#guard handlesEnded lostHandle.machine.trace ([], 0) == 2 && lostHandle.exit == some 0
#guard !lostHandle.releasedOnce

#eval expectNone "the cycle's walk" (walksClean "cycle" (handleCycle true))

/-- The cycle again, whose state also takes a handle of a frozen object that
holds a handle of a frozen `u64`. The objects are the `u64`'s, the one over it
and the shared one, in the order they are made. -/
def frozenCycle : Lowered := { prog := [
  { result := some "Status",
    locals := [("a", "Frozen<u64>", .own), ("f", "Frozen<Frozen<u64>>", .own), ("h", "Shared<FrozenLink>", .own),
      ("g", "Shared<FrozenLink>", .own), ("x", "FrozenLink", .own), ("v", "FrozenLink", .ref)],
    nodes := [
      nd [.share "a" (.leaf (lit (u 1))) "u64"] [1],
      nd [.share "f" (.leaf (mv (B "a"))) "Frozen<u64>"] [2],
      nd [.share "h" (.leaf (lit (.agg false 0 .nil))) "FrozenLink"] [3],
      nd [.handle "g" (B "h")] [4],
      nd [.init "x" (.agg false 1 [mv (B "g"), mv (B "f")])] [5],
      nd [.atomicBegin "v" (B "h") []] [6],
      nd [.swap (via "v") (B "x")] [7],
      nd [.atomicEnd "v"] [8],
      nd [.scopeExit [["v"]]] [9],
      nd [.scopeExit [["a", "f", "h", "g", "x"]]] [10],
      nd [retStatus 0] []] }] }

/-- For each object of the cycle, the handles given and ended, those the states
of shared objects hold and those the states and values of all objects hold at
the end. -/
def frozenCycleCounts : List (Nat × Nat × Nat × Nat) :=
  let r := checkRun frozenCycle
  let ofStates := r.machine.store.roots.flatMap fun x =>
    match x.1 with
    | .state _ => x.2.handleList
    | _ => []
  (List.range 3).map fun n =>
    let o : ObjId := ([], n)
    (handlesGiven r.machine.trace o, handlesEnded r.machine.trace o, ofStates.count o,
      (stateHandles r.machine.store).count o)

#eval expectEq "the cycle through a frozen object: its end and findings"
  ((checkRun frozenCycle).exit, (checkRun frozenCycle).findings) (some 0, [])
#guard (checkRun frozenCycle).releasedOnce
-- What is given is what is ended and what the last count holds. The states
-- alone leave out the handle of the frozen `u64` that the frozen object holds.
#eval expectEq "the handles the cycle keeps" frozenCycleCounts [(1, 0, 0, 1), (1, 0, 1, 1), (3, 2, 1, 1)]
#guard frozenCycleCounts.all fun (given, ended, _, held) => given == ended + held
#guard !frozenCycleCounts.all fun (given, ended, ofStates, _) => given == ended + ofStates

end OwnFixture
