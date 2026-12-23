import Whitefoot.WaitingChildKept

/-!
# The tests of a context waiting at its guard fail on wrong steps

`WaitingChild.lean` tests one step of the root context while the started
context waits at its guard: the walk of every interleaving by `childKeptStep`,
the schedule that reaches the root context's write by `metStep`. On the step
the first case's schedule reaches both pass, and on the relay case's. Each
`#guard` below changes that step so that it does what the statement excludes,
and the test fails:

- one more event that writes a binding of the waiting context's activation:
  the bindings test `bindingsApart`, so `childKeptStep`, is false;
- the same events with the store left as it was, as if the write had gone to
  another object's state: the guard stays false, so the walk's guard clause
  and `metStep` are false.
-/

namespace Probe.WaitingChild

open Kernel

/-- The machines before and after the root context's step that the first
case's met schedule reaches. -/
def metPair : Option (Machine SourcePt × Machine SourcePt) :=
  (List.range 8).findSome? fun k =>
    match stepsAlong firstCaseCode firstCaseEnv (firstCaseMetSchedule k) (Machine.start firstCaseCode) with
    | some m =>
      if metAt firstCaseCode firstCaseEnv 1 m then (stepBy firstCaseCode firstCaseEnv m []).map fun m' => (m, m')
      else none
    | none => none

/-- The same for the relay case's met schedule. -/
def relayMetPair : Option (Machine SourcePt × Machine SourcePt) :=
  match stepsAlong relayCode firstCaseEnv relayMetSchedule (Machine.start relayCode) with
  | some m => (stepBy relayCode firstCaseEnv m []).map fun m' => (m, m')
  | none => none

/-- The frames of the started context. -/
def childFrames (m : Machine SourcePt) : List (Frame SourcePt) :=
  ((m.strand? [0]).map (·.frames)).getD []

/-- The step with one more event: the root context writes the binding `cell`
of the started context's running activation. -/
def writesChildBinding (m m' : Machine SourcePt) : Machine SourcePt :=
  match childFrames m with
  | f :: _ =>
    let write : Access := { kind := .write, place := ⟨.binding f.act "cell", []⟩ }
    let e : Event := { strand := [], kind := .access write, origin := [] }
    { m' with trace := m'.trace.push e }
  | [] => m'

/-- The step with the store left as it was before it. -/
def keepsState (m m' : Machine SourcePt) : Machine SourcePt := { m' with store := m.store }

-- The schedule reaches the step, and the started context's binding `cell`
-- holds its handle there, so the changed step writes a binding that exists.
#guard metPair.isSome
#guard metPair.any fun (m, _) =>
  match childFrames m with
  | f :: _ => (m.store.root? (.binding f.act "cell")).isSome
  | [] => false

-- The step passes both tests.
#guard metPair.any fun (m, m') => childKeptStep m m' (childFrames m) firstCaseObject
#guard metPair.any fun (m, m') => metStep m m' (childFrames m) firstCaseObject 1

-- A write of the waiting context's binding fails the bindings test.
#guard metPair.any fun (m, m') => !bindingsApart m (writesChildBinding m m') (childFrames m)
#guard metPair.any fun (m, m') => !childKeptStep m (writesChildBinding m m') (childFrames m) firstCaseObject

-- A step whose write leaves the shared state as it was leaves the guard
-- false, which fails the walk's guard clause and the schedule's test.
#guard metPair.any fun (m, m') => guardValue (keepsState m m') [0] == some false
#guard metPair.any fun (m, m') => !childKeptStep m (keepsState m m') (childFrames m) firstCaseObject
#guard metPair.any fun (m, m') => !metStep m (keepsState m m') (childFrames m) firstCaseObject 1

/-! ## The relay case

The kernel does not walk the relay case's interleavings: the walk passes
104 628 machines, past the bound the research record set before measuring
(`research/investigations/places-and-progress/FIRST-CASE.md`). The walk runs
here natively; `relayWaitingChildKept_of_walk` (`WaitingChildKept.lean`)
proves the statement from it. -/

#guard relayWalkB

-- The met step: the started context has `consume`'s frame above `relay`'s,
-- its running activation holds handles of the two objects, and the step
-- passes both tests.
#guard relayMetPair.any fun (m, _) => (childFrames m).length == 2
#guard relayMetPair.any fun (m, _) =>
  match childFrames m with
  | f :: _ =>
    m.store.root? (.binding f.act "cell") == some (.owned (.handle ([], 0))) &&
      m.store.root? (.binding f.act "total") == some (.owned (.handle ([], 1)))
  | [] => false
#guard relayMetPair.any fun (m, m') => childKeptStep m m' (childFrames m) firstCaseObject
#guard relayMetPair.any fun (m, m') => metStep m m' (childFrames m) firstCaseObject 2

-- The two changed steps fail the tests as in the first case.
#guard relayMetPair.any fun (m, m') => !childKeptStep m (writesChildBinding m m') (childFrames m) firstCaseObject
#guard relayMetPair.any fun (m, m') => guardValue (keepsState m m') [0] == some false
#guard relayMetPair.any fun (m, m') => !childKeptStep m (keepsState m m') (childFrames m) firstCaseObject
#guard relayMetPair.any fun (m, m') => !metStep m (keepsState m m') (childFrames m) firstCaseObject 2

end Probe.WaitingChild
