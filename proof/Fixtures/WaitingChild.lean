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

The check of the relay case's distinct machines level by level is false on
the relay program that writes 0, and with one level too few.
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

The kernel checks the relay case's distinct machines level by level
(`relay_levels`, `RelayLevels.lean`). The guards here run the same check
natively on what it must refuse. -/

/-- The entries kept at each level from `ls`. -/
def levelSizes (c : SourceCodeK) : Nat → List (LevelEntry SourcePt) → List Nat
  | 0, _ | _, [] => []
  | n + 1, ls =>
    ls.length :: levelSizes c n (levelAfter c ({} : Env).unordered
      (Machine.fixUp (atomicHeaderAt c.params c.source) firstCaseWalk) Machine.sameKeyB ls)

-- Count the extra machines while the root is ready to join separately.
def atJoin : Nat → List (LevelEntry SourcePt) → Nat
  | 0, _ | _, [] => 0
  | n + 1, ls =>
    (ls.filter fun l => (l.m.strand? []).any fun s => match s.mode, s.frames with
      | .run, f :: _ => f.point.fn == "run" && f.point.phase == 14
      | _, _ => false).length + atJoin n (levelAfter relayCode ({} : Env).unordered
        (Machine.fixUp (atomicHeaderAt relayParams relaySource) firstCaseWalk) Machine.sameKeyB ls)

#eval (levelSizes relayCode 100 (startLevel relayCode)).sum
#eval atJoin 100 (startLevel relayCode)
-- Each distinct machine is kept once. A change of
-- the machine that keeps some twice shows here before it costs the kernel.
#guard (levelSizes relayCode 100 (startLevel relayCode)).sum == 1081
#guard (levelSizes relayCode 100 (startLevel relayCode)).length == relayLevelCount

/-- The check of a code with the relay case's parameters, level by level. -/
def relayLevelsB (c : SourceCodeK) (node : Machine SourcePt → Bool) (n : Nat) : Bool :=
  levels c ({} : Env).unordered node (Machine.fixUp (atomicHeaderAt c.params c.source) firstCaseWalk)
    Machine.sameKeyB n (startLevel c)

-- One level too few leaves machines untested, so the check is false.
#guard !relayLevelsB relayCode relayNode (relayLevelCount - 1)

/-- The relay program whose root context writes 0, the value the state holds,
where the relay case writes 7. -/
def relayZeroCode : SourceCodeK :=
  { source := readSource (.node "program" (judgedItems (linesBytes
      (relayLines.map fun l => if l == "    set value^ = 7_u8;" then "    set value^ = 0_u8;" else l))))
    params := relayParams }

-- Its write leaves the started context's guard false, so the check is false.
-- Without `childKeptAt` in the test the check is true, so the write is what
-- it refuses: the program is read, and its levels end.
#guard !(relayLevelsB relayZeroCode (fun m => envFree relayZeroCode m && childKeptAt relayZeroCode m) 100)
#guard relayLevelsB relayZeroCode (envFree relayZeroCode) 100

-- What the check refuses is that write: on the relay case's schedule it writes
-- the state while the started context waits, touches none of that context's
-- bindings, and leaves the guard false.
#guard match stepsAlong relayZeroCode firstCaseEnv relayMetSchedule (Machine.start relayZeroCode) with
  | some m => (stepBy relayZeroCode firstCaseEnv m []).any fun m' =>
      writesStateB (stepEvents m m') firstCaseObject && bindingsApart m m' (childFrames m) &&
        guardValue m' [0] == some false && !childKeptStep m m' (childFrames m) firstCaseObject
  | none => false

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
