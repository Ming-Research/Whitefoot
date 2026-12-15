import Whitefoot.FirstCase
import Whitefoot.Walk

/-!
# The walk of every interleaving of the first case

The kernel evaluates one walk (`Walk.lean`) of `firstCaseCode` under the
first case's environment with every order open. Its test at each machine is
that no strand's next step reads the environment (`envFree`) and none is
stuck; along each sequence of steps it carries how far the shared object's
state has got, 1 and then 2; and its test where no strand has a step is that
the execution ended with status 0, its trace holding the events of
`firstCaseOrder` in order, after the state held 1 and then 2. The theorems
of `Walk.lean` turn it into statements over every environment.

Nothing here formalizes a sentence of the specification: it is the kernel's
evaluation that part L14's proofs of the first case read.
-/

namespace Kernel

/-- The shared object of the first case: the first object the root context
makes. -/
def firstCaseObject : ObjId := ([], 0)

/-- The `u64` the first case's shared object's state holds, if it holds one. -/
def firstCaseStateValue (m : Machine SourcePt) : Option Int :=
  match m.store.get? ⟨.state firstCaseObject, []⟩ with
  | some (.owned (.int 64 false k)) => some k
  | _ => none

/-- Whether no strand of the machine is stuck, with every order open. -/
def firstCaseNoneStuck (m : Machine SourcePt) : Bool :=
  m.strands.all fun st =>
    match stepStrand firstCaseCode firstCaseEnv.unordered m st.id with
    | .stop (.stuck _) => false
    | _ => true

/-- The test at each machine: no strand's next step reads the environment,
and no strand is stuck. -/
def firstCaseChecked (m : Machine SourcePt) : Bool :=
  envFree firstCaseCode m && firstCaseNoneStuck m

/-- How far the shared state has got: 1 once it has held 1, then 2 once it
has held 2 after that. -/
def firstCasePhase (p : Nat) (m : Machine SourcePt) : Nat :=
  if p == 0 && firstCaseStateValue m == some 1 then 1
  else if p == 1 && firstCaseStateValue m == some 2 then 2
  else p

/-- The test where no strand has a step: the execution ended with status 0,
its trace holds the events of `firstCaseOrder` in order, and its shared state
held 1 and later 2. -/
def firstCaseEndsWell (p : Nat) (m : Machine SourcePt) : Bool :=
  m.ended == some (.owned (exitStatusValue 0)) &&
    eventsInOrder m.trace.toList firstCaseOrder && p == 2

/-- The number of steps the walk is given. -/
def firstCaseWalkSteps : Nat := 60

/-- The steps of the longest execution from `m`, if each takes fewer than
`fuel` steps. -/
def firstCaseLongest : Nat → Machine SourcePt → Option Nat
  | 0, _ => none
  | fuel + 1, m =>
    let next := nextMachines firstCaseCode firstCaseEnv.unordered m
    if next.isEmpty then some 0
    else
      next.foldl
        (fun acc m' =>
          match acc, firstCaseLongest fuel m' with
          | some k, some l => some (max k (l + 1))
          | _, _ => none)
        (some 0)

/-- Research probe, removed before review: the machines of the walk's tree. -/
def firstCaseTreeSize : Nat → Machine SourcePt → Nat
  | 0, _ => 0
  | fuel + 1, m =>
    (nextMachines firstCaseCode firstCaseEnv.unordered m).foldl
      (fun acc m' => acc + firstCaseTreeSize fuel m') 1

-- Research probe, removed before review: fails on purpose to report the
-- longest execution and the size of the walk's tree.
#eval show IO Unit from
  throw (IO.userError s!"probe: longest {firstCaseLongest 80 (Machine.start firstCaseCode)}, tree {firstCaseTreeSize 60 (Machine.start firstCaseCode)}")

-- Natively: the walk is true, and true with one step more than the longest
-- execution takes and false with that many.
#guard walk firstCaseCode firstCaseEnv.unordered firstCaseChecked firstCasePhase firstCaseEndsWell
  firstCaseWalkSteps 0 (Machine.start firstCaseCode)
#guard match firstCaseLongest 80 (Machine.start firstCaseCode) with
  | some k =>
    k < 34 &&
    walk firstCaseCode firstCaseEnv.unordered firstCaseChecked firstCasePhase firstCaseEndsWell
        (k + 1) 0 (Machine.start firstCaseCode) &&
      !walk firstCaseCode firstCaseEnv.unordered firstCaseChecked firstCasePhase firstCaseEndsWell
        k 0 (Machine.start firstCaseCode)
  | none => false

/-- Every interleaving of the first case under its environment with every
order open, evaluated by the kernel. -/
theorem firstCase_walk :
    walk firstCaseCode firstCaseEnv.unordered firstCaseChecked firstCasePhase firstCaseEndsWell
      firstCaseWalkSteps 0 (Machine.start firstCaseCode) = true := by
  decide +kernel

end Kernel
