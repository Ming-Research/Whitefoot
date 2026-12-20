import Fixtures.MemberSteps

/-! # The queues of one child replayed on its starter's stack

A member of a nested site reads the cell its reference argument names, keeps
the old value with its contribution in a binding of its own, releases the
place the reference names and writes the binding's value back. It leaves the
cell as an accumulation of its family does, from any start. Taken, the
release reaches the member's copy; executed in order on the starter's stack,
the cell itself. So the step the child owes and the step the starter owes
beside it release two different places, and no later machine of the
starter's run owes the release of the copy. `ReplayRunning` in
`Whitefoot/ConcurrencyLemmas.lean` compares the two queues with the child's
releases taken to the places they stand for (`Pending.onStack`).
`research/investigations/spec-redesign/LEAN-L12-PROOF.md` records the
statement and its correction. Each `#guard` fails the build when the machine
gives another outcome.
-/

namespace Probe.ReplayQueues

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.MemberSteps

/-- Keep the value read from `p` with `d` added in `t`, and release `p`. -/
def keepAndRelease (a : ActId) (d : Owned) (p : Place) (next : Pt) : Held → Row Pt
  | .owned w => .write (v a "t") (.owned (addCodes w d)) (.finish (.scopeExit [] [(p, fun _ => [])] next))
  | _ => .outside "not a cell"

/-- Read the cell the reference `c` names, keep its value with `x` added in
`t`, and release the place `c` names. -/
def readAndRelease (a : ActId) (next : Pt) : Row Pt :=
  .read (v a "x") fun x => .read (v a "c") fun c =>
    match x, c with
    | .owned d, .ref p => .read p (keepAndRelease a d p next)
    | _, _ => .outside "not a reference"

/-- Write `t` to the place the reference `c` names. -/
def writeBack (a : ActId) (next : Pt) : Row Pt :=
  .read (v a "c") fun c => .read (v a "t") fun t =>
    match c with
    | .ref p => .write p t (.finish (.goto next))
    | _ => .outside "not a reference"

/-- The root's site starts member 1, which owns `C` and runs an inner site
whose two members add 3 and 4 to `C` by reading, releasing and writing it
back. In order and taken the inner site leaves 7. -/
def releaseRewrite : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [("C", .owned (u8 0))])] [] (0, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ],
  [ fun a => .finish (.overlap
      [((3, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))]),
       ((3, 0), [("c", .ref (v a "C")), ("x", .owned (u8 4))])]
      [{ cell := v a "C", family := .op (u8 0) addCodes }] (2, 1)),
    fun a => .read (v a "C") fun x =>
      if heldSame (some x) (some (.owned (u8 7))) then .finish (.ret [])
      else .outside "unexpected sum" ],
  [ fun a => readAndRelease a (3, 1),
    fun a => writeBack a (3, 2),
    fun _ => .finish (.ret []) ]
]⟩

/-- The starter, member 1 of the root's site, and its first child. -/
def starter : StrandId := [1]
def child : StrandId := [1, 0]

/-- The starter paused before its site, and the machine after the taken
launch. -/
def paused : Option (Machine Pt) := afterSteps releaseRewrite takeAll [[]]
def launched : Option (Machine Pt) := afterSteps releaseRewrite takeAll [[], [1]]

/-- The child's first step alone, from the taken launch. -/
def childStep : Option (Machine Pt) := launched.bind fun m => stepBy releaseRewrite takeAll.solo m child

/-- The starter's launch in order and the first step of the child's frame on
its stack. -/
def starterStep : Option (Machine Pt) :=
  (paused.bind fun m => stepBy releaseRewrite takeAll.solo m starter).bind fun m =>
    stepBy releaseRewrite takeAll.solo m starter

/-- The places the releases of a queue name, in order, `none` for any other
step owed. -/
def releasePlaces : List Pending → List (Option Place)
  | [] => []
  | .release p _ :: rest => some p :: releasePlaces rest
  | _ :: rest => none :: releasePlaces rest

/-- The steps strand `s` owes at `m` that the replay of the child compares. -/
def compared (m : Machine Pt) (s : StrandId) : List Pending :=
  ((m.strand? s).map fun st => st.pending.filter (Pending.replayed child m)).getD []

/-- A check of the child's machine and the starter's beside it. -/
def atPosition (check : Machine Pt → Machine Pt → Bool) : Bool :=
  match childStep, starterStep with
  | some u, some w => check u w
  | _, _ => false

-- The views of both sites are permitted, and the premises hold of the
-- script with every site taken.
#guard addJudge.runPermits two && addJudge.runPermits [accumulatorView, accumulatorView]
#guard prefixesOk addJudge innerSites releaseRewrite takeAll 12
#guard obligationsSoundB addJudge innerSites releaseRewrite takeAll 12
#guard takenMembersDefined addJudge innerSites releaseRewrite takeAll 12

-- Alone, the child leaves its copy at the start with 3 added, from the
-- launch's identity 0 and from 5.
#guard launched.any fun m => (alone releaseRewrite takeAll.solo child 6 m).any fun x =>
  ((x.strand? child).any (·.completed)) &&
    heldSame (x.store.get? (copyPlace (child, 0) 0)) (some (.owned (u8 3)))
#guard launched.any fun m =>
  let varied : Machine Pt :=
    { m with store := m.store.setRoot (copyPlace (child, 0) 0).root (some (.owned (u8 5))) }
  (alone releaseRewrite takeAll.solo child 6 varied).any fun x =>
    ((x.strand? child).any (·.completed)) &&
      heldSame (x.store.get? (copyPlace (child, 0) 0)) (some (.owned (u8 8)))

-- After the first step the child owes the release of its copy, and the
-- starter the release of the cell.
#guard atPosition fun u _ => releasePlaces (compared u child) == [some (copyPlace (child, 0) 0)]
#guard atPosition fun _ w => releasePlaces (compared w starter) == [some (v ([1], 0) "C")]

-- No machine of the starter's run from there owes the release of the copy.
#guard starterStep.any fun w => (alone releaseRewrite takeAll.solo starter 20 w).all fun x =>
  !(releasePlaces (compared x starter)).contains (some (copyPlace (child, 0) 0))

/-- The inner site as the replay statements read it: its cell and its
starter. -/
def site : Option (MemberSite Pt) := do
  let before ← paused
  let start ← launched
  let st ← before.strand? starter
  let f ← st.frames.head?
  pure { before, starter := st, frame := f,
         entries := [((3, 0), [("c", .ref (v ([1], 0) "C")), ("x", .owned (u8 3))]),
                     ((3, 0), [("c", .ref (v ([1], 0) "C")), ("x", .owned (u8 4))])],
         cells := [{ cell := v ([1], 0) "C", family := .op (u8 0) addCodes }],
         next := (2, 1), store := before.store, start }

-- The queues of the position compared as the replay compares them: the
-- release of the copy stands for the release of the cell.
#guard site.any fun b => atPosition fun u w =>
  releasePlaces (compared w starter) == releasePlaces ((compared u child).map (Pending.onStack b child))

end Probe.ReplayQueues
