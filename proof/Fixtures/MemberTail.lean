import Fixtures.MemberSteps

/-! # A transfer from a taken child's first activation (#1167)

`tailMembers` in `MemberSteps.lean` joins children that each transfer from
their first activation. Here each inner child also writes a binding `x` of
the activation it transfers to. The premises' decided forms hold, as for
`tailMembers`. The actual join drops only each child's first activation, so
the second one and its binding stay in the store. The starter's run alone
executes the site in order and ends that activation at the child's return.
The two stores therefore differ at a binding outside every child's first
activation, which `MemberJoinStorage`, `JoinReplayed.other` and
`ReplayStorage.written` compare. Without the transfer both drop it.
-/

namespace Probe.MemberTail

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas

/-- As `tailMembers`, but each inner child writes `x` in the activation it
transfers to, or, without the transfer, in its first one. -/
def tailWrites (transfers : Bool) : Script := ⟨[
  [ fun _ => .finish (.overlap [((1, 0), []), ((3, 0), [])] [] (0, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.overlap [((2, 0), []), ((2, 0), [])] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun _ => if transfers then .finish (.tail (2, 1) [] []) else .finish (.goto (2, 1)),
    fun a => .write (v a "x") (.owned (u8 5)) (.finish (.ret [])) ],
  [ fun _ => .finish (.ret []) ]
]⟩

def innerChildren : List StrandId := [[0, 0], [0, 1]]

/-- Both launches, each inner child's steps, then the starter's join. -/
def transferSched (transfers : Bool) : List StrandId :=
  let child (z : StrandId) : List StrandId := if transfers then [z, z, z] else [z, z]
  [[], [0]] ++ child [0, 0] ++ child [0, 1] ++ [[0]]

/-- The starter `[0]` runs again after its site. -/
def resumedAfterSite (m : Machine Pt) : Bool :=
  (m.strand? [0]).any fun t => !t.completed && t.pending.isEmpty && (t.mode matches .run) &&
    t.frames.map (fun f => (f.point, f.act)) == [((1, 1), ([0], 0))]

/-- Each inner child's second activation exists and its `x` holds 5. -/
def keepsSecond (m : Machine Pt) : Bool :=
  innerChildren.all fun z => m.store.acts.contains (z, 1) &&
    heldSame (m.store.get? (v (z, 1) "x")) (some (.owned (u8 5)))

/-- No activation of an inner child exists, and no `x` of one holds a value. -/
def dropsBoth (m : Machine Pt) : Bool :=
  innerChildren.all fun z => [0, 1].all fun n =>
    !m.store.acts.contains (z, n) && (m.store.get? (v (z, n) "x")).isNone

/-- The starter's run alone from its launch, which executes its site in
order, at the first machine that satisfies `pick`. -/
def soloAt (transfers : Bool) (pick : Machine Pt → Bool) : Option (Machine Pt) := do
  let start ← afterSteps (tailWrites transfers) takeAll [[]]
  (alone (tailWrites transfers) takeAll.solo [0] 12 start).find? pick

/-- On the starter's stack, the first child has returned to the second. -/
def firstReplayed (m : Machine Pt) : Bool :=
  (m.strand? [0]).any fun t =>
    t.frames.map (fun f => (f.point, f.act)) == [((2, 0), ([0, 1], 0)), ((1, 1), ([0], 0))]

#guard [true, false].all fun t =>
  obligationsSoundB pathJudges Probe.MemberSteps.tailSites (tailWrites t) takeAll (transferSched t).length &&
    takenMembersDefined pathJudges Probe.MemberSteps.tailSites (tailWrites t) takeAll (transferSched t).length &&
    premisesHold pathJudges Probe.MemberSteps.tailSites (tailWrites t) takeAll

-- The first inner child's first row ends in a transfer from `([0, 0], 0)`.
#guard (afterSteps (tailWrites true) takeAll [[], [0]]).any fun m =>
  (m.strand? [0, 0]).any fun st =>
    match st.frames with
    | f :: _ => f.act == ([0, 0], 0) &&
      match execRow st.reach (Code.rowAt (tailWrites true) f.point f.act) m.store [] with
      | .ok _ _ (.tail _ _ _) => true
      | _ => false
    | [] => false

-- The actual join keeps each child's second activation and its binding.
#guard (afterSteps (tailWrites true) takeAll (transferSched true)).any fun m =>
  resumedAfterSite m && keepsSecond m

-- The starter alone ends both at each child's return.
#guard (soloAt true resumedAfterSite).any dropsBoth

-- The first child alone from the inner launch returns with them, while the
-- starter's replay of that child has dropped them (`JoinReplayed.other`).
#guard (afterSteps (tailWrites true) takeAll [[], [0]]).any fun inner =>
  (alone (tailWrites true) takeAll.solo [0, 0] 4 inner).getLast?.any fun u =>
    (u.strand? [0, 0]).any (·.completed) && u.store.acts.contains ([0, 0], 1) &&
      heldSame (u.store.get? (v ([0, 0], 1) "x")) (some (.owned (u8 5)))
#guard (soloAt true firstReplayed).any fun out =>
  !out.store.acts.contains ([0, 0], 1) && (out.store.get? (v ([0, 0], 1) "x")).isNone

-- Without the transfer the actual join and the run alone agree.
#guard (afterSteps (tailWrites false) takeAll (transferSched false)).any fun m =>
  resumedAfterSite m && dropsBoth m
#guard (soloAt false resumedAfterSite).any dropsBoth

end Probe.MemberTail
