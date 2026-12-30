import Fixtures.JoinCopies

/-! # Observe each outer copy write before the starter reduces [WAIT-2] -/

namespace Probe.CopyStepValues

open Kernel MemberProbe JoinCopies

abbrev Turn := Machine SourcePt × Machine SourcePt

/-- Use the child ids of this launch. Counting events alone would miss a
wrong intermediate value overwritten by the last addition. -/
def changes (z : StrandId) (turns : List Turn) : List (Option Held × Option Held) :=
  let q := copyPlace (z, 0) 0
  turns.flatMap fun (m, n) =>
    (stepEvents m n).filterMap fun e => match e.kind with
      | .access a =>
        if a.writes && a.place == q then some (m.store.get? q, n.store.get? q) else none
      | _ => none

def observe (c : SiteCode) : Nat → Machine SourcePt → List Turn →
    Option (List (List (Option Held × Option Held)))
  | 0, _, _ => none
  | fuelLeft + 1, m, turns => do
    let parent ← m.strand? []
    if let .joining ids cs _ := parent.mode then
      if waitingAtJoin m ids == none && !cs.isEmpty then
        return ids.map fun z => changes z turns.reverse
    let next ← (nextMachines c taking.unordered m).head?
    observe c fuelLeft next ((m, next) :: turns)

def writes (c : SiteCode) := observe c fuel (Machine.start c) []

def ordinary := [(some (MemberProbe.u64V 0), some (MemberProbe.u64V 0)), (some (MemberProbe.u64V 0), some (MemberProbe.u64V 1)),
  (some (MemberProbe.u64V 1), some (MemberProbe.u64V 3))]
def joined := [(some (MemberProbe.u64V 0), some (MemberProbe.u64V 3))]
def wrongWidth := [(some (MemberProbe.u64V 0), some (Held.owned (.int 8 false 3)))]

#guard writes outerOnly == some [ordinary, ordinary]
#guard writes both == some [joined, joined]
#guard writes both != some [wrongWidth, wrongWidth]

end Probe.CopyStepValues
