module

public import Whitefoot.Prelude.LinkedSource

/-! Read linked machines at the construct table's points for symbolic
arrivals. The machine still has every frame, including a supplied callee. -/

@[expose] public section


namespace Kernel.Prelude.LinkedPoints

/-- A point of the linked code as the rows name it: a definition's entry, where
they enter it, and its continuation a second phase of that. -/
def pointOf : CallPoint SourcePt → SourcePt
  | .source q => q
  | .enter i => suppliedPt i
  | .resume i => { suppliedPt i with phase := 1 }

def linkedAt (q : SourcePt) : CallPoint SourcePt :=
  match suppliedPoint? q with
  | some (i, true) => .enter i
  | some (i, false) => .resume i
  | none => .source q

theorem pointOf_linkedAt (q : SourcePt) : pointOf (linkedAt q) = q := by
  unfold linkedAt
  split
  · rename_i h
    exact (suppliedPoint?_eq.mp h).symm
  · rename_i h
    exact (suppliedPoint?_eq.mp h).symm
  · rfl

def frameOf (f : Frame (CallPoint SourcePt)) : Frame SourcePt :=
  { point := pointOf f.point, act := f.act, dests := f.dests, children := f.children, origin := f.origin }

def modeOf : Mode (CallPoint SourcePt) → Mode SourcePt
  | .run => .run
  | .joining ss cells next => .joining ss cells (pointOf next)
  | .host k dest writes next out => .host k dest writes (pointOf next) out
  | .atomic o h seen next => .atomic o h seen (pointOf next)

def attemptOf (a : GuardAttempt (CallPoint SourcePt)) : GuardAttempt SourcePt :=
  { target := a.target, header := a.header, entry := pointOf a.entry, frames := a.frames.map frameOf,
    receiver := a.receiver, name := a.name, origin := a.origin, base := a.base }

def strandOf (s : Strand (CallPoint SourcePt)) : Strand SourcePt :=
  { id := s.id, frames := s.frames.map frameOf, mode := modeOf s.mode, pending := s.pending, holding := s.holding,
    attempt := s.attempt.map attemptOf, waitStates := s.waitStates, waitTurn := s.waitTurn,
    readOnly := s.readOnly, completed := s.completed, member := s.member, starter := s.starter, redirect := s.redirect,
    within := s.within, withinReadOnly := s.withinReadOnly, resultTo := s.resultTo, result := s.result,
    resultRelease := s.resultRelease, steps := s.steps, windows := s.windows }

/-- A machine of the linked code with each point as the rows name it. -/
def machineOf (m : Machine (CallPoint SourcePt)) : Machine SourcePt :=
  { store := m.store, objects := m.objects, strands := m.strands.map strandOf, trace := m.trace, record := m.record,
    ended := m.ended, endedByHost := m.endedByHost, shared := m.shared, hostDone := m.hostDone, ends := m.ends,
    walks := m.walks, origins := m.origins, members := m.members, retiredOverlap := m.retiredOverlap,
    retiredTaken := m.retiredTaken, endedBindings := m.endedBindings,
    memberWindows := m.memberWindows, launches := m.launches.map fun (k, q) => (k, pointOf q) }

end Kernel.Prelude.LinkedPoints
