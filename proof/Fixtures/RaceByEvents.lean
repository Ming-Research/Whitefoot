import Whitefoot.RaceByEvents

/-!
# Races read by events, on traces written by hand

`Whitefoot/RaceByEvents.lean` proves that `racesE`, the check by events,
misses no race `races` finds, and that a race of a trace is a race of every
trace that extends it. These guards run both checks on traces of two writes
of one place, by the root context and by the context it starts. With the
start before both writes nothing orders them, and both checks find the race,
also once an event is appended. With the start between them, a chain of two
orders puts the root context's write before the other, no one order does,
and `reachE` finds the chain only through the event it reached first: neither
check finds a race.
-/

namespace RaceByEventsProbe

open Kernel

/-- A write of the whole state of the shared object `([], 0)`. -/
def stateWrite : Access := { kind := .write, place := ⟨.state ([], 0), []⟩ }

/-- Strand `s`'s write of that state. -/
def writeBy (s : StrandId) : Event := { strand := s, kind := .access stateWrite, origin := s }

/-- The root context's start of the context `[0]`. -/
def startChild : Event := { strand := [], kind := .start [0], origin := [] }

/-- The start, then the two writes: nothing orders the writes. -/
def unordered : Array Event := #[startChild, writeBy [], writeBy [0]]

/-- The same trace with the end of the execution appended. -/
def unorderedLonger : Array Event := unordered.push { strand := [], kind := .ended, origin := [] }

/-- The root context's write, its start of `[0]`, then `[0]`'s write. -/
def ordered : Array Event := #[writeBy [], startChild, writeBy [0]]

/-- The same trace with the end of the execution appended. -/
def orderedLonger : Array Event := ordered.push { strand := [], kind := .ended, origin := [] }

#guard races unordered && racesE unordered.toList
#guard races unorderedLonger && racesE unorderedLonger.toList
#guard !races ordered && !racesE ordered.toList
#guard !races orderedLonger && !racesE orderedLonger.toList
-- The order of the last two traces is a chain: no one order puts the first
-- write before the second.
#guard !direct ordered 0 2 && hb ordered 0 2

end RaceByEventsProbe
