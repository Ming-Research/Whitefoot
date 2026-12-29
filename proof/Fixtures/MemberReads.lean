import Fixtures.ArgumentRuns
import Fixtures.ConcurrencyPremises
import Whitefoot.PremiseFormsProof
import Whitefoot.ConcurrencyProof.Separation
import Whitefoot.ConcurrencyProof.RaceFree

/-! # Reads of roots outside the caller's storage [EXEC-2, EFF-2, PAR-1]

Two members call functions. The first reads a constant, the second reads
through a handle the starter owns. Only the read of the handle is in a row.
Changing the object to a one-word cell tests a boundary that bars overlap.
-/

namespace Probe.MemberReads

open Kernel Probe.Concurrency Probe.ConcurrencyPremises
open ArgumentRuns (CaseCode call into leave)

def code (kind : ObjKind) : CaseCode :=
  ⟨Dedup.Rows.ofFns [
    [fun a => .finish (.create kind Owned.handles (u8 0) (v a "h") (0, 1)),
     fun a => .finish (.overlap [((1, 0), []), ((2, 0), [("p", .ref (v a "h"))])] [] (0, 2)),
     fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (0, 3)), ArgumentRuns.exit],
    [fun _ => call 3 [] (1, 1), leave],
    [into "p" fun p => call 4 [("p", .ref p)] (2, 1), leave],
    [fun _ => .read ⟨.constant "k", []⟩ fun _ => .finish (.ret [])],
    [into "p" fun p => .read p (handleOf fun o => .read ⟨kind.root o, []⟩ fun _ => .finish (.ret []))]],
   some "k"⟩

def site : Sites := oneSite [{ accesses := [] }, { accesses := [rd ["h"]] }]

def key (i : Nat) : MemberKey := ⟨[], 0, i, true⟩

def readAt (r : Root) : Access := { kind := .read, place := ⟨r, []⟩ }

def observed (m : Machine Pt) (i : Nat) (r : Root) : Bool :=
  m.members.contains ([i], key i) && m.trace.toList.any fun e =>
    e.origin == [i] && e.kind == .access (readAt r)

def frozenRun := run (code .frozen) takeAll 40
def frozenMachine := machineOf frozenRun

#guard exitOf frozenRun == some 0
#guard observed frozenMachine 0 (.constant "k")
#guard observed frozenMachine 1 (.binding ([], 0) "h")
#guard observed frozenMachine 1 (.frozen firstObject)
#guard wordCallsIn pathJudges site.view frozenMachine
#guard !accessCoveredB site frozenMachine [0] (key 0) (readAt (.binding ([], 0) "h"))
#guard !accessCoveredB site frozenMachine [0] (key 0) { kind := .write, place := ⟨.constant "k", []⟩ }
#guard !accessCoveredB site frozenMachine [1] (key 1) { kind := .consume, place := ⟨.frozen firstObject, []⟩ }

-- A call whose view hides the external cell fails the word check.
def wordRun := run (code .word) takeAll 40
#guard exitOf wordRun == some 0
#guard observed (machineOf wordRun) 1 (.word firstObject)
#guard !wordCallsIn pathJudges site.view (machineOf wordRun)

-- The same external read is covered when the second call declares a
-- parameter type containing a one-word cell. Neither member waits.
private def boundary := oneSite [{ accesses := [] }, { accesses := [rd ["h"]], calls := [.callable 0] }]
private def wordJudges : Judges Path' :=
  { pathJudges with
    nodes := [.callable 0, .type 1]
    oneWord := (· == 1)
    next := fun n => if n == .callable 0 then [.type 1] else [] }

#guard wordCallsIn wordJudges boundary.view (machineOf wordRun)
#guard !wordCallsIn wordJudges site.view (machineOf wordRun)
#guard !accessCoveredB site (machineOf wordRun) [1] (key 1) (readAt (.word firstObject))

#guard memberCoveredB site frozenMachine [0] (key 0)
#guard memberCoveredB site frozenMachine [1] (key 1)

-- A covering write in the view cannot make a non-owner's write to an
-- immutable root possible. This includes the unresolved write.
def broad : Sites := oneSite [{ accesses := [{ use := .write, place := none }] }, { accesses := [] }]
def named : Sites :=
  { oneSite [{ accesses := [wr ["value"]] }, { accesses := [] }] with
    place := fun _ _ _ _ => some ⟨.frozen firstObject, []⟩ }

#guard accessCoveredB broad frozenMachine [0] (key 0) { kind := .write, place := ⟨.binding ([], 0) "h", []⟩ }
#guard !accessCoveredB broad frozenMachine [0] (key 0) { kind := .write, place := ⟨.constant "k", []⟩ }
#guard !accessCoveredB named frozenMachine [0] (key 0) { kind := .consume, place := ⟨.frozen firstObject, []⟩ }
#guard !accessCoveredB site frozenMachine [0] (key 0) (readAt (.frozen ([1], 0)))
#guard accessCoveredB site frozenMachine [0] (key 0) { kind := .write, place := ⟨.frozen ([0], 0), []⟩ }

-- Proposed accesses below a root. Neither a write of the whole value nor
-- an unresolved write can justify changing or taking one of its parts.
def part (r : Root) (kind : AccessKind) : Access := { kind, place := ⟨r, [0]⟩ }

def listsRoot (r : Root) : Sites := { named with place := fun _ _ _ _ => some ⟨r, []⟩ }

#guard accessCoveredB site frozenMachine [0] (key 0) (part (.constant "k") .read)
#guard accessCoveredB site frozenMachine [1] (key 1) (part (.frozen firstObject) .read)
#guard [Root.constant "k", .frozen firstObject].all fun r =>
  [broad, listsRoot r].all fun s =>
    !accessCoveredB s frozenMachine [0] (key 0) (part r .write) &&
    !accessCoveredB s frozenMachine [0] (key 0) (part r .consume)

-- The same covering entries still work on ordinary storage. A sibling's
-- private frozen root stays out of reach even with an unresolved entry.
#guard [broad, listsRoot (.binding ([], 0) "h")].all fun s =>
  accessCoveredB s frozenMachine [0] (key 0) (part (.binding ([], 0) "h") .consume)
#guard !accessCoveredB broad frozenMachine [0] (key 0) (part (.frozen ([1], 0)) .read)

#print axioms Root.immutableB_iff
#print axioms AccessCovered.notImmutable
#print axioms AccessCovered.listed
#print axioms AccessCovered.ofWrite
#print axioms accessCovered_of_accessCoveredB
#print axioms Ordinary.protect
#print axioms JoinSiblingsApart.viewsApart
#print axioms permissionSeparates
#print axioms chapterTwelveRaceFree_of

end Probe.MemberReads
