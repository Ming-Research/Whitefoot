import Fixtures.ArgumentRuns
import Fixtures.MemberProbe
import Whitefoot.CalleeCover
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

/-- Feed the reads recorded above to the three statement checks with no
listed place. The rows have numbered points, so keep the membership and
the empty redirection of these runs and use an empty source statement
reading. This checks the judgments, not a source-to-row correspondence. -/
def unlistedRead (runEnd : Machine Pt) (i : Nat) (r : Root) : List Bool := Id.run do
  let some e := runEnd.trace.toList.find? (fun e =>
    e.origin == [i] && e.kind == .access (readAt r)) | return []
  let .access a := e.kind | return []
  let c := siteCodeOf (MemberProbe.codeOf (DerivedSites.mainOf ["  let x = 0_u64;"]))
  let some x := c.calleeCtx? "main" | return []
  let f : Frame SourcePt := { point := { fn := "main", pos := [] }, act := ([i], 1), origin := [i] }
  let m : Machine SourcePt := { Machine.startAt f.point [] {} with members := runEnd.members }
  let absent := fun _ : SitePlace => (none : Option Place)
  return [accessCoveredTest c absent m [i] [i] (key i) none a,
    calleeAccessCovered c m [i] f none a,
    operandToldTest x absent m (ownRootB [i]) [0] [a]]

/-- With no statement at the supplied position the reading supplies an
unresolved write. Test hypothetical accesses, not writes in the trace. -/
def broadOperand (r : Root) (kind : AccessKind) : Bool := Id.run do
  let c := siteCodeOf (MemberProbe.codeOf (DerivedSites.mainOf []))
  let some x := c.calleeCtx? "main" | return false
  let m := Machine.startAt ({ fn := "main", pos := [] } : SourcePt) [] {}
  return operandToldTest x (fun _ => none) m (ownRootB [0]) [] [part r kind]

#guard broadOperand (.binding ([], 0) "h") .write
#guard !broadOperand (.constant "k") .write
#guard !broadOperand (.frozen firstObject) .consume

#guard unlistedRead frozenMachine 0 (.constant "k") == [true, true, true]
#guard unlistedRead frozenMachine 1 (.frozen firstObject) == [true, true, true]
#guard unlistedRead (machineOf wordRun) 1 (.word firstObject) == [false, false, false]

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
