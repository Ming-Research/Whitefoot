import Fixtures.ArgumentRuns
import Fixtures.MemberProbe.Programs
import Whitefoot.CalleeCover
import Whitefoot.CalleeStatements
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

/-- Source contexts for testing individual accesses. The first statement
does not name an external place, the unknown call supplies an unresolved
write, and the assignment writes the parameter's referent. No acceptance
or execution of the unknown call is assumed. -/
def contexts : SiteCode :=
  let src := DerivedSites.mainWith
    ["fn put(s: &u64) -> result: unit writes(s) {", "  let x = 0_u64;",
     "  missing();", "  set s^ = 1_u64;", "  return unit;", "}"] []
  ⟨MemberProbe.codeOf src, [{ fn := "put", first := [0], count := 3 }]⟩

/-- Use the same access, original target and position in all three checks.
The last check gives the callee only a result destination. -/
def checks (i pos : Nat) (a : Access) (other : Bool := false) : List Bool := Id.run do
  -- At a launch the callee would read the union of all three statements.
  let pt : SourcePt := { fn := "put", pos := [pos], caller := some (.call ([], 0)) }
  let y := [i]
  let f : Frame SourcePt := { point := pt, act := (y, 0), origin := y }
  let target : Place := ⟨if other then .binding ([], 0) "other" else a.place.root, []⟩
  let m : Machine SourcePt := { Machine.startAt pt [] {} with
    members := frozenMachine.members
    strands := [{ id := y, frames := [f] }]
    store := { roots := [(.binding f.act (entryName "s"), .ref target)] } }
  let some x := contexts.ctxOf? m y | return []
  let b : Begun := ⟨pt, m, y⟩
  let stands := fun q => (b.stands y f.act false q).head?
  return [accessCoveredTest contexts stands m y y (key i) (some pt) a,
    calleeAccessCovered contexts m y f (some b) a,
    operandToldTest x stands m (ownRootB y) pt.pos [a],
    calleeAccessCovered contexts m y { f with dests := [target] } none a]

/-- Use accesses from the two actual runs in the unlisted context. -/
def unlistedRead (runEnd : Machine Pt) (i : Nat) (r : Root) : List Bool := Id.run do
  let some e := runEnd.trace.toList.find? (fun e =>
    e.origin == [i] && e.kind == .access (readAt r)) | return []
  let .access a := e.kind | return []
  return checks i 0 a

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

#eval show IO Unit from do
  let mut errors : List String := []
  let names := ["member", "callee", "operand", "destination"]
  let compare := fun (label : String) (actual expected : List Bool) =>
    if actual.length != names.length then [s!"{label} missing context"] else
      (names.zip (actual.zip expected)).filterMap fun (name, got, want) =>
        if got == want then none else some s!"{label} {name} expected {want}"
  for (m, i, r, want) in [(frozenMachine, 0, Root.constant "k", true),
      (frozenMachine, 1, .frozen firstObject, true), (machineOf wordRun, 1, .word firstObject, false)] do
    errors := errors ++ compare s!"recorded {reprStr r}" (unlistedRead m i r) [want, want, want, true]
  -- Hypothetical accesses, including descendants of a listed root.
  for r in [Root.constant "k", .frozen firstObject, .binding ([], 0) "h"] do
    let mutableRoot := r == .binding ([], 0) "h"
    for path in [[], [0]] do
      let p : Place := ⟨r, path⟩
      errors := errors ++ compare s!"unlisted read {reprStr p}" (checks 0 0 { kind := .read, place := p })
        [!mutableRoot, !mutableRoot, !mutableRoot, true]
      for pos in [1, 2] do
        for kind in [AccessKind.write, .consume] do
          errors := errors ++ compare s!"statement {pos} {reprStr kind} {reprStr p}"
            (checks 0 pos { kind, place := p }) (List.replicate 4 mutableRoot)
  unless errors.isEmpty do throw <| IO.userError ("\n".intercalate errors)

-- Changing only the designated binding distinguishes the two write routes.
#guard checks 0 1 (part (.binding ([], 0) "h") .write) true == [true, true, true, false]
#guard checks 0 2 (part (.binding ([], 0) "h") .write) true == [false, false, false, false]
#guard checks 0 0 (part (.frozen ([0], 0)) .write) == [true, true, true, true]
#guard checks 0 1 (part (.frozen ([1], 0)) .read) == [false, true, true, true]

/-- Without launch provenance an arbitrary "cell" could be this
constant. Its read is covered without any current statement or destination. -/
example (x : MemberCtx) :
    let p : Place := ⟨.constant "k", []⟩
    let pt : SourcePt := { fn := "put", pos := [0] }
    let m := Machine.startAt pt [] {}
    let f : Frame SourcePt := { point := pt, act := ([0], 1), origin := [0] }
    let den := testReading (fun _ => none)
    CellsApart x (den [] 0) 0 [p] ∧
    StatementAccessCovered contexts den m [0] [0] (key 0) none (readAt p.root) ∧
    CalleeAccessCovered contexts m [0] f none (readAt p.root) ∧
    ¬ contexts.AccumulationTarget p := by
  refine ⟨?_, accessCovered_of_test rfl, calleeAccessCovered_of_test rfl, ?_⟩
  · constructor
    · intro _ _ _ _ _ _ _ impossible
      cases impossible
    · intro _ _ _ _ _ _ _ impossible
      cases impossible
    · intro _ _ _ _ _ _ impossible
      cases impossible
  · intro target
    have impossible := target.mutable_root
    cases impossible

#print axioms StatementAccessCovered.read
#print axioms OperandTold.read
#print axioms CalleeAccessCovered.read
#print axioms accessCovered_of_test
#print axioms statementCovers_of_test
#print axioms operandCovers_of_test
#print axioms calleeCovers_of_test
#print axioms calleeOperandCovers_of_test
#print axioms SiteCode.AccumulationTarget.mutable_root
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
