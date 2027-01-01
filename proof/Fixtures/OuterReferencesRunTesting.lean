import Fixtures.MemberProbe.Programs
import Fixtures.OuterReferencesTesting
import Whitefoot.SiteLaunches
import Whitefoot.ReferenceListing
import Whitefoot.ReferenceProgress
import Whitefoot.ReferenceOrigins
import Whitefoot.ReferenceHeaderHistory
import Whitefoot.ConcurrencyProof.JoinsOwed

/-! # Accesses through outer references, on the machine

The reference is the source run in order, which [PAR-1] says an overlapped
execution may not differ from, and [REF-1]: a reference holds the place it was
formed for. Each program is run in order and with its sites taken
(`MemberProbe.wrong`), and at each launch on the way, one inside a member
included, each outer reference has to hold what its view's location selects
(`holdsFormed`), as `SiteReferencesFormed` says. -/

namespace OuterReferencesRunTesting

open Kernel DerivedSites MemberProbe
open OuterReferencesTesting (sixth helped rowsOf partsOf besideElement)

/-- The outer references of the sites that a machine's strands launch now, each
with whether it holds a place listed for it, by the ledger `L`. -/
def held (c : SiteCode) (L : Ledger) (m : Machine SourcePt) : List (String × Bool) :=
  m.strands.flatMap fun st =>
    match st.frames.head? with
    | none => []
    | some f =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [], c.siteAt f.point with
      | .ok _ _ (.overlap ..), some s =>
        let ledger := L.atLaunch c.base.params c.base.source f
        (c.outerReferences s).map fun (r, q) =>
          (r, holdsFormed ledger (siteStore c.base.source ledger m f) f.act r q)
      | _, _ => []

/-- What the launches of an execution with every site taken say of the outer
references, by the ledger its steps leave. -/
def heldAlong (c : SiteCode) : Nat → Ledger → Machine SourcePt → List (String × Bool)
  | 0, _, _ => [("out of steps", false)]
  | n + 1, L, m =>
    held c L m ++
      match (stepSources m).findSome? fun s => (stepAt c taking.unordered m s).map (s, ·) with
      | some (s, m') => heldAlong c n (L.step c m s m') m'
      | none => []

/-- The programs, each with how many outer references its launches name at the
least. -/
def programs : List (Program × Nat) := [
  ({ name := "a run formed before the loop and again in each iteration",
     source := sixth (["  let lo = 1_u64;", "  let m = lo + 1_u64;", "  let r = &a[m..6_u64];"] ++
       times 2 ["    let n = lo + 1_u64;", "    let q = &a[n..6_u64];", "    let v = r^[i];", "    let u = v +wrap 5_u64;",
         "    set q^[i] = u;"]),
     watch := [("a", [0], cells [0, 0, 5, 5, 0, 0])], among := [([4], 1, .loop)], refers := true }, 1),
  ({ name := "two elements of one part of one run",
     source := partsOf "0_u64..4_u64" "0_u64..4_u64" "1_u64..3_u64" "1_u64..3_u64" 1 0,
     watch := [("a", [0], cells [0, 2, 1, 0, 0, 0])], among := [([5], 2, .run)] }, 2),
  ({ name := "an element of a run beside another", source := besideElement "r^[2_u64]",
     watch := [("a", [0], cells [0, 0, 0, 1, 2, 0])], among := [([3], 2, .run)] }, 2),
  ({ name := "elements of a run in a loop that moves the binding it was formed from",
     source := sixth ["  let lo = 1_u64;", "  let k = lo;", "  let r = &a[k..6_u64];", "  loop {", "    if 3_u64 <= k {",
       "      break;", "    }", "    let q = &a[lo..6_u64];", "    set r^[1_u64] = 1_u64;", "    set q^[0_u64] = 2_u64;",
       "    set k = k +wrap 1_u64;", "  }"],
     watch := [("a", [0], cells [0, 2, 1, 0, 0, 0])], among := [([4, 0, 2], 3, .run)], refers := true }, 4),
  ({ name := "two calls, each given a reference to an element",
     source := helped ["  let e = &a[0_u64];", "  let g = &a[1_u64];", "  put(s: e, v: 1_u64);", "  put(s: g, v: 2_u64);"],
     watch := [("a", [0], cells [1, 2, 0, 0, 0, 0])], among := [([3], 2, .run)] }, 2),
  ({ name := "a loop over each row", source := rowsOf 2,
     watch := [("a", [0], cells [0, 0, 1, 1, 0, 0])], among := [([1, 0, 3], 1, .loop)], refers := true }, 2),
  ({ name := "a run with no element, and one the iterations write",
     source := sixth (["  let r = &a[2_u64..2_u64];", "  let q = &a[1_u64..4_u64];"] ++
       times 2 ["    let z = r;", "    set q^[i] = 1_u64;"]),
     watch := [("a", [0], cells [0, 1, 1, 0, 0, 0])], among := [([3], 1, .loop)], refers := true }, 2),
  ({ name := "elements of a run of a parameter",
     source := given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)"
       ["  let s = &r^[1_u64..3_u64];", "  let e = &s^[0_u64];", "  set e^ = 4_u64;", "  set s^[1_u64] = 5_u64;"] [],
     watch := [("a", [0], cells [0, 4, 5])], among := [([2], 2, .run)] }, 2),
  ({ name := "a loop that copies a run of one parameter to another",
     source := programOf (["alias exit_status = std::process::exit_status;",
       "fn pour(a: &Array<u64, 3>, b: &Array<u64, 3>) -> result: unit reads(b), writes(a) {",
       "  let r = &b^[1_u64..3_u64];"] ++ times 2 ["    let v = r^[i];", "    set a^[i] = v;"] ++
       ["  return unit;", "}", "fn main() -> status: std::process::ExitStatus pure {", array "a" 3,
         "  let b = array_filled::<u64, 3>(value: 5_u64);", "  set b[2_u64] = 6_u64;", "  pour(a: &a, b: &b);",
         "  return exit_status(code: 0_u8);", "}"]),
     watch := [("a", [0], cells [5, 6, 0])], among := [([1], 1, .loop)] }, 1),
  ({ name := "two loops through references, each a site inside a member",
     source := mainOf ([array "a" 3, array "b" 3, "  let r = &a[1_u64..3_u64];", "  let q = &b;"] ++
       times 2 ["    set r^[i] = i;"] ++ times 2 ["    set q^[i] = 7_u64;"]),
     watch := [("a", [0], cells [0, 0, 1]), ("b", [1], cells [7, 7, 0])],
     among := [([4], 2, .run), ([4], 1, .loop), ([5], 1, .loop)] }, 4)]

/-- Statements that write one element through equal parts of two runs: run
overlapped by hand, they end otherwise. -/
def control : Program × SourceSite :=
  ({ name := "one element through equal parts of two runs",
     source := partsOf "0_u64..4_u64" "1_u64..5_u64" "1_u64..3_u64" "1_u64..3_u64" 1 0,
     watch := [("a", [0], cells [0, 0, 2, 0, 0, 0])] }, { fn := "main", first := [5], count := 2 })

#eval show IO Unit from do
  let problems := (programs.flatMap fun (p, _) => wrong p) ++
    (programs.filterMap fun (p, n) =>
      let hs := heldAlong p.code fuel {} (Machine.start p.code)
      if n ≤ hs.length && hs.all (·.2) then none else some s!"{p.name}: {reprStr hs}") ++
    (if differs control.1 control.2 then [] else [s!"{control.1.name}: no schedule ends otherwise"])
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- The execution and the kernel proofs use the same literal parse trees.
The native comparison checks each tree against the parser on the original
lines, including the wrapper used by DerivedSites.mainOf. -/
def mainItems (body : List String) : List Tree :=
  judgedItems (linesBytes (["alias exit_status = std::process::exit_status;",
    "fn main() -> status: std::process::ExitStatus pure {"] ++
    body ++ ["  return exit_status(code: 0_u8);", "}"]))

def reboundBody := oneTwo ++ ["  let r = &x;", "  let n = r^;", "  set n = 3_u64;",
  "  set r = &y;", "  let k = 4_u64;", "  let v = r^;", "  set x = 5_u64;"]

def reboundItems : List CTree := lit% CTree.ofTreeList (mainItems reboundBody)

#guard Tree.sameList (CTree.toTreeList reboundItems) (mainItems reboundBody)

/-- The second site reads the binding the first one hands back. Starting
the first site at the assignment also checks its preparatory read. -/
def rebound (first : Nat) : Program :=
  { name := s!"hand-back from statement {first}"
    source := readSource (.node "program" (CTree.toTreeList reboundItems))
    sites := some [{ fn := "main", first := [first], count := 7 - first },
                   { fn := "main", first := [7], count := 2 }]
    watch := [("r", [2], refTo "y" [1]), ("v", [7], u64V 2)] }

#guard (rebound 4).code.sites.map (·.first) == [[4], [7]]
#guard (rebound 5).code.sites.map (·.first) == [[5], [7]]

def firstLaunch (expected : Nat) (pos : SPos) (act : ActId) (prepared : Option ActId) : Bool :=
  pos == [expected] && (expected != 5 || prepared == some act)

#guard !(firstLaunch 5 [4] ([], 0) none)
#guard !(firstLaunch 5 [5] ([], 0) none)
#guard !(firstLaunch 5 [5] ([], 0) (some ([0], 0)))
#guard firstLaunch 5 [5] ([], 0) (some ([], 0))

/-- Inspect the actual launch steps, including frames that face a later
statement before the assigning member has run. -/
def transfers (c : SiteCode) (env : Env) (w : RefFlow) (expected : Nat) :
    Option ActId → Nat → Ledger → Machine SourcePt → List String
  | _, 0, _, _ => ["out of steps"]
  | preparedBy, n + 1, L, m => Id.run do
    let some (s, after) := (stepSources m).findSome? fun s => (stepAt c env m s).map (s, ·)
      | return ["missing second launch"]
    let next := L.stepIn c (fun _ => some w) m s after
    let go := fun seen => transfers c env w expected seen n next after
    let some f := rowFrame? m s
      | return if after.launches.length == m.launches.length then go preparedBy else ["launch without frame"]
    let r := binderName "r" [2]
    if after.launches.length == m.launches.length then
      if m.launches.isEmpty && (c.siteAt f.point).isSome && f.point.pos == [5] then
        let atPrep := (L.now w.reads f.act r).target.formed
        let prepared := (next.now w.reads f.act r).target.formed
        let root := Place.binding f.act r
        if atPrep != some [2] || prepared != some [2] ||
            m.store.get? root != some (refTo "x" [0]) || after.store.get? root != some (refTo "x" [0]) then
          return [s!"preparation {reprStr atPrep} to {reprStr prepared}"] ++ go preparedBy
        return go (some f.act)
      return go preparedBy
    let some site := c.siteAt f.point | return ["launch without site"]
    let atSite := L.atLaunch c.base.params c.base.source f
    let st := launchStore m f
    let root := Place.binding f.act r
    let record := (atSite.now w.reads f.act r).target
    if site.first == [7] then
      if m.launches.map (fun entry => entry.2.pos) != [[expected]] then
        return [s!"missing first launch at {expected} before v"]
      let [(name, [some q])] := c.outerReferences site | return ["expected one known target"]
      let y := Place.binding f.act (binderName "y" [1])
      if name != r || st.get? root != some (.ref y) || !refValid m.trace root.root ||
          !st.placeExists y || formedTargets atSite st f.act q != some [y] then
        return ["resumed storage or source target differs from y"]
      if record.formed != some [5] || record.place != some q.toTargetPlace then
        return [s!"resumed at v with y in storage but ledger has {reprStr record}"]
      return []
    if !m.launches.isEmpty || !firstLaunch expected site.first f.act preparedBy then
      return [s!"expected first launch at {expected}, saw {site.first}, prepared by {reprStr preparedBy}"]
    let frames := after.strands.flatMap (·.facing)
    let before := fun (p : SPos) (pos : SPos) => frames.any fun g =>
      g.point.pos == p && after.store.get? (Place.binding g.act r) == some (refTo "x" [0]) &&
        (next.now w.reads g.act r).target.formed == some [2] &&
        (w.at_ (w.nodeAt g.point) r).map (·.formed) == [some pos]
    let errors := if record.formed == some [2] && w.closed && before [5] [2] &&
        before [6] [5] && before [7] [5] then [] else [s!"launch {site.first} entered with {reprStr record.formed}, writer {before [5] [2]}, unused {before [6] [5]}, waiting {before [7] [5]}"]
    return errors ++ go preparedBy

def indexedBody (taken : Bool) :=
  [array "a" 3, "  let i = 1_u64;", "  let r = &a[0_u64];",
      (if taken then "  if i == 1_u64 {" else "  if i == 0_u64 {"),
      "    set r = &a[i];", "    let k = 4_u64;", "  }", "  let z = 3_u64;",
      "  set i = 2_u64;", "  let v = r^;", "  let j = 5_u64;"]

def indexedItems : List CTree := lit% CTree.ofTreeList (mainItems (indexedBody true))

#guard Tree.sameList (CTree.toTreeList indexedItems) (mainItems (indexedBody true))

def indexedBranch (taken : Bool) : Program :=
  { name := if taken then "a nested assignment captures i before it changes" else "the assignment is skipped"
    source := if taken then readSource (.node "program" (CTree.toTreeList indexedItems))
      else mainOf (indexedBody false)
    sites := some [{ fn := "main", first := [3], count := 2 },
      { fn := "main", first := [3, 0, 0], count := 2 }, { fn := "main", first := [6], count := 2 }]
    watch := [("r", [2], refToElement [0] (if taken then 1 else 0)), ("i", [1], u64V 2), ("v", [6], u64V 0)] }

def indexed : Program := indexedBranch true

/-- These programs use the default target reader. There is no supplied
entry through which a caller could enter a source member. -/
theorem entries (p : Program) : OwedRows.TargetEntries p.code.base.params p.code.base.source := by
  constructor
  intro caller pos t entry found
  have absent : p.code.base.params.target caller pos = none := by
    unfold Program.code
    split <;> rfl
  rw [absent] at found
  cases found

#print axioms entries

set_option maxRecDepth 8192 in
theorem reboundFourOutputs : (rebound 4).code.separateOutputs = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem reboundFiveOutputs : (rebound 5).code.separateOutputs = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem indexedOutputs : indexed.code.separateOutputs = true := by decide +kernel

#print axioms reboundFourOutputs
#print axioms reboundFiveOutputs
#print axioms indexedOutputs

set_option maxRecDepth 16384 in
theorem reboundFourTransfers : (rebound 4).code.transfers = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem reboundFiveTransfers : (rebound 5).code.transfers = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem indexedTransfers : indexed.code.transfers = true := by decide +kernel

#print axioms reboundFourTransfers
#print axioms reboundFiveTransfers
#print axioms indexedTransfers

set_option maxRecDepth 16384 in
theorem reboundFourCopies : (rebound 4).code.siblingCopies = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem reboundFiveCopies : (rebound 5).code.siblingCopies = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem indexedCopies : indexed.code.siblingCopies = true := by decide +kernel

#print axioms reboundFourCopies
#print axioms reboundFiveCopies
#print axioms indexedCopies

set_option maxRecDepth 16384 in
theorem reboundFourEntries : (rebound 4).code.entryCopies = true := by decide +kernel

#print axioms reboundFourEntries

set_option maxRecDepth 16384 in
theorem reboundFiveEntries : (rebound 5).code.entryCopies = true := by decide +kernel

#print axioms reboundFiveEntries

set_option maxRecDepth 16384 in
theorem indexedEntries : indexed.code.entryCopies = true := by decide +kernel

#print axioms indexedEntries

theorem reboundFourChecks : ReferenceChecks (rebound 4).code :=
  ⟨reboundFourOutputs, reboundFourCopies, reboundFourTransfers, reboundFourEntries⟩

theorem reboundFiveChecks : ReferenceChecks (rebound 5).code :=
  ⟨reboundFiveOutputs, reboundFiveCopies, reboundFiveTransfers, reboundFiveEntries⟩

theorem indexedChecks : ReferenceChecks indexed.code :=
  ⟨indexedOutputs, indexedCopies, indexedTransfers, indexedEntries⟩

set_option maxRecDepth 16384 in
theorem reboundFourLocal : (rebound 4).code.localEntries = true := by decide +kernel

#print axioms reboundFourLocal

set_option maxRecDepth 16384 in
theorem reboundFiveLocal : (rebound 5).code.localEntries = true := by decide +kernel

#print axioms reboundFiveLocal

set_option maxRecDepth 16384 in
theorem indexedLocal : indexed.code.localEntries = true := by decide +kernel

#print axioms indexedLocal

set_option maxRecDepth 16384 in
theorem reboundFourNested : (rebound 4).code.nestedOutputs = true := by decide +kernel

#print axioms reboundFourNested

set_option maxRecDepth 16384 in
theorem reboundFiveNested : (rebound 5).code.nestedOutputs = true := by decide +kernel

#print axioms reboundFiveNested

set_option maxRecDepth 16384 in
theorem indexedNested : indexed.code.nestedOutputs = true := by decide +kernel

#print axioms indexedNested

set_option maxRecDepth 16384 in
theorem reboundFourDirect : (rebound 4).code.noAccumulations = true := by decide +kernel

#print axioms reboundFourDirect

set_option maxRecDepth 16384 in
theorem reboundFiveDirect : (rebound 5).code.noAccumulations = true := by decide +kernel

#print axioms reboundFiveDirect

set_option maxRecDepth 16384 in
theorem indexedDirect : indexed.code.noAccumulations = true := by decide +kernel

#print axioms indexedDirect

set_option maxRecDepth 16384 in
theorem reboundFourRows : (rebound 4).code.hasRunRows = true := by decide +kernel

#print axioms reboundFourRows

set_option maxRecDepth 16384 in
theorem reboundFiveRows : (rebound 5).code.hasRunRows = true := by decide +kernel

#print axioms reboundFiveRows

set_option maxRecDepth 16384 in
theorem indexedRows : indexed.code.hasRunRows = true := by decide +kernel

#print axioms indexedRows

set_option maxRecDepth 16384 in
theorem reboundFourControls : ReferenceControls.checked (rebound 4).code = true := by decide +kernel

#print axioms reboundFourControls

set_option maxRecDepth 16384 in
theorem reboundFiveControls : ReferenceControls.checked (rebound 5).code = true := by decide +kernel

#print axioms reboundFiveControls

set_option maxRecDepth 16384 in
theorem indexedControls : ReferenceControls.checked indexed.code = true := by decide +kernel

#print axioms indexedControls

set_option maxRecDepth 16384 in
theorem reboundFourResume : (rebound 4).code.visibleResume = true := by decide +kernel

#print axioms reboundFourResume

set_option maxRecDepth 16384 in
theorem reboundFiveResume : (rebound 5).code.visibleResume = true := by decide +kernel

#print axioms reboundFiveResume

set_option maxRecDepth 16384 in
theorem indexedResume : indexed.code.visibleResume = true := by decide +kernel

#print axioms indexedResume

set_option maxRecDepth 16384 in
theorem reboundFourSourceNames : ReferenceRoots.sourceNames (rebound 4).code = true := by decide +kernel

#print axioms reboundFourSourceNames

set_option maxRecDepth 16384 in
theorem reboundFiveSourceNames : ReferenceRoots.sourceNames (rebound 5).code = true := by decide +kernel

#print axioms reboundFiveSourceNames

set_option maxRecDepth 16384 in
theorem indexedSourceNames : ReferenceRoots.sourceNames indexed.code = true := by decide +kernel

#print axioms indexedSourceNames

def reboundRoots := [binderName "x" [0], binderName "y" [1]]
def indexedRoots := [binderName "a" [0], binderName "i" [1]]

set_option maxRecDepth 16384 in
theorem reboundFourHomes : ReferenceRoots.sharedNames (rebound 4).code reboundRoots = true :=
  by decide +kernel

set_option maxRecDepth 16384 in
theorem reboundFiveHomes : ReferenceRoots.sharedNames (rebound 5).code reboundRoots = true :=
  by decide +kernel

set_option maxRecDepth 16384 in
theorem indexedHomes : ReferenceRoots.sharedNames indexed.code indexedRoots = true :=
  by decide +kernel

#guard !(ReferenceRoots.sharedNames indexed.code [binderName "r" [2]])
-- The declaration inside the branch is outside the scope of its enclosing launch.
#guard !(ReferenceRoots.sharedNames indexed.code [binderName "k" [3, 0, 1]])

/-- Resolve the same borrow operands the source rows evaluate. Use the
member parameters only for the assignments inside the groups. -/
def borrowAt (code : SiteCode) (pos : SPos) (prm : RowParams := code.base.params) : Option String := do
  let fn ← code.base.source.fn? "main"
  let binding ← sourceBindingAt fn pos
  let e ← binding.value
  ReferenceRoots.borrowedRoot prm code.base.source (scopeAt fn pos) e

#guard borrowAt (rebound 4).code [2] == some (binderName "x" [0])
#guard borrowAt (rebound 4).code.marking [5] == some (binderName "y" [1])
#guard borrowAt (rebound 5).code.marking [5] == some (binderName "y" [1])
#guard borrowAt indexed.code [2] == some (binderName "a" [0])
#guard borrowAt indexed.code.marking [3, 0, 0] == some (binderName "a" [0])
#guard (borrowAt indexed.code.marking [6]).isNone

-- The same subscript by a map's key, or one that names a segment, takes
-- other steps than the slot the proof follows.
#guard (borrowAt indexed.code [2]
  { indexed.code.base.params with key := fun _ _ => some .bytes }).isNone
#guard (borrowAt indexed.code [2]
  { indexed.code.base.params with storage := fun _ _ => some ⟨true, 0, ⟨true, false, fun _ _ i => i⟩⟩ }).isNone

#print axioms reboundFourHomes
#print axioms reboundFiveHomes
#print axioms indexedHomes

set_option maxRecDepth 16384 in
theorem reboundFourWrites : ReferenceRoots.memberWrites (rebound 4).code reboundRoots = true :=
  by decide +kernel

set_option maxRecDepth 16384 in
theorem reboundFiveWrites : ReferenceRoots.memberWrites (rebound 5).code reboundRoots = true :=
  by decide +kernel

set_option maxRecDepth 16384 in
theorem indexedWrites : ReferenceRoots.memberWrites indexed.code indexedRoots = true :=
  by decide +kernel

-- Omitting the root of the new binding must reject the assignment,
-- including when the write is nested under a conditional.
#guard !(ReferenceRoots.memberWrites (rebound 5).code [binderName "x" [0]])
#guard !(ReferenceRoots.memberWrites indexed.code [binderName "i" [1]])

#print axioms reboundFourWrites
#print axioms reboundFiveWrites
#print axioms indexedWrites

theorem reboundFourRun : ReferenceRun (rebound 4).code :=
  ⟨reboundFourChecks, reboundFourRows, reboundFourNested, reboundFourLocal, reboundFourDirect, entries (rebound 4)⟩

theorem reboundFourHistories : ReferenceRun.Histories (rebound 4).code :=
  reboundFourRun.histories

#print axioms reboundFourHistories

theorem reboundFiveRun : ReferenceRun (rebound 5).code :=
  ⟨reboundFiveChecks, reboundFiveRows, reboundFiveNested, reboundFiveLocal, reboundFiveDirect, entries (rebound 5)⟩

theorem reboundFiveHistories : ReferenceRun.Histories (rebound 5).code :=
  reboundFiveRun.histories

#print axioms reboundFiveHistories

theorem indexedRun : ReferenceRun indexed.code :=
  ⟨indexedChecks, indexedRows, indexedNested, indexedLocal, indexedDirect, entries indexed⟩

theorem indexedHistories : ReferenceRun.Histories indexed.code :=
  indexedRun.histories

#print axioms indexedHistories

set_option maxRecDepth 16384 in
theorem reboundFourOuter : ReferenceRoots.outerChecked (rebound 4).code reboundRoots = true :=
  by decide +kernel

theorem reboundFourCheckedRoots : ReferenceRoots.CheckedRoots (rebound 4).code reboundRoots :=
  ⟨reboundFourRun, reboundFourControls, reboundFourResume, reboundFourSourceNames,
    reboundFourHomes, reboundFourWrites, reboundFourOuter⟩

theorem reboundFourListings : ReferenceRoots.Listings (rebound 4).code :=
  reboundFourCheckedRoots.listings

theorem reboundFourHeaders : ReferenceRoots.HeaderHistories (rebound 4).code :=
  reboundFourCheckedRoots.headerHistories

#print axioms reboundFourListings
#print axioms reboundFourHeaders

set_option maxRecDepth 16384 in
theorem reboundFiveOuter : ReferenceRoots.outerChecked (rebound 5).code reboundRoots = true :=
  by decide +kernel

theorem reboundFiveCheckedRoots : ReferenceRoots.CheckedRoots (rebound 5).code reboundRoots :=
  ⟨reboundFiveRun, reboundFiveControls, reboundFiveResume, reboundFiveSourceNames,
    reboundFiveHomes, reboundFiveWrites, reboundFiveOuter⟩

theorem reboundFiveListings : ReferenceRoots.Listings (rebound 5).code :=
  reboundFiveCheckedRoots.listings

theorem reboundFiveHeaders : ReferenceRoots.HeaderHistories (rebound 5).code :=
  reboundFiveCheckedRoots.headerHistories

#print axioms reboundFiveListings
#print axioms reboundFiveHeaders

set_option maxRecDepth 16384 in
theorem indexedOuter : ReferenceRoots.outerChecked indexed.code indexedRoots = true :=
  by decide +kernel

theorem indexedCheckedRoots : ReferenceRoots.CheckedRoots indexed.code indexedRoots :=
  ⟨indexedRun, indexedControls, indexedResume, indexedSourceNames,
    indexedHomes, indexedWrites, indexedOuter⟩

theorem indexedListings : ReferenceRoots.Listings indexed.code :=
  indexedCheckedRoots.listings

theorem indexedHeaders : ReferenceRoots.HeaderHistories indexed.code :=
  indexedCheckedRoots.headerHistories

#print axioms indexedListings
#print axioms indexedHeaders

theorem reboundFourSteps : ReferenceChecks.RunSteps (rebound 4).code :=
  reboundFourChecks.runSteps (by decide +kernel)

theorem reboundFiveSteps : ReferenceChecks.RunSteps (rebound 5).code :=
  reboundFiveChecks.runSteps (by decide +kernel)

theorem indexedSteps : ReferenceChecks.RunSteps indexed.code :=
  indexedChecks.runSteps (by decide +kernel)

#print axioms reboundFourSteps
#print axioms reboundFiveSteps
#print axioms indexedSteps

namespace InputCases

def prior : BoundTarget := { place := none, formed := some [2] }
def listed : BoundTarget := { place := none, formed := some [5] }
def targets (r : String) : List BoundTarget := if r = "r" then [listed] else []
def direct : FlowStep := { forms := [("r", .ordinary none)] }
def via : FlowStep := { forms := [("r", .ordinary (some (.node "place" [])))] }

-- The destination is reachable, even though the private copy is stale.
example (reads : FnReads) :
    reads.after [5] direct targets (fun _ => prior) "r" ∈
      reads.allAfter [5] direct false targets targets "r" := by
  apply reads.after_mem_of_inputs
  refine ⟨rfl, ?_, ?_⟩
  · intro absent
    exact (absent (.ordinary none) rfl).elim
  · intro t eq _ source
    have same : Formation.ordinary none = t := Option.some.inj eq
    subst t
    cases source

example : ¬ via.Inputs (fun _ => some "other") targets (fun _ => prior) "r" := by
  intro ok
  have missing := ok.through (.ordinary (some (.node "place" []))) rfl "other" rfl
  change prior ∈ ([] : List BoundTarget) at missing
  cases missing

example : ¬ via.Inputs (fun _ => some "r") targets (fun _ => prior) "r" := by
  intro ok
  have stale := List.mem_singleton.mp (show prior ∈ [listed] from ok.through (.ordinary (some (.node "place" []))) rfl "r" rfl)
  cases stale

example : ¬ direct.Inputs (fun _ => none) (fun _ => []) (fun _ => prior) "r" := by
  intro ok
  have impossible := ok.present
  cases impossible

end InputCases

/-- Control groups differ only in the sibling beside the assignment. -/
def siblingControl (stmt : String) : SiteCode :=
  ⟨MemberProbe.codeOf (mainOf (oneTwo ++ ["  let r = &x;", "  set r = &y;", stmt])),
    [{ fn := "main", first := [3], count := 2 }]⟩

#guard (siblingControl "  let k = 4_u64;").separateOutputs
#guard (siblingControl "  let k = 4_u64;").siblingCopies
#guard !(siblingControl "  set r = &x;").separateOutputs
#guard !(siblingControl "  let k = r^;").siblingCopies
#guard !(siblingControl "  let k = &r^;").siblingCopies

/-- Removing the writer's exit must not make the universal output
check succeed on an empty set. The intact table must accept the same
writer and reject the target at the earlier input point. -/
def exitControl : Bool := Id.run do
  let c := (rebound 5).code
  let some w := flowOf c.base.params c.base.source c.base.source.entryPt | return false
  let writer := SoloMember.statement [5] [5]
  let r := binderName "r" [2]
  let missing := { w with table := w.table.filter fun row => row.1.1 != [5] }
  return w.exitsTo writer ([7], 0) r && !w.exitsTo writer ([5], 0) r &&
    !missing.exitsTo writer ([7], 0) r

#guard exitControl

/-- The last step filters a reference to a member local even though
the sequential table lists that local. The source check must reject
this exit before promising to deliver r. -/
def filteredExit : Bool := Id.run do
  let (p, site) := MemberProbe.localTarget
  let c : SiteCode := ⟨MemberProbe.codeOf p.source, [site]⟩
  let some w := flowOf c.base.params p.source p.source.entryPt | return false
  let some resume := w.resume site | return false
  let writer := SoloMember.statement [3] [3]
  let r := binderName "r" [2]
  let localName := binderName "t" [3, 0, 0]
  return (declaredInside writer w.reads.f).contains localName &&
    (w.at_ resume r).any (fun b => b.place.any fun q => q.place.root == .binding localName) &&
    !w.exitsTo writer resume r

#guard MemberProbe.localStaysInside
#guard filteredExit

/-- Check both deliveries before looking at the site that reads the result.
At the inner return the original activation must still have slot zero. -/
def nestedTransfers (c : SiteCode) (env : Env) (w : RefFlow) (taken : Bool) :
    Nat → Nat → Ledger → Machine SourcePt → List String
  | _, 0, _, _ => ["out of steps"]
  | returns, n + 1, L, m => Id.run do
    let some (s, after) := (stepSources m).findSome? fun s => (stepAt c env m s).map (s, ·)
      | return ["missing final launch"]
    let next := L.stepIn c (fun _ => some w) m s after
    let go := nestedTransfers c env w taken returns n next after
    let index := if taken then 1 else 0
    let formed : SPos := if taken then [3, 0, 0] else [2]
    let some f := rowFrame? m s | return go
    let r := binderName "r" [2]
    if f.point.phase == memberReturnPhase then
      if let some (.member v) := f.point.caller then
        if v.bound.contains r then
          let owner := v.owner f.act r
          let e := next.now w.reads owner r
          let inner := v.region == [3, 0, 0]
          let some due := L.owed f.act | return ["return without obligation"] ++ go
          if due.recipient != owner || due.names != [r] || due.member.index != 0 ||
              m.members.lookup f.origin != some due.member || (next.owed f.act).isSome ||
              inner != (taken && returns == 0) || (next.owed owner).isSome != inner then
            return ["wrong member, recipient or discharge"] ++ go
          if inner && (owner == ([], 0) || after.store.get? (Place.binding ([], 0) r) != some (refToElement [0] 0) ||
              (next.now w.reads ([], 0) r).target.formed != some [2]) then
            return ["inner return bypassed its starter"] ++ go
          if after.store.get? (Place.binding owner r) != some (refToElement [0] index) ||
              e.target.formed != some formed || e.values != [some index] || e.whole.map (·.offsets) != some [.lit index] then
            return [s!"missing delivery from {v.region} to {reprStr owner}"] ++ go
          return nestedTransfers c env w taken (returns + 1) n next after
    if after.launches.length != m.launches.length && f.point.pos == [6] then
      if returns != (if taken then 2 else 1) then return [s!"observed {returns} returns"]
      let some site := c.siteAt f.point | return ["missing site"]
      let [(name, qs)] := c.outerReferences site | return ["missing r"]
      let here := L.atLaunch c.base.params c.base.source f
      let e := here.now w.reads f.act r
      let st := launchStore m f
      let slot := (Place.binding f.act (binderName "a" [0])).below (Layout.slotPath index)
      let root := Place.binding f.act r
      if name != r || !w.closed || st.get? root != some (.ref slot) || !refValid m.trace root.root ||
          !st.placeExists slot || countIn m.store f (binderName "i" [1]) != some 2 then
        return ["wrong stored slot, index, validity or table"]
      if e.target.formed != some formed || e.values != [some index] ||
          e.whole.map (·.offsets) != some [.lit index] || qs.any (·.isNone) ||
          !qs.any (fun q => q.any fun q => some q.toTargetPlace == e.target.place &&
            formedTargets here st f.act q == some [slot]) then
        return [s!"nested slot {index}, ledger formation {reprStr e.target.formed}, values {reprStr e.values}"]
      return []
    return go

/-- Each layer can independently run in order or overlap. The nested launch
has its member's origin even when both layers use the same strand. -/
def schedules (nested : Bool) : List Env :=
  [taking.inOrder, taking.unordered] ++
    if nested then [{ taking.unordered with overlap := fun origin _ => origin.isEmpty },
                    { taking.unordered with overlap := fun origin _ => !origin.isEmpty }]
    else []

#eval show IO Unit from do
  let cases : List (Program × Sum Nat Bool) :=
    [(rebound 4, .inl 4), (rebound 5, .inl 5), (indexed, .inr true), (indexedBranch false, .inr false)]
  let problems := cases.flatMap fun (p, branch) =>
    let c := p.code
    match flowOf c.base.params p.source p.source.entryPt with
    | none => ["missing entry flow"]
    | some w =>
      let skipped : List Listed := match branch with
        | .inr false => [([3, 0, 0], 2, .run)]
        | _ => []
      let nested := match branch with
        | .inl _ => false
        | .inr _ => true
      wrongWithSkipped p skipped ++ (schedules nested).flatMap fun env =>
        let run := match branch with
          | .inr taken => nestedTransfers c env w taken 0
          | .inl expected => transfers c env w expected none
        (run fuel {} (Machine.start c)).map fun msg =>
          s!"{p.name}, outer {env.overlap [] 0}, inner {env.overlap [0] 0}: {msg}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- Each member saves a different loop-header target. The second
delivery must not restore its original copy of the other header. -/
def twoHeaders : Program :=
  { name := "two returned loop headers"
    source := mainOf [array "a" 4, "  let r = &a[0_u64];", "  let q = &a[0_u64];",
      "  for (i in 1_u64..2_u64) {", "    set r = &a[i];", "  }",
      "  for (j in 2_u64..3_u64) {", "    set q = &a[j];", "  }",
      "  let x = r^;", "  let y = q^;"]
    sites := some [{ fn := "main", first := [3], count := 2 }, { fn := "main", first := [5], count := 2 }]
    watch := [("r", [1], refToElement [0] 1), ("q", [2], refToElement [0] 2),
      ("x", [5], u64V 0), ("y", [6], u64V 0)] }

#guard twoHeaders.code.separateOutputs
#guard twoHeaders.code.siblingCopies
#guard twoHeaders.code.transfers

def checkHeaders (c : SiteCode) (w : RefFlow) (env : Env) (reverse : Bool) :
    Nat → Ledger → Machine SourcePt → List String
  | 0, _, _ => ["no header consumer"]
  | n + 1, L, m => Id.run do
    let sources := if reverse then (stepSources m).reverse else stepSources m
    let some (s, after) := sources.findSome? fun s => (stepAt c env m s).map (s, ·)
      | return ["stopped before the two header reads"]
    let next := L.stepIn c (fun _ => some w) m s after
    let go := checkHeaders c w env reverse n next after
    let some f := rowFrame? m s | return go
    if after.launches.length == m.launches.length || f.point.pos != [5] then return go
    let some site := c.siteAt f.point | return ["missing header consumer"]
    let here := L.atLaunch c.base.params c.base.source f
    let st := launchStore m f
    let check := fun (name : String) (i : Nat) => Id.run do
      let r := binderName name [i]
      let key := targetName [i + 2] r
      let root := Place.binding f.act r
      let slot := (Place.binding f.act (binderName "a" [0])).below (Layout.slotPath i)
      let e := here.now w.reads f.act r
      let some saved := here.headers f.act key | return [s!"missing {key}, target {reprStr e.target}"]
      let some qs := (c.outerReferences site).lookup r | return [s!"no targets for {r}"]
      if !here.saved f.act key || !e.usesHeader key || saved.values != [some i] ||
          saved.target.formed != some [i + 2, 0, 0] || e.whole.map (·.offsets) != some [.lit i] ||
          !refValid m.trace root.root || !st.placeExists slot || st.get? root != some (.ref slot) ||
          qs.any (·.isNone) || !qs.any (fun q => q.any fun q => some q.toTargetPlace == e.target.place &&
            formedTargets here st f.act q == some [slot]) then
        return [s!"wrong {key}, saved {reprStr saved.values}, target {reprStr e.target}, choices {reprStr (qs.map fun q => q.map (·.toTargetPlace))}"]
      return []
    return check "r" 1 ++ check "q" 2

#eval show IO Unit from do
  let p := twoHeaders
  let c := p.code
  let some w := flowOf c.base.params p.source p.source.entryPt | throw <| IO.userError "no header flow"
  let problems := wrong p ++ (schedules false).flatMap fun env =>
    [true, false].flatMap fun reverse =>
      (checkHeaders c w env reverse fuel {} (Machine.start c)).map fun msg =>
        s!"{p.name}, overlap {env.overlap [] 0}, reverse {reverse}: {msg}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end OuterReferencesRunTesting
