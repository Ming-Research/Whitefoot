import Fixtures.InOrderRuns
import Whitefoot.FirstCaseBodies
import Whitefoot.FirstCaseProof.Fixed
import Whitefoot.FirstCaseRealizes
import Whitefoot.OverlapCase
import Whitefoot.WalkTests

/-!
# The generated code of the first parallel case realizes its program

The rows the construct table gives
`tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf` (item
#1890). Its two calls of `store` form a site of [PAR-1]. `bodies` are the
functions as chapter 7 judges them and `nodeOf` the node of each point: the
statement of a member's call, and the state a member's end hands on. The code
meets the relation and every premise about runs of `OwnershipStepsProgress`,
whether the environment takes the site (`taken`) or not (`inOrder`). Where it
takes the site, the tests reach the machine of the launch and none after it
(#2118).

The rows release each binding of the case, unlike those of
`overlapCaseParams`: the relation compares the releases of an edge with those
STOR-3 gives.
-/

namespace Probe.ParallelCaseRealizes

open Kernel Kernel.FirstCaseBody Probe.InOrderRuns

/-! ## The code -/

/-- The bindings live on an edge that leaves their scope. -/
def live : List ((String × String) × String) :=
  [(("main", binderName "left" [0]), "u64"), (("main", binderName "right" [1]), "u64"),
   (("main", binderName "sum" [4]), "u64"), (("store", "value"), "u64")]

def params : RowParams := { firstCaseParams with release := releasesOf live }

def code : SiteCode := ⟨{ source := overlapCaseSource, params }, overlapCaseSites⟩

/-! ## The program chapter 7 judges -/

def left : String := binderName "left" [0]
def right : String := binderName "right" [1]
def sum : String := binderName "sum" [4]

/-- `store(slot: &x, value: n)`. -/
def stores (x : String) (n : Int) : Ev String := .call 1 [.ref (whole x), .own (.lit (u64 n))] [whole x] [] false

/-- A return of `main` in the block at `pos`: its status is kept, the scopes end
and the status is returned. -/
def leaves (pos : SPos) (code : Int) (last : Nat) : List (Node String) :=
  [{ evs := [.init (hiddenName "ret0" pos) (literal (exitStatusValue code)), scopes [sum, right, left]], succ := [last] },
   { evs := [.ret [copied (hiddenName "ret0" pos)] none] }]

/-- `main`: 0 and 1 are the two bindings, 2 launches the group, 3 and 4 are its
members, 5 adds, 6 is the condition, and each branch keeps and returns a
status. -/
def main : Body String where
  locals := [(left, "u64", .own), (right, "u64", .own), (sum, "u64", .own),
    (hiddenName "ret0" [5, 0, 0], "std::process::ExitStatus", .own),
    (hiddenName "ret0" [6], "std::process::ExitStatus", .own)]
  results := ["std::process::ExitStatus"]
  nodes := [
    { evs := [.init left (literal (u64 0))], succ := [1] },
    { evs := [.init right (literal (u64 0))], succ := [2] },
    { evs := [], succ := [3] },
    { evs := [stores left 3], succ := [4] },
    { evs := [stores right 5], succ := [5] },
    { evs := [.init sum (.op "u64" [.use (whole left) .bare, .use (whole right) .bare])], succ := [6] },
    { evs := [.branch (whole sum)], succ := [7, 9] }] ++ leaves [5, 0, 0] 0 8 ++ leaves [6] 1 10

/-- `store`: 0 writes through the reference, 1 keeps the result and ends the
parameters, and 2 returns it. -/
def store : Body String where
  params := [("slot", "u64", .ref), ("value", "u64", .own)]
  locals := [(hiddenName "ret0" [1], "unit", .own)]
  row := [⟨.writes, ⟨"slot", []⟩⟩]
  results := ["unit"]
  nodes := [
    { evs := [.assign (through "slot") (copied "value"), scopes []], succ := [1] },
    { evs := [.init (hiddenName "ret0" [1]) (literal .unit), scopes ["value", "slot"]], succ := [2] },
    { evs := [.ret [copied (hiddenName "ret0" [1])] none] }]

def bodies : OwnProgram String := [main, store]

/-- A point of `main` read in the activation that launched the group. -/
def member (pos : SPos) (phase : Nat) : SourcePt := { fn := "main", pos, phase, caller := some (.call ([], 0)) }

/-- A member's point, read in the entry's first activation. The activation that
launched a group does not change the statement a member is. -/
def key (pt : SourcePt) : SourcePt :=
  match pt.callAct? with
  | some _ => { pt with caller := some (.call ([], 0)) }
  | none => pt

/-- The node of each point. A member's call is at its statement's. -/
def nodes : List (SourcePt × (Nat × Nat)) :=
  let m := fun (pos : SPos) (phase : Nat) => ({ fn := "main", pos, phase } : SourcePt)
  let s := fun (pos : SPos) (phase : Nat) => ({ fn := "store", pos, phase } : SourcePt)
  [(m [0] 0, (0, 0)), (m [1] 0, (0, 1)), (m [2] 0, (0, 2)), (member [2] 0, (0, 3)), (member [3] 0, (0, 4)),
   (m [4] 0, (0, 5)), (m [5] 0, (0, 6)), (m [5, 0, 0] 0, (0, 7)), (m [5, 0, 0] 4, (0, 8)), (m [6] 0, (0, 9)),
   (m [6] 4, (0, 10)), (s [0] 0, (1, 0)), (s [1] 0, (1, 1)), (s [1] 4, (1, 2))]

/-- The node whose input state a member's end leaves. -/
def ends : List (SourcePt × (Nat × Nat)) := [(member [2] 3, (0, 4)), (member [3] 3, (0, 5))]

def nodeOf : NodeMap SourcePt String where
  node p := (nodes.find? (·.1 == key p)).map (·.2)
  memberEnd p := (ends.find? (·.1 == key p)).map (·.2)

/-- The analysis's states on entry to the nodes of each function. -/
def insList : List (List (Option (AState String))) :=
  [lit% (analyzeBody firstCaseCells (firstCaseNoFacts 0) main).pass.ins,
   lit% (analyzeBody firstCaseCells (firstCaseNoFacts 1) store).pass.ins]

def ins (fn : Nat) (_ : Body String) : List (Option (AState String)) := (insList[fn]?).getD []

theorem ins_eq : ∀ fn b, bodies[fn]? = some b →
    ins fn b = (analyzeBody firstCaseCells (firstCaseNoFacts fn) b).pass.ins := by
  have mains : ins 0 main = (analyzeBody firstCaseCells (firstCaseNoFacts 0) main).pass.ins := by decide +kernel
  have store_ : ins 1 store = (analyzeBody firstCaseCells (firstCaseNoFacts 1) store).pass.ins := by decide +kernel
  intro fn b h
  match fn with
  | 0 => cases h; exact mains
  | 1 => cases h; exact store_
  | n + 2 => simp [bodies] at h

/-- The case's run under an environment. -/
def run (env : Env) : Realized SiteCode SourcePt String :=
  ⟨code, env, firstCaseCells, firstCaseNoFacts, bodies, nodeOf, fun _ _ => firstCaseValues⟩

/-! ## The walks an exit carries -/

theorem params_walks (src : Source) : params.Walks src firstCaseWalk :=
  have h := firstCase_walks src
  { create := h.create, remaining := h.remaining, resultRelease := h.resultRelease, target := h.target,
    displaced := h.displaced, discarded := h.discarded, handleWalk := h.handleWalk
    release := by
      intro pt act gone e he
      obtain ⟨b, _, some_⟩ := List.mem_filterMap.mp he
      obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp some_
      have types : ∀ x ∈ live, x.2 ≠ "std::process::ExitStatus" := by decide
      exact firstCaseWalk_of (types x (List.mem_of_find?_eq_some found)) }

/-- Whether every location a node releases holds a `u64`. -/
def words (rels : List (Loc String × String)) : Bool := rels.all (·.2 == "u64")

theorem walks (env : Env) (st : Strand SourcePt) (f : Frame SourcePt) (s after : Store) (evs : List RowEvent)
    (ctl : Control SourcePt) (rel : List (Place × (Owned → List ObjId))) (fn j : Nat) (b : Body String)
    (node : Node String) (a : AState String)
    (ran : execRow st.reach (Code.rowAt code f.point f.act) s [] = .ok after evs ctl) (carries : ctl.exitReleases = some rel)
    (_ : nodeOf f.point = some (fn, j)) (_ : bodies[fn]? = some b) (_ : b.nodes[j]? = some node)
    (_ : (run env).stateAt fn j = some a)
    (known : words (nodeReleases (ctxAt firstCaseCells (firstCaseNoFacts fn) b j) a node.evs).1 = true)
    (same : rel.length = (nodeReleases (ctxAt firstCaseCells (firstCaseNoFacts fn) b j) a node.evs).1.length)
    (k : Nat) (q : Place) (w : Owned → List ObjId) (here : rel[k]? = some (q, w)) :
    ∃ l t, (nodeReleases (ctxAt firstCaseCells (firstCaseNoFacts fn) b j) a node.evs).1[k]? = some (l, t) ∧
      w = releaseWalk firstCaseCells t := by
  have fixed := own_execRow_finishes st.reach (siteRowsFixed code (params_walks _) f.point f.act) ran
  have walk : w = firstCaseWalk := by
    cases ctl <;> cases carries <;> exact fixed _ (List.mem_of_getElem? here)
  have lt := (List.getElem?_eq_some_iff.mp here).1
  rw [same] at lt
  obtain ⟨x, at_⟩ : ∃ x, (nodeReleases (ctxAt firstCaseCells (firstCaseNoFacts fn) b j) a node.evs).1[k]? = some x :=
    ⟨_, List.getElem?_eq_getElem lt⟩
  have type : x.2 = "u64" := eq_of_beq (List.all_eq_true.mp known x (List.mem_of_getElem? at_))
  exact ⟨x.1, x.2, at_, by rw [walk, type]; rfl⟩

/-! ## The case meets the relation -/

private theorem tests (env : Env)
    (tested : upTo code env (passes code env firstCaseCells bodies firstCaseNoFacts nodeOf firstCaseValues ins words) 60
      (Machine.start code) = true) : Tests (run env) firstCaseValues ins words 60 where
  frozen := FrozenEvidence.noTypes fun t => by
    change firstCaseCells.frozenType t = none
    simp only [TypeCells.frozenType, firstCaseCells]
    by_cases h : (t == "Shared<u64>") = true
    · simp [h]
    · by_cases k : (t == "Shared<u8>") = true <;> simp [h, k]
  valuation := rfl
  static := by change staticPremises firstCaseCells firstCaseNoFacts bodies = true; decide +kernel
  entry := by change nodeOf (Code.entry code) = some (0, 0); decide +kernel
  received := .empty rfl (fun _ => rfl)
    (by change bodies[0]?.all (·.params.isEmpty) = true; decide +kernel) (by change rowsOnRefParams bodies = true; decide +kernel)
  cells := firstCaseCells_lawful
  rebound := by change noReboundHolders firstCaseCells firstCaseNoFacts bodies = true; decide +kernel
  states := ins_eq
  tested := tested
  separate := fun _ _ _ _ => rfl
  answers := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ yes
    change false = true at yes
    cases yes
  walks := walks env
  constants := by
    change constantsHeld firstCaseCells bodies (Machine.start code : Machine SourcePt).store = true; decide +kernel
  named := by change programPlacesNamed firstCaseCells firstCaseNoFacts bodies = true; decide +kernel
  readOnly := by change readOnlyStatesKept firstCaseCells firstCaseNoFacts bodies = true; decide +kernel
  results := by change resultsReceived firstCaseCells bodies = true; decide +kernel
  inputs := by change releaseInputsFormed bodies = true; decide +kernel
  owners := by change programReleasesOwners firstCaseCells firstCaseNoFacts bodies = true; decide +kernel
  waits := ⟨fun _ => false, by change WaitsFormed _ bodies; decide +kernel⟩
  literals := by change literalsWithoutHandles bodies = true; decide +kernel

/-- Where the environment leaves the site, the whole execution meets the
relation and the premises, and no ownership stop occurs. -/
theorem inOrder : Tests (run {}) firstCaseValues ins words 60 := tests {} (by decide +kernel)

/-- Where it takes the site, the same holds up to the launch. -/
theorem taken : Tests (run overlapTaken) firstCaseValues ins words 60 := tests overlapTaken (by decide +kernel)

theorem both_realize : ∀ env, env = {} ∨ env = overlapTaken →
    RealizesProgram code env firstCaseCells firstCaseNoFacts bodies nodeOf (fun _ _ => firstCaseValues) ∧
      OwnershipStopsIn code env NoneTaken := by
  rintro env (rfl | rfl)
  · exact ⟨inOrder.realizes, inOrder.stops⟩
  · exact ⟨taken.realizes, taken.stops⟩

/-- The first choice runs both members in order, and the second takes the site:
the tests above reach the machine of the launch in both. -/
def launches (env : Env) (overlapped : Bool) : Bool :=
  !upTo code env (fun m => !(m.strand? []).any fun st => st.frames.head?.any fun f =>
      f.point == { fn := "main", pos := [2], phase := 0 } &&
        ((nextMachines code env m).any fun n => n.members.any (·.2.taken) == overlapped)) 60 (Machine.start code)

#guard launches {} false
#guard launches overlapTaken true

/-! ## Both member entries in source order

The calls borrow `left` and `right` directly. Neither borrow declares a
reference variable in the starter. After a taken launch the member entries
are outside the ownership prefix. -/

private def entryBindings (pos : SPos) (j : Nat) : Bool :=
  anyWithin code {} (fun m => (m.strand? []).any fun st =>
    match m.ended, st.pending, st.mode, st.frames with
    | none, [], .run, f :: _ =>
      key f.point == member pos 0 && nodeOf f.point == some (0, j) &&
        ((run {}).stateAt 0 j).any fun a =>
          a.live.contains left && a.live.contains right && (validNames a).isEmpty &&
          liveHeld a m.store f.readAct && !liveHeld a m.store f.act &&
          [left, right].all fun x =>
            (m.store.put (Place.binding f.readAct x) none).any fun missing =>
              !liveHeld a missing f.readAct
    | _, _, _, _ => false) 60 (Machine.start code)

#guard entryBindings [2] 3
#guard entryBindings [3] 4

/-! ## A changed point or body is refused -/

/-- Whether the machines up to a taken launch pass with the map `map`. -/
def passesWith (map : NodeMap SourcePt String) : Bool :=
  upTo code {} (fun m => realizedAt code firstCaseCells bodies firstCaseNoFacts map firstCaseValues ins m) 60 (Machine.start code)

#guard passesWith nodeOf
-- The first member's end describes the state after the second's statement.
#guard !passesWith { nodeOf with memberEnd := fun p => if p = member [2] 3 then some (0, 5) else nodeOf.memberEnd p }
-- The second member's call stands at the first one's statement.
#guard !passesWith { nodeOf with node := fun p => if p = member [3] 0 then some (0, 3) else nodeOf.node p }

end Probe.ParallelCaseRealizes
