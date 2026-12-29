import Whitefoot.SafetyProof.MemberEntry
import Fixtures.JoinHandlePositions
import Fixtures.WindowVectors

/-! # Two launches before an append (#2326)

These are executable machine rows, not source acceptance certificates.
The source obligations would include formation, typing, ownership and the
agreement of the declared effects and launch readings with these rows.
Here the window is represented by its content, with a conservative write
of the whole content. The only partial operation is checked against OP-10.
There are no host calls, input reads, accumulated cells or waits. The
schedule takes both permissions, with default inputs and no exhaustion.
-/

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

abbrev M := Machine Pt

def w := v ([], 0) "w"
def len := at' ([], 0) "w" 0
def x := v ([], 0) "x"
def emptyWindow := OwnFixture.storage 0 1 0 [none]
def tys := [WindowVectors.slotsTy, WindowVectors.elemTy]
def item := WindowVectors.e 7

def appendRow (a : ActId) : Row Pt :=
  .read (v a "r") fun r =>
    match r with
    | .ref p _ => .read p fun h =>
      match h with
      | .owned old =>
        match winPlaceBack.eval Layouts.machine tys [old, item] with
        | some out =>
          match out.windows with
          | [new] => .write p (.owned new) (.finish (.goto (1, 1)))
          | _ => .outside "expected one updated window"
        | none => .outside "place_back outside its domain"
      | _ => .outside "expected window content"
    | _ => .outside "expected window reference"

def put (a : ActId) := writeThrough a (.owned (u8 9)) (3, 1)

def program (inner : Bool) : Script := ⟨[
  [fun a => .write (v a "w") (.owned emptyWindow)
      (.write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 1)))),
   fun a => .finish (.overlap
      [((1, 0), [("r", .ref (v a "w"))]),
       ((if inner then 2 else 3, 0), [("r", .ref (v a "x"))])] [] (0, 2)),
   fun _ => .finish (.ret [statusOwned 0])],
  [appendRow, fun _ => .finish (.ret [])],
  [fun a => .read (v a "r") fun r =>
     .finish (.overlap [((3, 0), [("r", r)]), ((4, 0), [])] [] (2, 1)),
   fun _ => .finish (.ret [])],
  [put, fun _ => .finish (.ret [])],
  [fun _ => .finish (.ret [])]]⟩

def b : StrandId := [1]
def child : StrandId := [1, 0]
def keyB : MemberKey := { origin := [], site := 0, index := 1, taken := true }
def keyC : MemberKey := { origin := b, site := 0, index := 0, taken := true }

def outerView (readsLength keep : Bool) : List (Member Path') :=
  [{ accesses := [wr ["w"]] },
   { accesses := (if keep then [wr ["x"]] else []) ++
      (if readsLength then [rd ["w", "len"]] else []) }]

def tables (outerX innerX : Bool) : SitesOf Path' where
  view o _ := if o.isEmpty then .run (outerView false outerX)
    else .run [{ accesses := if innerX then [wr ["x"]] else [] }, { accesses := [] }]
  place _ _ _ p := if p == ["x"] then some x else if p == ["w"] then some w else none

def sites := tables true true

/-- Supply the actual OP-10 check rather than a default proved answer. -/
def room := winPlaceBack.domain Layouts.machine tys [emptyWindow, item]
def judge : Judges Path' := pathJudges (unproved := fun _ => !room)

theorem permission :
    winPlaceBack.admits tys = some .unit ∧ room = true ∧
    judge.runPermits (outerView false true) = true ∧
    (sites.view b 0).permits judge = true ∧
    pairOk judge.separate (fun _ => none) (wr ["w"]) (rd ["w", "len"]) = false ∧
    judge.runPermits (outerView true true) = false := by
  decide +kernel

/-- A schedule abbreviation. Each use below proves the step succeeded. -/
def go (c : Script) (env : Env) (s : StrandId) (m : M) : M :=
  (stepBy c env m s).getD m

theorem go_ok {c : Script} {env : Env} {s : StrandId} {m : M}
    (h : (stepBy c env m s).isSome = true) : stepBy c env m s = some (go c env s m) := by
  unfold go
  cases e : stepBy c env m s with
  | none => rw [e] at h; cases h
  | some _ => rfl

def before (i : Bool) := go (program i) takeAll [] (Machine.start (program i))
def born (i : Bool) := go (program i) takeAll [] (before i)
def innerBirth := go (program true) takeAll b (born true)
def written (i : Bool) := if i then go (program true) takeAll child innerBirth
  else go (program false) takeAll b (born false)

theorem reached (i : Bool) : Reaches (program i) takeAll (Machine.start (program i)) (before i) :=
  .step _ (before i) _ (.strand []) (go_ok (by cases i <;> decide +kernel)) (.refl _)

theorem launch (i : Bool) : stepBy (program i) takeAll (before i) [] = some (born i) := by
  exact go_ok (by cases i <;> decide +kernel)

theorem birth (i : Bool) : MemberStart (program i) takeAll (born i) b keyB (born i) :=
  ⟨before i, [], reached i, launch i, .refl _, by cases i <;> decide +kernel,
    by cases i <;> decide +kernel, rfl⟩

theorem childBirth : MemberStart (program true) takeAll innerBirth child keyC innerBirth :=
  ⟨born true, b, (reached true).tail (s := .strand []) (launch true), go_ok (by decide +kernel), .refl _,
    by decide +kernel, by decide +kernel, rfl⟩

def ordered := go (program false) takeAll.inOrder []
def serialLaunch := ordered (ordered (Machine.start (program false)))
def afterA := ordered (ordered serialLaunch)

theorem orderedEntry :
    Reaches (program false) takeAll.inOrder (Machine.start (program false)) afterA ∧
    afterA.originOf [] = b ∧ afterA.store.get? len = some (.owned (OwnFixture.u 1)) ∧
    afterA.store.get? w = some (.owned (OwnFixture.storage 1 1 0 [some item])) := by
  refine ⟨?_, by decide +kernel⟩
  exact .step _ (ordered (Machine.start (program false))) _ (.strand []) (go_ok (by decide +kernel))
    (.step _ serialLaunch _ (.strand []) (go_ok (by decide +kernel))
      (.step _ (ordered serialLaunch) _ (.strand []) (go_ok (by decide +kernel))
        (.step _ afterA _ (.strand []) (go_ok (by decide +kernel)) (.refl _))))

def writeX : Access := { kind := .write, place := x }

def Wrote (m : M) (s o : StrandId) : Prop :=
  m.store.get? x = some (.owned (u8 9)) ∧
  m.trace.toList.getLast? = some { strand := s, origin := o, kind := .access writeX }

def aloneWrite (i : Bool) := if i then go (program true) takeAll.solo child innerBirth
  else go (program false) takeAll.solo b (born false)

theorem wroteEarly : Wrote (written false) b b ∧ Wrote (aloneWrite false) b b := by
  unfold Wrote
  decide +kernel

/-- Actual and solo steps agree on the event and destination. The first
member is still at its first row when the second writes. -/
theorem early :
    (born false).store.get? len = some (.owned (OwnFixture.u 0)) ∧
    (born false).store.get? x = some (.owned (u8 0)) ∧
    stepBy (program false) takeAll (born false) b = some (written false) ∧
    stepBy (program false) takeAll.solo (born false) b = some (aloneWrite false) ∧
    StepsAlone (program false) takeAll.solo b (fun _ => True) (born false) (aloneWrite false) ∧
    (Wrote (written false) b b ∧ Wrote (aloneWrite false) b b) ∧
    ((written false).strand? [0]).map (·.completed) = some false ∧
    (written false).store.get? len = some (.owned (OwnFixture.u 0)) :=
  ⟨by decide +kernel, by decide +kernel, go_ok (by decide +kernel), go_ok (by decide +kernel),
    .step _ (aloneWrite false) _ trivial (go_ok (by decide +kernel)) (.refl _),
    wroteEarly, by decide +kernel⟩

def parent := go (program true) takeAll.solo b
def orderedInner := parent (born true)
def parentWrite := parent orderedInner
def resumed := parent (parent parentWrite)

theorem nestedWrite :
    stepBy (program true) takeAll (born true) b = some innerBirth ∧
    stepBy (program true) takeAll innerBirth child = some (written true) ∧
    stepBy (program true) takeAll.solo innerBirth child = some (aloneWrite true) ∧
    StepsAlone (program true) takeAll.solo child (fun _ => True) innerBirth (aloneWrite true) ∧
    (Wrote (written true) child child ∧ Wrote (aloneWrite true) child child ∧ Wrote parentWrite b child) ∧
    (child, { keyC with taken := false }) ∈ orderedInner.members ∧
    StepsAlone (program true) takeAll.solo b (fun _ => True) (born true) resumed ∧
    resumed.originOf b = b ∧ resumed.store.get? x = some (.owned (u8 9)) :=
  ⟨go_ok (by decide +kernel), go_ok (by decide +kernel), go_ok (by decide +kernel),
    .step _ (aloneWrite true) _ trivial (go_ok (by decide +kernel)) (.refl _),
    by unfold Wrote; decide +kernel, by decide +kernel,
    .step _ orderedInner _ trivial (go_ok (by decide +kernel))
      (.step _ parentWrite _ trivial (go_ok (by decide +kernel))
        (.step _ (parent parentWrite) _ trivial (go_ok (by decide +kernel))
          (.step _ resumed _ trivial (go_ok (by decide +kernel)) (.refl _)))),
    by decide +kernel⟩

/-- The same event needs both entries. Removing either keeps the place
reading and the trace fixed. -/
theorem twoViews :
    EnclosingCover sites.view sites.denotes (written true) child writeX ∧
    ¬ EnclosingCover (tables false true).view sites.denotes (written true) child writeX ∧
    ¬ EnclosingCover (tables true false).view sites.denotes (written true) child writeX := by
  constructor
  · let n := written true
    let i := n.trace.size - 1
    let e : Event := { strand := child, origin := child, kind := .access writeX }
    have cov : coveredInB sites (written true) = true := by decide +kernel
    have he : n.trace[i]? = some e := by unfold i n e; decide +kernel
    intro z k mem yes pre
    exact coveredIn_of_coveredInB cov i e writeX z k he rfl (by unfold i n; decide +kernel) mem yes pre
  constructor
  · intro h
    have bad := h b keyB (by decide +kernel) rfl ⟨[0], rfl⟩
    rcases bad with own | ⟨_, ext⟩
    · exact Bool.noConfusion (show false = true from own)
    · change ∃ u ∈ ([] : List (FootAccess Path')), _ at ext
      obtain ⟨u, hu, _⟩ := ext
      exact List.not_mem_nil hu
  · intro h
    have bad := h child keyC (by decide +kernel) rfl ⟨[], rfl⟩
    rcases bad with own | ⟨_, ext⟩
    · exact Bool.noConfusion (show false = true from own)
    · change ∃ u ∈ ([] : List (FootAccess Path')), _ at ext
      obtain ⟨u, hu, _⟩ := ext
      exact List.not_mem_nil hu

/-! The examples discharge local facts by evaluating one machine at a
time. The finite certificates below are specific to these terminating
scripts. No bound or termination assumption occurs in MemberEntry.along. -/

def node (c : Script) (S : SitesOf Path') (y : StrandId) (m : M) : Bool :=
  !stuckB c takeAll.solo m y && copyNamesAt c m && coveredInB S m && readsNoInput c m &&
    ((m.strand? y).all fun st => soloLocations c takeAll.solo m st) &&
    handlesCountedAt m && resourcesAt m

structure Local (c : Script) (S : SitesOf Path') (y : StrandId) (m : M) : Prop where
  atMember : MemberEntry.At c takeAll S.view S.denotes y m
  live : StoredHandlesLive m
  counted : HandlesCountedIn m
  resources : ∀ st ∈ m.strands, MemberResources m st

theorem local_of_node {c : Script} {S : SitesOf Path'} {y : StrandId} {m : M}
    (h : node c S y m = true) : Local c S y m := by
  simp only [node, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨stuck, names⟩, cov⟩, input⟩, loc⟩, counts⟩, res⟩ := h
  have live : storedHandlesLiveB m = true ∧ m.strands.all (pendingOwnedB m) = true := by
    simpa only [resourcesAt, Bool.and_eq_true] using res
  refine ⟨⟨not_stuck_of_stuckB stuck, ?_, copyNamesApart_of_copyNamesAt names y, ?_⟩,
    storedHandlesLive_of_storedHandlesLiveB live.1, handlesCounted_of_handlesCountedAt counts,
    fun _ mem => resources_of res mem⟩
  · cases hs : m.strand? y with
    | none =>
      intro st f fs store evs ctl hst
      rw [hs] at hst
      cases hst
    | some st =>
      have hid := id_of_strand? hs
      rw [hs] at loc
      have hloc : soloLocations c takeAll.solo m st = true := by simpa [Option.all] using loc
      have hin := List.all_eq_true.mp input st (mem_of_strand? hs)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hin
      have row := soloRow_of_soloLocations (env := takeAll) hloc
        (copyNamesApart_of_copyNamesAt names st.id) (hid.symm ▸ hs) hin.2
      rw [hid] at row
      exact row
  · intro i e a hi pre kind rel z k mem yes parentOf
    exact coveredIn_of_coveredInB cov i e a z k hi kind rel mem yes (prefix_trans parentOf pre)

def Checked (c : Script) (S : SitesOf Path') (y : StrandId) (m : M) : Prop :=
  ∃ fuel, soloWalk c takeAll.solo y (node c S y) fuel m = true

theorem checkedStep {c : Script} {S : SitesOf Path'} {y : StrandId} {m n : M}
    (h : Checked c S y m) (step : stepBy c takeAll.solo m y = some n) :
    Checked c S y n := by
  obtain ⟨_ | fuel, h⟩ := h
  · cases h
  simp only [soloWalk, Bool.and_eq_true, step] at h
  exact ⟨fuel, h.2⟩

theorem everyPrefix {c : Script} {S : SitesOf Path'} {y : StrandId} {k : MemberKey}
    {start last : M} (birthAt : MemberStart c takeAll last y k start)
    (initial : Checked c S y start) :
    ¬ NoneTaken start ∧ ∀ n, StepsAlone c takeAll.solo y (fun _ => True) start n →
      Local c S y n := by
  refine ⟨MemberEntry.taken birthAt, ?_⟩
  intro n path
  obtain ⟨_ | fuel, h⟩ := MemberEntry.along (I := Checked c S y) path checkedStep initial
  · cases h
  simp only [soloWalk, Bool.and_eq_true] at h
  exact local_of_node h.1

theorem outerPrefixes (i : Bool) :
    ¬ NoneTaken (born i) ∧ ∀ n,
      StepsAlone (program i) takeAll.solo b (fun _ => True) (born i) n →
      Local (program i) sites b n := by
  apply everyPrefix (birth i)
  exact ⟨6, by cases i <;> decide +kernel⟩

theorem innerPrefixes :
    ¬ NoneTaken innerBirth ∧ ∀ n,
      StepsAlone (program true) takeAll.solo child (fun _ => True) innerBirth n →
      Local (program true) sites child n :=
  everyPrefix childBirth ⟨3, by decide +kernel⟩

/-- At the inner launch only the starter has run since its own birth,
and only to launch its children. Its incoming facts do not depend on a
child's run. The actual launch binds the same external x in the child. -/
theorem parentEvidence :
    Local (program true) sites b (born true) ∧
    ¬ Race (born true).trace ∧ (born true).taken < innerBirth.taken ∧
    (born true).store.get? (v (b, 0) "r") = some (.ref x) ∧
    innerBirth.store.get? (v (child, 0) "r") = some (.ref x) ∧
    (∀ st ∈ innerBirth.strands, MemberResources innerBirth st) ∧
    (∀ st ∈ (written true).strands, MemberResources (written true) st) :=
  ⟨(outerPrefixes true).2 _ (.refl _), by unfold Race; decide +kernel,
    StrandSteps.taken_lt (src := .strand b) ((reached true).tail (s := .strand []) (launch true))
      nestedWrite.1, by decide +kernel, by decide +kernel, (innerPrefixes.2 _ (.refl _)).resources,
    fun _ mem => resources_of (by decide +kernel) mem⟩

/-- Exercise the same induction with two handles at birth. The child's
solo cleanup leaves one handle, as its sibling has taken no step. -/
theorem frozen :
    ((mach innerS).obj? ([], 0)).map (·.handles) = some 2 ∧
    (childEnd.obj? ([], 0)).map (·.handles) = some 1 ∧
    Local prog views childId (mach innerS) ∧ Local prog views childId childEnd := by
  have h := everyPrefix (S := views) child_birth ⟨12, by decide +kernel⟩
  exact ⟨by decide +kernel, by decide +kernel, h.2 _ (.refl _), h.2 _ child_alone⟩

end Probe.MemberEntryCase
