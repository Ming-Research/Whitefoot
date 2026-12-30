import Whitefoot.OwnProofs.MemberConclusions
import Whitefoot.OwnProofs.SharedStateTrail
import Whitefoot.OwnProofs.OpenStateRow

/-! # Shared state at each ordered endpoint -/

namespace Kernel
namespace CountedRuns

open Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

omit [DecidableEq Ty] in
private theorem grows {u v : Machine P} (path : R.Passes u v)
    (reach : R.At u) : u.taken ≤ v.taken := by
  induction path with
  | refl => exact Nat.le_refl _
  | step a b d src first _ ih =>
    exact Nat.le_trans (Nat.le_of_lt (reach.taken_lt first)) (ih (reach.tail first))

/-- A pending receiver supplies a positive node lookup on the projected
stack, even when its original frame is at the end of a member. -/
def ReceiversAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  m.ended = none → ∃ H, ∀ y ∈ m.strands, HandleTypes.Delivers R H y

private theorem arrivalFacts (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (quiet : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog)
    (rows : R.RowsKeepHandleTypes) (plain : literalsWithoutHandles R.prog = true) :
    ∀ (n : Nat) (m : Machine P), R.At m → m.taken < n →
      R.Arrival m ∧ R.facts m ∧ ReceiversAt R m := by
  intro n
  induction n with
  | zero => exact fun _ _ below => absurd below (Nat.not_lt_zero _)
  | succ n ih =>
    intro m reach below
    have bare : R.ReachedWith (fun _ => True) m := .of_all
      (real.mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)) reach constants fun _ _ _ => trivial
    have passed : ∀ (u v : Machine P) (src : StepSource), R.At u → R.Goes u src v → R.Passes v m →
        u.taken < n ∧ R.Reached u := fun u v src start step rest =>
      have less : u.taken < n := Nat.lt_of_lt_of_le (before_taken ⟨start, v, src, step, rest⟩) (Nat.le_of_lt_succ below)
      ⟨less, SeqRun.ReachedWith.of_all
        (real.mono (fun _ _ => trivial) (fun _ _ _ _ => trivial)) start constants fun w first path =>
        ⟨(ih w first (Nat.lt_of_le_of_lt (grows path first) less)).2.1, holds w⟩⟩
    have past : CountSteps.EvidenceBefore R m := fun u v src start step rest =>
      have here := (passed u v src start step rest).2
      ⟨here, allAgree_of_agreeing returnAgrees R u here, keeps u, exits u, quiet u, starts u⟩
    have types : R.Before R.RowsKeepHandleTypesAt m := fun u _ _ _ _ _ => rows u
    have entry := SeqRun.EntryChecks.of_realizes real reach.start trivial
    have arrival : R.Arrival m := by
      rcases reach.last with rfl | ⟨u, src, before, last⟩
      · exact .initial entry (CountRows.cells_lawful bare) reach
      · have less := (passed u m src before last (.refl _)).1
        exact (ih u before less).1.step past (SeqRun.ReachedOver.arrived bare)
          (capturesKept_of_realizes real trivial) bare.entryNodes last
    obtain ⟨H, trail⟩ := HandleTypes.Trail.of_reaches reach
    have arrived := SeqRun.ReachedOver.arrived bare
    have whole := WholeSharedStates.along entry plain trail arrived past types
    have count := CountSteps.trailed plain trail arrived past types
    have states : R.StatesFitAt m :=
      ⟨fun live _ => whole.guardFit arrival arrived ((count live).typed H rfl),
       OpenStateRow.openFit arrival plain past types (rows m) bare waiting (holds m),
       fun live _ => whole.closeFit reach (count live)⟩
    exact ⟨arrival, arrival.facts plain past types (rows m) bare waiting states,
      fun live => ⟨H, ((count live).typed H rfl).delivers⟩⟩

/-- State contents and receiver declarations before projection back to the
original machine. Neither is required of the current machine. -/
theorem states (real : R.realizes)
    (holds : R.provesHolds)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : R.RowsKeepHandles) (quiet : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (waiting : ∃ waits, WaitsFormed waits R.prog)
    (rows : R.RowsKeepHandleTypes) (plain : literalsWithoutHandles R.prog = true) :
    (m : Machine P) (reach : R.At m) : R.StatesFitAt m ∧ ReceiversAt R m :=
  have h := arrivalFacts real holds constants keeps quiet exits starts waiting rows plain _ m reach (Nat.lt_succ_self _)
  ⟨h.2.1.contents.toStatesFitAt, h.2.2⟩

end CountedRuns
end Kernel

namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {sizes : Extra}
  {last m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat}

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "S" => inOrder R sizes last

variable {u : Machine P}

omit [DecidableEq Ty] in
/-- A lookup at the projected head also identifies the original state node,
including the continuation represented at a member end. -/
theorem receiver_node (stood : Stood R.nodeOf R.prog u) {st : Strand P} (mem : st ∈ u.strands)
    {f : Frame P} {rest : List (Frame P)} (frames : st.frames = f :: rest)
    {g : Frame (Point P)} {gs : List (Frame (Point P))} (shape : stack R.nodeOf (f :: rest) = g :: gs)
    {p : Nat × Nat} (point : nodes R.nodeOf g.point = some p) :
    R.nodeOf.stateNode f.point = some p := by
  have stand := (stood st mem).1
  have heads := standing_speakers R.code stand
  rw [frames, shape] at heads
  have orig : original g = f := by
    have first : (speakers (f :: rest)).head? = some f := by
      change (match speakers rest with
        | [] => [f]
        | g :: rest => if f.act != f.readAct && f.readAct == g.readAct then f :: rest else f :: g :: rest).head? = _
      split
      · rfl
      · split <;> rfl
    rw [heads] at first
    exact Option.some.inj first
  have real := (standing_original R.code stand g (by rw [frames, shape]; exact List.mem_cons_self)).2 p point
  rw [orig] at real
  exact real

/-- In the reverse direction a receiver needs its actual projected node.
The projected fit alone would also accept an absent node. -/
theorem Ordered.original_states (h : Ordered R sizes last)
    (fit : (S).StatesFitAt (view last)) (receivers : CountedRuns.ReceiversAt (S) (view last)) :
    StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf last where
  guardFit live y mem := by
    have there : mapped y ∈ (view last).strands := List.mem_map.mpr ⟨y, mem, rfl⟩
    exact (guard_view (R := R) (sizes := sizes) (h.stood h.passed_last) mem).symm.trans
      (fit.guardFit live (Ordered.calm_view last) _ there)
  openFit s y f fn j running at_ := by
    obtain ⟨rest, frames⟩ := running.2.2.2.2.2
    obtain ⟨g, gs, runs, k⟩ := h.view_faces h.passed_last running frames
      (h.speaks_at h.passed_last running frames (by rw [at_]; simp))
    exact (k.stateFit (last := last) _).symm.trans (fit.openFit s _ g fn j runs (k.node.trans at_))
  closeFit live y mem := by
    have there : mapped y ∈ (view last).strands := List.mem_map.mpr ⟨y, mem, rfl⟩
    have given := fit.closeFit live (Ordered.calm_view last) _ there
    obtain ⟨H, typed⟩ := receivers live
    change deliveredStateFit R.tc R.prog (nodes R.nodeOf) (view last) (mapped y) = true at given
    unfold deliveredStateFit at given ⊢
    rw [show (mapped y).pending = y.pending from rfl, show (mapped y).frames = stack R.nodeOf y.frames from rfl] at given
    split
    · rename_i o a x more f rest due frames
      have first : Pending.endOfLife o (some ⟨.binding a x, []⟩) ∈ (mapped y).pending := by
        change _ ∈ y.pending
        rw [due]
        exact List.mem_cons_self
      obtain ⟨g, gs, _, fn, j, _, _, _, shape, _, point, _⟩ := typed _ there _ _ first
      change stack R.nodeOf y.frames = g :: gs at shape
      change nodes R.nodeOf g.point = some (fn, j) at point
      rw [frames] at shape
      have real := receiver_node (R := R) (h.stood h.passed_last) mem frames shape point
      rw [due, frames, shape] at given
      dsimp only at given ⊢
      rw [real]
      rw [point] at given
      exact given
    · rfl

/-- The shared states fit on every ordered execution, including executions
that enter and finish members in order. -/
theorem stateContentsFit_of_realizes
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    StateContentsFit R := by
  rintro m ⟨reach, limit⟩
  obtain ⟨sizes, path⟩ := timedPath (.refl _) reach
  have h : Ordered R sizes m :=
    ordered_of_read path limit (relation_parts real).1 fun u _ => (relation_parts real).2.1 u trivial
  have localReal := real.mono (on' := UpTo R.code R.env m) (over' := Crossed R.code R.env m)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  have states := CountedRuns.states (R := inOrder R sizes m)
    (h.realizes localReal (h.captures (relation_parts localReal).2.2))
    (h.answers fun u _ => holds u) constants (h.keepsHandles keeps) (h.quietHosts bare)
    (h.exits exits) (h.starts starts) waiting (h.keepsHandleTypes rows) plain _ h.here
  exact h.original_states states.1 states.2

#print axioms stateContentsFit_of_realizes

end Kernel.InOrder
