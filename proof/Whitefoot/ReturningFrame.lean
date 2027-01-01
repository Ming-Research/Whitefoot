module

public import Whitefoot.FrameRetirement
public import Whitefoot.ConcurrencyProof.StrandSteps

/-! # A ready return cannot step and keep the invocation alive -/

@[expose] public section


namespace Kernel.FrameSlot

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n start : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {below : List (Frame P)}

/-- The restriction on the row concerns only successful controls.
It requires neither that the row succeed nor that its strand be scheduled. -/
structure Returning (c : C) (s : StrandId) (st : Strand P) (f : Frame P)
    (below : List (Frame P)) : Prop where
  empty : st.pending = []
  mode : st.mode = .run
  stack : st.frames = f :: below
  inner : s ≠ [] ∨ below ≠ []
  returns : ∀ store out events ctl,
    execRow st.reach (Code.rowAt c f.point f.act) store [] = .ok out events ctl →
    ∃ results, ctl = .ret results

theorem Returning.other {src : StepSource} (atRow : Returning c s st f below)
    (look : m.strand? s = some st) (step : stepAt c env m src = some n)
    (survives : (FrameSlot.mk s below.length f.act).live n = true) :
    src ≠ .strand s ∧ src ≠ .host s := by
  constructor
  · rintro rfl
    change stepBy c env m s = some n at step
    obtain ⟨_, _, _, _, _, ran, _⟩ :=
      ReplaySteps.rowNext step look atRow.empty atRow.mode atRow.stack
    obtain ⟨_, eq⟩ := atRow.returns _ _ _ _ ran
    rw [eq] at ran
    obtain ⟨next, found, frames⟩ := pop step look atRow.empty atRow.mode atRow.stack ran atRow.inner
    simp [live, frame?, found, List.getElem?_eq_none (show next.frames.reverse.length ≤ below.length by
      rw [List.length_reverse, frames.length])] at survives
  · rintro rfl
    simp [stepAt, produceStep, look, atRow.mode] at step

theorem Returning.stays {prior : List (Machine P)} (atRow : Returning c s st f below)
    (initial : FrameStep.Inv m) (found : m.strand? s = some st) :
    ∀ {last : Machine P} {tail : List (Machine P)},
      ExecutionFrom c env start (last :: tail) →
      (FrameSlot.mk s below.length f.act).Through (m :: prior) (last :: tail) →
      last.strand? s = some st
  | last, [], _, path => by
    have eq := path.ordered.eq_of_length (by
      have le := path.ordered.length_le
      simp only [List.length_cons, List.length_nil] at le ⊢
      omega)
    cases eq
    exact found
  | last, prev :: tail, history, path => by
    rcases List.suffix_cons_iff.mp path.ordered with eq | shorter
    · cases eq
      exact found
    rw [ExecutionFrom] at history
    obtain ⟨⟨src, step⟩, earlier⟩ := history
    have sub := path.restrict (List.suffix_refl _) shorter (List.suffix_cons _ _)
    have look := Returning.stays atRow initial found earlier sub
    have liveAt := path.present last _ path.ordered (List.suffix_refl _)
    obtain ⟨other, away⟩ := atRow.other look step liveAt
    have inv := FrameStep.inv_reaches (interval earlier shorter).2 initial
    have rel := FrameStep.stepAt_rel inv step
    cases src with
    | strand y =>
      exact StrandSteps.restKeeps rel look
        (fun eq => other (congrArg StepSource.strand eq.symm))
    | host y =>
      exact StrandSteps.restKeeps rel look
        (fun eq => away (congrArg StepSource.host eq.symm))
    | terminate =>
      obtain ⟨_, _, _, same, _⟩ := stepAt_terminate step
      rw [Machine.strand?, same]
      exact look

/-- Identify the source of any one edge inside this occurrence. The
machine before it must still hold the entire original strand record. -/
theorem Returning.intervening {prior later : List (Machine P)} {last : Machine P}
    (atRow : Returning c s st f below) (initial : FrameStep.Inv m)
    (found : m.strand? s = some st) (history : ExecutionFrom c env start (last :: later))
    (path : (FrameSlot.mk s below.length f.act).Through (m :: prior) (last :: later))
    {a b : Machine P} {earlier : List (Machine P)} {src : StepSource}
    (left : (m :: prior) <:+ (a :: earlier))
    (right : (b :: a :: earlier) <:+ (last :: later))
    (step : stepAt c env a src = some b) :
    a.strand? s = some st ∧ src ≠ .strand s ∧ src ≠ .host s := by
  have sub := (List.suffix_cons b (a :: earlier)).trans right
  have earlierRun := (interval history sub).1
  have look := atRow.stays initial found earlierRun (path.restrict (List.suffix_refl _) left sub)
  have still := path.present b _ (left.trans (List.suffix_cons b _)) right
  exact ⟨look, atRow.other look step still⟩

end Kernel.FrameSlot
