module

public import Whitefoot.OwnProofs.ConsumeKeeps
public import Whitefoot.OwnProofs.ExitHistory
public import Whitefoot.OwnProofs.OwedNoStore
public import Whitefoot.OwnProofs.OwedRelease

/-!
# Part L4, block E (#1634): a pending release of a binding keeps the frames in agreement

`OwedStepAgrees` (`OwnProofs/StepObligations.lean`) asks that every step a strand
owes after a close, a scope exit or a self-tail transfer keeps the frame invariant.
`PendingHeadOrigin` says what the head of a nonempty queue can be: the release
of an object's root, the end of an object's life, of a binding of the running frame, of a binding of an
activation a transfer replaced, or of the result a context with no frame left
discards, or the retirement of an activation. This file takes the releases of a
binding, of the running frame (`owedRunningStepAgrees`) or of a replaced
activation (`owedReplacedStepAgrees`), and proves both from the consumed-root
lemma of `OwnProofs/ConsumeKeeps.lean`. The release of an object's root, the end of an object's life, of a
discarded result and the steps that change no store are other statements.

`ConsumeKeeps.allAgree_release` judges every frame under the
valuation of the machine before the step. `allAgree_of_valuedAt_kept` (#1632)
carries it to the machine after, as the step keeps every strand's frames
(`release_keeps_frames`, #1633).

The consumed-root lemma needs the consumed root to hold no reference
(`ConsumeKeeps.NoRef`). A release of a part of a binding succeeds only where the
binding holds an owned value, so it follows (`noRef_of_part`). A release of a
whole binding is defined for a reference too (`release` in `Objects.lean`), and
`ExitFacts.bindingRelease` constrains the valid holders and the places
references select, not the value the binding holds. That the binding a scope
exit or a transfer queued for release holds none are the statements
`WholeBindingReleaseHoldsNoRef` and `ReplacedReleaseHoldsNoRef`, proved in
`OwnProofs/ReferenceNames.lean` (#1630).
-/

@[expose] public section


namespace Kernel
namespace OwedBinding

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A part of a root can be put only where the root holds an owned value. -/
theorem root_owned_of_put {s t : Store} {p : Place} (h : s.put p none = some t) (hne : p.path ≠ []) :
    ∃ o, s.root? p.root = some (.owned o) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => exact absurd rfl hne
  | cons i rest =>
    cases hroot : s.root? r with
    | none => simp [Store.put, hroot] at h
    | some held =>
      cases held with
      | owned v => exact ⟨v, rfl⟩
      | ref q => simp [Store.put, hroot] at h
      | range b es => simp [Store.put, hroot] at h

/-- The release of a part of a binding, which the machine does, finds an owned
value at the root: it holds no reference. -/
theorem noRef_of_part {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = Pending.release p walk :: tail)
    (hne : p.path ≠ []) : ConsumeKeeps.NoRef p.root m.store := by
  obtain ⟨_, _, hst, hstep, _⟩ := hfrom
  obtain ⟨_, _, _, hrelease, _⟩ := ConsumeKeeps.release_step_shape hstep hst hp
  obtain ⟨_, hput, _, _⟩ := ConsumeKeeps.release_shape hrelease
  obtain ⟨o, ho⟩ := root_owned_of_put hput hne
  intro v hv
  rw [ho] at hv
  cases hv
  rfl

end OwedBinding

/-- Block E (#1634): a binding the running frame owes a release of, whole, holds
no reference. The release of a whole binding is defined for a reference too, and
`ExitFacts.bindingRelease` says nothing of the value the binding holds. A release
of a part needs no such statement (`OwedBinding.noRef_of_part`). -/
def WholeBindingReleaseHoldsNoRef : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (p : Place) (walk : Owned → List ObjId)
    (tail : List Pending),
    R.Reached m → m.ended = none → m.strand? s = some st → st.pending = Pending.release p walk :: tail →
    st.frames = f :: callers → ExitFacts.bindingRelease R m.store f p tail → p.path = [] →
    ConsumeKeeps.NoRef p.root m.store

/-- A binding of a replaced activation a strand owes a release of holds no
reference [FN-10]. -/
def ReplacedReleaseHoldsNoRef : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (p : Place) (walk : Owned → List ObjId) (tail : List Pending),
    R.Reached m → m.ended = none → m.strand? s = some st → st.pending = Pending.release p walk :: tail →
    ExitFacts.replacedRelease R st.frames s p tail → ConsumeKeeps.NoRef p.root m.store

/-- Block E (#1634): a step that releases a place under a binding root, which
the strand owes after a scope exit or a self-tail transfer, keeps the
invariant. -/
def OwedBindingStepAgrees : Prop :=
  ExitStackOrigins → WholeBindingReleaseHoldsNoRef →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (p : Place) (walk : Owned → List ObjId)
    (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release p walk :: tail → st.frames = f :: callers →
    (∃ (a : ActId) (x : String), p.root = .binding a x) → R.AllAgree m'

/-- A step that releases a binding of the running frame keeps the invariant. -/
theorem owedRunningStepAgrees (hO : ExitStackOrigins) (hN : WholeBindingReleaseHoldsNoRef) {C P Ty : Type}
    [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = Pending.release p walk :: tail)
    (hfr : st.frames = f :: callers) (hbr : ExitFacts.bindingRelease R m.store f p tail) : R.AllAgree m' := by
  have hfrom' := hfrom
  obtain ⟨hreach, _, hst, hstep, _⟩ := hfrom
  obtain ⟨_, _, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, _⟩ := stepStrand_next_shape hs
  have hnr : ConsumeKeeps.NoRef p.root m.store := by
    by_cases hpath : p.path = []
    · exact hN C P Ty R m s st f callers p walk tail hreach hend hst hp hfr hbr hpath
    · exact OwedBinding.noRef_of_part hfrom' hp hpath
  exact allAgree_of_valuedAt_kept hfrom' (release_keeps_frames hfrom' hp)
    (releaseOfBindingKeepsFrames hO C P Ty R m m' s st f callers p walk tail hfrom' hp hfr hbr hnr)

/-- A step that releases a binding of an activation a self-tail transfer
replaced keeps the invariant: no frame reads one (`rootUnheld_replaced`)
[FN-10]. -/
theorem owedReplacedStepAgrees (hO : ExitStackOrigins) (hN : ReplacedReleaseHoldsNoRef) {C P Ty : Type}
    [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {p : Place} {walk : Owned → List ObjId} {tail : List Pending} (hfrom : R.StepFrom m s st m')
    (hp : st.pending = Pending.release p walk :: tail) (hrep : ExitFacts.replacedRelease R st.frames s p tail) :
    R.AllAgree m' := by
  have hfrom' := hfrom
  obtain ⟨hreach, _, hst, hstep, _⟩ := hfrom
  obtain ⟨_, _, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, _⟩ := stepStrand_next_shape hs
  have hnr := hN C P Ty R m s st p walk tail hreach hend hst hp hrep
  obtain ⟨a, x, replaced, own, root, _, part, _, last⟩ := hrep
  have owed : Pending.drop a ∈ st.pending := by
    rw [hp]
    exact List.mem_cons_of_mem _ (List.mem_of_getLast? last)
  exact allAgree_of_valuedAt_kept hfrom' (release_keeps_frames hfrom' hp)
    (ConsumeKeeps.allAgree_release hfrom' hp hnr part
      (ConsumeKeeps.rootUnheld_replaced hO hreach hend hst (by rw [hp]; simp) replaced own owed root)
      (ConsumeKeeps.frozen_kept_release hstep hst hp (by rw [root]; rfl)))

end Kernel
