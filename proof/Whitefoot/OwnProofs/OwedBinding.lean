import Whitefoot.OwnProofs.ConsumeKeeps
import Whitefoot.OwnProofs.ExitHistory

/-!
# Part L4, block E (#1634): a pending release of a binding keeps the frames in agreement

`OwedStepAgrees` (`OwnProofs/Interface.lean`) asks that every step a strand
owes after a scope exit keeps the frame invariant. `PendingHeadOrigin` says
what the head of a nonempty queue can be: the release of an object's root, the
release of a binding of the running frame, the release of the result a context
with no frame left discards, or the retirement of an activation. This file
takes the second case, a release whose place is under a binding root, and
proves it from the consumed-root lemma of `OwnProofs/ConsumeKeeps.lean`.

The two cases that name a root apart are told apart by the root's form: an
object's root is a state, frozen or word root, a binding's a `binding` root
(`release_head_is_binding`). The release of an object's root, of a discarded
result and the steps that change no store are other statements.

`ConsumeKeeps.releaseOfBindingKeepsFrames` judges every frame under the
valuation of the machine before the step. `allAgree_of_valuedAt_release`
carries it to the machine after, as the step keeps every strand's frames.

The consumed-root lemma needs the consumed root to hold no reference
(`ConsumeKeeps.NoRef`). A release of a part of a binding succeeds only where the
binding holds an owned value, so it follows (`noRef_of_part`). A release of a
whole binding is defined for a reference too (`release` in `Objects.lean`), and
no statement on main says that the binding a scope exit queued for release holds
none: `ExitFacts.bindingRelease` constrains the valid holders and the places
references select, not the value the binding holds. It is the open statement
`WholeBindingReleaseHoldsNoRef`.
-/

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
      | owned v => exact ⟨v, hroot⟩
      | ref q => simp [Store.put, hroot] at h
      | range b es => simp [Store.put, hroot] at h

/-- The release of a part of a binding, which the machine does, finds an owned
value at the root: it holds no reference. -/
theorem noRef_of_part {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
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

/-- A release step leaves every strand's frames as they were. -/
theorem release_frames_kept {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = Pending.release p walk :: tail) :
    ∀ t st', m'.strand? t = some st' → ∃ a, m.strand? t = some a ∧ a.frames = st'.frames := by
  obtain ⟨_, _, hst, hstep, _⟩ := hfrom
  obtain ⟨_, pend, _, hrelease, hm'⟩ := ConsumeKeeps.release_step_shape hstep hst hp
  obtain ⟨_, _, hext, _⟩ := ConsumeKeeps.release_shape hrelease
  have hX : ({ st with steps := st.steps + 1, pending := pend ++ tail } : Strand P).id = s :=
    (by show st.id = s; exact strand?_id hst)
  intro t st' h
  obtain ⟨a, hma, hst''⟩ := ConsumeKeeps.strand?_replace hX hext.strands (by rw [hm'] at h; exact h)
  by_cases hts : t = s
  · rw [if_pos hts] at hst''
    have hat : a = st := by
      have h1 : m.strand? t = some st := by rw [hts]; exact hst
      exact Option.some.inj (hma.symm.trans h1)
    refine ⟨a, hma, ?_⟩
    subst hst''
    subst hat
    rfl
  · rw [if_neg hts] at hst''
    exact ⟨a, hma, by rw [hst'']⟩

/-- Agreement of every strand's frames under the valuation of the machine before
a release step is agreement under the valuation of the machine after it: the
frames are the same, the running one by `frameAgreesAt_of_valued` and the ones
that wait by `suspendedAgree_after`. -/
theorem allAgree_of_valuedAt_release {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
    {st : Strand P} {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = Pending.release p walk :: tail)
    (hall : (R.valuedAt m).AllAgree m') : R.AllAgree m' := by
  have hkept := release_frames_kept hfrom hp
  have hreal := hfrom.1.1
  have hreach := hfrom.1.2.2.1
  have hstep := hfrom.2.2.2.1
  refine ⟨hall.1, fun hne t st' hst' => ?_⟩
  obtain ⟨a, hma, hfa⟩ := hkept t st' hst'
  have hag := hall.2 hne t st' hst'
  cases hf : st'.frames with
  | nil => simp [Realized.StackAgrees]
  | cons f' rest =>
    rw [hf] at hag
    simp only [Realized.StackAgrees] at hag ⊢
    obtain ⟨hfa', hsa⟩ := hag
    have hafr : a.frames = f' :: rest := hfa.trans hf
    refine ⟨?_, ?_⟩
    · obtain ⟨fn, j, b, ast, hn, hb, ha, h⟩ := hfa'
      exact frameAgreesAt_of_valued hreal hreach hstep hma hafr hst' hf rfl hn hb ha h
    · exact (suspendedAgree_after hreal hreach hstep hma hafr hst' hf (f' :: rest) []).mp hsa

/-- The head of the queue is a release of a binding of the running frame where
its place is under a binding root: the other releases name another root or no
frame (`PendingHeadOrigin`). -/
theorem release_head_is_binding {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {p : Place} {walk : Owned → List ObjId}
    {tail : List Pending} (hreach : R.Reached m) (hend : m.ended = none)
    (hst : m.strand? s = some st) (hp : st.pending = Pending.release p walk :: tail)
    (hfr : st.frames = f :: callers) (hb : ∃ (a : ActId) (x : String), p.root = .binding a x) :
    ExitFacts.bindingRelease R m.store f p tail := by
  rcases pendingHeadOrigin C P Ty R m s st (Pending.release p walk) tail hreach hend hst hp with
    ⟨k, o, hpo⟩ | ⟨g, cs, hg, hbr⟩ | ⟨a, hnil, _⟩
  · exfalso
    obtain ⟨a, x, hbx⟩ := hb
    subst hpo
    have hroot : k.root o = Root.binding a x := hbx
    cases k <;> simp [ObjKind.root] at hroot
  · rw [hfr] at hg
    obtain ⟨hgf, _⟩ := List.cons.inj hg
    subst hgf
    exact hbr
  · rw [hfr] at hnil
    cases hnil

end OwedBinding

/-- Block E (#1634): a binding the running frame owes a release of, whole, holds
no reference. The release of a whole binding is defined for a reference too, and
the origins of references and pending work say nothing of the value the binding
holds. A release of a part needs no such statement (`OwedBinding.noRef_of_part`). -/
def WholeBindingReleaseHoldsNoRef : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (p : Place) (walk : Owned → List ObjId)
    (tail : List Pending),
    R.Reached m → m.ended = none → m.strand? s = some st → st.pending = Pending.release p walk :: tail →
    st.frames = f :: callers → ExitFacts.bindingRelease R m.store f p tail → p.path = [] →
    ConsumeKeeps.NoRef p.root m.store

/-- Block E (#1634): a step that releases a place under a binding root, which
the strand owes after a scope exit, keeps the invariant. -/
def OwedBindingStepAgrees : Prop :=
  ExitStackOrigins → WholeBindingReleaseHoldsNoRef →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (p : Place) (walk : Owned → List ObjId)
    (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release p walk :: tail → st.frames = f :: callers →
    (∃ (a : ActId) (x : String), p.root = .binding a x) → R.AllAgree m'

theorem owedBindingStepAgrees : OwedBindingStepAgrees := by
  intro hO hN C P Ty _ _ R m m' s st f callers p walk tail hfrom hp hfr hb
  have hfrom' := hfrom
  obtain ⟨hreach, _, hst, hstep, _⟩ := hfrom
  obtain ⟨_, _, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, _⟩ := stepStrand_next_shape hs
  have hbr := OwedBinding.release_head_is_binding hreach hend hst hp hfr hb
  have hnr : ConsumeKeeps.NoRef p.root m.store := by
    by_cases hpath : p.path = []
    · exact hN C P Ty R m s st f callers p walk tail hreach hend hst hp hfr hbr hpath
    · exact OwedBinding.noRef_of_part hfrom' hp hpath
  exact OwedBinding.allAgree_of_valuedAt_release hfrom' hp
    (releaseOfBindingKeepsFrames hO C P Ty R m m' s st f callers p walk tail hfrom' hp hfr hbr hnr)

end Kernel
