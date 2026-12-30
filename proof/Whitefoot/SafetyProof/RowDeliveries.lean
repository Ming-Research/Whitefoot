import Whitefoot.ConcurrencyProof.CopiesUnnamed
import Whitefoot.ConcurrencyProof.OwnStep
import Whitefoot.Determinism
import Whitefoot.OwnProofs.HostCalls
import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.SourceCopies

/-! # Deliveries before a row-locality proof

Only the machine before a delivery needs the ownership realization.
A waiting outcome is checked on its production edge, even if the
destination machine is the last machine of the execution.
-/

namespace Kernel.RowPlaces

open ReadyArrivalsProof

variable {C P Ty : Type} [Code C P] {env : Env} {z : Machine P}

/-- The initial word is supplied by the row itself [SHARE-3]. -/
def WordStarts (c : C) (env : Env) (z : Machine P) : Prop :=
  ∀ (u : Machine P) (st : Strand P) (f : Frame P) callers store es walk value dest next,
    StepTaken c env z u st.id → st ∈ u.strands → st.mode = .run → st.pending = [] →
    st.frames = f :: callers →
    execRow st.reach (Code.rowAt c f.point f.act) u.store [] =
      .ok store es (.create .word walk value dest next) → value.handles.isEmpty = true

omit [Code C P] in
private theorem receives {u : Machine P} {origin : StrandId} {ctl : Control P}
    (values : HostCalls.supplied env u origin ctl)
    (word : ∀ walk value dest next, ctl = .create .word walk value dest next →
      value.handles.isEmpty = true) : ctl.receivesValue env u origin = true := by
  cases ctl with
  | input =>
    unfold HostCalls.supplied at values
    simp only [Control.receivesValue, values, Option.isNone_none]
  | host _ _ waits _ _ _ =>
    cases waits with
    | false => exact values
    | true => rfl
  | create kind walk value dest next =>
    cases kind with
    | word => exact word walk value dest next rfl
    | _ => rfl
  | _ => rfl

variable [DecidableEq Ty]

/-- The ownership run at a strict predecessor must cover its own earlier
host calls. No realization at the destination is used. -/
def RealizedBefore (R : SeqRun C P Ty) (z : Machine P) : Prop :=
  PrefixInduction.Before R.code R.env
    (fun u => R.At u ∧ R.RealizesOn (R.UpTo u) (R.Crossed u)) z

theorem deliveries {R : SeqRun C P Ty} (past : RealizedBefore R z)
    (words : WordStarts R.code R.env z) : CopiesUnnamed.Deliveries R.code R.env z := by
  constructor
  · intro u st f callers store es ctl taken mem mode pending frames row
    obtain ⟨reach, v, step, rest⟩ := taken
    have move : stepAt R.code R.env u (.strand st.id) = some v := step
    obtain ⟨here, real⟩ := past u v _ reach move rest
    have look := strand?_of_nodup (strandIds_nodup reach) mem
    have live : st.completed = false := by
      apply Bool.eq_false_iff.mpr
      intro done
      have no := stepBy_completed R.code R.env u st.id ⟨st, look, done⟩
      rw [no] at step
      cases step
    have running : R.Running u st.id st f :=
      ⟨⟨here, here.busy_row row, here.calm (stepAt_unexhausted move)⟩, running_of_stepAt move,
        look, pending, mode, callers, frames⟩
    refine receives (HostCalls.supplied_at real running live row (fun _ => .inr ⟨trivial, rfl⟩)) ?_
    rintro walk value dest next rfl
    exact words u st f callers store es walk value dest next ⟨reach, v, step, rest⟩ mem mode pending frames row
  · intro u v st k dest writes next reach move rest look mode
    obtain ⟨here, real⟩ := past u v _ reach move rest
    exact (HostCalls.supplied_waiting real here (List.mem_of_find?_eq_some look) mode
      (fun _ earlier => .inl earlier)).1

/-- Obtain copy separation at the chosen endpoint before supplying
the frozen sources or the coverage of any member there. -/
theorem copiesBeforeLocality {R : SeqRun (Started SiteCode) SourcePt Ty} {m : Machine SourcePt}
    (names : ReaderNames R.code.code.base.params R.code.code.base.source)
    (caller : R.code.start.CallerPlain) (past : RealizedBefore R m)
    (words : WordStarts R.code R.env m) : CopiesUnnamedIn R.code R.env m :=
  siteCode_copies_of_deliveries (c := R.code) names caller (deliveries past words)

end Kernel.RowPlaces
