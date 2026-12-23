import Whitefoot.SecondCaseOwnership
import Whitefoot.SecondCaseProof.Acceptance
import Fixtures.BoundContextSchedules
import Fixtures.SecondCaseAnswers
import Fixtures.SecondCaseRealizes

/-!
# Ownership of the second whole program's lowered code

The acceptance proof leaves only the three named chapter 7 results as premises.
The execution, answers and realization here belong to the transcription
with its operation patches. They say nothing about realization of the
construct rows.
-/

namespace SecondCaseRuns.LoweredWalk
open Kernel OwnFixture

theorem final_state {m : M} (reach : Reaches secondCaseLowered inputs start m)
    (final : Final secondCaseLowered inputs m) :
    m.ended = some (.owned (exitStatusValue 0)) ∧ m.endedByHost = false ∧ ¬ Race m.trace := by
  obtain ⟨w, hw⟩ := reaches_iff_path.mp reach
  have h := walk_final walked hw final
  simp only [leaf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2, SecondCaseWalk.rootOnly h.1.1.2⟩

theorem ends : ∃ m, Reaches secondCaseLowered inputs start m ∧ Final secondCaseLowered inputs m ∧
    m.ended = some (.owned (exitStatusValue 0)) ∧ m.endedByHost = false := by
  obtain ⟨m, reach, final⟩ := walk_ends walked (.refl _)
  have h := final_state reach final
  exact ⟨m, reach, final, h.1, h.2.1⟩

private theorem clean {m : M} (reach : Reaches secondCaseLowered inputs start m) : ¬ Race m.trace := by
  intro race
  obtain ⟨last, steps, final⟩ := walk_ends walked reach
  obtain ⟨_, hx⟩ := reaches_iff_path.mp reach
  obtain ⟨_, hy⟩ := reaches_iff_path.mp steps
  have h := (final_state (reaches_iff_path.mpr ⟨_, Confluence.Path.append hx hy⟩) final).2.2
  exact h (race_of_prefix race (prefix_of_reaches reach steps))

/-- Every indexed selection has contents, each live binding has a value,
and every valid reference names existing places. -/
theorem ownership (holes : NoHoleObserved)
    (live : ConsumedNotReused) (refs : ValidReferenceExists) (env : Env)
    (m : M) (s : StrandId) (st : Strand Pt) (f : F)
    (run : RunningFrame secondCaseLowered env m s st f) :
    (∀ (b : Body String) (nd : Node String), secondCaseProg[f.point.1]? = some b →
      b.nodes[f.point.2]? = some nd → ∀ e ∈ nd.evs.head?.toList, ∀ p ∈ e.places,
      ∀ (base : RPlace String) (t : String) (i : Sym), p = base.extend [.index t i] →
      ∀ sel, resolvePlace secondCaseCells b (valuation m f) m.store f.act p = some sel →
        ∀ q ∈ sel.places, m.store.holds q = true) ∧
    (∀ (a : AState String) (x : String),
      (secondCaseRealized secondCaseLowered env some valuation).stateAt f.point.1 f.point.2 = some a →
      x ∈ a.live → m.store.holds (Place.binding f.act x) = true) ∧
    (∀ (an : Analysis String) (r : String),
      (secondCaseRealized secondCaseLowered env some valuation).analysis f.point.1 = some an →
      staticValid an f.point.2 r = true →
      ∀ q ∈ heldTargets m.store (.binding f.act r), m.store.placeExists q = true) := by
  have reach := live_empty run.1 run.2.1
  have record := walk_reaches walked reach
  simp only [node, Bool.and_eq_true] at record
  exact secondCaseOwnership Lowered Pt secondCaseLowered env some valuation secondCaseAccepted
    holes live refs provesHoldsOfCover (realizes env) (statements_live env) (covered env) (sound env) (agrees env)
    m s st f f.point.1 f.point.2 run.1 record.1.1.1.2 (clean reach) run rfl

end SecondCaseRuns.LoweredWalk

#standard_axioms_only SecondCaseRuns.LoweredWalk.walked SecondCaseRuns.LoweredWalk.realizes
  SecondCaseRuns.LoweredWalk.statements_live
  SecondCaseRuns.LoweredWalk.covered SecondCaseRuns.LoweredWalk.reads SecondCaseRuns.LoweredWalk.sound
  SecondCaseRuns.LoweredWalk.bounds SecondCaseRuns.LoweredWalk.operands SecondCaseRuns.LoweredWalk.agrees
  SecondCaseRuns.LoweredWalk.direct
  SecondCaseRuns.LoweredWalk.answers SecondCaseRuns.LoweredWalk.final_state SecondCaseRuns.LoweredWalk.ends
  SecondCaseRuns.LoweredWalk.ownership
