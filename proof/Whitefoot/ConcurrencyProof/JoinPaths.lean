module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame

/-! # The effect of a step on each path (#1160)

`MemberJoinPaths` (`ConcurrencyLemmas.lean`) has two parts, both proved in
`MemberPlaceFrame.lean`: equal observations at every path under a place give
agreement there (`PlaceFrame.observe_agrees`), and the walk over every kind
of step keeps the observation of a path no write covers
(`PlaceFrame.Progress.observes`). A machine an execution reaches, or one a
strand reaches alone from it, keeps the walk's invariant.
-/

@[expose] public section


namespace Kernel

namespace JoinPaths

variable {C P : Type} [Code C P] {c : C} {env : Env} {u : Machine P}

/-- A machine an execution reaches, or one strand's run alone from one,
keeps the invariant the walk starts from. -/
theorem solo_valid (r : SoloReached c env u) : PlaceFrame.Valid u := by
  obtain ⟨w, y, reach, alone⟩ := r
  have base := PlaceFrame.reached reach
  clear reach
  induction alone with
  | refl => exact base
  | step m m' m'' _ first _ ih =>
    exact ih (PlaceFrame.step (src := .strand y) base first).valid

end JoinPaths

/-- #1160. -/
theorem memberJoinPaths : MemberJoinPaths := by
  refine ⟨PlaceFrame.observe_agrees, ?_⟩
  intro C P _ c env env' u v src p r step uncovered acts
  exact (PlaceFrame.step (JoinPaths.solo_valid r) step).observes uncovered acts

end Kernel
