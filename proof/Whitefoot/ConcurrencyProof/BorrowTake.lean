import Whitefoot.CallProof.Beginnings
import Whitefoot.ConcurrencyProof.HolderOrder

/-! # The first take of a borrowed handle [EXEC-4]

A leading use can depend on a holder that the turn never reads. Follow
that particular place until a take. Only then can the ordinary transfer
proof use a newly placed handle or an ordered handle end.
-/

namespace Kernel.HolderOrder

open HandleOrder HandlePlaces

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {ms : Nat → Machine P} {a n i : Nat}
  {o : ObjId} {p : Place}

/-- For a place, takes depends only on the two machines. Quantify over
sources so a later application can use the actual source of the step. -/
def Untaken (ms : Nat → Machine P) (a n : Nat) (o : ObjId) (p : Place) : Prop :=
  ∀ j, a ≤ j → j < n → ∀ s, (ms j).takes (ms (j + 1)) s o (.place p) = false

/-- The outstanding case names a concrete first take strictly after the
use turn. The turn itself always has the leading use as a witness. -/
structure LaterTake (c : C) (env : Env) (ms : Nat → Machine P) (a j : Nat)
    (o : ObjId) (p : Place) (s : StepSource) : Prop where
  later : a < j
  earlier : Untaken ms a j o p
  held : (ms j).heldAt o (.place p) = true
  step : stepAt c env (ms j) s = some (ms (j + 1))
  takes : (ms j).takes (ms (j + 1)) s o (.place p) = true

/-- Reduce failure of the lifetime argument to the first intervening
take on this very history. No later lookup can erase that take. -/
theorem borrow_cut (run : RunTo c env ms n) (good : Good c env J V den (ms n))
    (lead : LeadingUse (ms a) (ms (a + 1)) i) (before : a ≤ n)
    (initial : (ms a).liveAt o = true) (held : (ms a).heldAt o (.place p) = true)
    (plain : Plain (.place p)) (running : (ms n).ended = none) (live : (ms n).liveAt o = true) :
    (Untaken ms a n o p ∧ (ms n).heldAt o (.place p) = true) ∨
    (a < n ∧ Kept c env (ms n) o i) ∨
    ∃ j < n, ∃ s, LaterTake c env ms a j o p s ∧ ¬ Comes (ms j) (ms (j + 1)) i := by
  have start := run.started before
  have first := Nat.le_trans (start_size start) lead.1
  have there : (ms a).obj? o ≠ none := by
    obtain ⟨ob, get, _⟩ := there_of_live initial
    rw [get]
    exact nofun
  suffices ∀ k, a ≤ k → k ≤ n → (ms k).ended = none → (ms k).liveAt o = true →
      (Untaken ms a k o p ∧ (ms k).heldAt o (.place p) = true) ∨
      (a < k ∧ Kept c env (ms k) o i) ∨
      ∃ j < k, ∃ s, LaterTake c env ms a j o p s ∧ ¬ Comes (ms j) (ms (j + 1)) i from
    this n before (Nat.le_refl _) running live
  intro k le
  induction le with
  | refl =>
    exact fun _ _ _ => .inl ⟨fun _ lo hi => absurd hi (Nat.not_lt_of_ge lo), held⟩
  | @step k le ih =>
    intro bound runs alive
    obtain ⟨s, step⟩ := run.2 k bound
    have kn := Nat.le_of_succ_le bound
    have reached := run.started kn
    have g := good.back (run.started bound) (run.reaches bound (Nat.le_refl _))
    have t := g.turn reached step
    have was := live_before reached step alive (stays start (run.reaches le kn) there)
    rcases ih kn t.running was with ⟨untaken, here⟩ | ⟨lt, kept⟩ | ⟨j, lt, w⟩
    · cases take : (ms k).takes (ms (k + 1)) s o (.place p) with
      | false =>
        have next := (HandleSteps.holders_lose reached step (.place p) here).resolve_right
          (by rw [take]; exact Bool.false_ne_true)
        refine .inl ⟨?_, next⟩
        intro j lo hi src
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
        · exact take
        · exact untaken j lo lt src
      | true =>
        right
        by_cases order : Comes (ms k) (ms (k + 1)) i
        · exact .inl ⟨Nat.lt_succ_of_le le, taken_kept t runs was alive here plain take first order⟩
        · have later : a < k := Nat.lt_of_le_of_ne le (by
            intro eq
            subst k
            exact order (.inl ⟨i, lead, .inl rfl⟩))
          exact .inr ⟨k, Nat.lt_succ_self _, s, ⟨later, untaken, here, step, take⟩, order⟩
    · obtain ⟨_, _, hi, _⟩ := lead
      have old := Nat.lt_of_lt_of_le (StrandTrace.inside hi)
        (size_le (run.started (Nat.le_trans lt kn)) (run.reaches lt kn))
      exact .inr (.inl ⟨Nat.lt_succ_of_lt lt, kept_next g t
        (fun b gb short => uses_kept _ b gb short) runs was alive first old kept⟩)
    · exact .inr (.inr ⟨j, Nat.lt_succ_of_lt lt, w⟩)

/-- At a lifetime end, either the use is ordered or a specific later
take on the strict prefix still needs a comparison. The end step itself
needs neither race freedom nor an order assumption on its result. -/
theorem borrow_life (run : RunTo c env ms n)
    {v : Machine P} {src : StepSource} (t : Turn c env J V den (ms n) v src)
    (lead : LeadingUse (ms a) (ms (a + 1)) i) (before : a < n)
    (initial : (ms a).liveAt o = true) (held : (ms a).heldAt o (.place p) = true)
    (plain : Plain (.place p)) {l : Nat} {d : Event} {b : Bool}
    (low : (ms n).trace.size ≤ l) (hl : v.trace[l]? = some d) (ends : d.kind = .endOfLife o b) :
    HappensBefore v.trace i l ∨
    ∃ j < n, ∃ s, LaterTake c env ms a j o p s ∧ ¬ Comes (ms j) (ms (j + 1)) i := by
  have good : Good c env J V den (ms n) :=
    ⟨t.sound, t.permitted, t.values, t.reach, t.before, t.free, t.order⟩
  refine Classical.or_iff_not_imp_right.mpr ?_
  intro no
  refine life_of_holder_or_end t (fun live => ?_) low hl ends
  rcases borrow_cut run good lead (Nat.le_of_lt before) initial held plain t.running live with
    ⟨_, here⟩ | ⟨_, kept⟩ | bad
  · exact .inl ⟨_, here⟩
  · exact kept.imp (fun ⟨h, here, _⟩ => ⟨h, here⟩) id
  · exact absurd bad no

end Kernel.HolderOrder
