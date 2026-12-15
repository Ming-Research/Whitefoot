import Whitefoot.State
import Whitefoot.RelProofs

/-!
# The cover check decides cover

`checkCovers` decides STATE-1 for one arrival under a valuation: each join's
choice, each root's content and each fact whose condition holds, adding a
problem for each that fails. `checkCovers_sound` says that a check that
reports no problem, under a valuation whose join choices and places are the
arrival's, gives `CoversUnder`, and `checkCovers_covers` that the state then
covers the arrival. Both hold of every setting, state, arrival and
valuation, so a proof that computes the check, as a walk over the machines
of a program does, reads cover from them.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L8's state.
-/

namespace Kernel

/-- A fold over a report each of whose steps leaves no problem only where it
was given none and its element is good: when the fold ends with no problem,
it began with none and every element is good. -/
theorem CoverReport.foldl_problems_nil {α : Type} (f : CoverReport → α → CoverReport) (good : α → Prop)
    (hstep : ∀ r x, (f r x).problems = [] → r.problems = [] ∧ good x) :
    ∀ (xs : List α) (r : CoverReport), (xs.foldl f r).problems = [] → r.problems = [] ∧ ∀ x ∈ xs, good x
  | [], _, h => ⟨h, fun _ hx => by cases hx⟩
  | x :: xs, r, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := CoverReport.foldl_problems_nil f good hstep xs (f r x) h
    obtain ⟨h3, h4⟩ := hstep r x h1
    refine ⟨h3, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h4
    · exact h2 y hy

/-- Two machine values `Held.same` finds the same are equal. -/
theorem Held.same_eq {a b : Held} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> simp_all [Held.same]

/-- Two optional machine values `sameHeld` finds the same are equal. -/
theorem sameHeld_eq : ∀ {x y : Option Held}, sameHeld x y = true → x = y
  | some _, some _, h => congrArg some (Held.same_eq h)
  | none, none, _ => rfl
  | some _, none, h => by simp [sameHeld] at h
  | none, some _, h => by simp [sameHeld] at h

/-- What `decideStated` decides true holds. -/
theorem decideStated_holds {σ : RelSetting} {f : RelFrame σ} :
    ∀ {s : Stated}, decideStated σ f s = true → Holds σ f s
  | .rel _, h => by simpa [decideStated, Holds] using h
  | .range c, h => (rangeDecided σ f c).1 h

/-- The cover check is sound: where it reports no problem, under a valuation
whose join choices and places are the arrival's, the state covers the
arrival under that valuation. -/
theorem checkCovers_sound {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {kind : String → String} (h : (checkCovers σ st a v kind).problems = [])
    (htook : v.took = a.took) (hplace : v.place = a.place) : CoversUnder σ st a v := by
  dsimp only [checkCovers] at h
  obtain ⟨hroots, hfacts⟩ := CoverReport.foldl_problems_nil _
    (fun fact : Fact => v.holds fact.cond = true →
      decideStated σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history)
        fact.stated = true)
    (by
      intro r fact hr
      try dsimp only at hr
      split at hr
      · split at hr
        · exact ⟨hr, fun _ => by assumption⟩
        · simp at hr
      · exact ⟨hr, fun hc => absurd hc (by assumption)⟩)
    st.facts _ h
  obtain ⟨hjoins, hcontents⟩ := CoverReport.foldl_problems_nil _
    (fun rv : String × String => ∃ p, a.place rv.1 = some p ∧
      sameHeld (a.store.get? p) (contentIn (evalAll σ v st) rv.2) = true)
    (by
      rintro r ⟨root, ver⟩ hr
      try dsimp only at hr
      cases hp : a.place root with
      | none => simp [hp] at hr
      | some p =>
        simp only [hp] at hr
        split at hr
        · exact ⟨hr, p, rfl, by assumption⟩
        · simp at hr)
    st.roots _ hroots
  obtain ⟨_, hchoices⟩ := CoverReport.foldl_problems_nil _
    (fun e : Cond × String × List Nat => v.holds e.1 = true →
      (e.2.2.any fun i => v.took e.2.1 == some i) = true)
    (by
      rintro r ⟨c, j, ins⟩ hr
      try dsimp only at hr
      split at hr
      · simp at hr
      · exact ⟨hr, fun _ => by simp_all⟩)
    st.joins _ hjoins
  unfold CoversUnder
  refine ⟨htook, hplace, ?_, ?_, ?_⟩
  · intro e he hc
    obtain ⟨i, hi, hi'⟩ := List.any_eq_true.1 (hchoices e he hc)
    exact ⟨i, hi, beq_iff_eq.1 hi'⟩
  · intro r hr
    obtain ⟨p, hp, hs⟩ := hcontents r hr
    exact ⟨p, hp, sameHeld_eq hs⟩
  · intro fact hf hc
    exact decideStated_holds (hfacts fact hf hc)

/-- Where the cover check reports no problem, under a valuation whose join
choices and places are the arrival's, the state covers the arrival. -/
theorem checkCovers_covers {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {kind : String → String} (h : (checkCovers σ st a v kind).problems = [])
    (htook : v.took = a.took) (hplace : v.place = a.place) : Covers σ st a :=
  ⟨v, checkCovers_sound h htook hplace⟩

end Kernel
