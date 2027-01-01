module

public import Whitefoot.State
public import Whitefoot.RelProofs

/-!
# The cover check decides cover

`checkCovers` decides STATE-1 for one arrival under a valuation: each join's
choice, each root's place and agreement with the stores, a formal referent's
observations and entry snapshot or an ordinary root's contents and their
types, and each fact whose condition holds, with the contents of the values
a type fact names, adding a problem for each that fails.
`checkCovers_sound` says that a check that reports no problem, under a
valuation whose join choices and places are the arrival's, gives
`CoversUnder`, and `checkCovers_covers` that the state then covers the
arrival. Both hold of every setting, state, arrival and valuation, so a proof
that computes the check, as a walk over the machines of a program does,
reads cover from them.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L8's state.
-/

@[expose] public section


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

/-- A fold each of whose steps appends an element's problems: when it ends
with no problem, it began with none and no element has one. -/
theorem CoverReport.foldl_append_nil {α : Type} (g : α → List String) {f : CoverReport → α → CoverReport}
    {xs : List α} {r : CoverReport} (h : (xs.foldl f r).problems = [])
    (hf : ∀ r x, (f r x).problems = r.problems ++ g x) : r.problems = [] ∧ ∀ x ∈ xs, g x = [] :=
  CoverReport.foldl_problems_nil f (fun x => g x = [])
    (fun r x hx => List.append_eq_nil_iff.1 ((hf r x).symm.trans hx)) xs r h

/-- A check that reports no problem holds. -/
theorem problemUnless_nil {c : Bool} {m : String} (h : problemUnless c m = []) : c = true := by
  cases c <;> simp_all [problemUnless]

/-- A type check that reports no problem: a value there is one of the
type. -/
theorem typedProblem_nil {σ : StateSetting} {s : Option Held} {t : Option σ.Ty} {m : String}
    (h : typedProblem σ s t m = []) : ∀ x ty, s = some x → t = some ty → typedHeld σ x ty = true := by
  intro x ty hs ht
  subst hs
  subst ht
  simp only [typedProblem] at h
  exact problemUnless_nil h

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

/-- A fact its route selects is one `Fact.selectedAt` decides selected. -/
theorem Fact.selectedAt_of_Selected {σ : RelSetting} {f : RelFrame σ} {fact : Fact}
    (h : fact.Selected f) : fact.selectedAt f = true := by
  unfold Fact.Selected at h
  unfold Fact.selectedAt
  cases hr : fact.route with
  | none => rfl
  | some p =>
    obtain ⟨x, w⟩ := p
    rw [hr] at h
    simpa [routeTest, decideStated, Holds] using h

/-- A join's check that reports no problem: where its condition holds, it
took one of the inputs it kept. -/
theorem joinProblems_nil {v : SValuation} {e : Cond × String × List Nat} (h : joinProblems v e = [])
    (hc : v.holds e.1 = true) : ∃ i ∈ e.2.2, v.took e.2.1 = some i := by
  have h1 := problemUnless_nil h
  have h2 : (e.2.2.any fun i => v.took e.2.1 == some i) = true := by
    cases hany : (e.2.2.any fun i => v.took e.2.1 == some i) <;> simp_all
  obtain ⟨i, hi, hi'⟩ := List.any_eq_true.1 h2
  exact ⟨i, hi, beq_iff_eq.1 hi'⟩

/-- An ordinary root's check that reports no problem gives its agreement
with the stores. -/
theorem ordinaryRootProblems_nil {σ : StateSetting} {st : State σ} {a : ArrivalAt σ}
    {memo : List (String × Option Held)} {root ver : String} {p : Place}
    (h : ordinaryRootProblems σ st a memo root ver p = []) :
    a.store.get? p = contentIn memo ver ∧
      (∀ x ty, a.store.get? p = some x → st.tyOf ver = some ty → typedHeld σ x ty = true) ∧
      (st.has (entryVerName root) = true → a.entry.get? p = contentIn memo (entryVerName root) ∧
        ∀ x ty, a.entry.get? p = some x → st.tyOf (entryVerName root) = some ty → typedHeld σ x ty = true) := by
  unfold ordinaryRootProblems at h
  obtain ⟨h12, h3⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h12
  refine ⟨sameHeld_eq (problemUnless_nil h1), typedProblem_nil h2, fun he => ?_⟩
  rw [ite_eq_left he] at h3
  obtain ⟨h4, h5⟩ := List.append_eq_nil_iff.1 h3
  exact ⟨sameHeld_eq (problemUnless_nil h4), typedProblem_nil h5⟩

/-- A root's check that reports no problem gives it a place where it agrees
with the stores (`RootAgreement`). -/
theorem rootProblems_nil {σ : StateSetting} {st : State σ} {a : ArrivalAt σ}
    {memo : List (String × Option Held)} {root ver : String}
    (h : rootProblems σ st a memo root ver = []) :
    ∃ p, a.place root = some p ∧ RootAgreement st memo a.entry a.store root ver p := by
  cases hp : a.place root with
  | none => simp [rootProblems, hp] at h
  | some p =>
    refine ⟨p, rfl, ?_⟩
    simp only [rootProblems, hp] at h
    cases hf : st.formal? root with
    | some d =>
      simp only [placedRootProblems, hf] at h
      simp only [RootAgreement, hf]
      exact problemUnless_nil h
    | none =>
      simp only [placedRootProblems, hf] at h
      simp only [RootAgreement, hf]
      exact ordinaryRootProblems_nil h

/-- A selected fact needs a defined exit read as well as its ordinary
relation. Type facts still require actual contents. -/
theorem factProblems_nil {σ : StateSetting} {st : State σ} {v : SValuation}
    {memo : List (String × Option Held)} {fr : RelFrame σ.toRelSetting} {fact : Fact}
    (h : factProblems σ st v memo fr fact = []) (hc : v.holds fact.cond = true) :
    (fact.Selected fr → fact.exitDefined σ st memo = true ∧ Holds σ.toRelSetting fr fact.stated) ∧
      (fact.source = .type → ∀ x ∈ fact.stated.names, st.isVal x = true →
        (contentIn memo x).isSome = true) := by
  unfold factProblems at h
  rw [ite_eq_left hc] at h
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
  have c1 := problemUnless_nil h1
  have c2 := problemUnless_nil h2
  constructor
  · intro hs
    have hsel := Fact.selectedAt_of_Selected hs
    rw [hsel] at c1
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at c1
    exact ⟨c1.1, decideStated_holds c1.2⟩
  · intro hsrc x hx hv
    rw [hsrc] at c2
    have hall : (fact.stated.names.any fun x => st.isVal x && (contentIn memo x).isNone) = false := by
      cases hany : (fact.stated.names.any fun x => st.isVal x && (contentIn memo x).isNone) <;> simp_all
    have hx' := List.any_eq_false.1 hall x hx
    cases hcm : contentIn memo x <;> simp_all

/-- A fact the check finds no problem with holds there. A fact without an exit
read is defined there whether or not it is selected, and one with such a read
is always selected. -/
theorem factProblems_holds {σ : StateSetting} {st : State σ} {v : SValuation}
    {memo : List (String × Option Held)} {fr : RelFrame σ.toRelSetting} {fact : Fact}
    (h : factProblems σ st v memo fr fact = []) (hc : v.holds fact.cond = true) :
    (fact.Selected fr → Holds σ.toRelSetting fr fact.stated) ∧
      (fact.source = .type → ∀ x ∈ fact.stated.names, st.isVal x = true →
        (contentIn memo x).isSome = true) ∧ fact.exitDefined σ st memo = true := by
  obtain ⟨selected, typed⟩ := factProblems_nil h hc
  refine ⟨fun hs => (selected hs).2, typed, ?_⟩
  cases h : fact.backExit with
  | none => exact Fact.exitDefined_of_none h
  | some d =>
    refine (selected ?_).1
    unfold Fact.Selected
    rw [(fact.exitClause d h).2.1]
    trivial

/-- The cover check is sound: where it reports no problem, under a valuation
whose join choices and places are the arrival's, the state covers the
arrival under that valuation. -/
theorem checkCovers_sound {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {kind : String → String} (h : (checkCovers σ st a v kind).problems = [])
    (htook : v.took = a.took) (hplace : v.place = a.place) : CoversUnder σ st a v := by
  dsimp only [checkCovers] at h
  obtain ⟨hroots, hfacts⟩ := CoverReport.foldl_append_nil
    (factProblems σ st v (evalAll σ v st) (frameOf σ st (evalAll σ v st) a.entry a.store a.history)) h
    (fun _ _ => rfl)
  obtain ⟨hjoins, hcontents⟩ := CoverReport.foldl_append_nil
    (fun rv : String × String => rootProblems σ st a (evalAll σ v st) rv.1 rv.2) hroots (fun _ _ => rfl)
  obtain ⟨_, hchoices⟩ := CoverReport.foldl_append_nil (joinProblems v) hjoins (fun _ _ => rfl)
  unfold CoversUnder
  refine ⟨htook, hplace, ?_, ?_, ?_⟩
  · intro e he hc
    exact joinProblems_nil (hchoices e he) hc
  · intro r hr
    exact rootProblems_nil (hcontents r hr)
  · intro fact hf hc
    exact factProblems_holds (hfacts fact hf) hc

/-- Where the cover check reports no problem, under a valuation whose join
choices and places are the arrival's, the state covers the arrival. -/
theorem checkCovers_covers {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {kind : String → String} (h : (checkCovers σ st a v kind).problems = [])
    (htook : v.took = a.took) (hplace : v.place = a.place) : Covers σ st a :=
  ⟨v, checkCovers_sound h htook hplace⟩

end Kernel
