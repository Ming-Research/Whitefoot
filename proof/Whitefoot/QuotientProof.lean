import Whitefoot.SiteStates
import Whitefoot.CertProofs

/-! # Specializing the quotient families of a site [DER-1, OP-17]

The choice of a trigger affects which indices are tried. Only the final
filter and the original family determine whether an instance is true. -/

namespace Kernel.QuotientProof

variable {σ : StateSetting} {s t : State σ} {o : Obligation}

private theorem loop_keeps {α β : Type} {xs : List α} {init out : β}
    {step : α → β → Option (ForInStep β)} (P : β → Prop)
    (run : forIn xs init step = some out) (start : P init)
    (kept : ∀ x ∈ xs, ∀ y z, P y → step x y = some z → match z with
      | .yield u | .done u => P u) : P out := by
  induction xs generalizing init with
  | nil => cases run; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨z, hz, rest⟩ := Option.bind_eq_some_iff.mp run
    have next := kept x List.mem_cons_self init z start hz
    cases z with
    | done u => cases rest; exact next
    | yield u => exact ih rest next (fun a ha => kept a (List.mem_cons_of_mem _ ha))

def Origin (fs : List Fact) (g : Fact) : Prop :=
  g ∈ fs ∨ ∃ f ∈ fs, ∃ c x q j, rowFamily f = some (c, x, q) ∧ j < 2 ^ 64 ∧
    g = quotientInstance f c x j

private abbrev Row := Fact × RangeClause × String × Der.Atom × List Nat

private def Collected (fs : List Fact) (rs : List Row) : Prop :=
  ∀ f c x a js, (f, c, x, a, js) ∈ rs → f ∈ fs ∧ ∃ q, rowFamily f = some (c, x, q)

private theorem collect {fs : List Fact} {rs : List Row} {f : Fact} {c : RangeClause}
    {x : String} {q : Term} {a : Der.Atom} {js : List Nat}
    (old : Collected fs rs) (mem : f ∈ fs) (found : rowFamily f = some (c, x, q)) :
    Collected fs ((f, c, x, a, js) :: rs) := by
  intro g d y b ks hit
  rcases List.mem_cons.mp hit with eq | tail
  · cases eq; exact ⟨mem, q, found⟩
  · exact old g d y b ks tail

private def FromFacts (s t : State σ) : Prop :=
  (∃ fs, t = { s with facts := fs }) ∧ ∀ g ∈ t.facts, Origin s.facts g

private theorem insert {g : Fact} (old : FromFacts s t) (newFact : Origin s.facts g) :
    FromFacts s (t.addFact g.id g.cond g.stated g.source g.route) := by
  obtain ⟨⟨fs, rfl⟩, prev⟩ := old
  unfold State.addFact
  split
  · exact ⟨⟨_, rfl⟩, prev⟩
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro h mem
  rcases List.mem_append.mp mem with m | m
  · exact prev h m
  · rw [List.mem_singleton.mp m]; exact newFact

private theorem selection (picked : rowProblem s o = some t) : FromFacts s t := by
  unfold rowProblem at picked
  dsimp only at picked
  split at picked
  · cases picked
    exact ⟨⟨_, rfl⟩, fun _ h => Or.inl h⟩
  unfold selectedFamilies at picked
  dsimp only at picked
  obtain ⟨_, _, picked⟩ := Option.bind_eq_some_iff.mp picked
  obtain ⟨_, _, picked⟩ := Option.bind_eq_some_iff.mp picked
  obtain ⟨⟨_, _⟩, _, picked⟩ := Option.bind_eq_some_iff.mp picked
  obtain ⟨⟨rows, _⟩, gather, picked⟩ := Option.bind_eq_some_iff.mp picked
  have origins : Collected s.facts rows := by
    refine loop_keeps (fun p => Collected s.facts p.1) gather ?_ ?_
    · intro _ _ _ _ _ h; cases h
    rintro ⟨f, c, x, q⟩ mem ⟨rs, produced⟩ z old step
    obtain ⟨g, hg, eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨v, found, pair⟩ := Option.map_eq_some_iff.mp eq
    cases pair
    dsimp only at step
    split at step
    · split at step
      · split at step
        · obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
          obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
          cases step
          exact collect old hg found
        · cases step; exact old
      · cases step; exact old
    · cases step; exact old
  obtain ⟨_, run, last⟩ := Option.bind_eq_some_iff.mp picked
  cases last
  refine loop_keeps (FromFacts s) run ⟨⟨_, rfl⟩, fun _ h => Or.inl (List.mem_filter.mp h).1⟩ ?_
  rintro ⟨f, c, x, a, js⟩ mem y z old step
  obtain ⟨hf, q, found⟩ := origins f c x a js (List.mem_reverse.mp mem)
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, inner, last⟩ := Option.bind_eq_some_iff.mp step
  cases last
  refine loop_keeps (FromFacts s) inner old ?_
  intro j hj u w prev given
  cases given
  exact insert (g := quotientInstance f c x j) prev
    (Or.inr ⟨f, hf, c, x, q, j, found, of_decide_eq_true (List.mem_filter.mp hj).2, rfl⟩)

theorem origin (picked : rowProblem s o = some t) {g : Fact} (mem : g ∈ t.facts) :
    Origin s.facts g := (selection picked).2 g mem

theorem selected_facts (picked : rowProblem s o = some t) :
    ∃ fs, t = { s with facts := fs } := (selection picked).1

end Kernel.QuotientProof
