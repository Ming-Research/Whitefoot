module

public import Whitefoot.StateProof.Measures

/-!
# What covers a state with its measures covers the state (part L8, #2124)

`State.readMeasures` ends each point's rule with values and facts that a
statement's acts know nothing of. `measuresCover` carries a covering of the
state before to the state after. The other direction needs no premise: the
state before has fewer facts and its values keep their contents, and no entry
version is added (`readMeasures_kept`). So what is known of the acts' own state
holds at the point they lead to (`measured_covers`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Extend

open Growing ValueActs

variable {σ : StateSetting}

theorem measureRead_kept (st : State σ) (y m source : String) :
    Kept st (st.measureRead (st.unused ("measure " ++ (m ++ " of " ++ y))) y m true source) := by
  obtain ⟨_, has, _⟩ := unused_apart st ("measure " ++ (m ++ " of " ++ y)) []
  have first : "measure ".toList = 'm' :: ['e', 'a', 's', 'u', 'r', 'e', ' '] := by decide
  exact (measureRead_spec st _ y m has (unused_ne_entry st [] (c := 'm')
    (cs := ['e', 'a', 's', 'u', 'r', 'e', ' '] ++ (m ++ " of " ++ y).toList)
    (by rw [String.toList_append, first]; rfl) (by decide)) true source).kept

theorem measuresRead_kept : ∀ (n : Nat) (todo : List (String × String)) (st : State σ),
    Kept st (st.measuresRead n todo)
  | 0, _, st => .refl st
  | _ + 1, [], st => .refl st
  | n + 1, (y, m) :: todo, st => by
    unfold State.measuresRead
    dsimp only
    split
    · exact (measureRead_kept st y m _).trans (measuresRead_kept n _ _)
    · exact measuresRead_kept n _ _

theorem kept_foldl {α : Type} {g : State σ → α → State σ} (each : ∀ s a, Kept s (g s a)) :
    ∀ (l : List α) (s : State σ), Kept s (l.foldl g s)
  | [], s => .refl s
  | a :: l, s => by
    rw [List.foldl_cons]
    exact (each s a).trans (kept_foldl each l (g s a))

theorem measuresRestated_kept (st : State σ) : Kept st st.measuresRestated := by
  unfold State.measuresRestated
  refine kept_foldl (fun s f => ?_) _ _
  dsimp only
  split
  · split
    · exact addFact_kept _ _ _ _ _ _
    · exact .refl s
  · exact .refl s

theorem readMeasures_kept (st : State σ) : Kept st st.readMeasures := by
  unfold State.readMeasures
  split
  · exact .refl st
  · exact (measuresRead_kept _ _ st).trans (measuresRestated_kept _)

/-- An arrival a larger state covers is covered by the smaller one, where the
larger has its roots, joins, formals and names and no other entry version. -/
theorem covers_back {st T : State σ} {a : ArrivalAt σ} {v : SValuation} (hw : st.WellFormed = true)
    (hw' : T.WellFormed = true) (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes) (facts : ∀ f ∈ st.facts, f ∈ T.facts)
    (hk : Kept st T) (hc : CoversUnder σ T a v) : CoversUnder σ st a v := by
  obtain ⟨took, places, chosen, roots, hold⟩ := hc
  have entries : ∀ x, st.has (entryVerName x) = true ∨ T.has (entryVerName x) = false := by
    intro x
    cases hx : T.has (entryVerName x) with
    | false => exact .inr rfl
    | true => exact .inl (hk.entry x hx)
  have versionHas : ∀ {x}, st.isVer x = true → st.has x = true := by
    intro x is
    unfold State.isVer at is
    unfold State.has
    cases node : st.node? x with
    | none => rw [node] at is; cases is
    | some _ => rfl
  refine ⟨took, places, fun e he => ?_, fun r mem => ?_, fun fact mem on => ?_⟩
  · exact chosen e (by rw [hk.joins]; exact he)
  · obtain ⟨root, ver⟩ := r
    obtain ⟨p, at_, agrees⟩ := roots (root, ver) (by rw [hk.roots]; exact mem)
    refine ⟨p, at_, ?_⟩
    have verIs : st.isVer ver = true := wf_rootVer hw (root, ver) mem
    have verHas := versionHas verIs
    have content := content_cases v hw hw' hsub (Or.inl verHas)
    have type := tyOf_cases hw hw' hsub (Or.inl verHas)
    unfold RootAgreement at agrees ⊢
    dsimp only at agrees ⊢
    rw [hk.formal? root] at agrees
    cases formal : st.formal? root with
    | none =>
      rw [formal] at agrees
      obtain ⟨now, typed, entry⟩ := agrees
      refine ⟨by rw [← content]; exact now, fun h ty got is => typed h ty got (by rw [type]; exact is), fun has => ?_⟩
      obtain ⟨before, typed⟩ := entry (has_of_sub hsub has)
      have content := content_cases v hw hw' hsub (Or.inl has)
      have type := tyOf_cases hw hw' hsub (Or.inl has)
      exact ⟨by rw [← content]; exact before, fun h ty got is => typed h ty got (by rw [type]; exact is)⟩
    | some d =>
      rw [formal] at agrees
      obtain ⟨entryIs, capture⟩ := wf_known hw (root, d) (known_of_formal formal)
      have entryHas := versionHas entryIs
      exact formalAgreement_of_lookups (st := T) (st' := st)
        (fun x _ => ⟨tyOf_cases hw hw' hsub (entries x), content_cases v hw hw' hsub (entries x)⟩)
        (content_cases v hw hw' hsub (Or.inl (has_of_isVal capture)))
        (content_cases v hw hw' hsub (entries d.parameter))
        (contentValue_cases v hw hw' hsub (Or.inl entryHas))
        (contentValue_cases v hw hw' hsub (Or.inl verHas))
        (tyOf_cases hw hw' hsub (Or.inl entryHas)) type entryIs verIs agrees
  · obtain ⟨holds, typed, exitOk⟩ := hold fact (facts fact mem) on
    have formed := (wf_parts hw).2.2.2 fact mem
    refine ⟨fun selected => (holds_sub v hw hw' hsub a.entry a.store a.history fact.stated formed.1 formed.2).2
      (holds ?_), fun isType x named value => ?_, ?_⟩
    · have reads : st.routeReads fact.route = true := by
        have hw := hw
        simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at hw
        exact (hw.2.1.2 fact mem).1
      unfold Fact.Selected at selected ⊢
      cases route : fact.route with
      | none => trivial
      | some p =>
        obtain ⟨x, tag⟩ := p
        rw [route] at selected reads
        simp only [State.routeReads, Bool.and_eq_true] at reads
        exact (holds_sub v hw hw' hsub a.entry a.store a.history (routeTest x tag) reads.2 rfl).1 selected
    · have has := has_of_isVal value
      rw [← content_cases v hw hw' hsub (Or.inl has)]
      exact typed isType x named (by rw [isVal_cases hw hw' hsub (Or.inl has)]; exact value)
    · exact (exitDefined_of_agreement hw (wf_parts hw').1 hsub (content_sub v hw hw' hsub) mem).symm.trans exitOk

theorem measured_covers (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (hc : CoversUnder σ st.readMeasures a v) : CoversUnder σ st a v :=
  have more := readMeasures_more hl (wellFormed_iff.1 hw)
  covers_back hw more.wf.wellFormed more.quiet.adds.nodes more.quiet.adds.facts (readMeasures_kept st) hc

end Extend
end StateProof
end Kernel
