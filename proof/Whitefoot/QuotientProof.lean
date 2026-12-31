module

public import Whitefoot.ObligationProblem.DerivesProof
public import Whitefoot.SiteStates
public import Whitefoot.CertProofs

/-! # Specializing the quotient families of a site [DER-1, OP-17]

The choice of a trigger affects which indices are tried. Only the final
filter and the original family determine whether an instance is true. -/

@[expose] public section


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

abbrev Row := Fact × RangeClause × String × Der.Atom × List Nat

def Collected (fs : List Fact) (rs : List Row) : Prop :=
  ∀ f c x a js, (f, c, x, a, js) ∈ rs → f ∈ fs ∧ ∃ q, rowFamily f = some (c, x, q)

private theorem collect {fs : List Fact} {rs : List Row} {f : Fact} {c : RangeClause}
    {x : String} {q : Term} {a : Der.Atom} {js : List Nat}
    (old : Collected fs rs) (mem : f ∈ fs) (found : rowFamily f = some (c, x, q)) :
    Collected fs ((f, c, x, a, js) :: rs) := by
  intro g d y b ks hit
  rcases List.mem_cons.mp hit with eq | tail
  · cases eq; exact ⟨mem, q, found⟩
  · exact old g d y b ks tail

def FromFacts (s t : State σ) : Prop :=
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
    refine loop_keeps (fun p : List Row × List Der.Impl => Collected s.facts p.1) gather ?_ ?_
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

/-- The recognizer alone checks neither the limits nor the positions
in which the clause uses its integer variable. -/
def Published (fs : List Fact) : Prop :=
  ∀ f ∈ fs, ∀ c x q, rowFamily f = some (c, x, q) →
    c.binders = [⟨x, tK 0, tK (2 ^ 64)⟩] ∧ ∀ r ∈ c.guards ++ c.concl, CertRelOk [x] r

theorem recognized {f : Fact} {c : RangeClause} {x : String} {q : Term}
    (h : rowFamily f = some (c, x, q)) : f.source = .row ∧ f.stated = .range c := by
  unfold rowFamily at h
  split at h
  · rename_i _ src stmt
    split at h
    · cases h; exact ⟨src, stmt⟩
    · cases h
  · cases h

theorem instance_holds {ρ : RelSetting} {fr : RelFrame ρ} {f : Fact} {c : RangeClause}
    {x : String} {j : Nat}
    (bounds : c.binders = [⟨x, tK 0, tK (2 ^ 64)⟩])
    (ok : ∀ r ∈ c.guards ++ c.concl, CertRelOk [x] r)
    (lt : j < 2 ^ 64) (holds : holdsRange ρ fr c) :
    Holds ρ fr (quotientInstance f c x j).stated := by
  unfold holdsRange at holds
  rw [bounds, holdsFrom] at holds
  obtain ⟨lo, hi, hlo, hhi, body⟩ := holds
  change some (0 : Int) = some lo at hlo
  change some ((2 : Int) ^ 64) = some hi at hhi
  cases hlo
  cases hhi
  have upper : (j : Int) < 2 ^ 64 := by omega
  have atIndex := body j (Int.natCast_nonneg _) upper
  have agree : CertAgree ρ fr [x] [(x, (j : Int))] [(x, tK j)] :=
    cert_agree_cons (x := x) (v := tK j) (z := j) cert_agree_nil (by simp) rfl
  intro r' hr' defined guards
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  have valid := ok r (List.mem_append.mpr (.inr hr))
  have conclusion := atIndex r hr
  rw [← cert_subst_rel agree r valid]
  apply conclusion
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨g, hg, read⟩ := List.mem_flatMap.mp ht
      exact cert_defined_rel agree g (ok g (List.mem_append.mpr (.inl hg)))
        (fun w hw => defined w (List.mem_append.mpr (.inl (List.mem_flatMap.mpr
          ⟨g.substMany [(x, tK j)], List.mem_map.mpr ⟨g, hg, rfl⟩, hw⟩)))) t read
    · exact cert_defined_rel agree r valid
        (fun w hw => defined w (List.mem_append.mpr (.inr hw))) t ht
  · intro g hg
    change evalRel ρ (certFrame fr [(x, (j : Int))]) g = some true
    rw [cert_subst_rel agree g (ok g (List.mem_append.mpr (.inl hg)))]
    exact guards _ (List.mem_map.mpr ⟨g, hg, rfl⟩)

/-- The frame and choices used to evaluate the route and its condition
are those of the original facts, even for a second-round instance. -/
theorem selected_hold {v : SValuation} {entry now : Store} {history : σ.History}
    (picked : rowProblem s o = some t) (published : Published s.facts)
    (holds : FactsHold σ s v entry now history) :
    FactsHold σ t v entry now history := by
  obtain ⟨fs, rfl⟩ := selected_facts picked
  intro g mem active
  rcases origin picked mem with old | ⟨f, hf, c, x, q, j, found, lt, rfl⟩
  · exact holds g old active
  obtain ⟨bounds, ok⟩ := published f hf c x q found
  obtain ⟨src, stmt⟩ := recognized found
  constructor
  · intro selected
    have family := (holds f hf active).1 selected
    rw [stmt] at family
    exact instance_holds (f := f) bounds ok lt family
  · intro ty
    change f.source = .type at ty
    rw [src] at ty
    cases ty

theorem sources_facts {σ : StateSetting} {s : State σ} {v : SValuation}
    {f : RelFrame σ.toRelSetting} {us : List ReadUse} (fs : List Fact)
    (sources : FrameSources σ s v f us) : FrameSources σ { s with facts := fs } v f us := by
  have targets : ∀ n x, ({ s with facts := fs } : State σ).targetsOf n x = s.targetsOf n x := by
    unfold State.targetsOf
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      simp only [State.targetsVia, ih]
      rfl
  refine ⟨sources.1, fun u hu => ⟨(sources.2 u hu).1, ?_⟩⟩
  intro entry sel r ver root version reads
  unfold State.readsTarget State.singleTarget State.hasAlternatives at reads
  simp only [targets] at reads
  obtain ⟨e, ty, lookup, referent, selected⟩ :=
    (sources.2 u hu).2 entry sel r ver root version reads
  refine ⟨e, ty, lookup, referent, ?_⟩
  unfold SelectedSource
  simp only [targets]
  exact selected

variable {v : SValuation} {fr : RelFrame σ.toRelSetting}

theorem selected_sources {us : List ReadUse} (picked : rowProblem s o = some t)
    (sources : FrameSources σ s v fr us) : FrameSources σ t v fr us := by
  obtain ⟨fs, rfl⟩ := selected_facts picked
  exact sources_facts fs sources

theorem selected_model (picked : rowProblem s o = some t) (published : Published s.facts)
    (model : ModelsUnder σ s fr v) : ModelsUnder σ t fr v := by
  obtain ⟨_, rfl⟩ := selected_facts picked
  obtain ⟨choices, bound, names, typed, roots, agree, valid⟩ := model
  exact ⟨choices, bound, names, typed, roots, agree, selected_hold picked published valid⟩

/-- Local soundness needs the publication invariant only at this state. -/
theorem row_sound (laws : StateLaws σ) (published : Published s.facts)
    (proved : rowDerives s o = true) (model : ModelsUnder σ s fr v)
    (reads : frameReads σ fr o.rootReads = true) (sources : FrameSources σ s v fr o.readUses)
    (constants : ConstantsInStore σ.toRelSetting fr) : ObligationHolds σ.toRelSetting fr o := by
  unfold rowDerives at proved
  cases picked : rowProblem s o with
  | none => simp [picked] at proved
  | some t =>
    rw [picked] at proved
    exact ObligationProblem.derives_sound laws t o fr v proved
      (selected_model picked published model) reads (selected_sources picked sources) constants

#print axioms origin
#print axioms selected_hold
#print axioms row_sound

end Kernel.QuotientProof
