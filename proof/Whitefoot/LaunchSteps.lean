module

public import Whitefoot.QuotientProof
public import Whitefoot.SiteJudgesProof
public import Whitefoot.LaunchAnswers

/-! # Separation steps at the two entries and at the two accesses [PAR-3]

Formation checks even the steps inactive at this instance. Only the
remaining steps need sources, all from the same entering frame. -/

@[expose] public section


namespace Kernel.CertifiedAt

open RelSubst

variable {src : Source} {prm : RowParams} {l : CertifiedAt} {r : SoloReads src}
  {st : State (siteStateSetting src)} {f : RelFrame (siteStateSetting src).toRelSetting}
  {w : SValuation}

/-- A lexical range is stored over value names. Its instance reads the
bindings installed by `named` for those values. -/
def LexicalInputs (st : State (siteStateSetting src))
    (f : RelFrame (siteStateSetting src).toRelSetting) (w : SValuation)
    (c : RangeClause) (xs : List String) (args : List Term) : Prop :=
  let m := xs.map fun x => (x, Term.name (heldName x))
  let values := frameOf (siteStateSetting src) st (evalAll (siteStateSetting src) w st) f.entry f.now f.history
  StatedOver (· ∈ xs) (.range c) ∧
  (∀ x ∈ xs, NRT values f x (img m x)) ∧
  ∀ actual, (Stated.range c).substMany m = .range actual →
    LaunchRange.InstanceInputs (siteStateSetting src) f actual args

private theorem lexical {c : RangeClause} {xs : List String} {name id : String}
    {args : List Term} {out : Stated}
    (ints : (siteStateSetting src).toRelSetting.IntsHaveNoParts)
    (model : ModelsUnder (siteStateSetting src) st f w)
    (found : heldRange st name id = some (c, xs))
    (inputs : LexicalInputs st f w c xs args)
    (got : (match (Stated.range c).substMany (xs.map fun x => (x, .name (heldName x))) with
      | .range actual => (NamedFact.range actual).instanceAt? args
      | .rel _ => none) = some out) : Holds (siteStateSetting src).toRelSetting f out := by
  unfold heldRange at found
  obtain ⟨g, hit, found⟩ := Option.bind_eq_some_iff.mp found
  have mem := List.mem_of_find?_eq_some hit
  have ok : (g.id == id && g.plain) = true :=
    List.find?_some (p := fun a : Fact => a.id == id && a.plain) hit
  have plain := (Bool.and_eq_true_iff.mp ok).2
  have both : g.cond = [] ∧ g.route = none := by simpa [Fact.plain] using plain
  obtain ⟨cond, route⟩ := both
  have facts := model.2.2.2.2.2.2
  have held := (facts g mem (by rw [cond]; rfl)).1 (by unfold Fact.Selected; rw [route]; trivial)
  cases hg : g.stated with
  | rel _ => simp [hg] at found
  | range a =>
    rw [hg] at held
    simp only [hg] at found
    split at found
    · cases found
      obtain ⟨scope, names, values⟩ := inputs
      have saved := holds_subst_on (F1 := frameOf (siteStateSetting src) st (evalAll (siteStateSetting src) w st) f.entry f.now f.history)
        (F2 := f) (TOk := NoEntry) ⟨rfl, rfl, rfl⟩ _ names (.range c)
        ⟨scope.1, fun q hq => (scope.2 q hq).2⟩ held
      split at got
      · rename_i actual eq
        obtain ⟨⟨ctx, form⟩, distinct, argsInt⟩ := values actual eq
        rw [eq] at saved
        change (if args.length == actual.binders.length then
          some (rangeInstance actual [] args) else none) = some out at got
        split at got
        · rename_i count
          cases got
          exact formedRangeInstanceSound _ f ctx .localInvariant actual args (by decide)
            form ints distinct (eq_of_beq count) argsInt saved
        · cases got
      · cases got
    · cases found

/-- Sources for a held step are requested only on the lookup branch
that returned the instance. -/
def NamedInputs (l : CertifiedAt) (prm : RowParams) (r : SoloReads src)
    (st : State (siteStateSetting src)) (f : RelFrame (siteStateSetting src).toRelSetting)
    (w : SValuation) : NamedFact → List Term → Prop
  | .range c, args =>
    ∀ pair, (l.ranges prm src).find? (·.1.name == c.name) = some pair →
      ∀ a xs, heldRange st c.name pair.2 = some (a, xs) → LexicalInputs st f w a xs args
  | .typeRange b c, v :: args =>
    st.WellFormed = true ∧ l.CapturedInputs r prm st f b c v args
  | _, _ => True

structure StepInputs (l : CertifiedAt) (prm : RowParams) (r : SoloReads src)
    (st : State (siteStateSetting src)) (f : RelFrame (siteStateSetting src).toRelSetting)
    (w : SValuation) (s : FormedStep) : Prop where
  named : ∀ fact args, s.named = some (fact, args) →
    ((l.settingWith prm src r).held st fact args).isSome = true → NamedInputs l prm r st f w fact args
  reads : s.heldInstance (l.settingWith prm src r) st = none →
    let o := Obligation.holds .localInvariant 0 s.derived none
    frameReads (siteStateSetting src) f o.rootReads = true ∧
      FrameSources (siteStateSetting src) st w f o.readUses
  scale : ∀ m e k, s.scaled = some (m, e, k) →
    FoldInputs (l.settingWith prm src r) st f m e ∧ ScaleInputs (l.scope prm src) f s m

theorem loop_keeps {α β : Type} {xs : List α} {init out : β}
    {step : α → β → Option (ForInStep β)} (P : β → Prop)
    (run : forIn xs init step = some out) (start : P init)
    (kept : ∀ x ∈ xs, ∀ y z, P y → step x y = some z → match z with
      | .yield t | .done t => P t) : P out := by
  revert run start kept
  induction xs generalizing init with
  | nil =>
    intro run start _
    cases run
    exact start
  | cons x xs ih =>
    intro run start kept
    rw [List.forIn_cons] at run
    obtain ⟨z, hz, rest⟩ := Option.bind_eq_some_iff.mp run
    have next := kept x List.mem_cons_self init z start hz
    cases z with
    | done t => cases rest; exact next
    | yield t => exact ih rest next fun a ha => kept a (List.mem_cons_of_mem _ ha)

/-- Selecting quotient instances changes only the facts. In particular the
frame still reads the same roots and the same reference targets. -/
theorem selected_facts {σ : StateSetting} {s t : State σ} {o : Obligation}
    (selected : rowProblem s o = some t) : ∃ fs, t = { s with facts := fs } := by
  unfold rowProblem at selected
  dsimp only at selected
  split at selected
  · cases selected
    exact ⟨_, rfl⟩
  unfold selectedFamilies at selected
  dsimp only at selected
  obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨_, _, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨⟨_, _⟩, _, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨⟨_, _⟩, _, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨_, run, last⟩ := Option.bind_eq_some_iff.mp selected
  cases last
  let P := fun u : State σ => ∃ fs, u = { s with facts := fs }
  refine loop_keeps P run ⟨_, rfl⟩ ?_
  rintro ⟨fact, clause, var, a, js⟩ _ y z start step
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, inner, last⟩ := Option.bind_eq_some_iff.mp step
  cases last
  refine loop_keeps P inner start ?_
  rintro j _ _ z ⟨fs, rfl⟩ given
  cases given
  dsimp only [P, State.addFact]
  split <;> exact ⟨_, rfl⟩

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

/-- Question selection preserves the same frame and valuation. Only
the truth of the selected facts can require new semantic evidence. -/
theorem selectedModel {σ : StateSetting} {s t : State σ} {o : Obligation}
    {fr : RelFrame σ.toRelSetting} {sv : SValuation}
    (selected : rowProblem s o = some t) (model : ModelsUnder σ s fr sv)
    (changed : t ≠ s → FactsHold σ t sv fr.entry fr.now fr.history) :
    ModelsUnder σ t fr sv := by
  by_cases same : t = s
  · exact same.symm ▸ model
  have valid := changed same
  obtain ⟨fs, rfl⟩ := selected_facts selected
  obtain ⟨choices, bound, names, typed, roots, agree, _⟩ := model
  exact ⟨choices, bound, names, typed, roots, agree, valid⟩

theorem selectedSources {σ : StateSetting} {s t : State σ} {o : Obligation}
    {fr : RelFrame σ.toRelSetting} {sv : SValuation} {us : List ReadUse}
    (selected : rowProblem s o = some t) (sources : FrameSources σ s sv fr us) :
    FrameSources σ t sv fr us := by
  obtain ⟨fs, rfl⟩ := selected_facts selected
  exact sources_facts fs sources

theorem stepAt (laws : StateLaws (siteStateSetting src))
    (ints : (siteStateSetting src).toRelSetting.IntsHaveNoParts)
    (model : ModelsUnder (siteStateSetting src) st f w)
    (constants : ConstantsInStore (siteStateSetting src).toRelSetting f)
    {s : FormedStep} (inputs : StepInputs l prm r st f w s)
    (facts : s.heldInstance (l.settingWith prm src r) st = none →
      ∀ t, rowProblem st (.holds .localInvariant 0 s.derived none) = some t → t ≠ st →
        FactsHold (siteStateSetting src) t w f.entry f.now f.history) :
    CertStepAt (l.settingWith prm src r) (l.scope prm src) st f s := by
  refine ⟨?_, ?_, inputs.scale⟩
  · intro fact args out named got
    have source := inputs.named fact args named (by rw [got]; rfl)
    cases fact with
    | typeRel _ _ _ => cases got
    | typeRange b c =>
      cases args with
      | nil => cases got
      | cons v args => exact l.held_selected r laws ints source.1 model source.2 got
    | range c =>
      simp only [settingWith] at got
      obtain ⟨pair, hit, got⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨⟨a, xs⟩, found, got⟩ := Option.bind_eq_some_iff.mp got
      exact lexical ints model found (source pair hit a xs found) got
  · intro missing proved
    obtain ⟨reads, sources⟩ := inputs.reads missing
    let o := Obligation.holds .localInvariant 0 s.derived none
    change (rowProblem st o).any (fun t => ObligationProblem.derives t o) = true at proved
    cases selected : rowProblem st o with
    | none => simp [selected] at proved
    | some t =>
      rw [selected] at proved
      exact ObligationProblem.derives_sound laws t o f w proved
        (selectedModel selected model (facts missing t selected)) reads
        (selectedSources selected sources) constants

theorem stepsAtEntry {R : SoloReader src} {j : StepJudge} {b : Bool}
    {steps : List ProofUse} {rels : List Stated}
    (reader : R (l.pair.key false) = some r) (entry : l.stateWith prm src r = some st)
    (judge : l.judge prm src R = some j) (ok : judgeProofSteps j b steps = .ok rels)
    (laws : StateLaws (siteStateSetting src))
    (ints : (siteStateSetting src).toRelSetting.IntsHaveNoParts)
    (model : ModelsUnder (siteStateSetting src) st f w)
    (constants : ConstantsInStore (siteStateSetting src).toRelSetting f)
    (inputs : ∀ formed, formSteps (l.settingWith prm src r) (l.scope prm src) steps = .ok formed →
      ∀ s ∈ formed, inactiveStep src (SiteTypes.read src) (l.scope prm src) s = false →
        StepInputs l prm r st f w s ∧
          (s.heldInstance (l.settingWith prm src r) st = none →
            ∀ t, rowProblem st (.holds .localInvariant 0 s.derived none) = some t → t ≠ st →
              FactsHold (siteStateSetting src) t w f.entry f.now f.history)) :
    ∀ q ∈ rels, Holds (siteStateSetting src).toRelSetting f q := by
  unfold CertifiedAt.judge at judge
  obtain ⟨r', hr, judge⟩ := Option.bind_eq_some_iff.mp judge
  cases Option.some.inj (hr.symm.trans reader)
  obtain ⟨st', hs, judge⟩ := Option.bind_eq_some_iff.mp judge
  cases Option.some.inj (hs.symm.trans entry)
  cases judge
  obtain ⟨active, form, derived⟩ := cert_judge_ok ok
  change (formSteps (l.settingWith prm src r) (l.scope prm src) steps).map
    (fun ss => ss.filter fun s => !inactiveStep src (SiteTypes.read src) (l.scope prm src) s) = .ok active at form
  cases eq : formSteps (l.settingWith prm src r) (l.scope prm src) steps with
  | error e => rw [eq] at form; cases form
  | ok formed =>
    rw [eq] at form
    cases form
    refine cert_steps_of_subset _ _ _ f eq (fun _ hs => (List.mem_filter.mp hs).1) derived ?_
    intro s hs
    obtain ⟨mem, active⟩ := List.mem_filter.mp hs
    obtain ⟨given, facts⟩ := inputs formed eq s mem (by simpa using active)
    exact stepAt laws ints model constants given facts

/-- A selected ordinary step needs no independent interpretation of its
instances. Held and scaled steps still use their own inputs at entry. -/
theorem stepsAtPublishedEntry {R : SoloReader src} {j : StepJudge} {b : Bool}
    {steps : List ProofUse} {rels : List Stated}
    (reader : R (l.pair.key false) = some r) (entry : l.stateWith prm src r = some st)
    (judge : l.judge prm src R = some j) (ok : judgeProofSteps j b steps = .ok rels)
    (laws : StateLaws (siteStateSetting src))
    (ints : (siteStateSetting src).toRelSetting.IntsHaveNoParts)
    (model : ModelsUnder (siteStateSetting src) st f w)
    (constants : ConstantsInStore (siteStateSetting src).toRelSetting f)
    (published : QuotientProof.Published st.facts)
    (inputs : ∀ formed, formSteps (l.settingWith prm src r) (l.scope prm src) steps = .ok formed →
      ∀ s ∈ formed, inactiveStep src (SiteTypes.read src) (l.scope prm src) s = false →
        StepInputs l prm r st f w s) :
    ∀ q ∈ rels, Holds (siteStateSetting src).toRelSetting f q := by
  refine stepsAtEntry reader entry judge ok laws ints model constants ?_
  intro formed eq s mem active
  refine ⟨inputs formed eq s mem active, ?_⟩
  intro _ t selected _
  exact QuotientProof.selected_hold selected published model.2.2.2.2.2.2

#print axioms stepsAtPublishedEntry

/-- The access frame may add names. Only names used by a step have
to keep their bindings in the same stores and history. -/
theorem stepsAtAccess {σ : RelSetting} (entry : RelFrame σ) (roots : List (RootEntry σ))
    {rels : List Stated} (steps : ∀ q ∈ rels, Holds σ entry q)
    (names : ∀ q ∈ rels, q.scoped = true ∧ ∀ x ∈ q.names,
      entry.lookup x = ({ entry with roots } : RelFrame σ).lookup x) :
    ∀ q ∈ rels, Holds σ { entry with roots } q := by
  intro q h
  obtain ⟨scope, same⟩ := names q h
  exact (StateProof.holds_roots entry roots q
    (StateProof.statedAgree_of_names roots entry q scope same)).mp (steps q h)

#print axioms stepsAtEntry
#print axioms stepsAtAccess

end Kernel.CertifiedAt
