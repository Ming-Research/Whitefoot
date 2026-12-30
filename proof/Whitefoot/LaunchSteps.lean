import Whitefoot.SiteJudgesProof
import Whitefoot.LaunchAnswers

/-! # Separation steps at the two entries and at the two accesses [PAR-3]

Formation checks even the steps inactive at this instance. Only the
remaining steps need sources, all from the same entering frame. -/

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
  | .typeRange .., v :: args =>
    st.WellFormed = true ∧ ∀ hs, r.captured.get = some hs → ∀ h ∈ hs,
      LaunchRange.BoundReads (siteStateSetting src) f h ∧ ReadMapProof.StatedShaped h.fact.stated ∧
      ∀ subs actual, h.indices st v = some subs → h.savedRange (siteStateSetting src) = some actual →
        LaunchRange.InstanceInputs (siteStateSetting src) f actual (subs ++ args)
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
    FoldAt (l.settingWith prm src r) st f ∧ ScaleInputs (l.scope prm src) f s m

theorem stepAt (laws : StateLaws (siteStateSetting src))
    (ints : (siteStateSetting src).toRelSetting.IntsHaveNoParts)
    (model : ModelsUnder (siteStateSetting src) st f w)
    (constants : ConstantsInStore (siteStateSetting src).toRelSetting f)
    {s : FormedStep} (inputs : StepInputs l prm r st f w s) :
    CertStepAt (l.settingWith prm src r) (l.scope prm src) st f s := by
  refine ⟨?_, ?_, inputs.scale⟩
  · intro fact args out named got
    have source := inputs.named fact args named (by rw [got]; rfl)
    cases fact with
    | typeRel _ _ _ => cases got
    | typeRange b c =>
      cases args with
      | nil => cases got
      | cons v args => exact l.held_type_range r laws ints source.1 model source.2 got
    | range c =>
      simp only [settingWith] at got
      obtain ⟨pair, hit, got⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨⟨a, xs⟩, found, got⟩ := Option.bind_eq_some_iff.mp got
      exact lexical ints model found (source pair hit a xs found) got
  · intro missing proved
    obtain ⟨reads, sources⟩ := inputs.reads missing
    exact ObligationProblem.derives_sound laws st (.holds .localInvariant 0 s.derived none) f w
      proved model reads sources constants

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
        StepInputs l prm r st f w s) :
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
    exact stepAt laws ints model constants (inputs formed eq s mem (by simpa using active))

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
