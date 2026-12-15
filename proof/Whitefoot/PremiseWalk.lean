import Whitefoot.PremiseFormsProof
import Whitefoot.ConcurrencyLemmas

/-!
# What a walk of every interleaving gives part L12's per-machine premises

A walk under one environment `e₀` with every order open, whose test at each
machine gives `premisesAt` (`PremiseForms.lean`), and every one of whose
strands that reads the implementation's choice reads it at one key `k₀`,
speaks of every environment `env` that chooses at `k₀` as `e₀` does
(`PremisesWalked.of_walk`): every machine an execution under `env` reaches,
with its orders or with every order open, passes `premisesAt`
(`PremisesWalked.reached`), since a step the inputs allow is one with every
order open (`openOrdersAllowEveryStep`) and the walk under `env` with every
order open is the walk under `e₀` (`walk_unordered_choice`). A member's run
alone, overlapping nothing, takes only steps an execution under `env` with
every order open takes, since only the root strand reads the choice
(`rootChoosesAt`) and no member is the root (`PremisesWalked.solo`): so its
machines pass `premisesAt` too, with no walk of their own.

From the forms' soundness (`PremiseFormsProof.lean`) this gives part L12's
per-machine premises at every machine an execution under `env` reaches:
`StepsFaithful`, `CellsLawfulIn`, `ObligationsSound`, the members done at a
final where the trusted base reports no exhaustion (`PremisesWalked.finals`:
a machine with a step no order blocks is final under no such environment),
and the parts of `MemberFacts` that are facts of the execution (`names`,
`sites`, `resources`).

Nothing here formalizes a sentence of the specification: it is proof
machinery for part L14's first case of automatic overlap.
-/

namespace Kernel

variable {C P Q α : Type} [Code C P]

section

variable {c : C} {J : Judges Q} {S : SitesOf Q} {e₀ : Env} {k₀ : StrandId × Nat}

theorem premisesAt_parts {m : Machine P} (h : premisesAt c J S e₀ k₀ m = true) :
    checkedAt c e₀ k₀ m = true ∧ rootChoosesAt c k₀ m = true ∧ readsNoInput c m = true ∧
      sitesAtChoice e₀ J S c m = true ∧ rowsStayLocalAt c e₀.unordered m = true ∧
      handlesCountedAt m = true ∧ noCellsAt c m = true ∧ coveredInB S m = true ∧ copyNamesAt c m = true ∧
      soloRowsAt c e₀.unordered m = true ∧ doneOrInnerStepB c e₀.unordered m = true ∧ resourcesB m = true := by
  simpa only [premisesAt, Bool.and_eq_true, and_assoc] using h

/-- Every machine a true walk under `e₀` stands for passes its test: under
an environment that chooses at `k₀` as `e₀` does, every machine an execution
with every order open reaches. -/
theorem node_of_walk {node : Machine P → Bool} {carry : α → Machine P → α} {leaf : α → Machine P → Bool}
    {n : Nat} {a : α} (hw : walk c e₀.unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true → premisesAt c J S e₀ k₀ x = true) {env : Env}
    (hk : env.overlap k₀.1 k₀.2 = e₀.overlap k₀.1 k₀.2) {m : Machine P}
    (hr : Reaches c env.unordered (Machine.start c) m) : node m = true := by
  have hagree : ∀ x, node x = true → inputFree c x = true ∧ ∀ st ∈ x.strands, ∀ k',
      choiceKey c x st = some k' → env.overlap k'.1 k'.2 = e₀.overlap k'.1 k'.2 := by
    intro x hx
    obtain ⟨hin, _, hch⟩ := checkedAt_parts x (premisesAt_parts (hnode x hx)).1
    refine ⟨hin, fun st hst k' hk' => ?_⟩
    rw [key_of_choiceAt hch hst hk']
    exact hk
  have he : walk c env.unordered node carry leaf n a (Machine.start c) = true := by
    rw [walk_unordered_choice hagree]
    exact hw
  exact walk_reaches he hr

end

/-- What a walk under `e₀` gives an environment `env` that chooses at `k₀`
as `e₀` does: every machine an execution under `env` with every order open
reaches passes `premisesAt`. -/
structure PremisesWalked (c : C) (J : Judges Q) (S : SitesOf Q) (e₀ : Env) (k₀ : StrandId × Nat)
    (env : Env) : Prop where
  choice : env.overlap k₀.1 k₀.2 = e₀.overlap k₀.1 k₀.2
  passes : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → premisesAt c J S e₀ k₀ m = true

namespace PremisesWalked

variable {c : C} {J : Judges Q} {S : SitesOf Q} {e₀ env : Env} {k₀ : StrandId × Nat}

theorem of_walk {node : Machine P → Bool} {carry : α → Machine P → α} {leaf : α → Machine P → Bool}
    {n : Nat} {a : α} (hw : walk c e₀.unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true → premisesAt c J S e₀ k₀ x = true)
    (hk : env.overlap k₀.1 k₀.2 = e₀.overlap k₀.1 k₀.2) : PremisesWalked c J S e₀ k₀ env :=
  ⟨hk, fun _ hr => hnode _ (node_of_walk hw hnode hk hr)⟩

/-- Every machine an execution under `env` reaches passes `premisesAt`. -/
theorem reached (hw : PremisesWalked c J S e₀ k₀ env) {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) : premisesAt c J S e₀ k₀ m = true :=
  hw.passes m (reaches_unordered hr)

/-- At a machine that passes `premisesAt`, each strand's next step with
every order open under `env` is its step under `e₀`. -/
theorem stepStrand_eq (hw : PremisesWalked c J S e₀ k₀ env) {m : Machine P}
    (hm : premisesAt c J S e₀ k₀ m = true) (s : StrandId) :
    stepStrand c env.unordered m s = stepStrand c e₀.unordered m s := by
  obtain ⟨hin, _, hch⟩ := checkedAt_parts m (premisesAt_parts hm).1
  exact stepStrand_choice (readsInputs_of_inputFree hin s) fun st hst k' hk' => by
    rw [key_of_choiceAt hch (mem_of_strand? hst) hk']
    exact hw.choice

/-- At a machine that passes `premisesAt`, a step the inputs of `env` allow
is a step under `e₀` with every order open. -/
theorem stepBy_walked (hw : PremisesWalked c J S e₀ k₀ env) {m m' : Machine P}
    (hm : premisesAt c J S e₀ k₀ m = true) {s : StrandId} (h : stepBy c env m s = some m') :
    stepBy c e₀.unordered m s = some m' := by
  rw [← stepBy_of_stepStrand (hw.stepStrand_eq hm s)]
  exact openOrdersAllowEveryStep _ _ c env m m' s h

/-- A strand that is not the root's takes, run alone overlapping nothing,
only steps an execution under `env` with every order open takes: only the
root strand reads the choice. -/
theorem solo (hw : PremisesWalked c J S e₀ k₀ env) {y : StrandId} (hy : y ≠ [])
    {inside : Machine P → Prop} {start n : Machine P} (h : StepsAlone c env.solo y inside start n) :
    Reaches c env.unordered (Machine.start c) start → Reaches c env.unordered (Machine.start c) n := by
  induction h with
  | refl _ => exact id
  | step u u' _ _ hs _ ih =>
    intro hr
    apply ih
    obtain ⟨hcheck, hroot, _⟩ := premisesAt_parts (hw.passes u hr)
    obtain ⟨hin, _, _⟩ := checkedAt_parts u hcheck
    have hs' : stepBy c env.inOrder.unordered u y = some u' := hs
    rw [stepBy_choice (env₁ := env.inOrder) (env₂ := env) (readsInputs_of_inputFree hin y)
      (fun st hst k' hk' => absurd ((id_of_strand? hst).symm.trans
        (rootChoosesAt_key hroot (mem_of_strand? hst) hk')) hy)] at hs'
    exact hr.tail hs'

/-! ## The premises at every machine -/

theorem sitesFaithful (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    SitesFaithfulIn c J S.view S.denotes env m := by
  unfold SitesFaithfulIn
  refine ⟨?_, ?_, ?_⟩
  · intro m₀ st f callers s' accs members cells next hp hst hmode hpend hf hrow
    obtain ⟨_, hroot, _, hsites, _⟩ := premisesAt_parts (hw.reached hp.1)
    have hkey := (rootChoosesAt_site hroot hst hmode hpend hf hrow).2
    unfold sitesAtChoice at hsites
    simp only [Bool.and_eq_true] at hsites
    obtain ⟨hfit, hacc, hcells⟩ := siteChecks_site hsites.1 hst hmode hpend hf hrow
    refine ⟨?_, hacc, hcells⟩
    have h1 : f.origin = k₀.1 := congrArg Prod.fst hkey
    have h2 : (m₀.counts f.origin).sites = k₀.2 := congrArg Prod.snd hkey
    have hov : env.overlap f.origin (m₀.counts f.origin).sites =
        e₀.overlap f.origin (m₀.counts f.origin).sites := by
      rw [h2, h1]
      exact hw.choice
    rw [hov]
    exact hfit
  · intro m₀ st f callers s' accs ctl y k hp hst hmode hpend hf hrow hwait hmem hpre
    obtain ⟨_, _, _, hsites, _⟩ := premisesAt_parts (hw.reached hp.1)
    unfold sitesAtChoice at hsites
    simp only [Bool.and_eq_true] at hsites
    exact siteChecks_waits hsites.1 hst hmode hpend hf hrow hwait hmem hpre
  · intro n hp
    obtain ⟨_, _, _, hsites, _⟩ := premisesAt_parts (hw.reached hp.1)
    unfold sitesAtChoice at hsites
    simp only [Bool.and_eq_true] at hsites
    exact hsites.2

/-- No strand of a machine that passes `premisesAt` reads an input in the
row at its running frame. -/
theorem readsInputs_ctl {m : Machine P} (h : readsNoInput c m = true) {st : Strand P} (hst : st ∈ m.strands)
    {f : Frame P} {callers : List (Frame P)} (hf : st.frames = f :: callers) {s' : Store}
    {evs : List RowEvent} {ctl : Control P}
    (hrow : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl) :
    ctl.readsInputs = false := by
  have h1 := List.all_eq_true.mp h st hst
  simp only [Bool.and_eq_true] at h1
  have h2 := h1.2
  unfold rowReadsInputs at h2
  simp only [hf, hrow, Bool.not_eq_true'] at h2
  exact h2

theorem rowsStayLocal (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    RowsStayLocalIn c env m := by
  unfold RowsStayLocalIn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m₀ st f callers s' evs ctl ht hst hmode hp hf hrow
    obtain ⟨hreach, m₁, hstep, _⟩ := ht
    have hm := hw.reached hreach
    obtain ⟨_, _, hinput, _, hlocal, _⟩ := premisesAt_parts hm
    have hstep' := hw.stepBy_walked hm hstep
    have hsrc := rowsStayLocalAt_row hlocal hst hmode hp hf hrow (by simp [hstep'])
    exact rowSources_of_rowSourcesB hsrc (readsInputs_ctl hinput hst hf hrow)
  · intro m₀ st dest next ht hst hmode _
    obtain ⟨_, _, hinput, _⟩ := premisesAt_parts (hw.reached ht.1)
    have h1 := List.all_eq_true.mp hinput st hst
    simp [hmode] at h1
  · intro m₀ st f callers o hd seen next p ht hst hmode hp hf hwd
    obtain ⟨hreach, m₁, hstep, _⟩ := ht
    have hm := hw.reached hreach
    obtain ⟨_, _, _, _, hlocal, _⟩ := premisesAt_parts hm
    have hstep' := hw.stepBy_walked hm hstep
    exact rowsStayLocalAt_word hlocal hst hmode hp hf hwd (by simp [hstep'])
  · intro m₀ st f callers o hd seen next b reads hpass hst hmode hf hlen htest
    have hm := hw.reached hpass.1
    obtain ⟨_, _, _, _, hlocal, _⟩ := premisesAt_parts hm
    obtain ⟨hhand, hloc⟩ := rowsStayLocalAt_test hlocal hst hmode hf hlen htest
    refine ⟨fun ht => ?_, hloc⟩
    obtain ⟨_, m₁, hstep, _⟩ := ht
    exact hhand (by simp [hw.stepBy_walked hm hstep])

theorem stepsFaithful (hw : PremisesWalked c J S e₀ k₀ env) {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) : StepsFaithful c env J S.view S.denotes m where
  covered := by
    obtain ⟨_, _, _, _, _, _, _, hcov, _⟩ := premisesAt_parts (hw.reached hr)
    exact coveredIn_of_coveredInB hcov
  sites := hw.sitesFaithful m
  stayLocal := hw.rowsStayLocal m
  counted := fun m₀ hp => by
    obtain ⟨_, _, _, _, _, hcount, _⟩ := premisesAt_parts (hw.reached hp.1)
    exact handlesCounted_of_handlesCountedAt hcount

theorem cellsLawful (hw : PremisesWalked c J S e₀ k₀ env) (T : Place → Owned → Prop) (m : Machine P) :
    CellsLawfulIn c T env m := by
  intro m₀ st f callers s' accs members cells next cl hp hst hmode hpend hf hrow hcl
  obtain ⟨_, _, _, _, _, _, hcells, _⟩ := premisesAt_parts (hw.reached hp.1)
  rw [cells_nil_of_noCellsAt hcells hst hmode hpend hf hrow] at hcl
  cases hcl

/-- `SoloRow` of a strand that is not the root's, at a machine that passes
`premisesAt`. -/
theorem soloRow {m : Machine P} (hm : premisesAt c J S e₀ k₀ m = true) {y : StrandId} (hy : y ≠ [])
    (env' : Env) : SoloRow c env' m y := by
  intro st f fs store evs ctl hst hmode hp hf hrow
  obtain ⟨_, _, hinput, _, _, _, _, _, hnames, hsolo, _⟩ := premisesAt_parts hm
  have hid := id_of_strand? hst
  have hmem := mem_of_strand? hst
  have hsl : soloLocations c e₀.unordered m st = true := by
    have h1 := List.all_eq_true.mp hsolo st hmem
    simp only [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · exact absurd (hid.symm.trans (List.isEmpty_iff.mp h1)) hy
    · exact h1
  have hin : rowReadsInputs c m st = false := by
    have h1 := List.all_eq_true.mp hinput st hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact h1.2
  have hst' : m.strand? st.id = some st := by
    rw [hid]
    exact hst
  have hrow' := soloRow_of_soloLocations (env := env') hsl (copyNamesApart_of_copyNamesAt hnames st.id) hst' hin
  rw [hid] at hrow'
  exact hrow' st f fs store evs ctl hst hmode hp hf hrow

theorem obligationsSound (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    ObligationsSound c J S.view S.denotes env m := by
  intro y k start hstart _ n hn
  obtain ⟨before, s, hbefore, hstep, _, _, hmem, _⟩ := hstart
  have hrs : Reaches c env.unordered (Machine.start c) start := reaches_unordered (hbefore.tail hstep)
  have hy : y ≠ [] := rootChoosesAt_member (premisesAt_parts (hw.passes start hrs)).2.1 hmem
  have hrn := hw.solo hy hn hrs
  have hnode := hw.passes n hrn
  obtain ⟨hcheck, hroot, _, _, _, _, _, hcov, hnames, _⟩ := premisesAt_parts hnode
  obtain ⟨hin, hstuck, _⟩ := checkedAt_parts n hcheck
  refine ⟨fun why => ?_, soloRow hnode hy env, copyNamesApart_of_copyNamesAt hnames y, ?_⟩
  · have e : stepStrand c env.solo n y = stepStrand c e₀.unordered n y :=
      stepStrand_choice (env₁ := env.inOrder) (env₂ := e₀) (readsInputs_of_inputFree hin y)
        (fun st hst k' hk' => absurd ((id_of_strand? hst).symm.trans
          (rootChoosesAt_key hroot (mem_of_strand? hst) hk')) hy)
    rw [e]
    exact stepStrand_not_stuck hstuck y why
  · intro i e a hi hpre hkind hrel z k' hmem' _ hz
    exact coveredIn_of_coveredInB hcov i e a z k' hi hkind hrel hmem' (prefix_trans hz hpre)

/-- Where the trusted base reports no exhaustion, every final machine an
execution under `env` reaches has every taken member completed and every
member returned. -/
theorem finals (hw : PremisesWalked c J S e₀ k₀ env) (hno : NoExhaustion env) {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) (hf : Final c env m) : MembersComplete m ∧ MembersReturned m := by
  have hm := hw.reached hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdone, _⟩ := premisesAt_parts hm
  exact finals_of_doneOrInnerStepB hdone hno (hw.stepStrand_eq hm) hf

theorem names (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    ∀ n y, StepTaken c env m n y → CopyNamesApart c n y := by
  intro n y ht
  obtain ⟨_, _, _, _, _, _, _, _, hnames, _⟩ := premisesAt_parts (hw.reached ht.1)
  exact copyNamesApart_of_copyNamesAt hnames y

theorem resources (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    ∀ n, PassesThrough c env m n → ∀ st ∈ n.strands, st.member = true → MemberResources n st := by
  intro n hp st hst _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hres⟩ := premisesAt_parts (hw.reached hp.1)
  exact memberResources_of_resourcesB hres hst

/-- Every launch on the path: its site lists no cell, so its targets hold
with no cell, and each child's runs alone from its one start, the launch's
own, are those of an execution under `env` with every order open. -/
theorem sites (hw : PremisesWalked c J S e₀ k₀ env) (T : Place → Owned → Prop) (m : Machine P) :
    ∀ b : MemberSite P, b.Occurs c env m → b.Targets S.view S.denotes T ∧ b.Contributions c env T := by
  intro b hocc
  obtain ⟨hreach, hpresent, hrun, hpend, ⟨fs, hframes⟩, ⟨evs, hrow⟩, _, hstep, _⟩ := hocc
  obtain ⟨_, _, _, _, _, _, hcells, _⟩ := premisesAt_parts (hw.reached hreach)
  have hnil : b.cells = [] := cells_nil_of_noCellsAt hcells (mem_of_strand? hpresent) hrun hpend hframes hrow
  have hrs : Reaches c env.unordered (Machine.start c) b.start := reaches_unordered (hreach.tail hstep)
  refine ⟨?_, ?_⟩
  · unfold MemberSite.Targets
    rw [hnil]
    exact And.intro List.Pairwise.nil (fun cl hcl => by cases hcl)
  · unfold MemberSite.Contributions
    intro y k hmem _
    have hy : y ≠ [] := rootChoosesAt_member (premisesAt_parts (hw.passes b.start hrs)).2.1 hmem
    have hcopy : ∀ s, b.CopyStarts T y s → s = b.start.store := by
      intro s hs
      unfold MemberSite.CopyStarts at hs
      rw [hnil] at hs
      rcases hs.1 with h | ⟨_, h⟩
      · exact h
      · exact h.trans rfl
    refine ⟨fun i cl hcl => by simp [hnil] at hcl, ?_, ?_⟩
    · unfold MemberSite.CopyStarts
      rw [hnil]
      exact And.intro (Or.inl rfl) (fun i cl hcl => by simp at hcl)
    · intro s t hs ht u hu
      have es := hcopy s hs
      have et := hcopy t ht
      subst es et
      have hu' : StepsAlone c env.solo y (fun _ => True) b.start u := hu
      have hru := hw.solo hy hu' hrs
      obtain ⟨_, _, _, _, _, _, _, _, hnames, _⟩ := premisesAt_parts (hw.passes u hru)
      refine ⟨copyNamesApart_of_copyNamesAt hnames y, u, hu, rfl, rfl, rfl, rfl, rfl,
        fun _ _ => rfl, fun _ _ _ _ i cl hcl => by simp [hnil] at hcl,
        fun _ _ _ i cl hcl => by simp [hnil] at hcl⟩

end PremisesWalked

end Kernel
