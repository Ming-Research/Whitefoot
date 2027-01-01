module

public import Whitefoot.DescribeProof.RootKeys.Guard
public import Whitefoot.DescribeProof.KnownReferents.FixedSources

/-!
# Keys of the states bound for a guard

Between reading the handles and leaving scope, a version already present
can only stay or be consumed. In particular the declaration cannot be
preceded by a version of its binding. Afterwards the declaration's empty
key sets, and the one plain target of its reference, persist as long as
there is content to read.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootKeys

open StateProof StateProof.Growing StateProof.ValueActs KnownReferents
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {st : State σ} {r ver : String} {act : Act σ}
  {a b c : ArrivalAt σ} {prior out : SValuation → Prop} {acts pre post : List (Act σ)}

theorem apart_fresh (hv : st.rootVer r = some ver) {y : String}
    (fresh : st.placementFresh y = true) : r ≠ y := by
  rintro rfl
  simp [State.placementFresh, hv] at fresh

/-- Consuming a whole root creates a version with no content. -/
theorem consume (laws : StateLaws σ) (wf : WF st) (hv : st.rootVer r = some ver) {z : String}
    (formed : (Act.write r [] .consumed z).formedIn st = true) :
    let T := st.perform (.write r [] .consumed z)
    T.rootVer r = some z ∧ ∀ v, contentIn (evalAll σ v T) z = none := by
  obtain ⟨ty, ht⟩ := Writes.version_typed wf hv
  have no : st.projectionOf r = none := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    simpa using formed.1.2.1
  let T := st.perform (.write r [] .consumed z)
  have eq : T = (st.addNode z (.ver (.write ver [] .consumed)) ty).setRoot r z := by
    change st.write r [] .consumed z = _
    simp only [State.write, hv, ht, State.writeVersion, no]
  have mem : (⟨z, .ver (.write ver [] .consumed), ty⟩ : SNode σ) ∈ T.nodes := by
    rw [eq]
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have fresh := (fresh_name formed.1.1.1.1.1).new
    exact List.mem_of_find?_eq_some (addNode_node?_self st z _ ty fresh)
  change T.rootVer r = some z ∧ ∀ v, contentIn (evalAll σ v T) z = none
  exact ⟨by rw [eq, setRoot_rootVer_self], fun v => node_content (RootTypes.perform_wf laws wf formed).wellFormed v mem⟩

theorem during_version (laws : StateLaws σ) (wf : WF st) (hv : st.rootVer r = some ver)
    (ok : Later act) (formed : act.formedIn st = true) :
    ∃ z, (st.perform act).rootVer r = some z ∧
      (z = ver ∨ ∀ v, contentIn (evalAll σ v (st.perform act)) z = none) := by
  have kept : (st.perform act).rootVer r = st.rootVer r → ∃ z, (st.perform act).rootVer r = some z ∧
      (z = ver ∨ ∀ v, contentIn (evalAll σ v (st.perform act)) z = none) :=
    fun same => ⟨ver, same.trans hv, .inl rfl⟩
  cases q : act.quiet with
  | true => exact kept ((perform_quiet laws wf act formed q).1.rootVer r)
  | false =>
    cases act with
    | declare x root name z =>
      obtain ⟨_, _, _, roots, _⟩ := declare_state formed
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      have ne := apart_fresh hv formed.1.2
      apply kept
      unfold State.rootVer
      rw [roots, List.lookup_cons, beq_eq_false_iff_ne.2 ne, lookup_filter_ne root r ne]
    | atomic root z ty site =>
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      have ne := apart_fresh hv formed.1.1.1.2
      have grown : JoinStages.Grows
          { (st.addNode z (.ver .base) ty).setRoot root z with
            known := ((st.addNode z (.ver .base) ty).setRoot root z).known.filter (·.1 != root) }
          (st.atomicEntry root z ty site) := by
        unfold State.atomicEntry
        dsimp only
        refine (JoinStages.readInto_grows _ _ _ _).trans (JoinStages.foldl_grows (fun s a => ?_) _ _)
        obtain ⟨c, i⟩ := a
        dsimp only
        split
        · exact JoinStages.addRead_grows _ _ _ _ _ _
        · exact JoinStages.Grows.refl _
      exact kept ((HeaderSummary.rootVer_of_roots grown.roots r).trans
        ((setRoot_rootVer_ne _ _ ne).trans (addNode_rootVer _ _ _ _ _)))
    | write root path wk z =>
      cases path with
      | cons => cases ok
      | nil =>
        cases wk with
        | consumed =>
          by_cases same : r = root
          · subst root
            have value := consume laws wf hv formed
            exact ⟨z, value.1, .inr value.2⟩
          · apply kept
            change (st.write root [] .consumed z).rootVer r = _
            unfold State.write
            split
            · split
              · exact (setRoot_rootVer_ne _ _ same).trans (addNode_rootVer _ _ _ _ _)
              · rfl
            · rfl
        | _ => cases ok
    | constant | through | leave => cases ok
    | _ => simp [Act.quiet] at q

theorem During.present (laws : StateLaws σ) (ok : During acts) (wf : WF st)
    (formed : st.actsFormed acts = true) (hv : st.rootVer r = some ver) :
    ∃ z, (st.applyAll acts).rootVer r = some z := by
  induction acts generalizing st ver with
  | nil => exact ⟨_, hv⟩
  | cons act acts ih =>
    obtain ⟨one, more⟩ := RootTypes.formed_cons formed
    obtain ⟨_, after, _⟩ := during_version laws wf hv (ok _ List.mem_cons_self) one
    exact ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) (RootTypes.perform_wf laws wf one) more after

def NoKeys (r : String) (st : State σ) (prior : SValuation → Prop) : Prop :=
  ∀ ver, st.rootVer r = some ver → ∀ v, prior v →
    ∀ h, contentIn (evalAll σ v st) ver = some h → h.selectors = [] ∧ (∀ rb es ks, h ≠ .range rb es ks) ∧
      ∃ x ty t, FixedValue st ver x ty [t] ∧ t.capture = .plain

theorem after_open (laws : StateLaws σ) (wf : WF st) (held : NoKeys r st prior)
    {mid exits : List (Act σ)} (ok : During mid) (leaves : ∀ x ∈ exits, lets x = true)
    (live : mid ≠ [] → ∃ z, st.rootVer r = some z)
    (eq : mid ++ exits = pre ++ post) (formed : st.actsFormed (mid ++ exits) = true)
    (taken : ActsTaken σ st pre a b prior out) : NoKeys r (st.applyAll pre) out := by
  induction pre generalizing mid exits st a prior with
  | nil => cases taken; exact held
  | cons act pre ih =>
    rw [eq] at formed
    obtain ⟨one, more⟩ := RootTypes.formed_cons formed
    have wt := RootTypes.perform_wf laws wf one
    obtain ⟨_, _, leads, tail⟩ := FormsProof.taken_cons taken
    cases mid with
    | nil =>
      cases exits with
      | nil => cases eq
      | cons x exits =>
        obtain ⟨same, e⟩ := List.cons.inj eq
        subst act
        have leaving := leaves _ List.mem_cons_self
        obtain ⟨y, rfl⟩ : ∃ y, x = .leave y := by
          cases x <;> simp [lets] at leaving ⊢
        rw [← e] at more
        refine ih wt ?_ (mid := []) (exits := exits) during_nil
          (fun z hz => leaves _ (List.mem_cons_of_mem _ hz)) (fun ne => absurd rfl ne) e more tail
        intro z hz w from_ h content
        obtain ⟨v, admit, _, kept⟩ := kept_act laws wf one (leads w from_)
        have mem : (r, z) ∈ st.roots.filter (·.1 != y) := mem_of_lookup _ hz
        have ne := bne_iff_ne.1 (List.mem_filter.1 mem).2
        have old : st.rootVer r = some z := (lookup_filter_ne y r ne st.roots).symm.trans hz
        obtain ⟨keys, off, x, ty, t, fixed, flat⟩ :=
          held z old v admit h ((kept z (version_has wf old)).symm.trans content)
        exact ⟨keys, off, x, ty, t, fixed.kept (RootTypes.keeps_act laws wf one).nodes, flat⟩
    | cons x mid =>
      obtain ⟨rfl, e⟩ := List.cons.inj eq
      obtain ⟨old, hv⟩ := live (by simp)
      obtain ⟨z, hz, kind⟩ := during_version laws wf hv (ok _ List.mem_cons_self) one
      rw [← e] at more
      refine ih wt ?_ (mid := mid) (exits := exits) (fun y hy => ok y (List.mem_cons_of_mem _ hy))
        leaves (fun _ => ⟨z, hz⟩) e more tail
      intro k hk w from_ h content
      cases Option.some.inj (hz.symm.trans hk)
      rcases kind with rfl | gone
      · obtain ⟨v, admit, _, kept⟩ := kept_act laws wf one (leads w from_)
        obtain ⟨keys, off, x, ty, t, fixed, flat⟩ :=
          held _ hv v admit h ((kept _ (version_has wf hv)).symm.trans content)
        exact ⟨keys, off, x, ty, t, fixed.kept (RootTypes.keeps_act laws wf one).nodes, flat⟩
      · rw [gone] at content
        cases content

theorem plain_keys (plain : st.formal? r = none) : rootKeys st a r = [] := by
  unfold rootKeys rootSource
  rw [plain]
  cases a.place r <;> rfl

theorem guard_pair (laws : StateLaws σ) (wf : WF st) (plain : st.formal? (referentName r) = none)
    {x name : String} {ty : σ.Ty}
    (one : (Act.form name (referentName r) [] ty none).formedIn st = true)
    (two : (Act.declare x r name ver).formedIn (st.perform (.form name (referentName r) [] ty none)) = true)
    (a b c : ArrivalAt σ) (prior : SValuation → Prop) :
    let T := st.perform (.form name (referentName r) [] ty none)
    let U := T.perform (.declare x r name ver)
    U.rootVer r = some ver ∧ NoKeys r U (FromAct T (.declare x r name ver) b c
      (FromAct st (.form name (referentName r) [] ty none) a b prior)) := by
  intro T U
  have hv : U.rootVer r = some ver := by
    unfold U T State.rootVer
    simp only [(declare_state two).choose_spec.2.2.1, List.lookup_cons, beq_self_eq_true]
  refine ⟨hv, ?_⟩
  intro z hz w from_ h content
  cases Option.some.inj (hv.symm.trans hz)
  have wt := RootTypes.perform_wf laws wf one
  obtain ⟨v, made, _, kept⟩ := kept_act laws wt two from_
  change contentIn (evalAll σ w (T.perform (.declare x r name ver))) ver = some h at content
  rw [installed laws wt two kept, (formed_ref one).choose_spec.1] at content
  obtain ⟨_, _, node, _, _, cond, choice, capture⟩ := formed_ref one
  obtain ⟨t, source, _, _, flat⟩ := FixedSource.direct one
  have fresh : T.has ver = false := by
    have placed := two
    simp only [Act.formedIn, Bool.and_eq_true] at placed
    exact (fresh_name placed.1.1).new
  exact ⟨(formed_selectors one made content).1.trans (plain_keys plain),
    plain_not_range wt.wellFormed node cond choice capture content,
    name, ty, t, (source.bind x r ver fresh).2, flat⟩

theorem guard_suffix (laws : StateLaws σ) (wf : WF st) (plain : st.formal? (referentName r) = none)
    {x name : String} {ty : σ.Ty} {mid exits : List (Act σ)}
    (ok : During mid) (leaves : ∀ x ∈ exits, lets x = true)
    (eq : .form name (referentName r) [] ty none :: .declare x r name ver :: (mid ++ exits) = pre ++ post)
    (formed : st.actsFormed (pre ++ post) = true) (taken : ActsTaken σ st pre a b prior out) :
    NoKeys r (st.applyAll pre) out := by
  rw [← eq] at formed
  obtain ⟨one, rest⟩ := RootTypes.formed_cons formed
  obtain ⟨two, more⟩ := RootTypes.formed_cons rest
  have fresh := two
  simp only [Act.formedIn, State.placementFresh, Bool.and_eq_true] at fresh
  have absent := Option.isNone_iff_eq_none.1 fresh.1.2.1.1
  cases pre with
  | nil =>
    rw [(perform_quiet laws wf _ one rfl).1.rootVer] at absent
    intro z hz
    cases absent.symm.trans hz
  | cons first pre =>
    obtain ⟨rfl, e⟩ := List.cons.inj eq
    obtain ⟨a1, _, leads, tail⟩ := FormsProof.taken_cons taken
    cases pre with
    | nil =>
      intro z hz
      cases absent.symm.trans hz
    | cons second pre =>
      obtain ⟨rfl, e'⟩ := List.cons.inj e
      obtain ⟨a2, _, leads', last⟩ := FormsProof.taken_cons tail
      obtain ⟨hv, held⟩ := guard_pair laws wf plain one two a a1 a2 prior
      have result := after_open laws (RootTypes.perform_wf laws (RootTypes.perform_wf laws wf one) two)
        (fun z hz w admit => held z hz w (FormsProof.fromAct_mono leads (leads' w admit)))
        ok leaves (fun _ => ⟨_, hv⟩) e' more last
      exact result

theorem Binds.noKeys (laws : StateLaws σ) (wf : WF st) (binds : Binds r acts)
    (plain : ∀ xs ys, acts = xs ++ ys → (st.applyAll xs).formal? (referentName r) = none)
    (eq : acts = pre ++ post) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st pre a b prior out) : NoKeys r (st.applyAll pre) out := by
  obtain ⟨_, exits, rfl, ⟨xs, x, name, ty, z, mid, first, rfl, later⟩, leaves⟩ := binds
  simp only [List.append_assoc, List.cons_append] at eq formed plain
  rcases List.append_eq_append_iff.mp eq with ⟨rest, cut, e⟩ | ⟨rest, cut, _⟩
  · rw [cut] at taken ⊢
    rw [RootTypes.applyAll_append]
    obtain ⟨front, back⟩ := RootTypes.formed_append formed
    rw [e] at back
    obtain ⟨_, _, _, tail⟩ := FormsProof.taken_split xs taken
    exact guard_suffix laws (RootTypes.applyAll_wf laws wf front) (plain xs _ rfl) later leaves e back tail
  · rw [cut, List.append_assoc] at formed
    obtain ⟨front, back⟩ := RootTypes.formed_append formed
    obtain ⟨during, pair⟩ := RootTypes.formed_append back
    obtain ⟨one, more⟩ := RootTypes.formed_cons pair
    have fresh := (RootTypes.formed_cons more).1
    simp only [Act.formedIn, State.placementFresh, Bool.and_eq_true] at fresh
    have absent := Option.isNone_iff_eq_none.1 fresh.1.2.1.1
    have wt := RootTypes.applyAll_wf laws wf front
    rw [(perform_quiet laws (RootTypes.applyAll_wf laws wt during) _ one rfl).1.rootVer] at absent
    have ok : During rest := by
      rw [cut] at first
      exact fun y hy => first y (List.mem_append_right _ hy)
    intro k hk
    obtain ⟨_, hz⟩ := ok.present laws wt during hk
    cases absent.symm.trans hz

end Kernel.DescribeProof.RootKeys
