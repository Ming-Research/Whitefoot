module

public import Whitefoot.DescribeProof.CalleeEnds.EntryRecord
public import Whitefoot.DescribeProof.ClauseReads.Selected
public import Whitefoot.StateProof.ExitView
public import Whitefoot.StateStatements

/-!
# Where the references an exit reads through point (part L8, #2189)

A postcondition reads each reference parameter as the function was given it,
whatever reference the body assigned to the parameter since. The state of an
exit still has the version the parameter had at the function's entry, whose one
target is the parameter's referent (`ExitRecord`). The state covers the arrival
at the exit, so the referent's place is where the reference was captured. The
exit's view, and its view on a route, name the parameter by that entry version,
so the read selects that target there (`exitSources_of`).
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof ExitProof

variable {σ : StateSetting}

/-! ## What the state of an exit keeps of the function's entry -/

/-- The state has the nodes and the known referents of the function's entry, and
a version of each reference parameter's referent. -/
structure ExitRecord (sig : EntrySig σ) (st : State σ) : Prop where
  wf : st.WellFormed = true
  nodes : ∀ n ∈ (entryRoots σ sig).nodes, n ∈ st.nodes
  known : st.known = (entryRoots σ sig).known
  referents : ∀ x ty, (x, ty, true) ∈ sig.params → (st.rootVer (referentName x)).isSome = true

theorem ExitRecord.formal (hl : StateLaws σ) {sig : EntrySig σ} {st : State σ} (h : ExitRecord sig st)
    (formed : sig.formed = true) {x : String} {ty : σ.Ty} (hp : (x, ty, true) ∈ sig.params) :
    st.formal? (referentName x) = some (formalReads σ sig x) := by
  rw [KnownReferents.formal_known (Extend.wellFormed_iff.1 h.wf), h.known,
    ← KnownReferents.formal_known (Extend.wellFormed_iff.1 (entryRoots_wellFormed hl formed))]
  exact (entry_formal formed hp).2

/-- Each known referent is a reference parameter's, so the state has a version of
it. -/
theorem ExitRecord.versioned {sig : EntrySig σ} {st : State σ} (h : ExitRecord sig st) (formed : sig.formed = true)
    {R : String} (known : (st.known.lookup R).isSome = true) : (st.rootVer R).isSome = true := by
  obtain ⟨d, found⟩ := Option.isSome_iff_exists.1 known
  have mem := mem_of_lookup _ found
  rw [h.known, (entryRoots_shape formed).known] at mem
  obtain ⟨⟨x, ty, isRef⟩, hp, eq⟩ := List.mem_map.1 mem
  obtain ⟨hp, isRef'⟩ := List.mem_filter.1 hp
  cases (show isRef = true from isRef')
  cases eq
  exact h.referents x ty (List.mem_reverse.1 hp)

/-- The state of each point of an accepted program's function keeps them. -/
theorem exit_record {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {f : SourceFn} (hf : f ∈ (R.source src).fns) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry f = some sig) (formed : sig.formed = true) {p : SPt}
    {st : State (R.setting src)} (at_ : stateAt (R.symbolic src) (R.derives src) p = some st) (fn : p.fn = f.name) :
    ExitRecord sig st := by
  have record := KnownReferents.recorded_states accepts reads laws hf entry p st at_ fn
  obtain ⟨_, good⟩ := KnownReferents.good_states (G := KnownReferents.sourceFixes (R.stateParams src)) accepts reads
    laws (KnownReferents.source_sound accepts reads laws) (KnownReferents.source_walks R src accepts reads laws)
    p st at_ f hf fn
  have known := (KnownReferents.source_entry reads hf entry).known
  refine ⟨record.wf.wellFormed, fun n hn => ?_, good.known.trans known, fun x ty hp => ?_⟩
  · exact (node?_mem (record.nodes n.name n
      (node?_of_mem (wf_parts (entryRoots_wellFormed laws formed)).1 hn))).1
  · exact record.roots _ (.inr ⟨(referentName x, formalReads (R.setting src) sig x), by
      rw [known]
      exact (entry_formal formed hp).1, rfl⟩)

/-! ## The state an obligation of the exit is derived in -/

/-- The state an exit's obligation is derived in grows from the exit's: it is the
exit's view, or that view on the obligation's route. -/
theorem exitState_view (hl : StateLaws σ) {sig : EntrySig σ} {st : State σ} {r : String} {ty : σ.Ty} {o : Obligation}
    (hw : st.WellFormed = true) (hrv : st.readsVal r = true)
    (hnd : (sig.contract.result :: sig.params.map (·.1)).Nodup) (hty : st.tyOf (st.canon r) = some ty)
    (route : ∀ i rt, exitRoute sig.contract o = some (i, rt) →
      ((rt.binds.map (·.bound)).Nodup ∧ (rt.binds.map (·.field)).Nodup) ∧
        ∀ b ∈ rt.binds, ∃ i t, σ.payloadField ty rt.variant b.field = some (i, t)) :
    ∃ V V0 R0 W variant P done N, ViewShape st V sig (st.canon r) V0 R0 ty ∧
      ViewInv st V (st.canon r) W variant ty P done (exitState sig st r o) N ∧
      ∀ b ∈ done, ∃ i rt, exitRoute sig.contract o = some (i, rt) ∧ b ∈ rt.binds := by
  obtain ⟨V0, R0, hs⟩ := exitView_shape sig st r hty hnd
  cases routed : exitRoute sig.contract o with
  | none =>
    have same : exitState sig st r o = exitView sig st r := by
      unfold exitState
      dsimp only
      rw [routed]
    rw [same]
    exact ⟨_, V0, R0, V0, "", False, [], _, hs, view_inv hl hw hrv hs "", fun b hb => by cases hb⟩
  | some p =>
    obtain ⟨i, rt⟩ := p
    have same : exitState sig st r o = (exitView sig st r).onRoute r rt.variant rt.binds s!"exit route {i}" := by
      unfold exitState
      dsimp only
      rw [routed]
    rw [same]
    obtain ⟨distinct, fields⟩ := route i rt routed
    obtain ⟨W, done, N, hN, binds⟩ := onRoute_view hl hw hrv hs hty distinct fields (exitName_route i)
    exact ⟨_, V0, R0, W, rt.variant, True, done, N, hs, hN, fun b hb => ⟨i, rt, rfl, (binds b).1 hb⟩⟩

/-! ## The sources of what an exit reads -/

/-- **Each reference an exit's obligation reads through selects the parameter's
referent**, in the frame of the return and in that of a route's fields. The
state of the exit keeps what the entry recorded and covers the arrival there. A
read selects the referent of a reference parameter only, and is available. -/
theorem exitSources_of (hl : StateLaws σ) {sig : EntrySig σ} {st : State σ} {r : String} {a : ArrivalAt σ}
    {v : SValuation} {ret : RelFrame σ.toRelSetting} {ty : σ.Ty} {o : Obligation} (purpose : Option (String × Bool)) (formed : sig.formed = true)
    (record : ExitRecord sig st) (hrv : st.readsVal r = true)
    (hnd : (sig.contract.result :: sig.params.map (·.1)).Nodup) (hty : st.tyOf (st.canon r) = some ty)
    (cover : CoversUnder σ st a v)
    (route : ∀ i rt, exitRoute sig.contract o = some (i, rt) →
      ((rt.binds.map (·.bound)).Nodup ∧ (rt.binds.map (·.field)).Nodup) ∧
        ∀ b ∈ rt.binds, ∃ i t, σ.payloadField ty rt.variant b.field = some (i, t))
    (fresh : ∀ i rt, exitRoute sig.contract o = some (i, rt) → ∀ b ∈ rt.binds, b.bound ∉ sig.params.map (·.1))
    (through : ∀ u ∈ (ExitOccurrence.mk o purpose).readUses, u.selection.isSome = true → ∃ ty, (u.root, ty, true) ∈ sig.params)
    (available : ∀ g, ((exitRoute sig.contract o = none ∧ g = ret) ∨
        ∃ i rt, exitRoute sig.contract o = some (i, rt) ∧ payloadFrame σ ret sig.contract.result rt = some g) →
      ∀ u ∈ (ExitOccurrence.mk o purpose).readUses, u.ContractSource σ sig.contract g True True) :
    ExitSources σ sig st r v ret o purpose := by
  intro w g took places contents models which
  obtain ⟨V, V0, R0, W, variant, P, done, N, hs, hN, bound⟩ := exitState_view hl record.wf hrv hnd hty route
  generalize exitState sig st r o = T at hN contents models ⊢
  have sub := grow_sub hN.nodes
  have wE := entryRoots_wellFormed hl formed
  have apart : noRepeat ((N ++ st.nodes).map (·.name)) = true := by
    have h := hN.nr
    rwa [hN.nodes] at h
  have old : ∀ y, st.has y = true → T.node? y = st.node? y := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := node_of_has hy
    exact grow_node? hN.nodes (not_mem_of_noRepeat_append apart n hn)
  have canon : ∀ y, T.canon y = st.canon y := by
    intro y
    unfold State.canon
    rw [hN.aliases]
  refine ⟨fun R hR formal => ?_, fun u hu => ⟨available g which u hu, fun atEntry sel root ver named version _ => ?_⟩⟩
  · have known : (st.known.lookup R.1).isSome = true := by
      unfold State.formal? at formal
      rw [hN.known] at formal
      split at formal
      · cases formal
      · exact formal
    have versioned := record.versioned formed known
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 versioned
    obtain ⟨p, placed, _⟩ := cover.2.2.2.1 _ (mem_of_lookup _ hk)
    have placed : a.place R.1 = some p := placed
    rw [places _ versioned, cover.2.1, placed]
    rfl
  · obtain ⟨ty', hp⟩ := through u hu (by rw [sel]; rfl)
    have here := available g which u hu
    obtain ⟨e, look⟩ : ∃ e, g.lookup u.root = some e := by
      rcases here with ⟨ordinary, _⟩ | ⟨_, _, _, count, _⟩
      · unfold ReadUse.available at ordinary
        rw [sel] at ordinary
        obtain ⟨e, _, _, found, _⟩ := ordinary
        exact ⟨e, found⟩
      · obtain ⟨_, e, _, _, _, _, _, _, found, _⟩ := count
        exact ⟨e, found⟩
    -- The view names the parameter by its version at entry.
    have entered : ver = entryVerName u.root := by
      obtain ⟨R, hR, hRv⟩ := hs.params _ hp
      have hR : V.names.lookup u.root = some R := hR
      have hRv : V.rootVer R = some (entryVerName u.root) := hRv
      have free : u.root ∉ done.map (·.bound) := by
        intro mem
        obtain ⟨b, hb, eq⟩ := List.mem_map.1 mem
        obtain ⟨i, rt, routed, hb⟩ := bound b hb
        refine fresh i rt routed b hb ?_
        rw [eq]
        exact List.mem_map.2 ⟨_, hp, rfl⟩
      rw [hN.keepNames _ free, hR] at named
      have eq := Option.some.inj named
      rw [← eq, hN.keepRoots R (by rw [hRv]; rfl), hRv] at version
      exact (Option.some.inj version).symm
    subst entered
    obtain ⟨_, _, entries, _⟩ := models
    have name : e.name = u.root := by simpa using List.find?_some look
    obtain ⟨root', ver', hn, hv, content, typed⟩ := entries e (List.mem_of_find?_eq_some look)
    rw [name, named] at hn
    have eq := Option.some.inj hn
    rw [← eq] at hv
    have hv : T.rootVer root = some ver' := hv
    rw [version] at hv
    have eq := Option.some.inj hv
    rw [← eq] at content typed
    -- What the entry's state has of the parameter.
    obtain ⟨rty', hrty⟩ := Option.isSome_iff_exists.1 ((params_apart formed).2.2 _ hp).2
    have hrty : σ.referent ty' = some rty' := hrty
    have nv : (⟨entryVerName u.root, .ver (.value ("&" ++ u.root)), ty'⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
      entryRoots_node_of formed hp (by simp [paramNodes, hrty])
    have nr : (⟨"&" ++ u.root, .val (paramRef σ sig u.root), ty'⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
      entryRoots_node_of formed hp (by simp [paramNodes, hrty])
    have nb : (⟨entryVerName (referentName u.root), .ver .base, rty'⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
      entryRoots_node_of formed hp (by simp [paramNodes, hrty])
    have sameTy : e.ty = ty' :=
      Option.some.inj (typed.symm.trans (StateProof.tyOf_of_mem hN.nr (sub _ (record.nodes _ nv))))
    have captured : contentIn (evalAll σ w T) ("&" ++ u.root) = some e.held := by
      have h : contentIn (evalAll σ w T) (entryVerName u.root) = contentIn (evalAll σ w T) ("&" ++ u.root) :=
        fold_content w T.tyOf T.nodes hN.nr hN.ro _ (sub _ (record.nodes _ nv))
      exact h.symm.trans content
    -- The state covers the arrival, so the referent is where the reference was captured.
    have versioned := record.referents _ _ hp
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 versioned
    obtain ⟨q, placed, agree⟩ := cover.2.2.2.1 _ (mem_of_lookup _ hk)
    have placed : a.place (referentName u.root) = some q := placed
    have agree : RootAgreement st (evalAll σ v st) a.entry a.store (referentName u.root) k q := agree
    unfold RootAgreement at agree
    rw [record.formal hl formed hp] at agree
    have agree : formalAgreement st (formalReads σ sig u.root) (evalAll σ v st) a.entry a.store (referentName u.root)
      k q = true := agree
    obtain ⟨cap, _, cur, typedK, alike⟩ := formalAgreement_capture agree
      ((contents _ (record.nodes _ nr)).symm.trans captured)
      (StateProof.tyOf_of_mem (wf_parts record.wf).1 (record.nodes _ nb))
    have versionK : st.isVer k = true :=
      (Extend.wellFormed_iff.1 record.wf).rootsVer _ (mem_of_lookup _ hk)
    have nodeK := old k (has_of_isVer versionK)
    have unnamed : ∀ p ∈ T.names, p.2 ≠ referentName u.root := by
      intro p mem eq
      have gone := hN.nameRoots p mem
      rw [eq, hk] at gone
      cases gone
    refine ⟨e, rty', look, by rw [sameTy]; exact hrty, fun store => ⟨paramTarget σ sig u.root, ?_, ?_⟩⟩
    · have has : st.has (entryVerName u.root) = true := StateProof.has_of_mem (record.nodes _ nv)
      have self := Growing.canon_of_has record.wf has
      have grown : T.targetsOf T.nodes.length (entryVerName u.root) =
          st.targetsOf st.nodes.length (entryVerName u.root) :=
        targets_grow record.wf old (fun y hy => (canon y).trans (Growing.canon_of_has record.wf hy))
          (by rw [hN.nodes, List.length_append]; omega) (by rw [self]; exact has) (canon _)
      rw [grown, ClauseReads.targets_in wE record.wf record.nodes (x := entryVerName u.root)
        (StateProof.has_of_mem nv), entry_ref_targets formed hp hrty]
      simp [RefTarget.selected, paramTarget, SValuation.holds, choiceHolds]
    · exact paramTarget_at (by rw [places _ versioned, cover.2.1]; exact placed) ((hN.old _ versioned).trans hk)
        ((ExitProof.isVer_of_node? nodeK).trans versionK) ((ExitProof.tyOf_of_node? nodeK).trans typedK) alike
        (param_projection ((formal?_view record.wf hN.known unnamed).trans (record.formal hl formed hp))) captured cap store

end Kernel.DescribeProof.CalleeEnds
