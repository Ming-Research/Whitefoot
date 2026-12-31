module

public import Whitefoot.DescribeProof.ReferentVersions.StoredWhole
public import Whitefoot.DescribeProof.ReferentVersions.BackedgeCuts

/-! # Whole declarations and proper parts at a partial overlay (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderPlaces FormsProof

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
  {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v : SValuation}

/-- A whole declaration suffices for replacement even when a header lists
only a field or a change in capacity. Other declarations on this parameter
still require their own back-edge checks. -/
theorem whole_overlay_cut {d : FormalReads} {ty : σ.Ty} {s : Store} {base : Place}
    {keys : List Place} {o x : Owned}
    (whole : ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = [])
    (there : ReferentThere σ s ty (.ref base keys))
    (actual : captureContents s (.ref base keys) = some x) :
    TypedCut σ row d ty (.ref base keys) o s [] := by
  obtain ⟨e, mem, write, param, bare⟩ := whole
  obtain ⟨y, cap, typed⟩ := there
  have same : y = x := Option.some.inj (cap.symm.trans actual)
  subst y
  refine ⟨⟨e, mem, write, param, base.below [], ?_, rfl⟩, fun _ =>
    ⟨unmapped_nil o, x, ?_, typed_of_typedHeld typed⟩⟩
  · simp [RowPath.below, bare]
  · simp [actual, Owned.at?]

/-- The remaining local checks for an ordinary reference. There is no
replacement obligation here if the row writes the entire parameter.
An unlisted cut only needs the map check when occupied on both sides. -/
structure OverlayParts (row : List RowEntry) (d : FormalReads) (ty : σ.Ty)
    (c : Held) (s : Store) (o x : Owned) (cs : List ChangedPlace) (back : Prop) : Prop where
  changes : ¬ (∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = []) →
    ∀ p, HeaderChange (namedAt σ cs d.mode.isSome ty) (roomsAt σ cs d.mode.isSome ty)
      o (headerOverlay σ d.mode.isSome o x ty cs) p →
      ∃ q, TypedCut σ row d ty c o s q ∧ q <+: p
  proper : back → ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
    ∀ cut z, CutPath e c cut z → cut ≠ [] →
      let m := headerOverlay σ d.mode.isSome o x ty cs
      let named := namedAt σ cs d.mode.isSome ty (tagsTo (some o) cut)
      (named → (m.at? cut = none ∧ x.at? cut = none) ∨ (StateProof.Reaches m cut ∧ StateProof.Reaches x cut)) ∧
      (¬ named → ∀ b u, o.at? cut = some b → x.at? cut = some u →
        o.unmapped cut = true ∧ x.unmapped cut = true)

/-- A parameter written only as a whole has no proper declared cut,
even for a partial overlay deep inside the captured object. -/
theorem OverlayParts.of_bare {d : FormalReads} {ty : σ.Ty} {s : Store} {base : Place}
    {keys : List Place} {o x : Owned} {cs : List ChangedPlace} {back : Prop}
    (written : ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter)
    (bare : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → e.path.steps = []) :
    OverlayParts row d ty (.ref base keys) s o x cs back where
  changes := by
    intro missing
    obtain ⟨e, mem, cat, param⟩ := written
    exact False.elim (missing ⟨e, mem, cat, param, bare e mem cat param⟩)
  proper := by
    intro _ e mem cat param cut z path ne
    have eq : cut = e.path.below := path.1
    exact False.elim (ne (by simp [eq, RowPath.below, bare e mem cat param]))

theorem HeaderCuts.of_parts (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (wi : input.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (kept : h.keptByNexts entering nexts = true) (edge : input = entering ∨ input ∈ nexts)
    (cover : CoversUnder σ input a v) (incoming : AtFormals input v (ValueAt σ row alive a.store))
    (other : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots → ∀ ty c,
      input.tyOf (entryVerName r) = some ty → contentIn (evalAll σ v input) d.capture = some c →
      Tracked row alive r d →
      ¬ (∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = []) →
      ReferentThere σ a.store ty c)
    (listed : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots →
      (h.placesOf r).any ChangedPlace.whole = false → ∃ e ∈ row, e.cat = .writes ∧
        e.path.param = d.parameter ∧ (d.mode.isSome = true → e.path.steps = []))
    (parts : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots →
      (h.placesOf r).any ChangedPlace.whole = false → d.mode.isSome = false →
      ∀ ev ty base keys o x, entering.rootVer r = some ev → entering.tyOf ev = some ty →
      contentIn (evalAll σ v entering) d.capture = some (.ref base keys) →
      contentValue (evalAll σ v entering) ev = some o → captureContents a.store (.ref base keys) = some x →
      ReferentThere σ a.store ty (.ref base keys) →
      OverlayParts row d ty (.ref base keys) a.store o x (h.placesOf r) (input ∈ nexts)) :
    HeaderCuts row alive entering input h nexts a v := by
  have hp := headerParts_of laws formed
  have known : input.known = entering.known := by
    rcases edge with eq | next
    · rw [eq]
    exact hp.known _ next
  have stored : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots → ∀ ty c,
      input.tyOf (entryVerName r) = some ty → contentIn (evalAll σ v input) d.capture = some c →
      Tracked row alive r d → ReferentThere σ a.store ty c := by
    intro r d formal written ty c type cap tracked
    by_cases whole : ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = []
    · exact incoming.stored_whole laws cover ((JoinCovered.formal_same wf wi known r).trans formal) type cap whole
    exact other r d formal written ty c type cap tracked whole
  refine ⟨stored, ?_, ?_⟩
  · intro r d formal written part
    obtain ⟨e, mem, write, param, _⟩ := listed r d formal written part
    exact ⟨e, mem, write, param⟩
  · intro r d formal written part ev ty c o x root type cap old actual
    obtain ⟨e, mem, write, param, bare⟩ := listed r d formal written part
    by_cases projected : d.mode.isSome = true
    · exact .inl ⟨projected, e, mem, write, param, bare projected⟩
    · have mode := Bool.eq_false_iff.mpr projected
      have shares : SharesRoots entering input := by
        rcases edge with eq | next
        · subst input
          exact ⟨wf, rfl, fun rv hm => ⟨rv.2, hm, rfl⟩, fun _ _ _ _ => rfl⟩
        exact ⟨wi, hp.known _ next, hp.roots _ next, fun b hb u hu => (hp.params b hb u hu).2.2 _ next⟩
      have nodes : ∀ n ∈ entering.nodes, n ∈ input.nodes := by
        rcases edge with eq | next
        · rw [eq]
          exact fun _ hm => hm
        exact backedge_nodes laws kept next
      obtain ⟨last, member, typeEq⟩ := shares.roots (r, ev) (mem_of_lookup _ root)
      obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, last) member
      unfold RootAgreement at agree
      dsimp only at agree
      rw [(JoinCovered.formal_same wf wi shares.known r).trans formal] at agree
      obtain ⟨saved, t, F⟩ := formalParts_of laws agree
      have te : ty = t := Option.some.inj (type.symm.trans (typeEq.symm.trans F.verTy))
      subst t
      have has := has_of_isVal (wf_known wf (r, d) (known_of_formal formal)).2
      have ce := Option.some.inj (F.capture.symm.trans ((content_cases v wf wi nodes (.inl has)).trans cap))
      subst saved
      have there := stored r d formal written ty c F.entryTy F.capture (tracked_row mem write param)
      obtain ⟨base, keys, rfl⟩ : ∃ base keys, c = .ref base keys := by
        have single := Writes.capture_mode F.held
        rw [mode] at single
        have held := F.held
        cases c with
        | ref => exact ⟨_, _, rfl⟩
        | range => cases single
        | owned => cases held
      have checks := parts r d formal written part mode ev ty base keys o x root type cap old actual there
      right
      constructor
      · by_cases whole : ∃ b ∈ row, b.cat = .writes ∧ b.path.param = d.parameter ∧ b.path.steps = []
        · exact fun _ _ => ⟨[], whole_overlay_cut whole there actual, List.nil_prefix⟩
        · exact checks.changes whole
      intro next b hb cat same cut z path
      by_cases nil : cut = []
      · subst cut
        exact .inr ⟨.nil _, .nil _⟩
      obtain ⟨named, plain⟩ := checks.proper next b hb cat same cut z path nil
      by_cases hit : namedAt σ (h.placesOf r) d.mode.isSome ty (tagsTo (some o) cut)
      · exact named hit
      exact incoming.unlisted_backedge laws wf wi formed kept next cover formal written part root type
        cap old actual hb cat same path hit (plain hit)

/-- If every overlaid formal is written and its writes all name the
whole parameter, both incoming edges follow from the incoming versions.
The header may still overlay only part of each object. -/
theorem HeaderCuts.of_bare (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (wi : input.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (kept : h.keptByNexts entering nexts = true) (edge : input = entering ∨ input ∈ nexts)
    (cover : CoversUnder σ input a v) (incoming : AtFormals input v (ValueAt σ row alive a.store))
    (rows : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots →
      (∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter) ∧
      (∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → e.path.steps = [])) :
    HeaderCuts row alive entering input h nexts a v := by
  refine HeaderCuts.of_parts laws wf wi formed kept edge cover incoming ?_ ?_ ?_
  · intro r d formal written _ _ _ _ _ missing
    obtain ⟨⟨e, mem, cat, param⟩, bare⟩ := rows r d formal written
    exact False.elim (missing ⟨e, mem, cat, param, bare e mem cat param⟩)
  · intro r d formal written _
    obtain ⟨⟨e, mem, cat, param⟩, bare⟩ := rows r d formal written
    exact ⟨e, mem, cat, param, fun _ => bare e mem cat param⟩
  · intro r d formal written _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact OverlayParts.of_bare (rows r d formal written).1 (rows r d formal written).2

end Kernel.ReferentVersions
