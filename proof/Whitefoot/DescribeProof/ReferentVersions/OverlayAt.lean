module

public import Whitefoot.DescribeProof.ReferentVersions.OverlayPaths

/-! # A loop header's cuts from its declared paths (#2263)

Above each listed place is a declared path. So each change the overlay makes to
the entering version is under a typed cut of the row, for the entering edge and
for a back edge.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderPlaces FormsProof DescribeProof

section Header

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
  {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v : SValuation}

/-- The type and the capture of a formal's entry are the same in the entering
state and in the input selected on an edge. -/
theorem entering_parts (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (wi : input.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (kept : h.keptByNexts entering nexts = true) (edge : input = entering ∨ input ∈ nexts)
    (cover : CoversUnder σ input a v) {r ev : String} {d : FormalReads}
    (formal : entering.formal? r = some d) (root : entering.rootVer r = some ev) :
    ∃ ty c p, entering.tyOf ev = some ty ∧ entering.tyOf (entryVerName r) = some ty ∧
      contentIn (evalAll σ v entering) d.capture = some c ∧ input.formal? r = some d ∧
      input.tyOf (entryVerName r) = some ty ∧ contentIn (evalAll σ v input) d.capture = some c ∧
      captureTyped σ ty d.mode a.entry p c = true := by
  have hp := headerParts_of laws formed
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
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, last) member
  unfold RootAgreement at agree
  dsimp only at agree
  have formal' := (JoinCovered.formal_same wf wi shares.known r).trans formal
  rw [formal'] at agree
  obtain ⟨c, ty, F⟩ := formalParts_of laws agree
  have hasCap := has_of_isVal (wf_known wf (r, d) (known_of_formal formal)).2
  have hasTy := has_of_isVer (wf_known wf (r, d) (known_of_formal formal)).1
  exact ⟨ty, c, p, typeEq.symm.trans F.verTy, (tyOf_cases wf wi nodes (.inl hasTy)).symm.trans F.entryTy,
    (content_cases v wf wi nodes (.inl hasCap)).symm.trans F.capture, formal', F.entryTy, F.capture, F.held⟩

/-- A header's cuts, for the entering edge and a back edge, from a
declared path above each listed place. -/
theorem HeaderCuts.of_declared (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (wi : input.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (kept : h.keptByNexts entering nexts = true) (edge : input = entering ∨ input ∈ nexts)
    (cover : CoversUnder σ input a v) (incoming : AtFormals input v (ValueAt σ row alive a.store))
    {before : Store} (start : AtFormals entering v (ValueAt σ row alive before))
    {Alone : FormalReads → σ.Ty → ChangedPlace → Prop}
    (stored : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots → ∀ ty c,
      input.tyOf (entryVerName r) = some ty → contentIn (evalAll σ v input) d.capture = some c →
      Tracked row alive r d → ReferentThere σ a.store ty c)
    (declared : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots →
      (h.placesOf r).any ChangedPlace.whole = false → ∀ ev ty s p c, entering.rootVer r = some ev →
        entering.tyOf ev = some ty → captureTyped σ ty d.mode s p c = true →
          PartsDeclared row d ty (Alone d ty) (h.placesOf r))
    (idle : ∀ r d, entering.formal? r = some d → Tracked row alive r d → d.mode.isSome = false →
      ∀ ev ty base keys o x, entering.rootVer r = some ev → entering.tyOf ev = some ty →
        contentIn (evalAll σ v entering) d.capture = some (.ref base keys) →
        contentValue (evalAll σ v entering) ev = some o → captureContents a.store (.ref base keys) = some x →
        σ.typed o ty = true → σ.typed x ty = true → ∀ c, Alone d ty c → IdleWord σ row d ty c o x) :
    HeaderCuts row alive entering input h nexts a v := by
  refine ⟨stored, ?_⟩
  intro r d formal written part ev ty c o x root type cap old actual
  obtain ⟨t, saved, p, type', inputTy, cap', formal', entryTy, capture, held⟩ :=
    entering_parts laws wf wi formed kept edge cover formal root
  have tyEq : t = ty := Option.some.inj (type'.symm.trans type)
  have capEq : saved = c := Option.some.inj (cap'.symm.trans cap)
  rw [tyEq] at inputTy entryTy held
  rw [capEq] at capture held
  have entries := declared r d formal written part ev ty _ p c root type held
  obtain ⟨e, mem, write, param⟩ := entries.written
  by_cases projected : d.mode.isSome = true
  · rcases entries.projected projected with whole | lengths
    · exact .inl ⟨projected, whole⟩
    by_cases whole : ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = []
    · exact .inl ⟨projected, whole⟩
    obtain ⟨names, rooms⟩ := lengths_name_nothing (σ := σ) (ty := ty) lengths
    rw [projected]
    exact .inr fun p change => (change.elim (fun h => names _ h.1) fun h => rooms _ h.1).elim
  have mode := Bool.eq_false_iff.mpr projected
  have tracked : Tracked row alive r d := tracked_row mem write param fun range => absurd range projected
  obtain ⟨base, keys, rfl⟩ : ∃ base keys, c = .ref base keys := by
    have single := Writes.capture_mode held
    rw [mode] at single
    cases c with
    | ref => exact ⟨_, _, rfl⟩
    | range => cases single
    | owned => cases held
  -- The value the loop was entered with, and the one selected on this edge.
  obtain ⟨ev', t0, c0, root0, type0, cap0, entered⟩ := start r d formal
  cases Option.some.inj (root0.symm.trans root)
  cases Option.some.inj (type0.symm.trans inputTy)
  cases Option.some.inj (cap0.symm.trans cap)
  rw [old] at entered
  obtain ⟨now, t1, c1, root1, type1, cap1, value⟩ := incoming r d formal'
  cases Option.some.inj (type1.symm.trans entryTy)
  cases Option.some.inj (cap1.symm.trans capture)
  obtain ⟨y, finish⟩ := Option.isSome_iff_exists.mp (value.present tracked)
  rw [finish] at value
  have parts := (partial_list formed formal written (by
    intro b hb eq
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp part b.2
      (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, beq_iff_eq.mpr eq⟩, rfl⟩)))).1
  have change : DiffersAt (namedAt σ (h.placesOf r) d.mode.isSome ty)
      (roomsAt σ (h.placesOf r) d.mode.isSome ty) o y := by
    rcases edge with eq | next
    · subst input
      cases Option.some.inj (root1.symm.trans root)
      cases Option.some.inj (finish.symm.trans old)
      exact .same _
    · have made := backedge_differs laws wf wi formed kept next cover parts root root1 type old finish
      rwa [projection_mode formal] at made
  have first := entered.base tracked
  have second := value.base tracked
  rw [mode] at first second
  obtain ⟨x', captured, typed⟩ := stored r d formal written ty _ entryTy capture tracked
  have full : typedHeld σ (.owned x') ty = true := typed
  rw [Option.some.inj (captured.symm.trans actual)] at full
  have above : ∀ c ∈ h.placesOf r, PathDeclared row d ty c ∨ IdleWord σ row d ty c o x := by
    intro c hc
    exact (entries.above mode c hc).imp id (idle r d formal tracked mode ev ty base keys o x root type cap old actual
      (first o rfl) (Bool.and_eq_true_iff.mp full).2 c)
  exact .inr (overlay_changes laws mode tracked entered value above change
    (overlay_differs _ o x ty _) (headerOverlay_mix _ o x ty _))

end Header

end Kernel.ReferentVersions
