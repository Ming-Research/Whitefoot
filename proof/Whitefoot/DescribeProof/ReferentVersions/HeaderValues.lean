module

public import Whitefoot.StateProof.Header.Backedge
public import Whitefoot.DescribeProof.ClauseReads.HeaderReads
public import Whitefoot.DescribeProof.ReferentVersions.Headers

/-!
# The input selected by the loop edge (#2199)

The header reads a whole referent from the arrival store. At a partial
write its two operands are the entering version evaluated under the
selected input and the current capture. Unwritten roots use the input
lookup. The capture and entry type survive all three cases.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderSummary FormsProof

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop} {r : String} {d : FormalReads}
  {a : ArrivalAt σ} {c : Held} {ty : σ.Ty} {v w : SValuation}

theorem range_of_capture {entry : Store} {p : Place}
    (held : captureTyped σ ty d.mode entry p c = true) (mode : d.mode.isSome = true) :
    ∃ base es ks, c = .range base es ks := by
  cases c with
  | owned => cases held
  | range => exact ⟨_, _, _, rfl⟩
  | ref =>
    obtain ⟨m, eq⟩ := Option.isSome_iff_exists.mp mode
    simp [captureTyped, eq] at held

/-- What a captured place holds has the type of the parameter's referent. -/
theorem there_typed {p : Place} (held : captureTyped σ ty d.mode a.entry p c = true)
    (there : ReferentThere σ a.store ty c) : ReadBase σ ty (captureContents a.store c) d.mode.isSome := by
  cases c with
  | owned => cases held
  | ref =>
    simp only [captureTyped, Bool.and_eq_true] at held
    obtain ⟨_, eq, typed⟩ := there
    cases mode : d.mode with
    | some => rw [mode] at held; cases held.1.1
    | none =>
      intro y value
      cases eq.symm.trans value
      exact typed_of_typedHeld typed
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true] at held
    rw [held.1.1.1.1]
    obtain ⟨_, _, _, _, el, elem, each⟩ := there
    refine ⟨el, projectRange a.store es, elem, rfl, ?_⟩
    intro i y value
    rw [projectRange_get] at value
    obtain ⟨q, slot, actual⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨_, same, typed⟩ := each q (List.mem_of_getElem? slot)
    cases same.symm.trans actual
    exact typed_of_typedHeld typed

/-- A version a header takes whole from the store. -/
theorem ValueAt.whole {p : Place} (held : captureTyped σ ty d.mode a.entry p c = true)
    (there : Tracked row alive r d → ReferentThere σ a.store ty c) :
    ValueAt σ row alive a.store r d ty c (captureContents a.store c) :=
  ⟨fun tracked => there_typed held (there tracked), fun tracked => Option.isSome_iff_exists.mpr ((there tracked).imp fun _ h => h.1),
    fun mode => by obtain ⟨_, _, _, rfl⟩ := range_of_capture held mode; rfl,
    fun tracked => filled_there (there tracked), fun e _ _ _ => ComparedAt.entry _ e _⟩

variable {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}

private theorem not_binder (formed : h.formedIn entering nexts = true)
    (formal : entering.formal? r = some d) :
    ∀ b, h.counted = some b → r ≠ b.root :=
  fun b hb => (Extend.headerOk_of formed).binder b hb (r, d) (known_of_formal formal)

/-- A header summarizes bindings, never the referent of a parameter. -/
theorem formal_unsummarized (formed : h.formedIn entering nexts = true) (formal : entering.formal? r = some d) :
    h.summaries.any (·.1 == r) = false := by
  cases found : h.summaries.any (·.1 == r) with
  | false => rfl
  | true =>
    obtain ⟨⟨r', ls⟩, hm, eq⟩ := List.any_eq_true.1 found
    have eq : r' = r := beq_iff_eq.1 eq
    subst eq
    unfold HeaderInfo.formedIn at formed
    simp only [Bool.and_eq_true] at formed
    obtain ⟨⟨⟨⟨⟨⟨⟨_, c8⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
    have one := List.all_eq_true.1 c8 (r', ls) hm
    simp only [Bool.and_eq_true] at one
    rw [formal] at one
    cases one.1.1.2

/-- A referent the header lists no place of keeps the version it entered with. -/
theorem no_write_lookup (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (hE : entering.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (formal : entering.formal? r = some d) (unsummed : h.summaries.any (·.1 == r) = false)
    (empty : patterns h r = []) :
    (header σ derives entering h).readMeasures.rootVer r = entering.rootVer r := by
  have ok := Extend.headerOk_of formed
  have wf := (Extend.headerValues_wf laws derives (Extend.wellFormed_iff.1 hE) ok).2
  have quiet := header_quiet laws derives wf
  have reads := ClauseReads.headerReads laws derives hE formed
  rw [rootVer_of_roots (readMeasures_kept _).roots, rootVer_of_roots quiet.roots,
    reads.roots r (not_binder formed formal)]
  apply HeaderBinder.headerSummaries_rootVer unsummed
  intro c hc eq
  have mem : c.2 ∈ patterns h r :=
    List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, beq_iff_eq.mpr eq⟩, rfl⟩
  rw [empty] at mem
  cases mem

private theorem no_write_value (laws : StateLaws σ)
    (hE : entering.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (formal : entering.formal? r = some d) (unsummed : h.summaries.any (·.1 == r) = false)
    (empty : patterns h r = []) (kept : h.keptByNexts entering nexts = true)
    (edge : input = entering ∨ input ∈ nexts)
    (wi : input.WellFormed = true) (cover : CoversUnder σ input a v)
    {first last : String} (start : entering.rootVer r = some first) (finish : input.rootVer r = some last)
    (present : (contentValue (evalAll σ v entering) first).isSome = true)
    (now : (contentValue (evalAll σ v input) last).isSome = true) :
    contentValue (evalAll σ v entering) first = contentValue (evalAll σ v input) last := by
  rcases edge with eq | next
  · subst input
    rw [Option.some.inj (start.symm.trans finish)]
  have other : h.counted.map (·.root) ≠ some r := by
    intro eq
    obtain ⟨b, hb, same⟩ := Option.map_eq_some_iff.mp eq
    exact not_binder formed formal b hb same.symm
  have none_ : h.writes.any (fun c => c.1 == r && c.2.whole) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨c, hc, both⟩ := List.any_eq_true.mp yes
    have mem : c.2 ∈ patterns h r :=
      List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, (Bool.and_eq_true_iff.mp both).1⟩, rfl⟩
    rw [empty] at mem
    cases mem
  have part : h.takesPart r = true := by
    unfold HeaderInfo.takesPart
    rw [unsummed, bne_iff_ne.2 other, none_]
    rfl
  obtain ⟨t, type⟩ := HeaderInvariants.root_typed (Extend.wellFormed_iff.1 hE) start
  obtain ⟨x, old⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨y, current⟩ := Option.isSome_iff_exists.mp now
  have diff := HeaderPlaces.backedge_differs laws hE wi formed kept next cover part start finish type old current
  rw [show h.placesOf r = [] from empty] at diff
  rw [old, current, unchanged_header diff]

theorem AtFormals.atHeader {before_ : Store} (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (hE : entering.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (shares : SharesRoots entering input) (rooted : entering.knownRooted = true)
    (values : ∀ n ∈ entering.nodes, n ∈ input.nodes)
    (kept : h.keptByNexts entering nexts = true) (edge : input = entering ∨ input ∈ nexts)
    (start : AtFormals entering v (ValueAt σ row alive before_))
    (cover : CoversUnder σ input a v) (incoming : AtFormals input v (ValueAt σ row alive a.store))
    (keeps : KeepsInputs entering v w)
    (own : ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2)
    (stored : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots → ∀ ty c,
      input.tyOf (entryVerName r) = some ty → contentIn (evalAll σ v input) d.capture = some c →
      Tracked row alive r d → ReferentThere σ a.store ty c)
    (overlay : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots →
      (patterns h r).any (·.whole) = false → Tracked row alive r d → ∀ ev ty c prev,
      entering.rootVer r = some ev → entering.tyOf ev = some ty →
      input.rootVer r = some prev → input.tyOf (entryVerName r) = some ty →
      contentIn (evalAll σ v input) d.capture = some c →
      ValueAt σ row alive a.store r d ty c (contentValue (evalAll σ v input) prev) →
      ReferentThere σ a.store ty c →
      (d.mode.isSome = true → ∃ base es ks, c = .range base es ks) →
      ∀ x, captureContents a.store c = some x →
      ∃ o, contentValue (evalAll σ v entering) ev = some o ∧
        ValueAt σ row alive a.store r d ty c (some (headerOverlay σ d.mode.isSome o x ty (patterns h r)))) :
    AtFormals (header σ derives entering h).readMeasures w (ValueAt σ row alive a.store) := by
  have made := header_made laws derives hE formed
  have parts := headerParts_of laws formed
  generalize dest : (header σ derives entering h).readMeasures = T at made ⊢
  have same := JoinCovered.formal_same hE shares.wf shares.known
  have older : ∀ {y : String}, entering.has y = true →
      contentIn (evalAll σ w T) y = contentIn (evalAll σ v input) y := by
    intro y has
    rw [content_carried hE made.wf made.enters keeps has, content_cases v hE shares.wf values (.inl has)]
  have carries : FormsProof.Carries input T (evalAll σ v input) (evalAll σ w T) :=
    header_carries hE made rooted same (fun _ has => older has)
  intro r d formal
  rw [carries.formal r] at formal
  have formalE : entering.formal? r = some d := by rw [← same]; exact formal
  obtain ⟨prev, ty, c, prevRoot, entryTy, cap, before⟩ := incoming r d formal
  obtain ⟨_, mem⟩ := carries.rooted r prev (mem_of_lookup _ prevRoot) (by rw [formal]; rfl)
  have has : ∃ ver, T.rootVer r = some ver := by
    cases found : T.rootVer r with
    | none => exact absurd found (lookup_ne_none _ mem)
    | some ver => exact ⟨ver, rfl⟩
  obtain ⟨ver, found⟩ := has
  have ent := has_of_isVer (wf_known hE (r, d) (known_of_formal formalE)).1
  refine ⟨ver, ty, c, found, (tyOf_cases hE made.wf made.enters (.inl ent)).trans
    ((tyOf_cases hE shares.wf values (.inl ent)).symm.trans entryTy),
    (carries.capture r d formal).trans cap, ?_⟩
  have range : d.mode.isSome = true → ∃ base es ks, c = .range base es ks := by
    obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, prev) (mem_of_lookup _ prevRoot)
    unfold RootAgreement at agree
    dsimp only at agree
    rw [formal] at agree
    obtain ⟨_, _, F⟩ := formalParts_of laws agree
    cases Option.some.inj (F.capture.symm.trans cap)
    exact range_of_capture (d := d) F.held
  have summed := (made.roots r d formalE ver).1 (mem_of_lookup _ found)
  have unsummarized := formal_unsummarized formed formalE
  rcases root_cases hE parts summed unsummarized with
    ⟨root, unchanged⟩ | ⟨written, ev, partTy, root, typed, named, node⟩
  · -- The loop does not write the referent.
    have oldRoot := no_write_lookup laws derives hE formed formalE unsummarized unchanged
    rw [dest] at oldRoot
    have first := oldRoot.symm.trans found
    have content : contentValue (evalAll σ w T) ver = contentValue (evalAll σ v entering) ver := by
      unfold contentValue
      rw [content_carried hE made.wf made.enters keeps (has_of_isVer (wf_rootVer hE (r, ver) root))]
    obtain ⟨old, oldTy, _, oldRoot', oldEntry, _, old_⟩ := start r d formalE
    have same := Option.some.inj (oldRoot'.symm.trans first)
    subst old
    have same := Option.some.inj (oldEntry.symm.trans
      ((tyOf_cases hE shares.wf values (.inl ent)).symm.trans entryTy))
    subst oldTy
    rw [content]
    by_cases tracked : Tracked row alive r d
    · rw [no_write_value laws hE formed formalE unsummarized unchanged kept edge shares.wf cover
        first prevRoot (old_.present tracked) (before.present tracked)]
      exact before
    · exact .untracked tracked old_.counted
  · have named : ver = versionName h r := named
    have value : w.own (versionName h r) = rootContent entering a r := by
      refine own (versionName h r, _) (List.mem_filterMap.2 ⟨r, written, ?_⟩)
      show (if (entering.rootVer r).isNone = true then none else _) = _
      rw [show entering.rootVer r = some ev from root]
      rfl
    obtain ⟨e, member, typeEq⟩ := shares.roots (r, ev) (mem_of_lookup _ root)
    obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, e) member
    unfold RootAgreement at agree
    dsimp only at agree
    rw [formal] at agree
    obtain ⟨c', t, F⟩ := formalParts_of laws agree
    have capEq : c' = c := Option.some.inj (F.capture.symm.trans cap)
    subst c
    have tyEq : t = ty := Option.some.inj (F.entryTy.symm.trans entryTy)
    subst ty
    have types : partTy = t := Option.some.inj (typed.symm.trans (typeEq.symm.trans F.verTy))
    subst partTy
    have thereIf := stored r d formalE written t c' entryTy cap
    have read := value.trans (root_content laws parts hE shares cover formalE member cap)
    have node' := made.sub _ node
    rw [named]
    cases whole : (patterns h r).any (·.whole) with
    | true =>
      have actual := contentValue_map ((header_own made.wf w node' whole).trans read)
      rw [actual]
      exact ValueAt.whole (a := a) F.held thereIf
    | false =>
      have over : ∀ o x, contentValue (evalAll σ v entering) ev = some o → captureContents a.store c' = some x →
          contentIn (evalAll σ w T) (versionName h r) =
            some (.owned (headerOverlay σ d.mode.isSome o x t (patterns h r))) := by
        intro o x old now
        have hasEv := has_of_isVer (wf_rootVer hE (r, ev) (mem_of_lookup _ root))
        have old' : contentValue (evalAll σ w T) ev = some o := by
          unfold contentValue
          rw [content_carried hE made.wf made.enters keeps hasEv]
          exact old
        rw [now, Option.map_some] at read
        rw [header_over made.wf w node' (by simp [whole]) old'
          ((tyOf_cases hE made.wf made.enters (.inl hasEv)).trans typed) read, projection_mode formalE]
      by_cases tracked : Tracked row alive r d
      case neg =>
        refine .untracked tracked fun mode => ?_
        obtain ⟨base, es, ks, rfl⟩ := range mode
        obtain ⟨_, _, _, oldRoot, _, _, old_⟩ := start r d formalE
        cases Option.some.inj (oldRoot.symm.trans root)
        obtain ⟨o, old⟩ := Option.isSome_iff_exists.mp (old_.counted mode)
        exact (congrArg Option.isSome (contentValue_map (o := some _) (over o _ old rfl))).trans rfl
      have there := thereIf tracked
      have applyOverlay := overlay r d formalE written whole tracked ev t c' prev root typed prevRoot entryTy cap before
        there range
      obtain ⟨x, now, _⟩ := there
      obtain ⟨o, old, done_⟩ := applyOverlay x now
      unfold contentValue
      rw [over o x old now]
      exact done_

end Kernel.ReferentVersions
