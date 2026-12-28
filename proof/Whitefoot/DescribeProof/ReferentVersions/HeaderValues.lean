import Whitefoot.DescribeProof.ReferentVersions.Headers

/-!
# The input selected by the loop edge (#2199)

The header reads a whole referent from the arrival store. At a partial
write its two operands are the entering version evaluated under the
selected input and the current capture. Unwritten roots use the input
lookup. The capture and entry type survive all three cases.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderSummary FormsProof

variable {σ : StateSetting} {row : List RowEntry} {r : String} {d : FormalReads}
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

theorem ValueAt.whole {p : Place} (held : captureTyped σ ty d.mode a.entry p c = true)
    (there : ReferentThere σ a.store ty c) :
    ValueAt σ row a.store r d ty c (captureContents a.store c) := by
  have exists_ : ∃ x, captureContents a.store c = some x := there.imp fun _ h => h.1
  refine ⟨?_, Option.isSome_iff_exists.mpr exists_, filled_there there,
    fun e _ _ _ => agrees_entry _ e _⟩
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
    rw [held.1.1.1]
    obtain ⟨_, _, _, _, el, elem, each⟩ := there
    refine ⟨el, projectRange a.store es, elem, rfl, ?_⟩
    intro i y value
    rw [projectRange_get] at value
    obtain ⟨q, slot, actual⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨_, same, typed⟩ := each q (List.mem_of_getElem? slot)
    cases same.symm.trans actual
    exact typed_of_typedHeld typed

variable {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}

theorem AtFormals.atHeader (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (hE : entering.WellFormed = true) (formed : h.formedIn entering nexts = true)
    (shares : SharesRoots entering input) (rooted : entering.knownRooted = true)
    (values : ∀ n ∈ entering.nodes, n ∈ input.nodes)
    (unwritten : ∀ r e, (r, e) ∈ entering.roots → (entering.formal? r).isSome = true →
      r ∉ h.overlayRoots → input.rootVer r = some e)
    (cover : CoversUnder σ input a v) (incoming : AtFormals input v (ValueAt σ row a.store))
    (keeps : KeepsInputs entering v w)
    (own : ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2)
    (stored : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots → ∀ ty c,
      input.tyOf (entryVerName r) = some ty → contentIn (evalAll σ v input) d.capture = some c →
      ReferentThere σ a.store ty c)
    (overlay : ∀ r d, entering.formal? r = some d → r ∈ h.overlayRoots →
      (patterns h r).any (·.whole) = false → ∀ ev ty c prev,
      entering.rootVer r = some ev → entering.tyOf ev = some ty →
      input.rootVer r = some prev → contentIn (evalAll σ v input) d.capture = some c →
      ValueAt σ row a.store r d ty c (contentValue (evalAll σ v input) prev) →
      ReferentThere σ a.store ty c →
      (d.mode.isSome = true → ∃ base es ks, c = .range base es ks) →
      ∀ x, captureContents a.store c = some x →
      ∃ o, contentValue (evalAll σ v entering) ev = some o ∧
        ValueAt σ row a.store r d ty c (some (headerOverlay σ d.mode.isSome o x ty (patterns h r)))) :
    AtFormals (header σ derives entering h).readMeasures w (ValueAt σ row a.store) := by
  have made := header_made laws derives hE formed
  have parts := headerParts_of laws formed
  generalize (header σ derives entering h).readMeasures = T at made ⊢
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
  have summed := (made.roots r d formalE ver).1 (mem_of_lookup _ found)
  have unsummarized : h.summaries.any (·.1 == r) = false := by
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
      rw [formalE] at one
      cases one.1.1.2
  rcases root_cases hE parts summed unsummarized with
    ⟨root, unchanged⟩ | ⟨written, ev, partTy, root, typed, named, node⟩
  · -- The loop does not write the referent.
    have apart : r ∉ h.overlayRoots := by
      intro written
      obtain ⟨x, hx, eq⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 written).1)
      have : x.2 ∈ patterns h r := List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, beq_iff_eq.2 eq⟩, rfl⟩
      rw [show patterns h r = [] from unchanged] at this
      cases this
    have eq := Option.some.inj (prevRoot.symm.trans (unwritten r ver root (by rw [formalE]; rfl) apart))
    subst prev
    unfold contentValue
    rw [older (has_of_isVer (wf_rootVer hE (r, ver) root))]
    exact before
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
    have there := stored r d formalE written t c' entryTy cap
    have read := value.trans (root_content laws parts hE shares cover formalE member cap)
    have node' := made.sub _ node
    rw [named]
    cases whole : (patterns h r).any (·.whole) with
    | true =>
      have actual := contentValue_map ((header_own made.wf w node' whole).trans read)
      rw [actual]
      exact ValueAt.whole (a := a) F.held there
    | false =>
      have applyOverlay := overlay r d formalE written whole ev t c' prev root typed prevRoot cap before
        there (range_of_capture (d := d) F.held)
      obtain ⟨x, now, _⟩ := there
      obtain ⟨o, old, done_⟩ := applyOverlay x now
      have hasEv := has_of_isVer (wf_rootVer hE (r, ev) (mem_of_lookup _ root))
      have typed' := (tyOf_cases hE made.wf made.enters (.inl hasEv)).trans typed
      have old' : contentValue (evalAll σ w T) ev = some o := by
        unfold contentValue
        rw [content_carried hE made.wf made.enters keeps hasEv]
        exact old
      rw [now, Option.map_some] at read
      unfold contentValue
      rw [header_over made.wf w node' (by simp [whole]) old' typed' read, projection_mode formalE]
      exact done_

end Kernel.ReferentVersions
