module

public import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges

/-! # Declared cuts outside the header's list of changes (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderPlaces FormsProof

variable {N R : PlaceSet} {o y m x : Owned} {cut : Path}

/-- At an unlisted path both versions are absent or both are present, also
where a capacity changed.
The physical input only has to agree with the incoming version at the
cut itself. No test for a map step is needed for an absent payload. -/
theorem unlisted_cut (closed : ∀ r s, N r → N (r ++ s))
    (incoming : DiffersAt N R o y) (overlay : DiffersAt N R o m)
    (off : ¬ N (tagsTo (some o) cut)) (agree : y.at? cut = x.at? cut)
    (plain : ∀ b a, o.at? cut = some b → x.at? cut = some a → o.unmapped cut = true ∧ x.unmapped cut = true) :
    m.at? cut = x.at? cut ∨ (StateProof.Reaches m cut ∧ StateProof.Reaches x cut) := by
  have away : ¬ placesBelow N (tagsTo (some o) cut) [] := by simpa [placesBelow] using off
  have left := overlay.at_ closed cut
  have right := incoming.at_ closed cut
  unfold SlotDiffers at left right
  rw [agree] at right
  rcases right.resolve_left away with ⟨old, absent⟩ | ⟨_, a, old, found, _⟩
  · rcases left.resolve_left away with ⟨_, missing⟩ | ⟨_, _, full, _⟩
    · exact .inl (missing.trans absent.symm)
    rw [old] at full
    cases full
  rcases left.resolve_left away with ⟨missing, _⟩ | ⟨_, b, _, present, _⟩
  · rw [old] at missing
    cases missing
  obtain ⟨before, actual⟩ := plain _ a old found
  have clear := DiffersAt.unmapped_before closed overlay (.same o) off before
  exact .inr ⟨reaches_cut clear present, reaches_cut actual found⟩

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
  {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v : SValuation} {r ev : String} {d : FormalReads}
  {ty : σ.Ty} {c : Held} {e : RowEntry} {z : Place}

/-- Apply the formation check on this back edge. In particular, the
incoming value used for agreement is the version selected by this
valuation, even if the loop has other back edges. -/
theorem AtFormals.unlisted_backedge (incoming : AtFormals input v (ValueAt σ row alive a.store))
    (laws : StateLaws σ) (wf : entering.WellFormed = true) (wi : input.WellFormed = true)
    (formed : h.formedIn entering nexts = true) (kept : h.keptByNexts entering nexts = true)
    (next : input ∈ nexts) (cover : CoversUnder σ input a v)
    (formal : entering.formal? r = some d) (written : r ∈ h.overlayRoots)
    (partial_ : (h.placesOf r).any ChangedPlace.whole = false)
    (first : entering.rootVer r = some ev) (type : entering.tyOf ev = some ty)
    (cap : contentIn (evalAll σ v entering) d.capture = some c)
    (old : contentValue (evalAll σ v entering) ev = some o)
    (actual : captureContents a.store c = some x)
    (mem : e ∈ row) (write : e.cat = .writes) (param : e.path.param = d.parameter)
    (path : CutPath e c cut z)
    (off : ¬ namedAt σ (h.placesOf r) d.mode.isSome ty (tagsTo (some o) cut))
    (plain : ∀ b u, o.at? cut = some b → x.at? cut = some u → o.unmapped cut = true ∧ x.unmapped cut = true) :
    let m := headerOverlay σ d.mode.isSome o x ty (h.placesOf r)
    m.at? cut = x.at? cut ∨ (StateProof.Reaches m cut ∧ StateProof.Reaches x cut) := by
  have known := (headerParts_of laws formed).known input next
  have formal' := (JoinCovered.formal_same wf wi known r).trans formal
  obtain ⟨last, t, saved, root, _, captured, value⟩ := incoming r d formal'
  have has := has_of_isVal (wf_known wf (r, d) (known_of_formal formal)).2
  have same := content_cases v wf wi (backedge_nodes laws kept next) (.inl has)
  have eq : saved = c := Option.some.inj (captured.symm.trans (same.trans cap))
  subst saved
  obtain ⟨current, finish⟩ := Option.isSome_iff_exists.mp (value.present (tracked_row mem write param))
  rw [finish] at value
  have part := (partial_list formed formal written (by
    intro b hb eq
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp partial_ b.2
      (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, beq_iff_eq.mpr eq⟩, rfl⟩)))).1
  have change := backedge_differs laws wf wi formed kept next cover part first root type old finish
  rw [projection_mode formal] at change
  have right := agrees_entry a.store e c cut z path
  rw [actual] at right
  change x.at? cut = ownedAt a.store z at right
  have left : current.at? cut = ownedAt a.store z := value.agrees e mem write param cut z path
  exact unlisted_cut (named_closed _ _ _) change (overlay_differs d.mode.isSome o x ty (h.placesOf r))
    off (left.trans right.symm) plain

end Kernel.ReferentVersions
