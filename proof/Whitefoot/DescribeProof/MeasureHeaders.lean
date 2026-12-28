import Whitefoot.DescribeProof.MeasurePrefixes
import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges
import Whitefoot.StateProof.Header.Windows

/-! # Raw header versions and the selected invariant inputs -/

namespace Kernel.StateProof

open ReferentVersions Growing Iterations HeaderSummary HeaderPlaces HeaderInvariants PointValues

variable {σ : StateSetting} {row : List RowEntry} {st s : State σ} {a : ArrivalAt σ} {saved : Store}
  {v u w initial : SValuation} {h : HeaderInfo} {nexts : List (State σ)}
  {derives : State σ → Obligation → Bool}

/-- A projection uses the index in the saved capture and has no
whole-container typing obligation. -/
theorem projected_cut_at {r : String} {d : FormalReads} {ty : σ.Ty} {b : RunBase}
    {es ks : List Place} {i : Nat} {p : Place} {e : RowEntry} {old : Owned}
    (before : ValueAt σ row saved r d ty (.range b es ks) (some old))
    (projected : d.mode.isSome = true) (member : e ∈ row) (writes : e.cat = .writes)
    (param : e.path.param = d.parameter) (whole : e.path.steps = [])
    (slot : es[i]? = some p) (plain : ∀ m, old ≠ .keyed m)
    (there : ReferentThere σ a.store ty (.range b es ks)) :
    TypedCut σ row d ty (.range b es ks) old a.store [i] ∧
    Reaches old [i] ∧ Reaches (projectRange a.store es) [i] := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (before.filled b es ks rfl i p slot old rfl)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    (filled_there there b es ks rfl i p slot (projectRange a.store es) rfl)
  exact ⟨⟨⟨e, member, writes, param, p, whole, i, rfl, slot⟩, by simp [projected]⟩,
    reaches_cut (WindowChanges.unmapped_one plain i) hx,
    reaches_cut (WindowChanges.unmapped_one (w := projectRange a.store es) (by simp [projectRange]) i) hy⟩

/-- Restrict only version nodes and captures. No coverage or measure
typing of the extended state is involved. -/
private theorem restrict_versions {T : State σ} (wf : st.WellFormed = true)
    (more : Extend.QuietWF st T) (all : AtFormals T w (ValueAt σ row a.store)) :
    AtFormals st w (ValueAt σ row a.store) := by
  intro r d formal
  have next := more.2.wellFormed
  obtain ⟨ver, ty, c, root, type, cap, value⟩ := all r d
    ((JoinCovered.formal_same wf next more.1.known r).trans formal)
  have found := (rootVer_of_roots more.1.roots r).symm.trans root
  obtain ⟨entry, held⟩ := wf_known wf (r, d) (known_of_formal formal)
  have has := has_of_isVer (wf_rootVer wf (r, ver) (mem_of_lookup _ found))
  have nodes := more.1.adds.nodes
  refine ⟨ver, ty, c, found, (tyOf_cases wf next nodes (.inl (has_of_isVer entry))).symm.trans type,
    (content_cases w wf next nodes (.inl (has_of_isVal held))).symm.trans cap, ?_⟩
  unfold contentValue at value
  rw [content_cases w wf next nodes (.inl has)] at value
  exact value

/-- Path evidence at the physical input. The comparison is between the
entering version and the actual overlay, never an intermediate fold. -/
structure HeaderCuts (row : List RowEntry) (st s : State σ) (h : HeaderInfo)
    (nexts : List (State σ)) (a : ArrivalAt σ) (v : SValuation) : Prop where
  stored : ∀ r d, st.formal? r = some d → r ∈ h.overlayRoots → ∀ ty c,
    s.tyOf (entryVerName r) = some ty → contentIn (evalAll σ v s) d.capture = some c →
    ReferentThere σ a.store ty c
  parts : ∀ r d, st.formal? r = some d → r ∈ h.overlayRoots →
    (patterns h r).any ChangedPlace.whole = false → ∀ ev ty c o x,
    st.rootVer r = some ev → st.tyOf ev = some ty → contentIn (evalAll σ v st) d.capture = some c →
    contentValue (evalAll σ v st) ev = some o → captureContents a.store c = some x →
    let cs := patterns h r
    let pj := d.mode.isSome
    let m := headerOverlay σ pj o x ty cs
    (∀ p, HeaderChange (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o m p →
      ∃ q, TypedCut σ row d ty c o a.store q ∧ q <+: p) ∧
    (s ∈ nexts → ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ∀ cut z, CutPath e c cut z → Reaches m cut ∧ Reaches x cut)

theorem header_bases_at (derives : State σ → Obligation → Bool)
    (arrived : ArrivesAtHeader σ st h nexts s a v) (kept : h.keptByNexts st nexts = true)
    (earlier : KeepsInputs st initial v)
    (before : AtFormals st initial (ValueAt σ row saved))
    (incoming : AtFormals s v (ValueAt σ row a.store)) (cuts : HeaderCuts row st s h nexts a v)
    (inputs : HeaderInputs σ st h a v u) (same : KeepsHeaderValues σ st h u w)
    (choices : w.took = a.took) (places : w.place = a.place) :
    AtFormals (headerValues σ derives st h) w (ValueAt σ row a.store) ∧
    AtFormals (header σ derives st h) w (ValueAt σ row a.store) := by
  have laws := arrived.1
  have wf := arrived.2.1
  have formed := arrived.2.2.2.1
  have edge := arrived.2.2.2.2
  have inv := FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp wf) earlier
  have keep : KeepsInputs st v w := by
    intro n hn
    rw [same.1]
    exact inputs.1 n hn
  have own : ∀ x ∈ h.rootValues st a, w.own x.1 = x.2 :=
    fun x hx => (same.2.2 _ (rootValues_has wf x hx)).trans (inputs.2.2.2 x hx)
  have start : AtFormals st v (ValueAt σ row saved) := by
    unfold AtFormals
    rw [inv]
    exact before
  have values := AtFormals.headerEdges (w := w) derives arrived ⟨keep, choices, places, own⟩ kept
    (headerArrival_covers edge) start incoming cuts.stored cuts.parts
  have binder := (Extend.headerValues_wf laws derives (Extend.wellFormed_iff.mp wf)
    (Extend.headerOk_of formed)).2
  have raw := Extend.header_wf laws derives binder
  have more := Extend.readMeasures_more laws raw.2
  have result := restrict_versions raw.2.wellFormed ⟨more.quiet, more.wf⟩ values
  exact ⟨restrict_versions binder.wellFormed raw result, result⟩

theorem header_selection_at {prior : SValuation → Prop} (sound : DerivesSound σ derives)
    (arrived : ArrivesAtHeader σ st h nexts s a v) (kept : h.keptByNexts st nexts = true)
    (earlier : KeepsInputs st initial v)
    (before : AtFormals st initial (ValueAt σ row saved))
    (incoming : AtFormals s v (ValueAt σ row a.store)) (cuts : HeaderCuts row st s h nexts a v)
    (apart : (headerValues σ derives st h).bindingsApart (clauseNames h) = true)
    (accepted : headerRejection derives h st nexts = none) (input : prior v)
    (available : ReadsAvailable σ (headerValues σ derives st h) a h.stated (FromHeader st s h a prior)) :
    let raw := header σ derives st h
    let t := headerValues σ derives st h
    let m := (t.valuesFor (clauseNames h) (fun _ => none) (some (h.stated.flatMap Stated.readUses))).2
    ∃ w, FromHeader st s h a prior w ∧ CoversUnder σ raw a w ∧
      AtFormals raw w (ValueAt σ row a.store) ∧ VersionsTyped raw w ∧
      ∀ use ∈ h.stated.flatMap Stated.readUses, ∀ b y,
        use.selection = some b → use.mapped m = some y → m.length use.root = none →
        ∃ x ty, Holds1 raw w y x ty ∧ typedHeld σ (.owned x) ty = true := by
  obtain ⟨u, w, from_, raw, _, same, inputs, _, mid, binder, _, saved, _, _, selected⟩ :=
    header_inputs sound arrived apart accepted input available
  have atBinder := (header_bases_at derives arrived kept earlier before incoming cuts inputs saved binder.1 binder.2.1).1
  have atRaw := (header_bases_at derives arrived kept earlier before incoming cuts inputs same raw.1 raw.2.1).2
  exact ⟨w, from_, raw, atRaw, (raw_bases arrived.1 raw atRaw).2,
    selected (raw_bases arrived.1 binder atBinder).1⟩

end Kernel.StateProof
