module

public import Whitefoot.DescribeProof.MeasurePrefixes
public import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges
public import Whitefoot.StateProof.MappedMeasures

/-! # The type of a version that a selection reuses

A clause can select through a reference to a parameter's referent after the
parameter itself has ended or has another referent. The contents of the version
are then not compared with the store. Where the row writes nothing of the
parameter, the version still has the contents the referent had at the entry, and
those have its type. -/

@[expose] public section


namespace Kernel.StateProof

open ReferentVersions PointValues Growing Iterations HeaderSummary FormsProof

variable {σ : StateSetting} {st T enter : State σ} {a : ArrivalAt σ} {v w : SValuation}
  {row : List RowEntry} {alive : String → Prop} {r x : String} {d : FormalReads}
  {h : HeaderInfo} {nexts : List (State σ)}

/-- The version of `r` has the contents of the version the entry gave it. -/
def EntryVersion (st : State σ) (v : SValuation) (r : String) : Prop :=
  ∀ ver, st.rootVer r = some ver →
    contentValue (evalAll σ v st) ver = contentValue (evalAll σ v st) (entryVerName r)

/-- A later state that keeps the version and the values of the nodes keeps it. -/
theorem EntryVersion.kept (entry : EntryVersion st v r) (wf : st.WellFormed = true) (after : T.WellFormed = true)
    (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) (keep : KeepsInputs st v w) (formal : st.formal? r = some d)
    (same : T.rootVer r = st.rootVer r) : EntryVersion T w r := by
  intro ver root
  rw [same] at root
  have old := entry ver root
  have hasVer := has_of_isVer (wf_rootVer wf (r, ver) (mem_of_lookup _ root))
  have hasEntry := has_of_isVer (wf_known wf (r, d) (known_of_formal formal)).1
  unfold contentValue at old ⊢
  rw [content_carried wf after sub keep hasVer, content_carried wf after sub keep hasEntry]
  exact old

/-- The version of each single parameter a selection of `x` reuses is one whose
contents are followed, or one with its entry contents. -/
def SelectionTyped (row : List RowEntry) (alive : String → Prop) (st : State σ) (v : SValuation)
    (x : String) : Prop :=
  ∀ r d, SelectsRoot st x r → st.formal? r = some d → d.mode.isSome = false →
    Tracked row alive r d ∨ EntryVersion st v r

theorem SelectionTyped.bases (typed : SelectionTyped row alive st v x) (laws : StateLaws σ)
    (cover : CoversUnder σ st a v) (values : AtFormals st v (ValueAt σ row alive a.store)) :
    SelectedBases st v x := by
  intro r d ver ty chosen formal single root type
  rcases typed r d chosen formal single with tracked | entry
  · have base := raw_bases laws cover values r (by
      intro other found
      obtain rfl := Option.some.inj (formal.symm.trans found)
      exact tracked) ver ty root type
    rw [projection_mode formal, single] at base
    exact base
  · obtain ⟨_, _, found, value, fits⟩ := snapshot laws cover formal root
    obtain rfl := Option.some.inj (found.symm.trans type)
    rw [projection_mode formal, single] at fits
    rw [entry ver root, value]
    exact fits

/-- The same at a loop's header. There the entry contents are those of the state
the loop was entered from, and the header gives the parameter no version. -/
def HeaderSelection (row : List RowEntry) (alive : String → Prop) (enter T : State σ) (h : HeaderInfo)
    (v : SValuation) (x : String) : Prop :=
  ∀ r d, SelectsRoot T x r → enter.formal? r = some d → d.mode.isSome = false →
    Tracked row alive r d ∨ r ∉ h.overlayRoots ∧ EntryVersion enter v r

/-- The header's summaries and its counted binder leave such a version alone. -/
theorem EntryVersion.header (entry : EntryVersion enter v r) (laws : StateLaws σ)
    (derives : State σ → Obligation → Bool) (wf : enter.WellFormed = true) (formed : h.formedIn enter nexts = true)
    (keep : KeepsInputs enter v w) (formal : enter.formal? r = some d) (unlisted : r ∉ h.overlayRoots) :
    EntryVersion (headerValues σ derives enter h) w r := by
  have reads := ClauseReads.headerReads laws derives wf formed
  have unsummed := formal_unsummarized formed formal
  refine entry.kept wf reads.wf (fun n mem => reads.sub n (reads.inner n mem)) keep formal ?_
  rw [reads.roots r fun b counted =>
    (Extend.headerOk_of formed).binder b counted (r, d) (known_of_formal formal)]
  refine HeaderBinder.headerSummaries_rootVer unsummed fun c mem eq => unlisted ?_
  unfold HeaderInfo.overlayRoots
  refine List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_map.2 ⟨c, mem, eq⟩), ?_⟩
  rw [unsummed]
  rfl

theorem HeaderSelection.bases {derives : State σ → Obligation → Bool}
    (typed : HeaderSelection row alive enter (headerValues σ derives enter h) h v x) (laws : StateLaws σ)
    (wf : enter.WellFormed = true) (formed : h.formedIn enter nexts = true) (keep : KeepsInputs enter v w)
    (cover : CoversUnder σ (headerValues σ derives enter h) a w)
    (values : AtFormals (headerValues σ derives enter h) w (ValueAt σ row alive a.store)) :
    SelectedBases (headerValues σ derives enter h) w x := by
  have reads := ClauseReads.headerReads laws derives wf formed
  refine SelectionTyped.bases (row := row) (alive := alive) ?_ laws cover values
  intro r d chosen formal single
  have before : enter.formal? r = some d :=
    (JoinCovered.formal_same wf reads.wf reads.known r).symm.trans formal
  rcases typed r d chosen before single with tracked | ⟨unlisted, entry⟩
  · exact .inl tracked
  · exact .inr (entry.header laws derives wf formed keep before unlisted)

end Kernel.StateProof
