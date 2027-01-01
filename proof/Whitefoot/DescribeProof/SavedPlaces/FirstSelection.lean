module

public import Whitefoot.StateProof.Header.BaseVersions
public import Whitefoot.StateProof.Header.SavedEntries
public import Whitefoot.StateProof.Writes.Contents

/-! # Selection placement using the actual entering version [STATE-5] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.HeaderSummary
open StateProof.Iterations StateProof.SavedInput

variable {σ : StateSetting} {E : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v w : SValuation}

/-- The content of one version made by the header. This includes an
unoccupied root and an input that has no parts. -/
theorem version_mix {S : State σ} (wf : S.WellFormed = true) (w : SValuation)
    {name ev : String} {pats : List ChangedPlace} {pj : Bool} {ty : σ.Ty}
    (node : (⟨name, .ver (.header ev pats pj), ty⟩ : SNode σ) ∈ S.nodes)
    (typed : S.tyOf ev = some ty) :
    OMix (contentValue (evalAll σ w S) ev) (ownedOf (w.own name)) (contentValue (evalAll σ w S) name) := by
  by_cases whole : pats.any (·.whole) = true
  · right
    left
    rw [Writes.contentValue_eq, header_own wf w node whole]
  have old : contentValue (evalAll σ w S) ev = none ∨ (∀ x, w.own name ≠ some (.owned x)) →
      contentValue (evalAll σ w S) name = contentValue (evalAll σ w S) ev := by
    intro absent
    rw [Writes.contentValue_eq, header_entering wf w node whole absent, Writes.contentValue_eq]
  cases prev : contentValue (evalAll σ w S) ev with
  | none => exact .inl ((old (.inl prev)).trans prev)
  | some o =>
    by_cases has : ∃ x, w.own name = some (.owned x)
    · obtain ⟨x, hx⟩ := has
      rw [Writes.contentValue_eq, header_over wf w node whole prev typed hx, hx]
      exact .inr (.inr ⟨o, x, _, rfl, rfl, rfl, headerOverlay_mix pj o x ty pats⟩)
    · exact .inl ((old (.inr (fun x hx => has ⟨x, hx⟩))).trans prev)

/-- Before the summaries are added, the target's version is the
entering version or the overlay node for that root. -/
theorem base_cases (laws : StateLaws σ) (wf : E.WellFormed = true)
    (formed : h.formedIn E nexts = true) (inputs : HeaderInputs σ E h a v w)
    {r ev bv : String} {ty : σ.Ty}
    (first : E.rootVer r = some ev) (type : E.tyOf ev = some ty)
    (base : (headerBases E h).rootVer r = some bv)
    (summed : h.summaries.any (·.1 == r) = false → (headerSummaries E h).rootVer r = some bv) :
    (bv = ev ∧ (h.summaries.any (·.1 == r) = true ∨ h.placesOf r = [])) ∨
      (w.own bv = rootContent E a r ∧
      (⟨bv, .ver (.header ev (patterns h r) (E.projectionOf r).isSome), ty⟩ : SNode σ) ∈
        (headerSummaries E h).nodes) := by
  cases hs : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨x, hx, eq⟩ := List.any_eq_true.1 hs
    have mem : r ∈ h.summaries.map (·.1) := List.mem_map.2 ⟨x, hx, beq_iff_eq.1 eq⟩
    have eq := (summariesShape (headerFormed_of formed)).summarized r mem
    exact .inl ⟨Option.some.inj (base.symm.trans (eq.trans first)), .inl rfl⟩
  | false =>
    have now := summed hs
    rcases root_cases wf (headerParts_of laws formed)
        (rv := (r, bv)) (mem_of_lookup _ now) hs with
      ⟨_, empty⟩ | ⟨written, x, u, found, typed, named, node⟩
    · have no : ∀ z ∈ h.writes, z.1 ≠ r := by
        intro z hz eq
        have one : z.2 ∈ patterns h r :=
          List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, beq_iff_eq.2 eq⟩, rfl⟩
        rw [show patterns h r = [] from empty] at one
        cases one
      exact .inl ⟨Option.some.inj (now.symm.trans ((HeaderBinder.headerSummaries_rootVer hs no).trans first)),
        .inr empty⟩
    · have eq : bv = versionName h r := named
      have sameVer : x = ev := Option.some.inj (found.symm.trans first)
      subst x
      have sameType : u = ty := Option.some.inj (typed.symm.trans type)
      subst u
      rw [eq]
      refine .inr ⟨inputs.2.2.2 (versionName h r, _) ?_, node⟩
      refine List.mem_filterMap.2 ⟨r, written, ?_⟩
      show (if (E.rootVer r).isNone = true then none else _) = _
      rw [first]
      rfl

theorem entering_mix (laws : StateLaws σ) (wf : E.WellFormed = true)
    (formed : h.formedIn E nexts = true) (inputs : HeaderInputs σ E h a v w)
    {root ev bv : String} {ty : σ.Ty}
    (first : E.rootVer root = some ev) (typed : E.tyOf ev = some ty)
    (base : (headerBases E h).rootVer root = some bv)
    (summed : h.summaries.any (·.1 == root) = false → (headerSummaries E h).rootVer root = some bv) :
    OMix (contentValue (evalAll σ v E) ev) (ownedOf (rootContent E a root))
      (contentValue (evalAll σ w (headerSummaries E h)) bv) := by
  have ext := headerExtends σ (fun _ _ => false) laws E h nexts wf formed
  have kept := FormsProof.content_carried wf ext.2.1 ext.1.1.1 inputs.1 (has_of_tyOf typed)
  rcases base_cases laws wf formed inputs first typed base summed with ⟨rfl, _⟩ | ⟨own, node⟩
  · left
    unfold contentValue
    rw [kept]
  · have oldType := (tyOf_cases wf ext.2.1 ext.1.1.1 (.inl (has_of_tyOf typed))).trans typed
    have result := version_mix ext.2.1 w node oldType
    rw [own] at result
    unfold contentValue at result ⊢
    rw [kept] at result
    exact result

/-- At first entry use the version actually chosen for the root of
the map, independently of the summary binding for the selection. -/
theorem entering_selection (laws : StateLaws σ) (wf : E.WellFormed = true)
    (formed : h.formedIn E nexts = true) (inputs : HeaderInputs σ E h a v w)
    {ver ev : String} {t : RefTarget} {p : Place} {el : σ.Ty}
    (first : E.rootVer t.root = some ev)
    (n : NamesSelection E t ver (v.place t.root) (t.projection.bind (contentIn (evalAll σ v E)))
      (E.tyOf ev) p el [contentValue (evalAll σ v E) ev, ownedOf (rootContent E a t.root)]) :
    let S := headerSummaries E h
    let bv := ((headerBases E h).rootVer t.root).getD ""
    NamesSelection E t ver (v.place t.root) (t.projection.bind (contentIn (evalAll σ v E)))
      (S.tyOf bv) p el [contentValue (evalAll σ w S) bv, ownedOf (rootContent E a t.root)] := by
  obtain ⟨node, _, found, _⟩ := Extend.isVer_iff.1
    ((Extend.wellFormed_iff.1 wf).rootsVer (t.root, ev) (mem_of_lookup _ first))
  have typed := Extend.tyOf_of_node? found
  obtain ⟨bv, base, type, summed⟩ := HeaderBinder.typed_base laws wf formed first typed
  have mix := entering_mix laws wf formed inputs first typed base summed
  dsimp only
  rw [base, Option.getD_some, type, ← typed]
  exact n.mixed mix

theorem selection_entering (laws : StateLaws σ) (wf : E.WellFormed = true)
    (formed : h.formedIn E nexts = true) (inputs : HeaderInputs σ E h a v w)
    (describes : h.describesInput E = true)
    {r ver ev : String} {ls : List HeaderLoc} {l : HeaderLoc} {t target : RefTarget}
    {p : Place} {el : σ.Ty}
    (first : E.rootVer t.root = some ev)
    (n : NamesSelection E t ver (v.place t.root) (t.projection.bind (contentIn (evalAll σ v E)))
      (E.tyOf ev) p el [contentValue (evalAll σ v E) ev, ownedOf (rootContent E a t.root)])
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : E.rootVer r = some ver)
    (root : t.root = l.root) (single : l.numbered = false) (empty : l.suffix = []) (projection : target.projection = t.projection)
    (ordinary : target.entriesLength = false)
    (apart : HeaderPlaces.ApartIn (t.projection.bind (contentIn (evalAll σ v E))))
    (keys : Prelude.KeySet) (selectors : List Place) :
    let S := headerSummaries E h
    let bv := ((headerBases E h).rootVer t.root).getD ""
    ∀ e ∈ heldPlaces (.range p.keyedBase (keys.keys.map p.entry) selectors),
      target.placed σ l (v.place t.root) (t.projection.bind (contentIn (evalAll σ v E)))
        (S.tyOf bv) (contentValue (evalAll σ w S) bv) (some el) e = true := by
  have named := entering_selection laws wf formed inputs first n
  exact named.placed laws wf describes hr hl hv root single empty
    projection ordinary apart (.inl rfl) keys selectors

end Kernel.DescribeProof.SavedPlaces
