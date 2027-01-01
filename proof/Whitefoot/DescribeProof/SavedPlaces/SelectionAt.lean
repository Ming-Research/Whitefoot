module

public import Whitefoot.DescribeProof.SavedPlaces.CarriedSelection
public import Whitefoot.DescribeProof.SavedPlaces.SummarySelection

/-! # A selected map after its operand names have left scope [STATE-5, PRE-1] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.SavedInput StateProof.Iterations HeldReferences

variable {σ : StateSetting} {S T E : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {x r ev : String} {t : RefTarget} {p : Place} {el : σ.Ty}

/-- A saved target retains the map in both contents even for an empty selection. -/
def SelectionAt (S : State σ) (v : SValuation) (a : ArrivalAt σ)
    (x : String) (t : RefTarget) (p : Place) (el : σ.Ty) : Prop :=
  S.projectionOf t.root = t.projection ∧ ∃ ver, S.rootVer t.root = some ver ∧
    NamesSelection S t x (v.place t.root) (t.projection.bind (contentIn (evalAll σ v S)))
      (S.tyOf ver) p el [contentValue (evalAll σ v S) ver, ownedOf (rootContent S a t.root)]

theorem SelectionOrigin.atVersion (origin : SelectionOrigin S v a x t p el ev)
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    (formal : ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d) :
    SelectionAt S v a x t p el :=
  ⟨origin.2.1, ev, origin.1, (origin.layout laws wf cover formal).1⟩

/-- Both valuations read the same entry capture of the formal. This also
covers a back edge, where the input state need not extend the summary. -/
theorem SelectionAt.of_saved {target : RefTarget}
    (cover : CoversUnder σ S a v) (current : CoversUnder σ T a w)
    (caps : Captured S v a) (now : Captured T w a)
    (old : S.rootVer t.root = some ev) (version : T.rootVer target.root = some target.ver)
    (root : t.root = target.root) (formal : T.formal? t.root = S.formal? t.root)
    (proj : S.projectionOf t.root = t.projection) (same : target.projection = t.projection)
    (names : NamesSelection T target x (v.place t.root) (t.projection.bind (contentIn (evalAll σ v S)))
      (T.tyOf target.ver) p el [contentValue (evalAll σ w T) target.ver, ownedOf (rootContent S a t.root)]) :
    SelectionAt T w a x target p el := by
  have parent : t.projection.bind (contentIn (evalAll σ w T)) =
      t.projection.bind (contentIn (evalAll σ v S)) := by
    rw [← proj]
    cases hp : S.projectionOf t.root with
    | none => rfl
    | some c =>
      obtain ⟨d, found, _, rfl⟩ := projection_formal hp
      rw [← root] at version
      exact (now _ _ d (mem_of_lookup _ version) (formal.trans found)).trans
        (caps _ _ d (mem_of_lookup _ old) found).symm
  refine ⟨?_, target.ver, version, ?_⟩
  · rw [← root, projection_same formal, proj, same]
  · have store : rootContent T a t.root = rootContent S a t.root := by
      unfold rootContent
      rw [formal]
    rw [← root, same, parent, store, current.2.1, ← cover.2.1]
    exact names

/-- The map operand names an owned value even if the selected range
is empty. Thus its root cannot itself be a summarized reference. -/
theorem SelectionOrigin.summaryVersion (origin : SelectionOrigin S v a x t p el ev)
    {h : HeaderInfo} {nexts : List (State σ)} {l : HeaderLoc} {ls : List HeaderLoc}
    (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : S.WellFormed = true)
    (formed : h.formedIn E nexts = true) (input : S = E ∨ S ∈ nexts)
    (cover : CoversUnder σ S a v) (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls)
    (root : t.root = l.root) :
    (headerSummaries E h).rootVer l.root = some (h.target (headerBases E h) r l).ver := by
  have ok := HeaderSummary.headerFormed_of formed
  obtain ⟨old, first⟩ := ok.located r ls hr l hl
  rw [← root] at first
  obtain ⟨last, _, _, _, _, _, _, _, _, _, _, _, names⟩ := origin
  obtain ⟨_, _, _, _, _, _, ty, _, _, current, _, _, all⟩ := names p List.mem_cons_self
  obtain ⟨_, value, _⟩ := all _ List.mem_cons_self
  have typed : E.tyOf old = some ty := by
    rcases input with rfl | next
    · rw [Option.some.inj (first.symm.trans last)]
      exact current
    · obtain ⟨_, _, _, ver, typed, actual, same⟩ :=
        ok.incoming S next t.root old (mem_of_lookup _ first)
      rw [Option.some.inj (ver.symm.trans last), ← laws.same_ty _ _ same] at actual
      exact typed.trans (actual.symm.trans current)
  have unsummed := owned_input_unsummed laws wf wi formed input cover first typed last current value
  obtain ⟨bv, base, _, summed⟩ := HeaderBinder.typed_base laws wf formed first typed
  change (headerSummaries E h).rootVer l.root = some (((headerBases E h).rootVer l.root).getD "")
  rw [← root, base, Option.getD_some]
  exact summed unsummed

/-- Instantiate the comparison for the target made by the header. The
entering state and every back edge share the same formal table. -/
theorem SelectionOrigin.summaryAt (origin : SelectionOrigin S v a x t p el ev)
    {h : HeaderInfo} {nexts : List (State σ)} {l : HeaderLoc}
    (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : S.WellFormed = true)
    (formed : h.formedIn E nexts = true) (input : S = E ∨ S ∈ nexts)
    (cover : CoversUnder σ S a v) (current : CoversUnder σ (headerSummaries E h) a w)
    (caps : Captured S v a) (now : Captured (headerSummaries E h) w a)
    {ls : List HeaderLoc} (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (root : t.root = l.root)
    (names : let T := headerSummaries E h
             let target := h.target (headerBases E h) r l
             NamesSelection T target (h.summaryName r) (v.place t.root)
               (t.projection.bind (contentIn (evalAll σ v S))) (T.tyOf target.ver) p el
               [contentValue (evalAll σ w T) target.ver, ownedOf (rootContent S a t.root)]) :
    SelectionAt (headerSummaries E h) w a (h.summaryName r) (h.target (headerBases E h) r l) p el := by
  have known : S.known = E.known := by
    rcases input with rfl | next
    · rfl
    · exact (headerParts_of laws formed).known S next
  have bases := Extend.headerBases_made (Extend.wellFormed_iff.1 wf) (Extend.headerOk_of formed)
  have summaries := Extend.headerSummaries_made laws (Extend.wellFormed_iff.1 wf) (Extend.headerOk_of formed)
  have version := origin.summaryVersion laws wf wi formed input cover hr hl root
  refine SelectionAt.of_saved (t := t) cover current caps now origin.1 version root ?_ origin.2.1 ?_ names
  · rw [formal?_known summaries.wf.wellFormed, formal?_known wi, summaries.rooted.known, known]
  · change (headerBases E h).projectionOf l.root = t.projection
    rw [← origin.2.1, root]
    unfold State.projectionOf
    rw [formal?_known bases.wf.wellFormed, formal?_known wi, bases.rooted.known, known]

section Visits

variable {h : HeaderInfo} {nexts : List (State σ)} {l : HeaderLoc} {ls : List HeaderLoc}

theorem SelectionOrigin.first_at (origin : SelectionOrigin S v a x t p el ev)
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    (formal : ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d)
    (formed : h.formedIn S nexts = true) (inputs : HeaderInputs σ S h a v w)
    (describes : h.describesInput S = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : S.rootVer r = some x)
    (root : t.root = l.root) (empty : l.suffix = [])
    (current : CoversUnder σ (headerSummaries S h) a w)
    (caps : Captured S v a) (now : Captured (headerSummaries S h) w a) :
    SelectionAt (headerSummaries S h) w a (h.summaryName r) (h.target (headerBases S h) r l) p el :=
  origin.summaryAt laws wf wf formed (.inl rfl) cover current caps now hr hl root
    (origin.first_saved laws wf cover formal formed inputs describes hr hl hv root empty)

theorem SelectionOrigin.next_at (origin : SelectionOrigin S v a x t p el ev)
    (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : S.WellFormed = true)
    (cover : CoversUnder σ S a v)
    (formal : ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : S ∈ nexts) (uncounted : h.counted.map (·.root) ≠ some t.root)
    (describes : h.describesInput S = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : S.rootVer r = some x)
    (root : t.root = l.root) (empty : l.suffix = []) (caps : Captured S v a) :
    let arrived := h.atArrival E S a v (h.indexValues S v)
    let T := headerSummaries E h
    CoversUnder σ T a arrived → Captured T arrived a →
      SelectionAt T arrived a (h.summaryName r) (h.target (headerBases E h) r l) p el :=
  fun current now => origin.summaryAt laws wf wi formed (.inr next) cover current caps now hr hl root
    (origin.next_saved laws wf wi cover formal formed kept next uncounted describes hr hl hv root empty)

end Visits

/-- Carry the same location through operand evaluation and a possible
renaming of the chosen root version. -/
theorem SelectionAt.carried (n : SelectionAt S v a x t p el)
    (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ node ∈ S.nodes, node ∈ T.nodes) (keeps : KeepsInputs S v w) (has : S.has x = true)
    (place : w.place t.root = v.place t.root) (formal : T.formal? t.root = S.formal? t.root)
    (store : rootContent T b t.root = rootContent S a t.root)
    (version : ∀ old, S.rootVer t.root = some old → ∃ y, T.rootVer t.root = some y ∧
      T.tyOf y = T.tyOf old ∧ contentIn (evalAll σ w T) y = contentIn (evalAll σ w T) old) :
    SelectionAt T w b x t p el := by
  obtain ⟨proj, old, found, names⟩ := n
  obtain ⟨y, now, type, same⟩ := version old found
  have he := has_of_isVer (wf_rootVer wf (t.root, old) (mem_of_lookup _ found))
  have parent := capture_kept wf wt sub keeps t.root
  rw [proj] at parent
  refine ⟨(projection_same formal).trans proj, y, now, ?_⟩
  unfold NamesSelection contentValue
  rw [Locations.locations_in t wf wt sub has, place, parent, store, type,
    tyOf_cases wf wt sub (.inl he), same, content_kept wf wt sub keeps he]
  exact names

theorem SelectionAt.argument (n : SelectionAt S v a (S.canon r) t p el)
    (laws : StateLaws σ) (cover : CoversUnder σ S a v) (version : S.rootVer t.root = some ev)
    {keys : Prelude.KeySet} {selectors : List Place} {view : σ.Ty}
    (read : contentIn (evalAll σ v S) (S.canon r) = some ((Sel.entries p keys).capture selectors))
    (href : (S.tyOf (S.canon r)).bind σ.referent = some view)
    (viewed : σ.entryElement view = some el) (elem : σ.element view = some el) :
    Returns.ArgumentLocation S v r t ev := by
  obtain ⟨proj, ver, found, names⟩ := n
  obtain rfl := Option.some.inj (found.symm.trans version)
  exact Returns.ArgumentLocation.of_selection (keys := keys) (selectors := selectors)
    laws cover version read names proj href viewed elem

end Kernel.DescribeProof.SavedPlaces
