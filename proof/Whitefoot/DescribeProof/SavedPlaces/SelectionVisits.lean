module

public import Whitefoot.DescribeProof.SavedPlaces.NextValue
public import Whitefoot.StateProof.CallWrites.Roots
public import Whitefoot.DescribeProof.SavedPlaces.SelectionCut
public import Whitefoot.StateProof.Header.SelectionOverlay

/-! # Placing the captured entries on the two visits to a header [STATE-5]

The map and the saved reference can have different roots. The version
used to overlay the map is the one for the former.
-/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.HeaderSummary StateProof.HeaderPlaces StateProof.Iterations

variable {I : ChapterInput} {S E : State I.chapterSetting} {h : HeaderInfo}
  {nexts : List (State I.chapterSetting)} {v w : SValuation} {a : ArrivalAt I.chapterSetting}
  {t target : RefTarget} {p : Place} {el : MT} {r ver ev : String} {ls : List HeaderLoc} {l : HeaderLoc}

theorem SelectionOrigin.apart (origin : SelectionOrigin S v a ver t p el ev)
    (laws : StateLaws I.chapterSetting) (cover : CoversUnder I.chapterSetting S a v) :
    ApartIn (t.projection.bind (contentIn (evalAll I.chapterSetting v S))) := by
  have apart := capture_apart laws cover origin.1
  rw [origin.2.1] at apart
  intro b es ks held
  cases hp : t.projection with
  | none => rw [hp] at held; cases held
  | some c => exact apart c hp b es ks held

theorem SelectionOrigin.first_placed (origin : SelectionOrigin S v a ver t p el ev)
    (laws : StateLaws I.chapterSetting) (wf : S.WellFormed = true)
    (cover : CoversUnder I.chapterSetting S a v)
    (formal : ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d)
    (formed : h.formedIn S nexts = true) (inputs : HeaderInputs I.chapterSetting S h a v w)
    (describes : h.describesInput S = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : S.rootVer r = some ver)
    (root : t.root = l.root) (empty : l.suffix = []) (projection : target.projection = t.projection)
    (ordinary : target.entriesLength = false) (keys : Prelude.KeySet) (selectors : List Place) :
    let T := headerSummaries S h
    let bv := ((headerBases S h).rootVer t.root).getD ""
    ∀ e ∈ heldPlaces ((Sel.entries p keys).capture selectors),
      target.placed I.chapterSetting l (v.place t.root)
        (t.projection.bind (contentIn (evalAll I.chapterSetting v S)))
        (T.tyOf bv) (contentValue (evalAll I.chapterSetting w T) bv) (some el) e = true :=
  selection_entering laws wf formed inputs describes origin.1 (origin.layout laws wf cover formal).1
    hr hl hv root empty projection ordinary (origin.apart laws cover) keys selectors

/-- Read the actual header version on a back edge. A whole write uses
storage directly. For a partial overlay both map parents come from the
same incoming capture. -/
theorem SelectionOrigin.next_placed (origin : SelectionOrigin S v a ver t p el ev)
    (laws : StateLaws I.chapterSetting) (wf : E.WellFormed = true) (wi : S.WellFormed = true)
    (cover : CoversUnder I.chapterSetting S a v)
    (formal : ∀ d, S.formal? t.root = some d → FormalSelection S v a t p ev d)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : S ∈ nexts) (uncounted : h.counted.map (·.root) ≠ some t.root)
    (describes : h.describesInput S = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : S.rootVer r = some ver)
    (root : t.root = l.root) (empty : l.suffix = []) (projection : target.projection = t.projection)
    (ordinary : target.entriesLength = false)
    (keys : Prelude.KeySet) (selectors : List Place) :
    let T := headerSummaries E h
    let bv := ((headerBases E h).rootVer t.root).getD ""
    let arrived := h.atArrival E S a v (h.indexValues S v)
    ∀ e ∈ heldPlaces ((Sel.entries p keys).capture selectors),
      target.placed I.chapterSetting l (v.place t.root)
        (t.projection.bind (contentIn (evalAll I.chapterSetting v S))) (T.tyOf bv)
        (contentValue (evalAll I.chapterSetting arrived T) bv) (some el) e = true := by
  have ok := headerFormed_of formed
  obtain ⟨old, first⟩ := ok.located r ls hr l hl
  rw [← root] at first
  obtain ⟨now, ty, u, last, typed, current, same⟩ :=
    ok.incoming S next t.root old (mem_of_lookup _ first)
  rw [Option.some.inj (last.symm.trans origin.1), ← laws.same_ty _ _ same] at current
  have proj : E.projectionOf t.root = t.projection := by
    rw [← origin.2.1]
    unfold State.projectionOf
    rw [formal?_known wf, formal?_known wi, (headerParts_of laws formed).known S next]
  obtain ⟨named, tags⟩ := origin.layout laws wi cover formal
  have witnesses := named
  obtain ⟨_, _, _, _, _, _, _, _, _, all⟩ := witnesses
  obtain ⟨y, finish, _⟩ := all _ List.mem_cons_self
  obtain ⟨x, stored, _⟩ := all _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have unsummed := owned_unsummed laws wf wi formed next cover first typed origin.1 current finish
  obtain ⟨bv, base, type, summed⟩ := HeaderBinder.typed_base laws wf formed first typed
  have inputs := (atArrival_inputs (input := S) ok (h.indexValues S v) cover.1 cover.2.1).1
  dsimp only
  rw [base, Option.getD_some, type]
  rw [current] at named
  rcases next_value laws wf wi formed next inputs first typed unsummed uncounted base
      (summed unsummed) with whole | ⟨part, value⟩
  · exact named.placed laws wi ok describes hr hl hv root empty projection ordinary
      (origin.apart laws cover) (.inr (.inl whole)) keys selectors
  rw [finish, stored] at named tags
  rw [proj] at value
  refine named.backedge_placed laws wf wi formed kept next cover part first origin.1 typed finish
    proj ?_ describes hr hl hv root empty projection ordinary (origin.apart laws cover)
    (fun o start => value o x start (CallWrites.owned_of_some stored)) keys selectors
  intro q lands
  exact ⟨tags q lands y List.mem_cons_self, tags q lands x (List.mem_cons_of_mem _ List.mem_cons_self)⟩

end Kernel.DescribeProof.SavedPlaces
