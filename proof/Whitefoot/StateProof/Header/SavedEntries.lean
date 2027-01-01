module

public import Whitefoot.StateProof.Header.HeldLocations
public import Whitefoot.StateProof.Header.TargetLocations
public import Whitefoot.StateProof.Header.NamedEntries

/-! # The map location of a selection on entry and on back edges [STATE-5] -/

@[expose] public section

namespace Kernel.StateProof.SavedInput

open HeaderPlaces NamedPlaces HeaderSummary

/-- A selection has one map location in all the contents that will
be checked, including when there are no keys to enumerate. -/
def NamesSelection {σ : StateSetting} (S : State σ) (t : RefTarget) (x : String)
    (base : Option Place) (parent : Option Held) (ty : Option σ.Ty) (p : Place) (el : σ.Ty)
    (cs : List (Option Owned)) : Prop :=
    ∃ d ∈ S.locationsOf t x, d.root = t.root ∧ ∃ q T bt,
      RangeSource.versionPath ⟨t.root, "", t.projection, []⟩ base parent p = some q ∧
      ty = some bt ∧ TagsAgree cs q ∧
      ∀ c ∈ cs, ∃ w, c = some w ∧ NamedMap σ d t.projection.isSome w bt T el q

/-- A write filters the locations by root. Use the location of the
chosen map in the particular content on which the write operates. -/
theorem NamesSelection.within {σ : StateSetting} {S : State σ} {t : RefTarget} {x : String}
    {base : Option Place} {parent : Option Held} {ty refTy : Option σ.Ty}
    {p : Place} {el view : σ.Ty} {cs : List (Option Owned)} {c : Option Owned}
    (n : NamesSelection S t x base parent ty p el cs)
    (laws : StateLaws σ) (apart : ApartIn parent) (hc : c ∈ cs)
    (href : refTy.bind σ.referent = some view)
    (viewed : σ.entryElement view = some el) (elem : σ.element view = some el)
    (proj : t.projection.isSome = true → (ty.bind σ.element).isSome = true)
    (keys : Prelude.KeySet) (selectors : List Place) :
    (⟨t.root, x, t.projection, (S.locationsOf t x).filter (·.root == t.root)⟩ : RangeSource).within
      σ base parent (some ((Sel.entries p keys).capture selectors)) refTy ty c = true := by
  obtain ⟨d, hd, root, q, T, bt, path, rfl, _, all⟩ := n
  obtain ⟨w, rfl, named⟩ := all c hc
  let src : RangeSource := ⟨t.root, x, t.projection, (S.locationsOf t x).filter (·.root == t.root)⟩
  have loc : d ∈ src.locs := List.mem_filter.2 ⟨hd, beq_iff_eq.2 root⟩
  exact NamedMap.within (src := src) laws named apart path href viewed elem proj loc keys selectors

/-- Selecting entries follows the map operand through its own chosen
arm. The set contributes the keys, never a second storage root. -/
theorem NamesHeld.selected {σ : StateSetting} {S : State σ} {x y set : String} {t : RefTarget}
    {base : Option Place} {parent : Option Held} {p : Place} {ks : List Place}
    {ty refTy : Option σ.Ty} {cs : List (Option Owned)} {map el : σ.Ty}
    (wf : S.WellFormed = true) (hx : S.has x = true) (ht : t ∈ S.targetsOf S.nodes.length x)
    (cap : t.capture = .entries y set)
    (n : NamesHeld σ (S.locationsOf t y) t.root t.projection base parent ty refTy (.ref p ks) cs)
    (referent : refTy.bind σ.referent = some map) (typed : entryTy σ map = some el)
    (slots : ∀ q, LandsFrom t.projection base parent p q →
      ∀ w, some w ∈ cs → ∃ s, w.at? (q ++ [Layout.slots]) = some (.keyed s)) :
    NamesSelection S t x base parent ty p el cs := by
  obtain ⟨d, hd, root, kind, q, T, bt, u, path, hty, type, tags, all⟩ := n p List.mem_cons_self
  have single : d.mode = none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 kind)
  obtain rfl : u = map := Option.some.inj (type.symm.trans referent)
  refine ⟨runLoc d [.entries] (some .run), ?_, ?_, q, T, bt, path, hty, tags, ?_⟩
  · refine Locations.target_mem wf hx ht ?_
    simp only [Locations.one, cap, Capture.parent?]
    exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, beq_iff_eq.2 root⟩, rfl⟩
  · unfold runLoc
    split <;> exact root
  · intro c mem
    obtain ⟨w, rfl, named⟩ := all c mem
    exact ⟨w, rfl, named.selectEntries single typed (slots q (versionPath_lands path) w mem)⟩

/-- Apply the header's own choice of location to the entire selection.
The same argument works for the first input and each back edge. -/
theorem placed_entries {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {r ver : String} {ls : List HeaderLoc} {l d : HeaderLoc} {t : RefTarget}
    {base : Option Place} {parent : Option Held} {p : Place} {q : Path}
    {w : Owned} {ty el : σ.Ty} {T : SPath}
    (laws : StateLaws σ) (ok : HeaderFormed h E nexts) (describes : h.describesInput I = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) (hv : I.rootVer r = some ver)
    (hd : d ∈ I.allLocations ver) (root : d.root = l.root) (empty : l.suffix = [])
    (apart : ApartIn parent)
    (path : RangeSource.versionPath ⟨t.root, "", t.projection, []⟩ base parent p = some q)
    (ordinary : t.entriesLength = false) (n : NamedMap σ d t.projection.isSome w ty T el q)
    (keys : Prelude.KeySet) (selectors : List Place) :
    ∀ e ∈ heldPlaces (.range p.keyedBase (keys.keys.map p.entry) selectors),
      t.placed σ l base parent (some ty) (some w) (some el) e = true := by
  obtain ⟨_, wide⟩ := n.widen (takes_location ok describes hr hl hv hd root) empty
  exact wide.placed laws apart path ordinary keys selectors

/-- A first visit combines the entering version with the store.
A later visit can use the already computed header content by taking
the left alternative of OMix. In both cases the location must belong
to the selected incoming target. -/
theorem NamesSelection.placed {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {r ver : String} {ls : List HeaderLoc} {l : HeaderLoc} {incoming target : RefTarget}
    {base : Option Place} {parent : Option Held} {p : Place} {ty : Option σ.Ty} {el : σ.Ty}
    {a b c : Option Owned}
    (n : NamesSelection I incoming ver base parent ty p el [a, b])
    (laws : StateLaws σ) (wf : I.WellFormed = true) (ok : HeaderFormed h E nexts)
    (describes : h.describesInput I = true) (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls)
    (hv : I.rootVer r = some ver) (root : incoming.root = l.root) (empty : l.suffix = [])
    (projection : target.projection = incoming.projection) (ordinary : target.entriesLength = false)
    (apart : ApartIn parent) (mix : OMix a b c) (keys : Prelude.KeySet) (selectors : List Place) :
    ∀ e ∈ heldPlaces (.range p.keyedBase (keys.keys.map p.entry) selectors),
      target.placed σ l base parent ty c (some el) e = true := by
  obtain ⟨d, mem, same, q, T, bt, path, rfl, _, all⟩ := n
  obtain ⟨y, rfl, first⟩ := all a List.mem_cons_self
  obtain ⟨x, rfl, second⟩ := all b (List.mem_cons_of_mem _ List.mem_cons_self)
  have result : ∃ z, c = some z ∧ NamedMap σ d incoming.projection.isSome z bt T el q := by
    rcases mix with eq | eq | ⟨_, _, z, e, f, eq, mixed⟩
    · exact ⟨y, eq, first⟩
    · exact ⟨x, eq, second⟩
    cases e
    cases f
    exact ⟨z, eq, NamedMap.mixed mixed first second⟩
  obtain ⟨z, rfl, named⟩ := result
  have has := has_of_isVer (Growing.wf_rootVer wf (r, ver) (mem_of_lookup _ hv))
  have listed := Locations.target_all wf has incoming mem
  refine placed_entries (t := target) (q := q) (T := T) laws ok describes hr hl hv listed
    (same.trans root) empty apart ?_ ordinary ?_ keys selectors
  · rw [projection]
    exact path
  · rw [projection]
    exact named

/-- Apply the placement check to the actual argument version, using
the canonical reference and the selected target's locations. -/
theorem NamesSelection.sourceWithin {σ : StateSetting} {S : State σ} {v : SValuation}
    {t : RefTarget} {x ver : String} {p : Place} {el view : σ.Ty}
    {keys : Prelude.KeySet} {selectors : List Place} {other : Option Owned}
    (n : NamesSelection S t (S.canon x) (v.place t.root)
      (t.projection.bind (contentIn (evalAll σ v S))) (S.tyOf ver) p el
      [contentValue (evalAll σ v S) ver, other])
    (laws : StateLaws σ) (wf : S.WellFormed = true)
    (projection : S.projectionOf t.root = t.projection)
    (apart : ApartIn (t.projection.bind (contentIn (evalAll σ v S))))
    (held : contentIn (evalAll σ v S) (S.canon x) = some ((Sel.entries p keys).capture selectors))
    (href : (S.tyOf (S.canon x)).bind σ.referent = some view)
    (viewed : σ.entryElement view = some el) (elem : σ.element view = some el)
    (proj : t.projection.isSome = true → ((S.tyOf ver).bind σ.element).isSome = true) :
    let src := S.writeSource (S.locationsOf t) t.root (S.canon x)
    let memo := evalAll σ v S
    src.within σ (v.place src.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (S.tyOf src.ref) (S.tyOf ver) (contentValue memo ver) = true := by
  obtain ⟨_, ty, _⟩ := Option.bind_eq_some_iff.1 href
  dsimp only [State.writeSource, State.rangeSource]
  rw [Growing.canon_of_has wf (has_of_tyOf ty), projection, held]
  exact n.within laws apart List.mem_cons_self href viewed elem proj keys selectors

end Kernel.StateProof.SavedInput
