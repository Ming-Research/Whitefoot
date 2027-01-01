module

public import Whitefoot.StateProof.Header.NamedPlaces
public import Whitefoot.StateProof.Header.Written
public import Whitefoot.StateTypes

/-! # The places of a saved selection [PRE-1, REF-1, STATE-5]

Follow the storage steps to the map itself. The final slot is determined
by the captured key, including when the map has no stored cell there.
The witness below a cover ends before that slot.
-/

@[expose] public section

namespace Kernel.StateProof.NamedPlaces

open HeaderPlaces

variable {σ : StateSetting} {l d : HeaderLoc} {projected : Bool} {w : Owned}
  {ty el : σ.Ty} {T : SPath} {q : Path}

/-- The part of the trail before the final element of the selection. -/
def mapTrail (l : HeaderLoc) (T : SPath) : SPath :=
  l.storage ++ (if l.cover then T ++ shapeStorage l.suffix else [])

structure NamedMap (σ : StateSetting) (l : HeaderLoc) (projected : Bool) (w : Owned)
    (ty : σ.Ty) (T : SPath) (el : σ.Ty) (q : Path) : Prop where
  run : l.mode = some .run
  stands : Stands (some w) q
  along : ∃ map, (q, map) ∈ wildParts σ projected (some w) ty (mapTrail l T) ∧ entryTy σ map = some el
  slots : ∃ s, w.at? (q ++ [Layout.slots]) = some (.keyed s)

theorem Named.selectEntries {map : σ.Ty} (n : Named σ l projected w ty T map q)
    (single : l.mode = none) (typed : entryTy σ map = some el)
    (slots : ∃ s, w.at? (q ++ [Layout.slots]) = some (.keyed s)) :
    NamedMap σ (runLoc l [.entries] (some .run)) projected w ty T el q := by
  refine ⟨by unfold runLoc; split <;> rfl, n.stands, ⟨map, ?_, typed⟩, slots⟩
  have eq : mapTrail (runLoc l [.entries] (some .run)) T = trail l T := by
    by_cases cover : l.cover = true
    · simp [mapTrail, runLoc, trail, single, cover, HeaderLoc.storage, lastOf]
    · simp [mapTrail, runLoc, trail, single, cover, HeaderLoc.storage, storage_append, lastOf]
      rfl
  rw [eq]
  exact n.along

/-- Choose the path once for all contents of the map. -/
theorem mapTrail_of_takes (takes : l.takesIn d = true) (empty : l.suffix = []) (T : SPath) :
    l.mode = d.mode ∧ ∃ U, mapTrail l U = mapTrail d T := by
  obtain ⟨mode, U, path⟩ := trail_of_takes takes empty T
  have same : mapTrail l U = mapTrail d T := by
    have both : mapTrail l U ++ lastOf d.mode = mapTrail d T ++ lastOf d.mode := by
      simpa only [mapTrail, List.append_assoc, mode, trail] using path
    exact List.append_cancel_right both
  exact ⟨mode, U, same⟩

/-- The same map is named at a header that covers the incoming location. -/
theorem NamedMap.widen (n : NamedMap σ d projected w ty T el q)
    (takes : l.takesIn d = true) (empty : l.suffix = []) :
    ∃ U, NamedMap σ l projected w ty U el q := by
  obtain ⟨mode, U, same⟩ := mapTrail_of_takes takes empty T
  refine ⟨U, mode.trans n.run, n.stands, ?_, n.slots⟩
  rw [same]
  exact n.along

/-- A wildcard may choose a different offset in each content. Its
result type is fixed by the steps alone. -/
theorem steps_type {P : SPath} {r : Path} {a b : σ.Ty}
    (left : StepsTo σ projected ty P q a) (right : StepsTo σ projected ty P r b) : a = b := by
  induction left generalizing r b with
  | here => cases right; rfl
  | field field _ ih =>
    cases right with
    | field other rest =>
      obtain ⟨_, eq⟩ := Prod.mk.inj (Option.some.inj (field.symm.trans other))
      cases eq
      exact ih rest
  | payload field _ ih =>
    cases right with
    | payload other rest =>
      obtain ⟨_, eq⟩ := Prod.mk.inj (Option.some.inj (field.symm.trans other))
      cases eq
      exact ih rest
  | index _ elem _ ih =>
    cases right with
    | index _ other rest =>
      cases Option.some.inj (elem.symm.trans other)
      exact ih rest

/-- The slot sequence remains sparse when both inputs have sparse
slots, even if their stored keys differ. -/
private theorem mixed_slots {a b c : Owned} (mix : Mix a b c)
    (ha : ∃ s, a.at? q = some (.keyed s)) (hb : ∃ s, b.at? q = some (.keyed s)) :
    ∃ s, c.at? q = some (.keyed s) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have parts := mix.at q
  rw [hx, hy] at parts
  rcases parts with h | h | ⟨_, _, z, ex, ey, ez, m⟩
  · exact ⟨x, h⟩
  · exact ⟨y, h⟩
  cases ex
  cases ey
  cases m with
  | left => exact ⟨_, ez⟩
  | right => exact ⟨_, ez⟩
  | parts _ _ _ head _ _ _ _ =>
    rcases head with head | head <;> cases head <;> exact ⟨_, ez⟩

theorem NamedMap.mixed {a b c : Owned} (mix : Mix a b c)
    (ha : NamedMap σ l projected a ty T el q) (hb : NamedMap σ l projected b ty T el q) :
    NamedMap σ l projected c ty T el q := by
  obtain ⟨m, first, typed⟩ := ha.along
  obtain ⟨u, second, _⟩ := hb.along
  have eq : m = u := steps_type (wildParts_steps _ _ _ _ _ first) (wildParts_steps _ _ _ _ _ second)
  subst u
  have both : OMix (some a) (some b) (some c) := .inr (.inr ⟨a, b, c, rfl, rfl, rfl, mix⟩)
  have st := Stands.mixed both ha.stands hb.stands
  exact ⟨ha.run, st, ⟨m, wild_mixed _ (tags_mixed both _) st first second, typed⟩,
    mixed_slots mix ha.slots hb.slots⟩

theorem NamedMap.namesEntry (laws : StateLaws σ) (n : NamedMap σ l projected w ty T el q)
    (i : Nat) : l.namesEntry σ projected w ty el (q ++ [Layout.slots, i]) = true := by
  obtain ⟨map, along, typed⟩ := n.along
  obtain ⟨s, slots⟩ := n.slots
  unfold HeaderLoc.namesEntry
  refine Bool.and_eq_true_iff.mpr ⟨by rw [n.run]; rfl, List.any_eq_true.2 ⟨(q, map), ?_, ?_⟩⟩
  · unfold mapTrail at along
    by_cases cover : l.cover = true
    · rw [ite_eq_left cover]
      rw [ite_eq_left cover, ← List.append_assoc] at along
      obtain ⟨y, hy, z, hz, eq⟩ := wildParts_append _ along
      have split : q = y.1 ++ z.1 := congrArg Prod.fst eq
      rw [split, List.append_assoc, rel_at?_append] at slots
      obtain ⟨v, hv, _⟩ := Option.bind_eq_some_iff.mp slots
      have e : ((some w).bind fun a => a.at? y.1) = some v := hv
      rw [e, ← stepsTo_isEmpty (wildParts_steps _ _ _ _ y hy)] at hz
      exact List.mem_flatMap.2 ⟨(y.1, v, y.2), below_listed laws hy hv, List.mem_map.2 ⟨z, hz, eq.symm⟩⟩
    · rw [ite_eq_right cover]
      rwa [ite_eq_right cover, List.append_nil] at along
  · obtain ⟨tc, cells, elem⟩ := Option.bind_eq_some_iff.mp typed
    split at elem
    · next keyed =>
      have pre : (q ++ [Layout.slots]).isPrefixOf (q ++ [Layout.slots, i]) = true :=
        List.isPrefixOf_iff_prefix.2 ⟨[i], by simp⟩
      simp [cells, keyed, elem, laws.same_ty_refl, pre, slots]
    · cases elem

/-- Each element held by the selection is placed in the root's version.
The projection, when present, changes only the path to the map. -/
theorem NamedMap.placed (laws : StateLaws σ) {t : RefTarget} {base : Option Place}
    {parent : Option Held} {p : Place} (apart : ApartIn parent)
    (path : RangeSource.versionPath ⟨t.root, "", t.projection, []⟩ base parent p = some q)
    (ordinary : t.entriesLength = false) (n : NamedMap σ l t.projection.isSome w ty T el q)
    (keys : Prelude.KeySet) (selectors : List Place) :
    ∀ e ∈ heldPlaces (.range p.keyedBase (keys.keys.map p.entry) selectors),
      t.placed σ l base parent (some ty) (some w) (some el) e = true := by
  intro e mem
  obtain ⟨key, _, rfl⟩ := List.mem_map.1 (show e ∈ keys.keys.map p.entry from mem)
  unfold RefTarget.placed
  rw [ordinary, ite_eq_right Bool.false_ne_true]
  dsimp only
  rw [Bool.or_eq_true, Bool.or_eq_true]
  refine .inl (.inr ?_)
  rw [show RangeSource.versionPath ⟨t.root, "", t.projection, []⟩ base parent (p.entry key) =
    some (q ++ [Layout.slots, Sparse.index key]) from versionPath_append apart path _]
  exact n.namesEntry laws _

/-- Every captured entry is within the saved map location, including
entries with default content. The empty capture needs no slot. -/
theorem NamedMap.within (laws : StateLaws σ) {src : RangeSource}
    {base : Option Place} {parent : Option Held} {p : Place} {refTy : Option σ.Ty} {view : σ.Ty}
    (n : NamedMap σ l src.projection.isSome w ty T el q)
    (apart : ApartIn parent) (path : src.versionPath base parent p = some q)
    (href : refTy.bind σ.referent = some view)
    (viewed : σ.entryElement view = some el) (elem : σ.element view = some el)
    (proj : src.projection.isSome = true → (σ.element ty).isSome = true)
    (loc : l ∈ src.locs) (keys : Prelude.KeySet) (selectors : List Place) :
    src.within σ base parent (some ((Sel.entries p keys).capture selectors)) refTy (some ty) (some w) = true := by
  rw [RangeSource.within, Bool.or_eq_true]
  right
  rw [Option.any_some]
  refine List.all_eq_true.mpr fun e mem => ?_
  obtain ⟨key, _, rfl⟩ := List.mem_map.mp (show e ∈ keys.keys.map p.entry from mem)
  apply Bool.or_eq_true_iff.mpr
  right
  have atKey : src.versionPath base parent (p.entry key) = some (q ++ [Layout.slots, Sparse.index key]) :=
    versionPath_append apart path _
  unfold RangeSource.entryWithin
  rw [atKey, href, Option.bind_some, elem]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩,
    List.any_eq_true.mpr ⟨l, loc, n.namesEntry laws _⟩⟩
  · rw [viewed]
    exact laws.same_ty_refl _
  · cases h : src.projection.isSome with
    | false => rfl
    | true => exact proj h

/-- Computing the address of a whole entry follows the captured ordinal.
The last guard only checks that the physical slot can be written. It does
not ask whether the key occurred in the old sparse representation. -/
theorem captured_address {src : RangeSource} {base : Option Place} {parent : Option Held}
    {p : Place} {keys : Prelude.KeySet} {key : Prelude.MapKey} {selectors : List Place}
    {refTy : Option σ.Ty} {idx : String → Option Int} {x : String} {i : Nat}
    (apart : ApartIn parent) (path : src.versionPath base parent p = some q)
    (index : idx x = some (Int.ofNat i)) (hit : keys.keys[i]? = some key)
    (elem : (refTy.bind σ.referent).bind σ.element = some el)
    (slot : (w.setAt (q ++ [Layout.slots, Sparse.index key]) none).isSome = true) :
    src.address σ idx base parent (some ((Sel.entries p keys).capture selectors))
      refTy (some w) [.index x] = some (p.entry key, q ++ [Layout.slots, Sparse.index key]) := by
  have found : derefStep ((Sel.entries p keys).capture selectors) (.index i) = some (.inl (p.entry key)) := by
    change (keys.keys.map p.entry)[i]?.map Sum.inl = _
    rw [List.getElem?_map, hit]
    rfl
  have atKey : src.versionPath base parent (p.entry key) = some (q ++ [Layout.slots, Sparse.index key]) :=
    versionPath_append apart path _
  change src.elementAddress σ idx base parent (some ((Sel.entries p keys).capture selectors))
    refTy (some w) [.index x] = _
  simp [RangeSource.elementAddress, index, guard, found, atKey, elem, slot]

/-- A row below the i-th captured entry uses the i-th key in insertion
order. Only the map itself needs to be present before the write. -/
theorem NamedMap.captured_write (laws : StateLaws σ) {src : RangeSource}
    {base : Option Place} {parent : Option Held} {p e : Place} {view : σ.Ty}
    {keys : Prelude.KeySet} {selectors : List Place} {i : Nat}
    {row : RowRegion} {cs : List ChangedPlace} {r : Tagged}
    (n : NamedMap σ l src.projection.isSome w ty T el q)
    (apart : ApartIn parent) (path : src.versionPath base parent p = some q)
    (captured : (heldPlaces ((Sel.entries p keys).capture selectors))[i]? = some e)
    (viewed : σ.entryElement view = some el) (elem : σ.element view = some el)
    (proj : src.projection.isSome = true → (σ.element ty).isSome = true)
    (loc : l ∈ src.locs) (changes : src.changes row = some cs) (own : OwnNames σ l row el r) :
    ∃ key c, keys.keys[i]? = some key ∧ e = p.entry key ∧
      src.versionPath base parent e = some (q ++ [Layout.slots, Sparse.index key]) ∧
      c ∈ cs ∧ Under (FromEach σ (TagNames σ c) c src.projection.isSome ty)
        (tagsTo (some w) (q ++ [Layout.slots, Sparse.index key]) ++ r) := by
  change (keys.keys.map p.entry)[i]? = some e at captured
  rw [List.getElem?_map] at captured
  obtain ⟨key, atKey, rfl⟩ := Option.map_eq_some_iff.mp captured
  obtain ⟨_, c, hc, changed⟩ := location_changed changes loc
  exact ⟨key, c, atKey, rfl, versionPath_append apart path [Layout.slots, Sparse.index key], hc,
    selected_loc_named laws (n.namesEntry laws _) viewed elem proj changed own⟩

/-- An address through the selection names the change at the captured
slot followed by the actual suffix, including a payload field. -/
theorem NamedMap.address_named (laws : StateLaws σ) {src : RangeSource}
    {base : Option Place} {parent : Option Held} {p dest : Place} {view : σ.Ty}
    {keys : Prelude.KeySet} {selectors : List Place} {refTy : Option σ.Ty}
    {idx : String → Option Int} {way : SPath} {target : Path} {cs : List ChangedPlace}
    (n : NamedMap σ l src.projection.isSome w ty T el q)
    (apart : ApartIn parent) (path : src.versionPath base parent p = some q)
    (href : refTy.bind σ.referent = some view)
    (viewed : σ.entryElement view = some el) (elem : σ.element view = some el)
    (proj : src.projection.isSome = true → (σ.element ty).isSome = true)
    (loc : l ∈ src.locs) (changes : src.changes { path := way } = some cs)
    (address : src.address σ idx base parent (some ((Sel.entries p keys).capture selectors))
      refTy (some w) way = some (dest, target)) :
    namedAt σ cs src.projection.isSome ty (tagsTo (some w) target) := by
  rcases address_steps address with ⟨_, _, _, _, _, _, bad, _⟩ |
    ⟨b, es, ks, e, arr, u, i, x, rest, q0, tail, t, cap, hit, rfl, harr, hu, hq, rfl, steps⟩
  · cases bad
  · change some (Held.range p.keyedBase (keys.keys.map p.entry) selectors) = _ at cap
    cases cap
    have arrEq := Option.some.inj (harr.symm.trans href)
    subst arr
    have elEq := Option.some.inj (hu.symm.trans elem)
    subst u
    have own : OwnNames σ l { path := .index x :: rest } el (tagsTo (w.at? q0) tail) := by
      intro c0 h0
      rw [changed_path] at h0
      cases h0
      exact .inr ⟨by rw [n.run]; rfl, view, (none, 0), elem,
        TagSteps.named (c := { path := .index x :: rest }) rfl
          (.index (b := []) (StateSetting.wild_of_element elem) rfl steps)⟩
    obtain ⟨key, c, _, _, hslot, hc, under⟩ := n.captured_write laws apart path
      (keys := keys) (selectors := selectors) (i := i) (e := e) hit viewed elem proj loc changes own
    rw [← Option.some.inj (hq.symm.trans hslot)] at under
    rw [tagsTo_append]
    exact ⟨c, hc, under⟩

end Kernel.StateProof.NamedPlaces
