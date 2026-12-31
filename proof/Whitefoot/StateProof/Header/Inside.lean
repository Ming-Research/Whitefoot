module

public import Whitefoot.StateProof.CallWrites
public import Whitefoot.StateProof.Header.Stored

/-!
# A write at a listed place is below its root (STATE-5, #2265)

A header that takes a root in part lists no place that is all of the root
(`PartsOnly`). So a write whose places the list has goes below the root, however
the write reaches it: along a path of the root (`direct_inside`), through a
reference (`through_inside`), or as an entry of a call's row (`row_inside`).
Such a write needs the root's value and leaves one.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

open Growing Iterations Extend Writes CallWrites

variable {σ : StateSetting}

/-! ## A list of parts -/

/-- No place of the list is all of the root, or every value at or below a known
prefix. -/
def PartsOnly (cs : List ChangedPlace) : Prop := ∀ c ∈ cs, c.whole = false ∧ c.everyValue = false

theorem ownTakesIn_root {c : ChangedPlace} (h : c.ownTakesIn { path := [] } = true) : c.path = [] ∧ c.word = none := by
  obtain ⟨p, w, above⟩ := c
  cases w with
  | some m =>
    have h : (SPath.anyOffsets p == SPath.anyOffsets [] && (some m == (none : Option String))) = true := h
    exact absurd (Bool.and_eq_true_iff.1 h).2 (by simp)
  | none =>
    cases p with
    | nil => exact ⟨rfl, rfl⟩
    | cons s p =>
      have h : (SPath.anyOffsets (s :: p)).isPrefixOf ([] : SPath) = true := h
      have e : SPath.anyOffsets (s :: p) = [] := List.prefix_nil.1 (List.isPrefixOf_iff_prefix.1 h)
      simp [SPath.anyOffsets] at e

/-- Only such a place takes in all of the root. -/
theorem takesIn_root {c : ChangedPlace} (h : c.takesIn { path := [] } = true) : c.whole = true ∨ c.everyValue = true := by
  obtain ⟨p, w, above⟩ := c
  cases above with
  | none =>
    obtain ⟨h1, h2⟩ := ownTakesIn_root (c := { path := p, word := w }) h
    obtain rfl : p = [] := h1
    obtain rfl : w = none := h2
    exact .inl rfl
  | some R =>
    have h : (List.range 1).any (fun k => R.anyOffsets.isPrefixOf (SPath.anyOffsets (List.take k [])) &&
        ChangedPlace.ownTakesIn { path := p, word := w, above := some R } { path := List.drop k [] }) = true := h
    obtain ⟨k, _, h⟩ := List.any_eq_true.1 h
    have h : (R.anyOffsets.isPrefixOf (SPath.anyOffsets (List.take k [])) &&
        ChangedPlace.ownTakesIn { path := p, word := w, above := some R } { path := List.drop k [] }) = true := h
    rw [List.drop_nil] at h
    obtain ⟨h1, h2⟩ := ownTakesIn_root (c := { path := p, word := w, above := some R }) (Bool.and_eq_true_iff.1 h).2
    obtain rfl : p = [] := h1
    obtain rfl : w = none := h2
    exact .inr rfl

theorem PartsOnly.no_root {cs ds : List ChangedPlace} (parts : PartsOnly cs) (listed : placesListed cs ds = true) :
    ({ path := [] } : ChangedPlace) ∉ ds := by
  intro mem
  obtain ⟨c, hc, took⟩ := List.any_eq_true.1 (List.all_eq_true.1 listed _ mem)
  rcases takesIn_root took with h | h
  · rw [(parts c hc).1] at h
    cases h
  · rw [(parts c hc).2] at h
    cases h

/-! ## Along a path of the root -/

theorem place_below {p p0 : Place} {q : Path} (e : p = ⟨p0.root, p0.path ++ q⟩) (ne : q ≠ []) : p ≠ p0 := by
  intro eq
  have l := congrArg (fun z : Place => z.path.length) (eq.symm.trans e)
  simp only [List.length_append] at l
  exact ne (List.length_eq_zero_iff.1 (by omega))

theorem direct_inside {st : State σ} {v : SValuation} {root : String} {path : SPath} {p p0 : Place}
    (hp0 : v.place root = some p0) (plain : st.projectionOf root = none) (ne : path ≠ [])
    (at_ : placeAtPath σ st v root path = some p) : p ≠ p0 := by
  obtain ⟨old, hr⟩ := placeAtPath_root at_
  unfold placeAtPath at at_
  rw [hp0, hr] at at_
  dsimp only at at_
  rw [plain] at at_
  cases path with
  | nil => exact absurd rfl ne
  | cons s rest =>
    have at_ : (match contentIn (evalAll σ v st) old, st.tyOf old with
      | some (.owned w), some ty =>
        (walkPath σ (intIn (evalAll σ v st)) w ty (s :: rest)).bind fun (q, _) =>
          if w.partAt q then some (⟨p0.root, p0.path ++ q⟩ : Place) else none
      | _, _ => none) = some p := at_
    split at at_
    · next w ty _ _ =>
      obtain ⟨⟨q, t⟩, walk, at_⟩ := Option.bind_eq_some_iff.1 at_
      dsimp only at at_
      split at at_
      · refine place_below (Option.some.inj at_).symm fun nil => ?_
        have e := (walkPath_tags _ _ _ walk).empty
        rw [tags_isEmpty, nil] at e
        simp at e
      · cases at_
    · cases at_

/-! ## Through a reference -/

theorem last_plain {l : HeaderLoc} (h : (if l.mode.isSome = true then [.index "*"] else [] : SPath) = []) :
    l.mode.isSome = false := by
  cases hm : l.mode.isSome with
  | false => rfl
  | true =>
    rw [hm, ite_eq_left (rfl : true = true)] at h
    cases h

/-- A location that names all of a value is the place of the value itself. So
an entry that changes all of what a reference there refers to changes all of
the value. -/
theorem loc_root (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {w : Owned} {ty at_ : σ.Ty}
    (names : l.names σ projected w ty at_ [] = true) {row : RowRegion} {root : String} {c : ChangedPlace}
    (hc : l.changed row = some (root, c)) :
    l.mode.isSome = false ∧ (row.changed [] = some { path := [] } → c = { path := [] }) := by
  have steps := names_steps laws names
  have nil : tagsTo (some w) [] = [] := rfl
  rw [nil] at steps
  unfold LocSteps at steps
  unfold HeaderLoc.changed at hc
  dsimp only at hc
  obtain ⟨c1, h1, e⟩ := Option.map_eq_some_iff.1 hc
  cases hv : l.cover with
  | false =>
    rw [hv, ite_eq_right Bool.false_ne_true] at h1 e steps
    obtain ⟨storage, last⟩ := List.append_eq_nil_iff.1 (List.isEmpty_iff.1 steps.empty.symm)
    have mode := last_plain last
    refine ⟨mode, fun h0 => ?_⟩
    rw [mode, storage] at h1
    have h1 : row.changed [] = some c1 := h1
    obtain rfl := Option.some.inj (h1.symm.trans h0)
    exact (Prod.mk.inj e).2.symm
  | true =>
    rw [hv, ite_eq_left (rfl : true = true)] at h1 e steps
    obtain ⟨T, s1, s2, t, eq, first, rest⟩ := steps
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 eq.symm
    obtain ⟨storage, _⟩ := List.append_eq_nil_iff.1 (List.isEmpty_iff.1 first.empty.symm)
    obtain ⟨suffix, last⟩ := List.append_eq_nil_iff.1 (List.isEmpty_iff.1 rest.empty.symm)
    have mode := last_plain last
    refine ⟨mode, fun h0 => ?_⟩
    rw [mode, suffix] at h1
    have h1 : row.changed [] = some c1 := h1
    obtain rfl := Option.some.inj (h1.symm.trans h0)
    rw [storage] at e
    exact (Prod.mk.inj e).2.symm

/-- The path of a version that a listed write through a reference has. -/
theorem address_inside (laws : StateLaws σ) {src : RangeSource} {idx : String → Option Int} {base : Option Place}
    {parent cap : Option Held} {refTy : Option σ.Ty} {ty : σ.Ty} {w : Owned} {path : SPath} {p : Place} {q : Path}
    (h : src.address σ idx base parent cap refTy (some w) path = some (p, q))
    (within : src.within σ base parent cap refTy (some ty) (some w) = true) {ds : List ChangedPlace}
    (changes : src.changes { path := path } = some ds) (inside : ({ path := [] } : ChangedPlace) ∉ ds) : q ≠ [] := by
  intro nil
  cases some_ : src.locs.isEmpty with
  | true =>
    unfold RangeSource.changes at changes
    rw [some_, ite_eq_left (rfl : true = true)] at changes
    split at changes
    · next hp =>
      have hp := beq_iff_eq.1 hp
      have flagged : ∀ {q0 : Path} {p0 : Place}, src.versionPath base parent p0 = some q0 → q0 ≠ [] := by
        intro q0 p0 hq e
        have f := versionPath_flag hq
        rw [hp, e] at f
        simp at f
      rcases address_steps h with ⟨p0, ks, el, q0, tail, t, _, _, hq, e, _⟩ |
        ⟨b, es, ks, e', arr, el, i, x, rest, q0, tail, t, _, _, _, _, _, hq, e, _⟩
      · exact flagged hq (List.append_eq_nil_iff.1 (e.symm.trans nil)).1
      · exact flagged hq (List.append_eq_nil_iff.1 (e.symm.trans nil)).1
    · cases changes
  | false =>
    rcases address_steps h with ⟨p0, ks, el, q0, tail, t, rfl, hel, hq, e, steps⟩ |
      ⟨b, es, ks, e', arr, el, i, x, rest, q0, tail, t, rfl, hi, _, harr, hel, hq, e, _⟩
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 (e.symm.trans nil)
      obtain ⟨_, l, root, c, hc, _, changed, names⟩ := within_loc within some_ changes
        (.inl ⟨p0, ks, rfl, rfl, hel⟩) (List.mem_singleton.2 rfl) hq
      have empty := steps.empty
      rw [tags_isEmpty] at empty
      obtain rfl : path = [] := List.isEmpty_iff.1 empty.symm
      rw [(loc_root laws names changed).2 (changed_path [])] at hc
      exact inside hc
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 (e.symm.trans nil)
      obtain ⟨_, l, root, c, _, mode, changed, names⟩ := within_loc within some_ changes
        (.inr ⟨b, es, ks, rfl, rfl, by rw [harr]; exact hel⟩) (List.mem_of_getElem? hi) hq
      have plain := (loc_root laws names changed).1
      rw [mode] at plain
      cases plain

/-- A write a step makes through a reference, whose version differs at listed
places alone. -/
theorem through_inside (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {s : Store}
    {ref : String} {t : RefTarget} {place : SPath} {p p0 : Place} (hp0 : v.place t.root = some p0)
    (plain : st.projectionOf t.root = none) (href : st.has (st.canon ref) = true)
    (at_ : throughPlace σ st v s ref t place = some p) {cs : List ChangedPlace} (parts : PartsOnly cs)
    {r : String} {projection : Option String} {known : String → Option Differing} {old : String} {wk : WriteKind}
    {d : Differing}
    (listed : (throughVersion ref (place.canonical st.canon) wk { locs := st.locationsOf } st t old).differing σ r
      projection cs known = some d) : p ≠ p0 := by
  have wf := wellFormed_iff.1 hw
  unfold throughVersion at listed
  dsimp only at listed
  rcases throughPlace_at at_ with ⟨direct, at_⟩ | ⟨direct, within, q, at_⟩
  · simp only [direct, ↓reduceIte] at listed
    unfold State.writeVersion at listed
    rw [plain] at listed
    simp only [Ver.differing] at listed
    split at listed
    · next test =>
      refine direct_inside hp0 plain (fun nil => ?_) at_
      refine parts.no_root (Bool.and_eq_true_iff.1 test).2 ?_
      rw [nil]
      exact List.mem_cons_self
    · cases listed
  · simp only [direct, Bool.false_eq_true, ↓reduceIte, Ver.differing] at listed
    split at listed
    · next test =>
      obtain ⟨ds, changes, listed⟩ := CallWrites.any_some (Bool.and_eq_true_iff.1 test).2
      have source : st.writeSource (st.locationsOf t) t.root (t.capture.source (st.canon ref)) =
          st.writeSource (st.locationsOf t) t.root (t.capture.source ref) := by
        have self : st.rangeSource t.root (st.canon ref) = st.rangeSource t.root ref := by
          unfold State.rangeSource
          rw [canon_of_has hw href]
        cases t.capture <;> first
          | (show st.writeSource (st.locationsOf t) t.root (st.canon ref) = st.writeSource (st.locationsOf t) t.root ref
             unfold State.writeSource
             rw [self, canon_of_has hw href])
          | rfl
      rw [← source] at changes
      obtain ⟨address, _⟩ := rangeAddress_spec at_
      obtain ⟨w, _, version, _⟩ := address_parts address
      rw [version] at address
      obtain ⟨ver, hr, value⟩ := Option.bind_eq_some_iff.1 version
      obtain ⟨ty, hty⟩ := version_typed wf hr
      have within := heldWithin_at within hr
      rw [hty, value] at within
      have inside : q ≠ [] :=
        address_inside laws (src := st.writeSource (st.locationsOf t) t.root (t.capture.source (st.canon ref)))
          address within changes (parts.no_root listed)
      have lands := rangeAddress_lands hp0 at_
      unfold Lands at lands
      rw [plain] at lands
      exact place_below lands inside
    · cases listed

/-! ## An entry of a call's row -/

/-- An entry that selects all of what it selects from changes all of it. -/
theorem parts_root (laws : StateLaws σ) {row : RowRegion} {idx : String → Option Int} {ty : σ.Ty} {w : Option Owned}
    {part : ObservedPart} (mem : part ∈ row.parts σ idx ty w false) (sup : part.support = false)
    (root : part.path = []) : row.changed [] = some { path := [] } := by
  have none_ := terminal_whole laws idx _ [] ty w part mem sup root
  obtain ⟨path, selection, suffix⟩ := row
  unfold RowRegion.region at none_
  dsimp only at none_
  obtain ⟨h1, h3⟩ := List.append_eq_nil_iff.1 none_
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h1
  obtain rfl := List.map_eq_nil_iff.1 h1
  obtain rfl := List.map_eq_nil_iff.1 h3
  cases selection <;> first
    | rfl
    | exact absurd h2 (List.cons_ne_nil _ _)

/-- A run's elements have a type, by which a location names one. -/
theorem range_element {src : RangeSource} {base : Option Place} {parent : Option Held} {b : RunBase}
    {es ks : List Place} {refTy : Option σ.Ty} {ty : σ.Ty} {w : Owned}
    (within : src.within σ base parent (some (.range b es ks)) refTy (some ty) (some w) = true)
    (some_ : src.locs.isEmpty = false) {e : Place} (he : e ∈ es) :
    ∃ el, (refTy.bind σ.referent).bind σ.element = some el := by
  cases hel : (refTy.bind σ.referent).bind σ.element with
  | some el => exact ⟨el, rfl⟩
  | none =>
    exfalso
    unfold RangeSource.within at within
    rw [some_, Bool.false_or] at within
    have within : (heldPlaces (.range b es ks)).all (fun p => (src.locs.any fun l => l.mode.isSome == true &&
        src.placed σ l base parent (some ty) (some w) ((refTy.bind σ.referent).bind σ.element) p) &&
          (src.versionPath base parent p).all fun q => (some w).all (·.unmapped q)) = true := within
    obtain ⟨one, _⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 within e he)
    obtain ⟨l, _, one⟩ := List.any_eq_true.1 one
    have placed := (Bool.and_eq_true_iff.1 one).2
    unfold RangeSource.placed at placed
    rw [hel] at placed
    cases hv : src.versionPath base parent e with
    | none =>
      rw [hv] at placed
      cases placed
    | some q =>
      rw [hv] at placed
      cases placed

/-- The path of a version that a listed entry writes. -/
theorem row_inside (laws : StateLaws σ) {st : State σ} (wf : WF st) {u : SValuation} {s : Store} {ref : String}
    {t : RefTarget} {row : RowRegion} {ps : List Place} (places : rowPlaces σ st u s ref t row = some ps)
    (some_ : (st.writeSource (st.locationsOf t) t.root ref).locs.isEmpty = false) {ds : List ChangedPlace}
    (changes : (st.writeSource (st.locationsOf t) t.root ref).changes row = some ds)
    (inside : ({ path := [] } : ChangedPlace) ∉ ds) {z : Place} (hz : z ∈ ps) {q : Path}
    (hq : pathOf st u t.root ref z = some q) : q ≠ [] := by
  intro nil
  rw [nil] at hq
  obtain ⟨c, ty, w, _, target, hc, hty, version, _, selected, resolved, _⟩ := rowPlaces_spec places
  obtain ⟨ver, hr, value⟩ := Option.bind_eq_some_iff.1 version
  obtain ⟨tv, htv⟩ := version_typed wf hr
  have within := heldWithin_at (rowPlaces_within places) hr
  rw [htv, value, hc] at within
  -- Only an ordinary root, or a formal of one place, has a path that takes no step.
  have flag := versionPath_flag hq
  have lands := versionPath_lands hq
  cases hp : (st.rangeSource t.root ref).projection with
  | some x =>
    rw [hp] at flag
    simp at flag
  | none =>
    rw [hp] at lands
    obtain ⟨b, hb, ez⟩ := lands
    have above : ∀ {e : Place} {q0 rest : Path},
        (st.rangeSource t.root ref).versionPath (u.place t.root) ((st.projectionOf t.root).bind (contentIn (evalAll σ u st)))
          e = some q0 → (⟨e.root, e.path ++ rest⟩ : Place) = z → q0 = [] ∧ rest = [] := by
      intro e q0 rest path eq
      have lands := versionPath_lands path
      rw [hp] at lands
      obtain ⟨b', hb', ee⟩ := lands
      rw [hb] at hb'
      cases hb'
      have l := congrArg (fun z : Place => z.path.length) (eq.trans ez)
      have l' := congrArg (fun z : Place => z.path.length) ee
      simp only [List.length_append, List.length_nil] at l l'
      exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
    obtain ⟨part, mem, sup, place⟩ := places_part resolved hz
    cases c with
    | owned _ => cases place
    | ref p0 ks =>
      obtain ⟨q0, hq0, _⟩ := Option.bind_eq_some_iff.1
        (show ((st.rangeSource t.root ref).versionPath (u.place t.root)
          ((st.projectionOf t.root).bind (contentIn (evalAll σ u st))) p0).bind w.at? = some target from selected)
      obtain ⟨rfl, whole⟩ := above hq0 (Option.some.inj place)
      obtain ⟨_, l, root, c', hc', _, changed, names⟩ := within_loc within some_ changes
        (.inl ⟨p0, ks, rfl, rfl, hty⟩) (List.mem_singleton.2 rfl) hq0
      rw [(loc_root laws names changed).2 (parts_root laws mem sup whole)] at hc'
      exact inside hc'
    | range b' es ks =>
      obtain ⟨xs, rfl, slots⟩ := contents_slots (src := st.rangeSource t.root ref) selected
      cases hx : part.path with
      | nil =>
        rw [hx] at place
        cases place
      | cons i rest =>
        rw [hx] at place
        obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1
          (show es[i]?.map (fun p => (⟨p.root, p.path ++ rest⟩ : Place)) = some z from place)
        obtain ⟨q0, hq0, _⟩ := slots i e he
        obtain ⟨rfl, _⟩ := above hq0 eq
        obtain ⟨el, hel⟩ := range_element within some_ (List.mem_of_getElem? he)
        obtain ⟨_, l, root, c', _, mode, changed, names⟩ := within_loc within some_ changes
          (.inr ⟨b', es, ks, rfl, rfl, hel⟩) (List.mem_of_getElem? he) hq0
        have plain := (loc_root laws names changed).1
        rw [mode] at plain
        cases plain

end HeaderPlaces
end StateProof
end Kernel
