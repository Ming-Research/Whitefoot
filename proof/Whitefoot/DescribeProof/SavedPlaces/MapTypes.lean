module

public import Whitefoot.StateProof.Header.SelectionOverlay
public import Whitefoot.DescribeProof.HeldReferences.TypedSteps
public import Whitefoot.DescribeProof.ReferentVersions.TagWays

/-! # Type of the map at a saved selection [TYPE-12, REF-1]

Follow the tags in each content separately. A projected version starts
with the element of the original range, before any steps within it.
-/

@[expose] public section

namespace Kernel.StateProof

open HeaderPlaces NamedPlaces SavedInput ReferentVersions DescribeProof.HeldReferences

variable {σ : StateSetting}

/-- The occupied endpoint of a named path has the type selected by
the path. A projected root must pass through a range element. -/
theorem NamedPlaces.Named.typed_at (laws : StateLaws σ) {l : HeaderLoc} {T : SPath}
    {ty el : σ.Ty} {w m : Owned} {q : Path} {projected : Bool}
    (n : Named σ l projected w ty T el q)
    (base : ReadBase σ ty (some w) projected)
    (under : projected = true → q ≠ []) (found : w.at? q = some m) :
    σ.typed m el = true := by
  have steps : TagSteps σ projected ty (trail l T) (tagsTo (some w) q) el :=
    wildParts_tags _ _ _ _ (q, el) n.along
  cases projected with
  | false =>
    have typed : σ.typed w ty = true := base w rfl
    exact leads_typed laws (steps_lead steps rfl rfl) rfl typed found
  | true =>
    obtain ⟨e, a, elem, eq, typed⟩ := base
    cases eq
    rcases steps_projected laws steps (by rw [elem]; rfl) with ⟨empty, _⟩ | ⟨k, r, u, path, he, way⟩
    · exact absurd empty (under rfl)
    obtain rfl : e = u := Option.some.inj (elem.symm.trans he)
    rw [path, at_cons] at found
    obtain ⟨child, atChild, below⟩ := Option.bind_eq_some_iff.1 found
    rw [Option.bind_some, atChild] at way
    exact leads_typed laws way rfl (typed k child atChild) below

/-- The place of the reference determines one version path in every
content. Only the map must be present. Its selected cells may be absent. -/
theorem SavedInput.NamesHeld.map_typed (laws : StateLaws σ)
    {locs : List HeaderLoc} {root : String} {projection : Option String}
    {base : Option Place} {parent : Option Held} {p : Place} {ks : List Place}
    {ty map : σ.Ty} {refTy : Option σ.Ty} {cs : List (Option Owned)}
    (n : NamesHeld σ locs root projection base parent (some ty) refTy (.ref p ks) cs)
    (referent : refTy.bind σ.referent = some map) (apart : Apart projection parent)
    {q : Path} (lands : LandsFrom projection base parent p q)
    {w m : Owned} (mem : some w ∈ cs) (based : ReadBase σ ty (some w) projection.isSome)
    (found : w.at? q = some m) : σ.typed m map = true := by
  obtain ⟨d, _, _, _, path, T, bt, el, address, ht, he, _, all⟩ := n p List.mem_cons_self
  have same := path_of_lands (src := ⟨root, "", projection, []⟩) apart lands
  obtain rfl : path = q := Option.some.inj (address.symm.trans same)
  obtain rfl : ty = bt := Option.some.inj ht
  obtain rfl : el = map := Option.some.inj (he.symm.trans referent)
  obtain ⟨_, eq, named⟩ := all (some w) mem
  cases eq
  refine named.typed_at laws based ?_ found
  intro projected
  cases projection with
  | none => cases projected
  | some c =>
    obtain ⟨_, _, _, i, _, tail, _, _, eq, _⟩ := lands
    rw [eq]
    exact List.cons_ne_nil _ _

/-- At formation the store contains the map even for an empty selection.
Only the version needs a separate occupancy proof when it differs from
the store. Compare the map before enumerating any keys. -/
theorem SavedInput.selection_present {projection : Option String} {base : Option Place}
    {parent : Option Held} {p : Place} {s : Store} {version storage : Option Owned}
    (view : storage = storeView projection base parent s)
    (there : (ownedAt s p).isSome = true)
    (other : version ≠ storage → ∀ q, LandsFrom projection base parent p q →
      (version.bind (·.at? q)).isSome = true)
    (q : Path) (lands : LandsFrom projection base parent p q)
    (w : Owned) (mem : some w ∈ [version, storage]) : (w.at? q).isSome = true := by
  have actual : (storage.bind (·.at? q)).isSome = true := by
    rw [view, landed_content lands]
    exact there
  rcases List.mem_cons.1 mem with eq | rest
  · have saved : (version.bind (·.at? q)).isSome = true := by
      by_cases same : version = storage
      · rw [same]
        exact actual
      exact other same q lands
    rw [← eq] at saved
    exact saved
  · rw [← List.mem_singleton.1 rest] at actual
    exact actual

/-- Obtain the parent tags and selection from the version and storage
read bases, without assuming a typed lookup at the map itself. -/
theorem SavedInput.NamesHeld.selected_of_bases {S : State σ}
    {x y set : String} {t : RefTarget} {base : Option Place} {parent : Option Held}
    {p : Place} {ks : List Place} {ty map el : σ.Ty} {refTy : Option σ.Ty} {cs : List (Option Owned)}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (hx : S.has x = true)
    (ht : t ∈ S.targetsOf S.nodes.length x) (cap : t.capture = .entries y set)
    (n : NamesHeld σ (S.locationsOf t y) t.root t.projection base parent
      (some ty) refTy (.ref p ks) cs)
    (referent : refTy.bind σ.referent = some map)
    (entry : entryTy σ map = some el) (apart : Apart t.projection parent)
    (bases : ∀ w, some w ∈ cs → ReadBase σ ty (some w) t.projection.isSome)
    (present : ∀ q, LandsFrom t.projection base parent p q → ∀ w, some w ∈ cs → (w.at? q).isSome = true) :
    NamesSelection S t x base parent (some ty) p el cs ∧
      ∀ q, LandsFrom t.projection base parent p q → ∀ w, some w ∈ cs →
        (w.at? q).bind Owned.tag? = some 0 := by
  have layout (q : Path) (lands : LandsFrom t.projection base parent p q)
      (w : Owned) (mem : some w ∈ cs) :
      (w.at? q).bind Owned.tag? = some 0 ∧ ∃ s, w.at? (q ++ [Layout.slots]) = some (.keyed s) := by
    obtain ⟨m, found⟩ := Option.isSome_iff_exists.1 (present q lands w mem)
    rw [rel_at?_append, found]
    exact laws.typed_entry_layout map el m entry (n.map_typed laws referent apart lands mem (bases w mem) found)
  exact ⟨NamesHeld.selected wf hx ht cap n referent entry (fun q path w mem => (layout q path w mem).2),
    fun q path w mem => (layout q path w mem).1⟩

end Kernel.StateProof
