import Whitefoot.StateProof.Header.Locations
import Whitefoot.StateProof.Header.SavedInput

/-!
# Naming the places of references taken through other references [REF-1, REF-4]

Only formation uses the parent. What is kept for the new reference is
its own location, together with the path from its root in each content.
The root may be a range parameter. Its entry capture, unlike the binding
of the intermediate reference, is fixed throughout the activation.
-/

namespace Kernel.StateProof.SavedInput

open Locations NamedPlaces

variable {σ : StateSetting} {S : State σ} {x y : String} {t : RefTarget}
  {base : Option Place} {parent : Option Held} {projection : Option String}
  {ty refTy newTy : Option σ.Ty} {cs : List (Option Owned)}
  {b : RunBase} {es ks keys : List Place} {mode : RangeMode} {lo hi : String}

/-- A projected root's entry capture has disjoint elements, as given by
`versionOf_apart`. There is no condition on an ordinary root. -/
def Apart (projection : Option String) (parent : Option Held) : Prop :=
  ∀ c, projection = some c → ∀ b es ks, parent = some (.range b es ks) → placesApart es = true

/-- Recover the computed path from a decomposition of the physical place.
Disjointness makes the slot unique even for a place far below the element. -/
theorem path_of_lands {src : RangeSource} {p : Place} {q : Path}
    (apart : Apart src.projection parent) (lands : LandsFrom src.projection base parent p q) :
    src.versionPath base parent p = some q := by
  cases hp : src.projection with
  | none =>
    rw [hp] at lands
    obtain ⟨a, rfl, rfl⟩ := lands
    exact versionPath_plain hp _ _ _
  | some c =>
    rw [hp] at lands
    obtain ⟨a, elems, sel, i, e, rest, rfl, he, rfl, rfl⟩ := lands
    have ha := apart c hp a elems sel rfl
    let z : Place := ⟨e.root, e.path ++ rest⟩
    have covers : e.covers z = true := covers_append e rest
    have found : elems.find? (fun f => f.covers z) = some e := by
      cases hf : elems.find? (fun f => f.covers z) with
      | none => exact absurd covers (List.find?_eq_none.1 hf e (List.mem_of_getElem? he))
      | some f =>
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hf)
        have eq := placesApart_index ha hj he (by simpa using List.find?_some hf) covers
        rw [eq, he] at hj
        exact hj.symm
    change src.versionPath base (some (.range a elems sel)) z = some (i :: rest)
    unfold RangeSource.versionPath
    rw [hp]
    simp [found, idxOf_nodup (placesApart_nodup ha) he, show z.path = e.path ++ rest from rfl]

theorem path_below {src : RangeSource} {p : Place} {q : Path}
    (apart : Apart src.projection parent) (path : src.versionPath base parent p = some q) (r : Path) :
    src.versionPath base parent (p.below r) = some (q ++ r) :=
  path_of_lands apart ((versionPath_lands path).append r)

/-- The initial location of a path, before selecting any run. -/
def directLoc (t : RefTarget) : HeaderLoc := { root := t.root, steps := t.path.shape }

theorem locations_direct (wf : S.WellFormed = true) (hx : S.has x = true)
    (ht : t ∈ S.targetsOf S.nodes.length x) (noParent : t.capture.parent? = none)
    (fresh : ∀ l, t.capture ≠ .saved l) :
    runLoc (directLoc t) t.capture.steps t.capture.mode? ∈ S.allLocations x := by
  refine (mem_locations wf hx).2 ⟨t, ht, ?_⟩
  cases h : t.capture with
  | element _ _ => rw [h] at noParent; cases noParent
  | saved l => exact absurd h (fresh l)
  | interval m a b y =>
    rw [h] at noParent
    have eq : y = none := noParent
    subst y
    rw [one, h]
    exact List.mem_cons_self
  | _ =>
    rw [one, h]
    exact List.mem_cons_self

/-- A direct path supplies the base case for a single reference and
for taking a run without an intermediate reference. -/
theorem NamesHeld.direct {locs : List HeaderLoc} (loc : directLoc t ∈ locs)
    {p : Place} {q : Path} {u el : σ.Ty} (type : refTy.bind σ.referent = some el)
    (apart : Apart projection parent) (lands : LandsFrom projection base parent p q)
    (walk : ∀ v ∈ cs, ∃ w, v = some w ∧ (q, el) ∈ wildParts σ projection.isSome (some w) u t.path ∧
      Stands (some w) q ∧ (w.at? q).isSome = true) :
    NamesHeld σ locs t.root projection base parent (some u) refTy (.ref p ks) cs := by
  intro z hz
  obtain rfl := List.mem_singleton.1 (show z ∈ [p] from hz)
  refine ⟨_, loc, rfl, rfl, q, [], u, el, path_of_lands apart lands, rfl, type, ?_⟩
  intro v hv
  obtain ⟨w, rfl, steps, stands, value⟩ := walk v hv
  refine ⟨w, rfl, ?_, stands, fun _ => value⟩
  simpa [trail, directLoc, HeaderLoc.storage, lastOf, storage_shape, wild_star] using steps

/-- Reference parameters that are runs use their own list of slots. No
occupancy of the captured slots is required, even in the entry store. -/
theorem NamesHeld.formal (wf : S.WellFormed = true) (hx : S.has x = true)
    (ht : t ∈ S.targetsOf S.nodes.length x) (cap : t.capture = .formal mode) (empty : t.path = [])
    {c : String} (apart : placesApart es = true) {u el : σ.Ty}
    (element : σ.element u = some el) (type : (refTy.bind σ.referent).bind σ.element = some el)
    (contents : ∀ v ∈ cs, ∃ s, v = some (projectRange s es)) :
    NamesHeld σ (S.allLocations x) t.root (some c) base (some (.range b es ks))
      (some u) refTy (.range b es ks) cs := by
  intro p hp
  change p ∈ es at hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
  let d : HeaderLoc := { root := t.root, steps := [], mode := some mode }
  have loc : d ∈ S.allLocations x := by
    refine (mem_locations wf hx).2 ⟨t, ht, ?_⟩
    simp [one, cap, empty, Capture.parent?, Capture.steps, Capture.mode?, runLoc, SPath.shape, d]
  refine ⟨d, loc, rfl, rfl, [i], [], u, el, versionPath_projected rfl base apart hi, rfl, type, ?_⟩
  intro v hv
  obtain ⟨s, rfl⟩ := contents v hv
  have lt : i < (projectSlots s es).length := by
    rw [projectSlots_length]
    exact (List.getElem?_eq_some_iff.1 hi).1
  refine ⟨_, rfl, ?_, ?_, fun h => by cases h⟩
  · change ([i], el) ∈ wildParts σ true (some (projectRange s es)) u [.index "*"]
    have slots : (some (projectRange s es)).bind (·.at? (slotsBelow σ true u)) = some (projectRange s es) := rfl
    rw [wildParts, element, slots]
    exact List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, by simp [wildParts, slotsBelow]⟩
  · intro r j rest eq
    cases r with
    | nil =>
      cases eq
      exact ⟨false, 0, projectSlots s es, rfl, lt⟩
    | cons _ _ => simp at eq

/-- A run taken of a run keeps exactly the witnesses for the selected
elements. The child may have a different reference type. -/
theorem NamesHeld.sliced (wf : S.WellFormed = true) (hx : S.has x = true)
    (ht : t ∈ S.targetsOf S.nodes.length x) (cap : t.capture = .interval mode lo hi (some y))
    (n : NamesHeld σ (S.allLocations y) t.root projection base parent ty refTy (.range b es ks) cs)
    (same : (newTy.bind σ.referent).bind σ.element = (refTy.bind σ.referent).bind σ.element)
    (l k : Nat) :
    NamesHeld σ (S.allLocations x) t.root projection base parent ty newTy (.range b ((es.drop l).take k) keys) cs := by
  intro p hp
  have mem : p ∈ es := List.mem_of_mem_drop (List.mem_of_mem_take
    (show p ∈ (es.drop l).take k from hp))
  obtain ⟨d, hd, root, run, q, T, u, el, path, hty, type, all⟩ := n p mem
  refine ⟨_, locations_slice wf hx ht cap hd root, ?_, ?_, q, T, u, el, path, hty, same.trans type, ?_⟩
  · unfold runLoc
    split <;> exact root
  · unfold runLoc
    split <;> rfl
  · intro v hv
    obtain ⟨w, rfl, named⟩ := all v hv
    exact ⟨w, rfl, named.slice run _ _⟩

/-- The part of the path *after* the parent place. For a run, selection
of its element is already accounted for by the parent's location. -/
def Below (σ : StateSetting) (projection : Option String) (q : Path) (el : σ.Ty)
    (rest : SPath) (r : Path) (e : σ.Ty) (cs : List (Option Owned)) : Prop :=
  ∀ w, some w ∈ cs →
    (r, e) ∈ wildParts σ (projection.isSome && q.isEmpty) (w.at? q) el rest ∧
    Stands (w.at? q) r ∧ (w.at? (q ++ r)).isSome = true

theorem NamesHeld.child (wf : S.WellFormed = true) (hx : S.has x = true)
    (ht : t ∈ S.targetsOf S.nodes.length x) {way rest : SPath} (cap : t.capture = .element y way)
    {g : Held} (n : NamesHeld σ (S.allLocations y) t.root projection base parent ty refTy g cs)
    {p : Place} (mem : p ∈ heldPlaces g)
    (step : match g with
      | .range .. => ∃ i, way = .index i :: rest
      | _ => way = rest)
    (apart : Apart projection parent) {r : Path} {e : σ.Ty} (type : newTy.bind σ.referent = some e)
    (walk : ∀ q el, LandsFrom projection base parent p q → placeType σ refTy g = some el →
      Below σ projection q el rest r e cs) :
    NamesHeld σ (S.allLocations x) t.root projection base parent ty newTy (.ref (p.below r) keys) cs := by
  intro z hz
  obtain rfl := List.mem_singleton.1 (show z ∈ [p.below r] from hz)
  obtain ⟨d, hd, root, kind, q, T, u, el, path, hty, old, all⟩ := n p mem
  have h : Way d way rest := by
    cases g with
    | range _ _ _ => exact .inl ⟨kind, step⟩
    | _ => exact .inr ⟨Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 kind), step⟩
  refine ⟨_, locations_child wf hx ht cap hd root, ?_, ?_, q ++ r, T, u, e,
    path_below apart path r, hty, type, ?_⟩
  · unfold childLoc
    split <;> exact root
  · unfold childLoc
    split <;> rfl
  · intro v hv
    obtain ⟨w, rfl, named⟩ := all v hv
    obtain ⟨along, stands, value⟩ := walk q el (versionPath_lands path) old w hv
    exact ⟨w, rfl, named.child h along stands value⟩

/-- The last part of a path of aggregates is one of the listed part
numbers. This only uses the size of the sequence, never the slot's value. -/
theorem slot_of_stands {a : Option Owned} {r : Path} {k : Nat} (h : Stands a (r ++ [k])) :
    ∃ s, (a.bind (·.at? r)) = some s ∧ k ∈ s.partNumbers := by
  obtain ⟨hp, t, ps, found, lt⟩ := h r k [] rfl
  exact ⟨_, found, List.mem_range.2 lt⟩

/-- Form a run at a single place. `slots` is the physical part of
`TakesSlots`. The size condition is needed in each content, even at
an unobserved parameter. Both direct and indirect runs use this step. -/
theorem NamesHeld.taken {locs more : List HeaderLoc} {root : String} {steps : List RangeStep}
    (n : NamesHeld σ locs root projection base parent ty refTy (.ref b.toPlace ks) cs)
    (loc : ∀ d ∈ locs, d.root = root → runLoc d steps (some mode) ∈ more)
    (apart : Apart projection parent) {u el : σ.Ty}
    (referent : refTy.bind σ.referent = some u) (element : σ.element u = some el)
    (type : (newTy.bind σ.referent).bind σ.element = some el)
    (slots : ∀ p ∈ es, ∃ k, p = b.below (σ.toRelSetting.slotPath u k))
    (size : ∀ q, LandsFrom projection base parent b.toPlace q →
      ∀ k, b.below (σ.toRelSetting.slotPath u k) ∈ es →
        ∀ w, some w ∈ cs → Stands (w.at? q) (σ.toRelSetting.slotPath u k)) :
    NamesHeld σ more root projection base parent ty newTy (.range b es keys) cs := by
  intro p hp
  obtain ⟨k, rfl⟩ := slots p hp
  obtain ⟨d, hd, hr, kind, q, T, bt, e, path, hty, he, all⟩ := n b.toPlace List.mem_cons_self
  have one : d.mode = none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 kind)
  have eq : e = u := Option.some.inj (he.symm.trans referent)
  subst e
  have lands : LandsFrom projection base parent b.toPlace q := versionPath_lands path
  have ordinary : (projection.isSome && q.isEmpty) = false := by
    cases projection with
    | none => rfl
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := lands
      rfl
  refine ⟨_, loc d hd hr, ?_, ?_, _, T, bt, el, path_below apart path (σ.toRelSetting.slotPath u k),
    hty, type, ?_⟩
  · unfold runLoc
    split <;> exact hr
  · unfold runLoc
    split <;> rfl
  · intro v hv
    obtain ⟨w, rfl, named⟩ := all v hv
    have stands := size q lands k hp w hv
    obtain ⟨s, hs, mem⟩ := slot_of_stands (r := σ.slotsPath u) (k := k) stands
    have same : slotsBelow σ (projection.isSome && q.isEmpty) u = σ.slotsPath u := by
      rw [ordinary]
      rfl
    rw [← same] at hs
    refine ⟨w, rfl, ?_⟩
    have h := named.taken one element hs mem (by rw [same]; exact stands) steps mode
    rw [same] at h
    exact h

end Kernel.StateProof.SavedInput
