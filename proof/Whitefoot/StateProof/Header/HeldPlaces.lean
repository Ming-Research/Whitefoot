module

public import Whitefoot.StateProof.Header.Locations
public import Whitefoot.StateProof.Header.SavedInput

/-!
# Naming the places of references taken through other references [REF-1, REF-4]

Only formation uses the parent. What is kept for the new reference is
its own location, together with the path from its root in each content.
The root may be a range parameter. Its entry capture, unlike the binding
of the intermediate reference, is fixed throughout the activation.
-/

@[expose] public section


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
    runLoc (rootLoc (keyedRef S x) t) t.capture.steps t.capture.mode? ∈ S.locationsOf t x := by
  refine target_mem wf hx ht ?_
  cases h : t.capture with
  | element _ _ | entries _ _ => rw [h] at noParent; cases noParent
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

theorem rootLoc_one (keyed : Bool) (one : t.capture.isRun = false) : rootLoc keyed t = directLoc t := by
  simp [rootLoc, directLoc, one]

/-- The step that says a run is of selected entries leads nowhere. -/
theorem trail_root (keyed : Bool) (t : RefTarget) (T : SPath) : trail (rootLoc keyed t) T = trail (directLoc t) T := by
  unfold trail rootLoc directLoc HeaderLoc.storage
  dsimp only
  rw [storage_append]
  split <;> simp [shapeStorage]

/-- A direct path supplies the base case for a single reference and
for taking a run without an intermediate reference. -/
theorem NamesHeld.direct {locs : List HeaderLoc} (loc : directLoc t ∈ locs)
    {p : Place} {q : Path} {u el : σ.Ty} (type : refTy.bind σ.referent = some el)
    (apart : Apart projection parent) (lands : LandsFrom projection base parent p q) (tags : TagsAgree cs q)
    (walk : ∀ v ∈ cs, ∃ w, v = some w ∧ (q, el) ∈ wildParts σ projection.isSome (some w) u t.path ∧
      Stands (some w) q) :
    NamesHeld σ locs t.root projection base parent (some u) refTy (.ref p ks) cs := by
  intro z hz
  obtain rfl := List.mem_singleton.1 (show z ∈ [p] from hz)
  refine ⟨_, loc, rfl, rfl, q, [], u, el, path_of_lands apart lands, rfl, type, tags, ?_⟩
  intro v hv
  obtain ⟨w, rfl, steps, stands⟩ := walk v hv
  refine ⟨w, rfl, ?_, stands⟩
  simpa [trail, directLoc, HeaderLoc.storage, lastOf, storage_shape, wild_star] using steps

/-- Reference parameters that are runs use their own list of slots. No
occupancy of the captured slots is required, even in the entry store. -/
theorem NamesHeld.formal (wf : S.WellFormed = true) (hx : S.has x = true)
    (ht : t ∈ S.targetsOf S.nodes.length x) (cap : t.capture = .formal mode) (empty : t.path = [])
    {c : String} (apart : placesApart es = true) {u el : σ.Ty}
    (element : σ.element u = some el) (type : (refTy.bind σ.referent).bind σ.element = some el)
    (contents : ∀ v ∈ cs, ∃ s, v = some (projectRange s es)) :
    NamesHeld σ (S.locationsOf t x) t.root (some c) base (some (.range b es ks))
      (some u) refTy (.range b es ks) cs := by
  intro p hp
  change p ∈ es at hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
  let d : HeaderLoc := runLoc (rootLoc (keyedRef S x) t) [] (some mode)
  have loc : d ∈ S.locationsOf t x := by
    refine target_mem wf hx ht ?_
    simp only [one, cap, Capture.parent?, Capture.steps, Capture.mode?]
    exact List.mem_cons_self
  have along : ∀ T, trail d T = [.index "*"] := by
    intro T
    rw [show d = runLoc (rootLoc (keyedRef S x) t) [] (some mode) from rfl, trail_run]
    have none_ : ({ rootLoc (keyedRef S x) t with mode := none } : HeaderLoc) = rootLoc (keyedRef S x) t := rfl
    rw [none_, trail_root]
    simp [trail, directLoc, empty, SPath.shape, HeaderLoc.storage, shapeStorage, lastOf]
  refine ⟨d, loc, rfl, rfl, [i], [], u, el, versionPath_projected rfl base apart hi, rfl, type, ?_, ?_⟩
  · intro v hv w hw r j s eq
    obtain ⟨_, rfl⟩ := contents v hv
    obtain ⟨_, rfl⟩ := contents w hw
    cases r with
    | nil => rfl
    | cons _ _ => simp at eq
  intro v hv
  obtain ⟨s, rfl⟩ := contents v hv
  have lt : i < (projectSlots s es).length := by
    rw [projectSlots_length]
    exact (List.getElem?_eq_some_iff.1 hi).1
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [along]
    change ([i], el) ∈ wildParts σ true (some (projectRange s es)) u [.index "*"]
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
    (n : NamesHeld σ (S.locationsOf t y) t.root projection base parent ty refTy (.range b es ks) cs)
    (same : (newTy.bind σ.referent).bind σ.element = (refTy.bind σ.referent).bind σ.element)
    (l k : Nat) {b' : RunBase} :
    NamesHeld σ (S.locationsOf t x) t.root projection base parent ty newTy (.range b' ((es.drop l).take k) keys) cs := by
  intro p hp
  have mem : p ∈ es := List.mem_of_mem_drop (List.mem_of_mem_take
    (show p ∈ (es.drop l).take k from hp))
  obtain ⟨d, hd, root, run, q, T, u, el, path, hty, type, tags, all⟩ := n p mem
  refine ⟨_, locations_slice wf hx ht cap hd root, ?_, ?_, q, T, u, el, path, hty, same.trans type, tags, ?_⟩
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
    Stands (w.at? q) r

/-- Every target admitted by the selected target's filter is itself
selected. Thus uniqueness lets us unpack a location at this very
target, even after a copy or join. -/
theorem location_of_unique (wf : S.WellFormed = true) (hx : S.has x = true)
    {v : SValuation} {memo : List (String × Option Held)}
    (only : (S.targetsOf S.nodes.length x).filter (RefTarget.selected v memo) = [t])
    {l : HeaderLoc} (mem : l ∈ S.locationsOf t x) : l ∈ one (keyedRef S x) (S.locationsOf t) t := by
  have selected : t ∈ (S.targetsOf S.nodes.length x).filter (RefTarget.selected v memo) := by
    rw [only]
    exact List.mem_cons_self
  have active := (List.mem_filter.1 selected).2
  rw [target_fold wf hx, List.mem_eraseDups, List.mem_flatMap] at mem
  obtain ⟨u, hu, found⟩ := mem
  obtain ⟨here, path⟩ := List.mem_filter.1 hu
  have chosen : u.selected v memo = true := by
    simp only [State.onTargetPath, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at path
    simp only [RefTarget.selected, SValuation.holds, Bool.and_eq_true, List.all_eq_true] at active ⊢
    exact ⟨fun a h => active.1 a (path.2 a h), by rw [path.1]; exact active.2⟩
  have selectedU : u ∈ (S.targetsOf S.nodes.length x).filter (RefTarget.selected v memo) :=
    List.mem_filter.2 ⟨here, chosen⟩
  rw [only] at selectedU
  have eq : u = t := List.mem_singleton.1 selectedU
  subst u
  exact found

theorem child_append (d : HeaderLoc) (a b : SPath) (m c : Bool) :
    childLoc (childLoc d a m c) b m c = childLoc d (a ++ b) m c := by
  cases cover : d.cover <;> simp [childLoc, cover, SPath.shape, List.map_append, List.append_assoc]

/-- A further projection through an element retains the *original*
parent name. Append to its suffix without asking that parent to be
live, or even to have a binding. -/
theorem part_location (wf : S.WellFormed = true) (hx : S.has x = true) (hy : S.has y = true)
    {v : SValuation} {memo : List (String × Option Held)} {u : RefTarget}
    (only : (S.targetsOf S.nodes.length y).filter (RefTarget.selected v memo) = [u])
    (ht : t ∈ S.targetsOf S.nodes.length x) {old : State σ} {way : SPath}
    (part : old.partTarget y way u = some t)
    {l : HeaderLoc} (mem : l ∈ S.locationsOf u y) (root : l.root = u.root) :
    ∃ counted, childLoc l way t.entriesLength counted ∈ S.locationsOf t x := by
  unfold State.partTarget at part
  obtain ⟨ver, _, eq⟩ := Option.map_eq_some_iff.1 part
  have found := location_of_unique wf hy only mem
  cases cap : u.capture with
  | plain =>
    rw [cap] at eq
    subst t
    simp only [one, cap, Capture.parent?, Capture.mode?, Capture.steps, List.mem_singleton] at found
    subst l
    refine ⟨false, target_mem wf hx ht ?_⟩
    simp [one, cap, rootLoc, Capture.isRun, Capture.parent?, Capture.mode?, Capture.steps, childLoc, runLoc, SPath.shape]
  | element z below =>
    rw [cap] at eq
    subst t
    simp only [one, cap] at found
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 found
    obtain ⟨memD, rootD⟩ := List.mem_filter.1 hd
    refine ⟨u.numbered, ?_⟩
    show childLoc (childLoc d below u.entriesLength u.numbered) way u.entriesLength u.numbered ∈ _
    rw [child_append]
    exact locations_child wf hx ht (y := z) (way := below ++ way) rfl memD (beq_iff_eq.1 rootD)
  | _ =>
    rw [cap] at eq
    subst t
    exact ⟨_, locations_child wf hx ht (y := y) (way := way) rfl mem root⟩

theorem NamesHeld.child {locs more : List HeaderLoc} {rootName : String} {way rest : SPath} {number : Bool}
    (extend : ∀ d ∈ locs, d.root = rootName → ∃ counted, childLoc d way number counted ∈ more)
    {g : Held} (n : NamesHeld σ locs rootName projection base parent ty refTy g cs)
    {p : Place} (mem : p ∈ heldPlaces g)
    (step : match (generalizing := false) g with
      | .range .. => ∃ i, way = .index i :: rest
      | _ => way = rest)
    (apart : Apart projection parent) {r : Path} {e : σ.Ty} (type : newTy.bind σ.referent = some e)
    (walk : ∀ q el, LandsFrom projection base parent p q → placeType σ refTy g = some el →
      Below σ projection q el rest r e cs)
    (tags : ∀ q, LandsFrom projection base parent p q → TagsAgree cs (q ++ r)) :
    NamesHeld σ more rootName projection base parent ty newTy (.ref (p.below r) keys) cs := by
  intro z hz
  obtain rfl := List.mem_singleton.1 (show z ∈ [p.below r] from hz)
  obtain ⟨d, hd, root, kind, q, T, u, el, path, hty, old, _, all⟩ := n p mem
  have h : Way d way rest := by
    cases g with
    | range _ _ _ => exact .inl ⟨kind, step⟩
    | _ => exact .inr ⟨Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 kind), step⟩
  obtain ⟨counted, listed⟩ := extend d hd root
  refine ⟨_, listed, ?_, ?_, q ++ r, T, u, e,
    path_below apart path r, hty, type, tags q (versionPath_lands path), ?_⟩
  · unfold childLoc
    split <;> exact root
  · unfold childLoc
    split <;> rfl
  · intro v hv
    obtain ⟨w, rfl, named⟩ := all v hv
    obtain ⟨along, stands⟩ := walk q el (versionPath_lands path) old w hv
    exact ⟨w, rfl, named.child h along stands number counted⟩

/-- The last part of a path of aggregates is one of the listed part
numbers. This only uses the size of the sequence, never the slot's value. -/
theorem slot_of_stands {a : Option Owned} {r : Path} {k : Nat} (h : Stands a (r ++ [k])) :
    ∃ s, (a.bind (·.at? r)) = some s ∧ k ∈ s.partNumbers := by
  obtain ⟨hp, t, ps, found, lt⟩ := h r k [] rfl
  exact ⟨_, found, List.mem_range.2 lt⟩

/-- A slot of a named place is named by the location of a run formed there. -/
theorem slot_named {d : HeaderLoc} {p : Place} {q : Path} {w : Owned} {bt u el : σ.Ty} {T : SPath} {k : Nat}
    (lands : LandsFrom projection base parent p q) (named : Named σ d projection.isSome w bt T u q)
    (one : d.mode = none) (element : σ.element u = some el)
    (stands : Stands (w.at? q) (σ.toRelSetting.slotPath u k)) (steps : List RangeStep) (mode : RangeMode) :
    Named σ (runLoc d steps (some mode)) projection.isSome w bt T el (q ++ σ.toRelSetting.slotPath u k) := by
  have ordinary : (projection.isSome && q.isEmpty) = false := by
    cases projection with
    | none => rfl
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := lands
      rfl
  obtain ⟨s, hs, mem⟩ := slot_of_stands (r := σ.slotsPath u) (k := k) stands
  have same : slotsBelow σ (projection.isSome && q.isEmpty) u = σ.slotsPath u := by
    rw [ordinary]
    rfl
  rw [← same] at hs
  have h := named.taken one element hs mem (by rw [same]; exact stands) steps mode
  rw [same] at h
  exact h

/-- Form a run at a single place. `slots` is the physical part of
`TakesSlots`. The size condition is needed in each content, even at
an unobserved parameter. -/
theorem NamesHeld.taken {locs more : List HeaderLoc} {root : String} {steps : List RangeStep}
    (n : NamesHeld σ locs root projection base parent ty refTy (.ref b.toPlace ks) cs)
    (loc : ∀ d ∈ locs, d.root = root → runLoc d steps (some mode) ∈ more)
    (apart : Apart projection parent) {u el : σ.Ty}
    (referent : refTy.bind σ.referent = some u) (element : σ.element u = some el)
    (type : (newTy.bind σ.referent).bind σ.element = some el)
    (slots : ∀ p ∈ es, ∃ k, p = b.below (σ.toRelSetting.slotPath u k))
    (size : ∀ q, LandsFrom projection base parent b.toPlace q →
      ∀ k, b.below (σ.toRelSetting.slotPath u k) ∈ es →
        ∀ w, some w ∈ cs → Stands (w.at? q) (σ.toRelSetting.slotPath u k))
    (tags : ∀ q, LandsFrom projection base parent b.toPlace q →
      ∀ k, b.below (σ.toRelSetting.slotPath u k) ∈ es → TagsAgree cs (q ++ σ.toRelSetting.slotPath u k)) :
    NamesHeld σ more root projection base parent ty newTy (.range b es keys) cs := by
  intro p hp
  obtain ⟨k, rfl⟩ := slots p hp
  obtain ⟨d, hd, hr, kind, q, T, bt, e, path, hty, he, _, all⟩ := n b.toPlace List.mem_cons_self
  have one : d.mode = none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 kind)
  have eq : e = u := Option.some.inj (he.symm.trans referent)
  subst e
  have lands : LandsFrom projection base parent b.toPlace q := versionPath_lands path
  refine ⟨_, loc d hd hr, ?_, ?_, _, T, bt, el, path_below apart path (σ.toRelSetting.slotPath u k),
    hty, type, tags q lands k hp, ?_⟩
  · unfold runLoc
    split <;> exact hr
  · unfold runLoc
    split <;> rfl
  · intro v hv
    obtain ⟨w, rfl, named⟩ := all v hv
    exact ⟨w, rfl, slot_named lands named one element (size q lands k hp w hv) steps mode⟩

/-- Form a run at the end of a path of the root, with no reference to its
base. The base needs no reference type of its own. -/
theorem NamesHeld.direct_run {locs : List HeaderLoc} {steps : List RangeStep} {keyed : Bool}
    (loc : runLoc (rootLoc keyed t) steps (some mode) ∈ locs) (apart : Apart projection parent)
    {q : Path} {bt u el : σ.Ty} (lands : LandsFrom projection base parent b.toPlace q)
    (walk : ∀ v ∈ cs, ∃ w, v = some w ∧ (q, u) ∈ wildParts σ projection.isSome (some w) bt t.path ∧
      Stands (some w) q)
    (element : σ.element u = some el) (type : (newTy.bind σ.referent).bind σ.element = some el)
    (slots : ∀ p ∈ es, ∃ k, p = b.below (σ.toRelSetting.slotPath u k))
    (size : ∀ k, b.below (σ.toRelSetting.slotPath u k) ∈ es →
      ∀ w, some w ∈ cs → Stands (w.at? q) (σ.toRelSetting.slotPath u k))
    (tags : ∀ k, b.below (σ.toRelSetting.slotPath u k) ∈ es → TagsAgree cs (q ++ σ.toRelSetting.slotPath u k)) :
    NamesHeld σ locs t.root projection base parent (some bt) newTy (.range b es keys) cs := by
  intro p hp
  obtain ⟨k, rfl⟩ := slots p hp
  refine ⟨_, loc, ?_, ?_, _, [], bt, el, path_below apart (path_of_lands apart lands) (σ.toRelSetting.slotPath u k),
    rfl, type, tags k hp, ?_⟩
  · unfold runLoc
    split <;> rfl
  · unfold runLoc
    split <;> rfl
  · intro v hv
    obtain ⟨w, rfl, along, stands⟩ := walk v hv
    have named : Named σ (rootLoc keyed t) projection.isSome w bt [] u q := by
      refine ⟨?_, stands⟩
      rw [trail_root]
      simpa [trail, directLoc, HeaderLoc.storage, lastOf, storage_shape, wild_star] using along
    exact ⟨w, rfl, slot_named lands named rfl element (size k hp w hv) steps mode⟩

end Kernel.StateProof.SavedInput
