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

open Locations NamedPlaces HeaderPlaces

variable {σ : StateSetting} {S : State σ} {x y : String} {t : RefTarget}
  {base : Option Place} {parent : Option Held} {projection : Option String}
  {ty refTy newTy : Option σ.Ty} {cs : List (Option Owned)}
  {b : RunBase} {es ks keys : List Place} {mode : RangeMode} {lo hi : String}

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

/-- A location names a place along values one content has, where the others have
values of the same kinds. -/
theorem StepsAlong.direct {loc : HeaderLoc} {T : SPath} {projected : Bool} {ty el : σ.Ty} {q : Path}
    {c0 : Option Owned} (mem : c0 ∈ cs) (steps : TagSteps σ projected ty (trail loc T) (tagsTo c0 q) el)
    (parents : PartsAbove c0 q) (agree : ∀ c ∈ cs, c.isSome = true ∧ KindsKept c0 c q) :
    ∃ ks : KindPath, ks.path = q ∧ StepsAlong σ loc projected ty T el ks [] ∧
      ∀ c ∈ cs, c.isSome = true ∧ HasKinds c ks := by
  obtain ⟨ks, rfl, has⟩ := has_of_parents parents
  exact ⟨ks, rfl, .of_steps has steps, fun c hc => ⟨(agree c hc).1, has.kept (agree c hc).2⟩⟩

/-- The steps of a target's own path are those of its first location. -/
theorem direct_steps {projected : Bool} {ty el : σ.Ty} {s : Tagged} (keyed : Bool)
    (steps : TagSteps σ projected ty t.path s el) : TagSteps σ projected ty (trail (rootLoc keyed t) []) s el := by
  rw [trail_root]
  simpa [trail, directLoc, HeaderLoc.storage, lastOf, storage_shape] using steps_stars steps

/-- A direct path supplies the base case for a single reference and
for taking a run without an intermediate reference. One content has the path, and
the others have values of the same kinds above its end. -/
theorem NamesHeld.direct {locs : List HeaderLoc} (loc : directLoc t ∈ locs)
    {p : Place} {q : Path} {u el : σ.Ty} (type : refTy.bind σ.referent = some el)
    (apart : Apart projection parent) (lands : LandsFrom projection base parent p q)
    {c0 : Option Owned} (mem : c0 ∈ cs) (steps : TagSteps σ projection.isSome u t.path (tagsTo c0 q) el)
    (parents : PartsAbove c0 q) (agree : ∀ c ∈ cs, c.isSome = true ∧ KindsKept c0 c q) :
    NamesHeld σ locs t.root projection base parent (some u) refTy (.ref p ks) cs := by
  intro z hz
  obtain rfl := List.mem_singleton.1 (show z ∈ [p] from hz)
  have way := direct_steps true steps
  rw [trail_root] at way
  obtain ⟨kinds, rfl, along, all⟩ := StepsAlong.direct mem way parents agree
  exact ⟨_, loc, rfl, rfl, kinds, [], [], u, el, by rw [List.append_nil]; exact path_of_lands apart lands, rfl, type,
    along, all⟩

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
  refine ⟨d, loc, rfl, rfl, [], [i], [], u, el, versionPath_projected rfl base apart hi, rfl, type, ?_, ?_⟩
  · intro r hr
    rw [along]
    exact slot_steps (k := i) (StateSetting.wild_of_element element) "*" r (by simpa [slotsBelow] using hr)
  · intro v hv
    obtain ⟨s, rfl⟩ := contents v hv
    exact ⟨rfl, has_nil _⟩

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
  obtain ⟨d, hd, root, run, q, s, T, u, el, path, hty, type, steps, all⟩ := n p mem
  refine ⟨_, locations_slice wf hx ht cap hd root, ?_, ?_, q, s, T, u, el, path, hty, same.trans type,
    steps.same (trail_slice run _ _ _), all⟩
  · unfold runLoc
    split <;> exact root
  · unfold runLoc
    split <;> rfl

/-- The part of the path *after* the parent place. For a run, selection
of its element is already accounted for by the parent's location. One content has
the parts, and the others have values of the same kinds above the last one. -/
def Below (σ : StateSetting) (projection : Option String) (q : Path) (el : σ.Ty)
    (rest : SPath) (r : Path) (e : σ.Ty) (cs : List (Option Owned)) : Prop :=
  ∃ c0 ∈ cs, TagSteps σ (projection.isSome && q.isEmpty) el rest (tagsTo (c0.bind fun w => w.at? q) r) e ∧
    (r ≠ [] → PartsAbove c0 (q ++ r) ∧ ∀ c ∈ cs, KindsKept c0 c (q ++ r))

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
      Below σ projection q el rest r e cs) :
    NamesHeld σ more rootName projection base parent ty newTy (.ref (p.below r) keys) cs := by
  intro z hz
  obtain rfl := List.mem_singleton.1 (show z ∈ [p.below r] from hz)
  obtain ⟨d, hd, root, kind, kinds, s, T, u, el, path, hty, old, steps, all⟩ := n p mem
  have h : Way d way rest := by
    cases g with
    | range _ _ _ => exact .inl ⟨kind, step⟩
    | _ => exact .inr ⟨Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 kind), step⟩
  obtain ⟨counted, listed⟩ := extend d hd root
  have rootEq : (childLoc d way number counted).root = rootName := by
    unfold childLoc
    split <;> exact root
  have single : (childLoc d way number counted).mode.isSome = false := by
    unfold childLoc
    split <;> rfl
  have whole := path_below apart path r
  have trailEq := trail_child h number counted T
  obtain ⟨c0, in_, along, solid⟩ := walk _ el (versionPath_lands path) old
  by_cases same : r = []
  · subst r
    refine ⟨_, listed, rootEq, single, kinds, s ++ [], T, u, e, by rw [whole, List.append_assoc], hty, type,
      steps.append trailEq fun t ht => ?_, all⟩
    obtain rfl := List.map_eq_nil_iff.1 ht
    exact steps_stars along
  · obtain ⟨parents, agree⟩ := solid same
    obtain ⟨more, full, has⟩ := has_of_parents parents
    refine ⟨_, listed, rootEq, single, more, [], T, u, e, by rw [whole, List.append_nil, full], hty, type,
      steps.solid (all c0 in_).2 has full trailEq (steps_stars along), fun c hc => ?_⟩
    exact ⟨(all c hc).1, has.kept (by rw [full]; exact agree c hc)⟩

theorem single_root (steps : List RangeStep) (d : HeaderLoc) : (runLoc d steps (some mode)).root = d.root := by
  unfold runLoc
  split <;> rfl

theorem single_mode (steps : List RangeStep) (d : HeaderLoc) : (runLoc d steps (some mode)).mode.isSome = true := by
  unfold runLoc
  split <;> rfl

/-- A path that leads to a place of a projected root is not empty. -/
theorem lands_ordinary {p : Place} {q : Path} (lands : LandsFrom projection base parent p q) :
    (projection.isSome && q.isEmpty) = false := by
  cases projection with
  | none => rfl
  | some _ =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := lands
    rfl

/-- A slot of a named place, or the entry of a key where the place is a map's, is
named by the location of a run formed there. The steps do not say that the slot
holds a value or that the map stores the key. -/
theorem slot_named {d : HeaderLoc} {p : Place} {kinds : KindPath} {s : Path} {bt u el : σ.Ty} {T : SPath} {k : Nat}
    (lands : LandsFrom projection base parent p (kinds.path ++ s))
    (named : StepsAlong σ d projection.isSome bt T u kinds s)
    (one : d.mode = none) (element : σ.wildElement u = some el) (steps : List RangeStep) (mode : RangeMode) :
    StepsAlong σ (runLoc d steps (some mode)) projection.isSome bt T el kinds (s ++ (σ.slotsPath u ++ [k])) := by
  refine named.append (trail_taken one steps mode T) fun t ht => slot_steps (k := k) element "*" t ?_
  rw [lands_ordinary lands]
  exact ht

/-- Form a run at a single place, of its slots or of the entries of keys. `slots` is the physical part of
`TakesSlots`. Whether a slot is there is not asked. -/
theorem NamesHeld.selected {locs more : List HeaderLoc} {root : String} {steps : List RangeStep} {at_ : Place}
    (n : NamesHeld σ locs root projection base parent ty refTy (.ref at_ ks) cs)
    (loc : ∀ d ∈ locs, d.root = root → runLoc d steps (some mode) ∈ more)
    (apart : Apart projection parent) {u el : σ.Ty}
    (referent : refTy.bind σ.referent = some u) (element : σ.wildElement u = some el)
    (type : (newTy.bind σ.referent).bind σ.element = some el)
    (slots : ∀ p ∈ es, ∃ k, p = at_.below (σ.slotsPath u ++ [k])) :
    NamesHeld σ more root projection base parent ty newTy (.range b es keys) cs := by
  intro p hp
  obtain ⟨k, rfl⟩ := slots p hp
  obtain ⟨d, hd, hr, kind, kinds, s, T, bt, e, path, hty, he, along, all⟩ := n at_ List.mem_cons_self
  have one : d.mode = none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 kind)
  have eq : e = u := Option.some.inj (he.symm.trans referent)
  subst e
  exact ⟨_, loc d hd hr, (single_root steps d).trans hr, single_mode steps d, kinds, _, T, bt, el,
    by rw [path_below apart path, List.append_assoc], hty, type,
    slot_named (k := k) (versionPath_lands path) along one element steps mode, all⟩

theorem NamesHeld.taken {locs more : List HeaderLoc} {root : String} {steps : List RangeStep}
    (n : NamesHeld σ locs root projection base parent ty refTy (.ref b.toPlace ks) cs)
    (loc : ∀ d ∈ locs, d.root = root → runLoc d steps (some mode) ∈ more)
    (apart : Apart projection parent) {u el : σ.Ty}
    (referent : refTy.bind σ.referent = some u) (element : σ.element u = some el)
    (type : (newTy.bind σ.referent).bind σ.element = some el)
    (slots : ∀ p ∈ es, ∃ k, p = b.below (σ.toRelSetting.slotPath u k)) :
    NamesHeld σ more root projection base parent ty newTy (.range b es keys) cs :=
  n.selected loc apart referent (StateSetting.wild_of_element element) type slots

/-- Form a run at the end of a path of the root, with no reference to its
base. The base needs no reference type of its own. -/
theorem NamesHeld.direct_run {locs : List HeaderLoc} {steps : List RangeStep} {keyed : Bool}
    (loc : runLoc (rootLoc keyed t) steps (some mode) ∈ locs) (apart : Apart projection parent)
    {q : Path} {bt u el : σ.Ty} (lands : LandsFrom projection base parent b.toPlace q)
    {c0 : Option Owned} (mem : c0 ∈ cs) (walk : TagSteps σ projection.isSome bt t.path (tagsTo c0 q) u)
    (parents : PartsAbove c0 q) (agree : ∀ c ∈ cs, c.isSome = true ∧ KindsKept c0 c q)
    (element : σ.element u = some el) (type : (newTy.bind σ.referent).bind σ.element = some el)
    (slots : ∀ p ∈ es, ∃ k, p = b.below (σ.toRelSetting.slotPath u k)) :
    NamesHeld σ locs t.root projection base parent (some bt) newTy (.range b es keys) cs := by
  intro p hp
  obtain ⟨k, rfl⟩ := slots p hp
  obtain ⟨kinds, rfl, along, all⟩ := StepsAlong.direct mem (direct_steps keyed walk) parents agree
  have lands : LandsFrom projection base parent b.toPlace (kinds.path ++ []) := by
    rw [List.append_nil]
    exact lands
  exact ⟨_, loc, single_root steps _, single_mode steps _, kinds, _, [], bt, el,
    by rw [← List.append_assoc]; exact path_below apart (path_of_lands apart lands) (σ.slotsPath u ++ [k]),
    rfl, type, slot_named (k := k) lands along rfl (StateSetting.wild_of_element element) steps mode, all⟩

end Kernel.StateProof.SavedInput
