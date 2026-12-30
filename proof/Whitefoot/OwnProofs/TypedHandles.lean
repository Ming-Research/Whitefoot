import Whitefoot.OwnProofs.EntryAnchors
import Whitefoot.OwnProofs.HandleCount
import Whitefoot.OwnProofs.RowLastBinding
import Whitefoot.OwnProofs.RowEntriesTyped

/-!
# The handles a value holds at a type

`typedHandles` lists the handles a value of a type is or holds, each with the
kind and the content type of the object its part's handle type names. Here the list is every such
pair a path of the value gives (`mem_typed`), and what a store holds below a
root of a type is followed through a read and a write of one place: a read
finds only pairs the root holds (`Good.read`), and a write of a place adds only
those its value holds at the place's type (`Good.put`).
-/

namespace Kernel
namespace HandleTypes

open RowKept EntriesTyped

/-! ## Every handle's path is listed -/

/-- A path of a part is a path of the parts, under the part's index. -/
theorem parts_path {w : Owned} {l : Path} (mem : l ∈ w.handlePaths) :
    ∀ (ps : Parts) (k i : Nat), ps.get? i = some (some w) → (k + i) :: l ∈ Parts.handlePaths k ps
  | .nil, _, _, h => by simp [Parts.get?] at h
  | .vacant _, _, 0, h => by simp [Parts.get?] at h
  | .vacant r, k, i + 1, h => by
    have rest := parts_path mem r (k + 1) i h
    rw [show k + 1 + i = k + (i + 1) by omega] at rest
    simpa only [Parts.handlePaths] using rest
  | .full v r, k, 0, h => by
    have same : v = w := by simpa [Parts.get?] using h
    subst same
    simp only [Parts.handlePaths]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨l, mem, rfl⟩)
  | .full v r, k, i + 1, h => by
    have rest := parts_path mem r (k + 1) i h
    rw [show k + 1 + i = k + (i + 1) by omega] at rest
    simp only [Parts.handlePaths]
    exact List.mem_append_right _ rest

/-- A path of an entry is a path of the map's entries, under the entry's index. -/
theorem sparse_path {ps : Parts} {l : Path} (mem : l ∈ Parts.handlePaths 0 ps) :
    ∀ (s : Sparse) (k i : Nat), s.find? i = some ps → (k + i) :: l ∈ Sparse.handlePaths k s
  | .nil _, _, _, h => by simp [Sparse.find?] at h
  | .cell gap qs r, k, i, h => by
    simp only [Sparse.find?] at h
    simp only [Sparse.handlePaths]
    split at h
    · cases h
    · rename_i ge
      split at h
      · rename_i eq
        obtain rfl := Option.some.inj h
        subst eq
        exact List.mem_append_left _ (List.mem_map.mpr ⟨l, mem, rfl⟩)
      · rename_i ne
        have rest := sparse_path mem r (k + gap + 1) (i - (gap + 1)) h
        rw [show k + gap + 1 + (i - (gap + 1)) = k + i by omega] at rest
        exact List.mem_append_right _ rest

/-- Each path of a value at which a handle stands is listed. -/
theorem mem_paths {o : ObjId} : ∀ (l : Path) (v : Owned), v.at? l = some (.handle o) → l ∈ v.handlePaths
  | [], v, h => by
    have same : v = .handle o := by simpa [Owned.at?] using h
    subst same
    simp [Owned.handlePaths]
  | i :: l, .agg heap tag ps, h => by
    rw [Owned.at?] at h
    split at h
    · rename_i w hw
      have rest := parts_path (mem_paths l w h) ps 0 i hw
      rw [Nat.zero_add] at rest
      simpa only [Owned.handlePaths] using rest
    · cases h
  | i :: l, .keyed s, h => by
    rw [Owned.at?] at h
    split at h
    · rename_i w hw
      have rest := mem_paths l w h
      have some_ : ∃ ps, s.find? i = some ps ∧ l ∈ Parts.handlePaths 0 ps := by
        unfold Sparse.get at hw
        cases found : s.find? i with
        | none =>
          rw [found] at hw
          obtain rfl := Option.some.inj hw
          cases kind : s.numbers with
          | map b => cases b <;> simp [kind, Sparse.absent, Owned.handlePaths, Parts.handlePaths] at rest
          | filled w =>
            cases w <;> simp [kind, Sparse.absent, EntryFill.parts, Owned.handlePaths, Parts.handlePaths] at rest
        | some ps =>
          rw [found] at hw
          by_cases empty : ps = .nil
          · subst empty
            simp [Sparse.unpack] at hw
          rw [Sparse.unpack_present empty] at hw
          obtain rfl := Option.some.inj hw
          rcases Sparse.present_cases s.numbers ps with eq | ⟨eq, _⟩
          · rw [eq] at rest
            exact ⟨_, rfl, by simpa only [Owned.handlePaths] using rest⟩
          · rw [eq] at rest
            simp [Owned.handlePaths, Parts.handlePaths] at rest
      obtain ⟨ps, found, mem⟩ := some_
      have all := sparse_path mem s 0 i found
      rw [Nat.zero_add] at all
      simpa only [Owned.handlePaths] using all
    · cases h
  | _ :: _, .int .., h => by simp [Owned.at?] at h
  | _ :: _, .float .., h => by simp [Owned.at?] at h
  | _ :: _, .unit, h => by simp [Owned.at?] at h
  | _ :: _, .handle _, h => by simp [Owned.at?] at h

variable {Ty : Type} {tc : TypeCells Ty} {s t : Store}

/-- Some path of `v`, a value of type `ty`, has a handle of `o` at a handle
type that names objects of kind and content type `u`. -/
def Holds (tc : TypeCells Ty) (ty : Ty) (v : Owned) (o : ObjId) (u : ObjKind × Ty) : Prop :=
  ∃ l e, v.at? l = some (.handle o) ∧ typeAtPath tc ty v l = some e ∧ tc.handle e = true ∧ tc.object e = some u

/-- `typedHandles` lists the pairs the paths of a value give, and no other. -/
theorem mem_typed {ty : Ty} {v : Owned} {o : ObjId} {u : ObjKind × Ty} :
    (o, u) ∈ typedHandles tc ty v ↔ Holds tc ty v o u := by
  unfold typedHandles
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, _, h⟩
    split at h
    · rename_i o' e at_ ty_
      split at h
      · rename_i handle
        obtain ⟨u', state, eq⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact ⟨l, e, at_, ty_, handle, state⟩
      · cases h
    · cases h
  · rintro ⟨l, e, at_, ty_, handle, state⟩
    refine ⟨l, mem_paths l v at_, ?_⟩
    simp [at_, ty_, handle, state]

/-! ## The handles below a place -/

/-- Below place `a`, a place of type `ty`, a handle of `o` stands at a handle
type that names objects of kind and content type `u`. -/
def HeldAt (tc : TypeCells Ty) (s : Store) (a : Place) (ty : Ty) (o : ObjId) (u : ObjKind × Ty) : Prop :=
  ∃ l e, s.get? (a.below l) = some (.owned (.handle o)) ∧ walk tc s a ty l = some e ∧
    tc.handle e = true ∧ tc.object e = some u

/-- The handles below a place that holds a value are the value's. -/
theorem heldAt_value {a : Place} {ty : Ty} {v : Owned} {o : ObjId} {u : ObjKind × Ty} (here : s.get? a = some (.owned v)) :
    HeldAt tc s a ty o u ↔ (o, u) ∈ typedHandles tc ty v := by
  rw [mem_typed]
  refine exists_congr fun l => exists_congr fun e => ?_
  rw [ov_get_path here, walk_owned here]
  constructor
  · rintro ⟨h, rest⟩
    refine ⟨?_, rest⟩
    cases at_ : v.at? l with
    | none => simp [at_] at h
    | some w =>
      rw [at_] at h
      rw [Held.owned.inj (Option.some.inj h)]
  · rintro ⟨h, rest⟩
    exact ⟨by rw [h]; rfl, rest⟩

/-- A handle stands only below a place that holds a value. -/
theorem heldAt_owned {a : Place} {ty : Ty} {o : ObjId} {u : ObjKind × Ty} (h : HeldAt tc s a ty o u) :
    ∃ v, s.get? a = some (.owned v) := by
  obtain ⟨l, _, get, _⟩ := h
  by_cases nil : l = []
  · subst nil
    exact ⟨_, by simpa [Place.below] using get⟩
  · exact get_owned_of_below nil get

/-- The pairs of a held value at type `ty` are all in `H`. -/
def GoodHeld (tc : TypeCells Ty) (H : List (ObjId × ObjKind × Ty)) (ty : Ty) (h : Held) : Prop :=
  ∀ o u, (o, u) ∈ h.typedHandles tc ty → (o, u) ∈ H

/-- The pairs the store holds below root `r`, of type `ty`, are all in `H`. -/
def Good (tc : TypeCells Ty) (H : List (ObjId × ObjKind × Ty)) (s : Store) (r : Root) (ty : Ty) : Prop :=
  ∀ o u, HeldAt tc s ⟨r, []⟩ ty o u → (o, u) ∈ H

theorem GoodHeld.mono {H H' : List (ObjId × ObjKind × Ty)} {ty : Ty} {h : Held} (good : GoodHeld tc H ty h)
    (sub : ∀ p ∈ H, p ∈ H') : GoodHeld tc H' ty h := fun o u mem => sub _ (good o u mem)

theorem Good.mono {H H' : List (ObjId × ObjKind × Ty)} {r : Root} {ty : Ty} (good : Good tc H s r ty)
    (sub : ∀ p ∈ H, p ∈ H') : Good tc H' s r ty := fun o u mem => sub _ (good o u mem)

/-- What a root holds says what the store holds below it. -/
theorem good_root {H : List (ObjId × ObjKind × Ty)} {r : Root} {ty : Ty} (h : ∀ v, s.root? r = some v → GoodHeld tc H ty v) :
    Good tc H s r ty := by
  intro o u held
  obtain ⟨v, here⟩ := heldAt_owned held
  exact h _ here o u ((heldAt_value here).mp held)

theorem Good.root {H : List (ObjId × ObjKind × Ty)} {r : Root} {ty : Ty} (good : Good tc H s r ty) {v : Held}
    (here : s.root? r = some v) : GoodHeld tc H ty v := by
  intro o u mem
  cases v with
  | owned v => exact good o u ((heldAt_value (a := ⟨r, []⟩) here).mpr mem)
  | _ => exact (List.not_mem_nil mem).elim

/-- A root that keeps its value keeps what it holds. -/
theorem Good.same {H : List (ObjId × ObjKind × Ty)} {r : Root} {ty : Ty} (good : Good tc H s r ty)
    (same : ∀ v, t.root? r = some v → s.root? r = some v) : Good tc H t r ty :=
  good_root fun v here => good.root (same v here)

/-- A value holding no handle holds no pair. -/
theorem goodHeld_plain {H : List (ObjId × ObjKind × Ty)} {ty : Ty} {h : Held}
    (plain : ∀ v, h = .owned v → ∀ l o, v.at? l ≠ some (.handle o)) : GoodHeld tc H ty h := by
  intro o u mem
  cases h with
  | owned v =>
    obtain ⟨l, _, at_, _⟩ := mem_typed.mp (show (o, u) ∈ typedHandles tc ty v from mem)
    exact (plain v rfl l o at_).elim
  | _ => exact (List.not_mem_nil mem).elim

/-- What a place of the root holds at its type, the root holds. -/
theorem Good.read {H : List (ObjId × ObjKind × Ty)} {q : Place} {T ty : Ty} (good : Good tc H s q.root T)
    (there : walk tc s ⟨q.root, []⟩ T q.path = some ty) {h : Held} (get : s.get? q = some h) :
    GoodHeld tc H ty h := by
  intro o u mem
  cases h with
  | owned v =>
    obtain ⟨l, e, get', at_, rest⟩ := (heldAt_value get).mpr mem
    refine good o u ⟨q.path ++ l, e, get', ?_, rest⟩
    rw [walk_suffix l q.path there]
    exact at_
  | _ => exact (List.not_mem_nil mem).elim

/-- No write of a proper part leaves a handle. -/
theorem setAt_handle {v : Owned} {l : Path} {w : Option Owned} {o : ObjId} (h : v.setAt l w = some (.handle o)) :
    False := by
  cases l with
  | nil => cases v <;> simp [Owned.setAt] at h
  | cons i rest =>
    by_cases hk : ∃ e, v = .keyed e
    · obtain ⟨e, rfl⟩ := hk
      obtain ⟨_, set, _⟩ := edit_keyed h
      obtain ⟨_, eq, _⟩ := Sparse.set_spec set
      cases eq
    · obtain ⟨_, _, _, _, _, _, eq, _⟩ := edit_part h fun e h => hk ⟨e, h⟩
      cases eq

/-- What a write of `w` at place `q` leaves below the root was there before,
or `w` holds it at the place's type. -/
theorem Good.put {H : List (ObjId × ObjKind × Ty)} {q : Place} {T : Ty} {w : Option Held} (good : Good tc H s q.root T)
    (put : s.put q w = some t)
    (new : ∀ h, w = some h → (∃ ty, walk tc s ⟨q.root, []⟩ T q.path = some ty ∧ GoodHeld tc H ty h) ∨
      ∀ v, h = .owned v → ∀ l o, v.at? l ≠ some (.handle o)) : Good tc H t q.root T := by
  intro o u held
  obtain ⟨l, e, get, at_, handle, state⟩ := held
  have edit : Edit s t q := .inr ⟨w, put⟩
  by_cases cover : q.path <+: l
  · obtain ⟨k, rfl⟩ := cover
    have here : t.get? q = w := StateProof.get?_put_self put
    have get : t.get? (q.below k) = some (.owned (.handle o)) := get
    have found : ∃ v, w = some (.owned v) ∧ v.at? k = some (.handle o) := by
      by_cases nil : k = []
      · subst nil
        refine ⟨.handle o, ?_, rfl⟩
        rw [← here]
        simpa [Place.below] using get
      · obtain ⟨v, hv⟩ := get_owned_of_below nil get
        refine ⟨v, by rw [← here, hv], ?_⟩
        rw [ov_get_path hv] at get
        cases at' : v.at? k with
        | none => simp [at'] at get
        | some x =>
          rw [at'] at get
          rw [Held.owned.inj (Option.some.inj get)]
    obtain ⟨v, rfl, below⟩ := found
    rcases new _ rfl with ⟨ty, there, value⟩ | plain
    · have safe : Protected q q := protect fun _ => Nat.le_refl _
      have there' : walk tc t ⟨q.root, []⟩ T q.path = some ty := by
        rw [← edit.walk safe tc q.path ⟨q.root, []⟩ T (by cases q; rfl)]
        exact there
      rw [walk_suffix k q.path there'] at at_
      have at_ : walk tc t q ty k = some e := at_
      rw [walk_owned here] at at_
      exact value o u (mem_typed.mpr ⟨k, e, below, at_, handle, state⟩)
    · exact (plain v rfl k o below).elim
  · have off : q.covers (Place.below ⟨q.root, []⟩ l) ≠ true := fun h =>
    cover (ov_covers_iff.mp h).2
    have safe : Protected q (Place.below ⟨q.root, []⟩ l) := fun r cov _ h => off (ov_covers_trans h cov)
    rcases edit.at_place off with same | ⟨_, v, l', w', _, hv, _, set⟩
    · refine good o u ⟨l, e, same.trans get, ?_, handle, state⟩
      rw [edit.walk safe tc l ⟨q.root, []⟩ T rfl]
      exact at_
    · rw [get] at hv
      obtain rfl := Held.owned.inj (Option.some.inj hv)
      exact (setAt_handle set).elim

/-- A write leaves the other roots as they were. -/
theorem Good.apart {H : List (ObjId × ObjKind × Ty)} {q : Place} {r : Root} {T : Ty} {w : Option Held}
    (good : Good tc H s r T) (put : s.put q w = some t) (ne : r ≠ q.root) : Good tc H t r T := by
  obtain ⟨v, rfl, _⟩ := HandleCount.put_root_value put
  exact good.same fun x here => by rwa [Store.root?_setRoot_other _ _ ne] at here

/-- The root an address with a type is under, and the walk to it. -/
theorem address_walk [DecidableEq Ty] {rt : Root → Option Ty} {q : Place} {ty : Ty}
    (typed : RowEdit.addressTy tc s rt q = some ty) (there : s.placeExists q = true) :
    ∃ T, rt q.root = some T ∧ walk tc s ⟨q.root, []⟩ T q.path = some ty := by
  unfold RowEdit.addressTy at typed
  obtain ⟨T, root, route⟩ := Option.bind_eq_some_iff.mp typed
  exact ⟨T, root, RowLastBinding.route_walk q.path.length q.path (Nat.le_refl _) ⟨q.root, []⟩ T ty route
    fun k lt => RowLastBinding.owned_prefix (r := q.root) (p := q.path) there k lt⟩

/-- The type of a frozen handle's value is the one its object is named at. -/
theorem frozenType_object {t u : Ty} (h : tc.frozenType t = some u) :
    tc.object t = some (.frozen, u) ∧ tc.handle t = true := by
  unfold TypeCells.frozenType at h
  split at h
  · rename_i object
    split at h
    · rename_i handle
      exact ⟨by rw [object, Option.some.inj h], handle⟩
    · cases h
  · cases h

/-- The root an address with a type is under, and the walk to it, where the
place holds a value. -/
theorem address_held [DecidableEq Ty] {rt : Root → Option Ty} {q : Place} {ty : Ty} {v : Owned}
    (typed : RowEdit.addressTy tc s rt q = some ty) (get : s.get? q = some (.owned v)) :
    ∃ T, rt q.root = some T ∧ walk tc s ⟨q.root, []⟩ T q.path = some ty := by
  unfold RowEdit.addressTy at typed
  obtain ⟨T, root, route⟩ := Option.bind_eq_some_iff.mp typed
  refine ⟨T, root, RowLastBinding.route_walk q.path.length q.path (Nat.le_refl _) ⟨q.root, []⟩ T ty route
    fun k lt => ?_⟩
  refine get_owned_of_below (l := q.path.drop k) (w := v) (fun nil => ?_) ?_
  · have len := congrArg List.length nil
    simp only [List.length_drop, List.length_nil] at len
    omega
  · have same : (Place.below ⟨q.root, []⟩ (q.path.take k)).below (q.path.drop k) = q := by
      simp [Place.below, List.take_append_drop]
    rw [same]
    exact get

/-- A frozen root's type is one the list has of its object, where the roots of
declared types and the listed frozen values hold only handles of the list.
What holds of each such object a stored handle names holds of this one. -/
theorem occurrence_listed [DecidableEq Ty] {H : List (ObjId × ObjKind × Ty)} {rt : Root → Option Ty}
    {o : ObjId} {T : Ty} (B : ObjId → Prop) (declared : ∀ r t, rt r = some t → Good tc H s r t)
    (inner : ∀ x t, (x, ObjKind.frozen, t) ∈ H → Good tc H s (.frozen x) t)
    (named : ∀ q x, s.get? q = some (.owned (.handle x)) → B x)
    (found : RowEdit.FrozenOccurrence tc s rt o T) : (o, ObjKind.frozen, T) ∈ H ∧ B o := by
  refine RowEdit.FrozenOccurrence.prove (fun x u => (x, ObjKind.frozen, u) ∈ H ∧ B x) ?_ ?_ found
  · intro q x t u get addr names
    obtain ⟨object, handle⟩ := frozenType_object names
    obtain ⟨_, root, there⟩ := address_held addr get
    exact ⟨(declared _ _ root).read there get x (.frozen, u)
      (show (_, _) ∈ typedHandles tc t (.handle x) from
        mem_typed.mpr ⟨[], t, by simp [Owned.at?], by simp [typeAtPath], handle, object⟩), named q x get⟩
  · rintro x t ⟨listed, _⟩ v root l y e u at_ ty names
    obtain ⟨object, handle⟩ := frozenType_object names
    have whole : s.get? ⟨.frozen x, []⟩ = some (.owned v) := root
    have get : s.get? (Place.below ⟨.frozen x, []⟩ l) = some (.owned (.handle y)) := by
      rw [ov_get_path whole, at_]
      rfl
    exact ⟨inner x t listed y (.frozen, u) ⟨l, e, get, (walk_owned whole tc t l).trans ty, handle, object⟩,
      named _ y get⟩

theorem reach_listed [DecidableEq Ty] {H : List (ObjId × ObjKind × Ty)} {rt : Root → Option Ty} {hs : List Place}
    {o : ObjId} {T : Ty} (B : ObjId → Prop) (declared : ∀ r t, rt r = some t → Good tc H s r t)
    (inner : ∀ x t, (x, ObjKind.frozen, t) ∈ H → Good tc H s (.frozen x) t)
    (named : ∀ q x, s.get? q = some (.owned (.handle x)) → B x)
    (found : RowEdit.reachTy tc s rt hs (.frozen o) = some T) : (o, ObjKind.frozen, T) ∈ H ∧ B o := by
  exact occurrence_listed B declared inner named (.of_reachTy found)

end HandleTypes

namespace EntryAnchors

variable {Ty : Type} {b : Body Ty} {start : EntryStart} {written : List Place}
  {s : Store} {q p : Place} {k : ObjId}

/-- A live source is enumerated even when another field of the caller
binding has changed. Use the current value at the original path. -/
theorem Source.listed (origin : Source start written q k) (live : Live s q k p) :
    q ∈ RowEdit.callerPaths s := by
  obtain ⟨x, _, _, root, _⟩ := origin.caller
  have get := live.handle
  have current : ∃ v, s.root? q.root = some (.owned v) ∧ v.at? q.path = some (.handle k) := by
    cases path : q.path with
    | nil =>
      refine ⟨.handle k, ?_, rfl⟩
      simpa only [Store.get?, path] using get
    | cons i rest =>
      cases held : s.root? q.root with
      | none => simp [Store.get?, path, held] at get
      | some h =>
        cases h with
        | owned v =>
          refine ⟨v, rfl, ?_⟩
          simp only [Store.get?, path, held] at get
          obtain ⟨w, hw, eq⟩ := Option.map_eq_some_iff.mp get
          exact hw.trans (congrArg some (Held.owned.inj eq))
        | _ => simp [Store.get?, path, held] at get
  obtain ⟨v, held, atPath⟩ := current
  rw [root] at held
  refine List.mem_flatMap.mpr ⟨_, ov_root?_mem held, ?_⟩
  change q ∈ v.handlePaths.map (fun path => Place.mk (.binding ([], 0) x) path)
  exact List.mem_map.mpr ⟨q.path, HandleTypes.mem_paths _ _ atPath, by rw [← root]⟩

/-- Current address typing is separate from the original parameter's
permission. The listed head has the identity retained through forwarding. -/
theorem ProtectedBy.typed_head {x : String} {tc : TypeCells Ty} {rt : Root → Option Ty} {t u : Ty}
    (h : ProtectedBy b start x s q k p) (typed : RowEdit.addressTy tc s rt q = some t)
    (kind : tc.frozenType t = some u) :
    (k, u) ∈ (RowEdit.callerPaths s).filterMap (RowEdit.handleHead tc s rt) := by
  refine List.mem_filterMap.mpr ⟨q, h.source.listed h.live, ?_⟩
  simp only [RowEdit.handleHead, h.live.handle, typed, Option.bind_some, kind]

/-- An inherited selection retains its original formal through aliases.
The caller place supplying the type is also the place supplying liveness. -/
def TypedSelection (tc : TypeCells Ty) (b : Body Ty) (start : EntryStart) (x : String)
    (s : Store) (rt : Root → Option Ty) (t : Ty) (z : Sel) : Prop :=
  z.inFrozen = true → ∃ q k a,
    Source start (if b.inRow x then startWrites b start else []) q k ∧
    Live s q k z.storage ∧ EntriesTyped.PositionAt tc s rt q k a t z

variable {tc : TypeCells Ty} {rt : Root → Option Ty} {x : String} {t : Ty} {z : Sel}

theorem TypedSelection.binding {act : ActId} {name : String} {h : Held}
    (typed : TypedSelection tc b start x s rt t z)
    (get : s.root? (.binding act name) = some h) (sel : h.sel? = some z)
    (shape : z.wellFormed = true) : EntriesTyped.FrozenBinding tc s rt act name t := by
  refine .of_selection get sel shape ?_
  intro frozen
  obtain ⟨_, _, _, _, _, position⟩ := typed frozen
  exact position.current

theorem TypedSelection.moved {u : Store} {rt' : Root → Option Ty}
    (typed : TypedSelection tc b start x s rt t z) (values : Anchors.ValuesKept s u)
    (keep : ∀ q k a, Source start (if b.inRow x then startWrites b start else []) q k →
      Live s q k z.storage → RowEdit.handleHead tc s rt q = some (k, a) →
      u.get? q = s.get? q ∧ RowEdit.handleHead tc u rt' q = some (k, a)) :
    TypedSelection tc b start x u rt' t z := by
  intro frozen
  obtain ⟨q, k, a, source, live, position⟩ := typed frozen
  obtain ⟨same, current⟩ := keep q k a source live position.head
  exact ⟨q, k, a, source, live.moved values same, position.moved values same current⟩

/-- Only a used original formal gives protection against the entry writes.
Preservation of its address type is still required independently. -/
theorem TypedSelection.used {u : Store} {rt' : Root → Option Ty}
    (typed : TypedSelection tc b start x s rt t z) (read : b.inRow x = true)
    (values : Anchors.ValuesKept s u)
    (spared : ∀ q k, Source start (startWrites b start) q k →
      s.get? q = some (.owned (.handle k)) → u.get? q = some (.owned (.handle k)))
    (address : ∀ q k, ProtectedBy b start x s q k z.storage →
      RowEdit.addressTy tc u rt' q = RowEdit.addressTy tc s rt q) :
    TypedSelection tc b start x u rt' t z := by
  apply typed.moved values
  intro q k a source live head
  rw [if_pos read] at source
  have same := (spared q k source live.handle).trans live.handle.symm
  exact ⟨same, (RowEdit.handleHead_kept same (address q k ⟨read, source, live⟩)).trans head⟩

end EntryAnchors
end Kernel
