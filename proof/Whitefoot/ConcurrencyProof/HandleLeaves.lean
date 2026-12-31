module

public import Whitefoot.ConcurrencyProof.HandleCells
public import Whitefoot.ConcurrencyProof.HandlePlaces
public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.OwnProofs.HandleCount
public import Whitefoot.OwnProofs.Overlap

/-! # Handles and the places that hold them

A value that holds a handle of an object has a place below it that is the
handle (`below`). A store whose handles of an object lie at places of a second
store too holds no more of them than the second (`count_le`), and fewer where
the second has one more place (`count_lt`): both follow from the count over
places of `HandleCells.lean`. The proofs of what a member's step leaves outside
the member (`OutsideHandles.lean`) compare the stores before and after a step
by these.
-/

@[expose] public section


namespace Kernel.HandleLeaves

open HandleCount

/-- The place is a handle of the object. -/
def Leaf (s : Store) (o : ObjId) (p : Place) : Prop := s.get? p = some (.owned (.handle o))

variable {s t : Store} {o q : ObjId} {p r : Place}

/-- A place that holds a value with the handle has the handle below it. -/
theorem below {v : Owned} (get : s.get? p = some (.owned v)) (has : o ∈ v.handles) :
    ∃ r, p.covers r = true ∧ Leaf s o r := by
  obtain ⟨path, found⟩ := HandlePlaces.owned_path v has
  obtain ⟨w, root, sub'⟩ := rel_get?_owned (s := s) (r := p.root) (path := p.path) get
  refine ⟨⟨p.root, p.path ++ path⟩, ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩, ?_⟩
  exact rel_get?_of_root root (by rw [rel_at?_append, sub']; exact found)

theorem Leaf.held (h : Leaf s o p) : o ∈ storeHandles s := by
  obtain ⟨w, mem, inside⟩ := Store.handleAtRoot h (List.mem_singleton.mpr rfl)
  exact List.mem_flatMap.mpr ⟨_, mem, inside⟩

/-- Nothing lies strictly below a handle. -/
theorem Leaf.bottom (h : Leaf s o p) {v : Held} (get : s.get? r = some v)
    (cover : p.covers r = true) : r = p := by
  obtain ⟨root, d, path⟩ := ov_covers_iff.mp cover
  obtain ⟨pr, pp⟩ := p
  obtain ⟨rr, rp⟩ := r
  dsimp only at root path
  subst root path
  cases d with
  | nil => rw [List.append_nil]
  | cons i d =>
    have under := StorePut.get?_append s ⟨rr, pp⟩ (i :: d)
    rw [h] at under
    simp only [StorePut.descend, Owned.at?, Option.map_none] at under
    rw [under] at get
    cases get

/-- Above a place a write edited, no place is a handle. -/
theorem above {w : Option Held} (put : s.put p w = some t) (h : Leaf t q r)
    (cover : r.covers p = true) : r = p := by
  obtain ⟨root, d, path⟩ := ov_covers_iff.mp cover
  obtain ⟨pr, pp⟩ := p
  obtain ⟨rr, rp⟩ := r
  dsimp only at root path
  subst root path
  cases d with
  | nil => rw [List.append_nil]
  | cons i d =>
    obtain ⟨j, l, whole⟩ : ∃ j l, rp ++ i :: d = j :: l := by cases rp <;> exact ⟨_, _, rfl⟩
    rw [whole] at put
    obtain ⟨v, v', y, _, _, edit, now⟩ := StorePut.putPart put
    rw [← whole] at edit
    obtain ⟨x, x', _, after, inner⟩ := RowEdit.setAt_inside (List.cons_ne_nil i d) edit
    have holds := rel_get?_of_root now after
    rw [h] at holds
    cases Option.some.inj holds
    cases x <;> simp only [Owned.setAt] at inner <;> try contradiction
    all_goals (repeat' split at inner) <;> simp [Sparse.set?] at inner

/-- A store whose handles of an object all lie at places of another store
holds no more of them. -/
theorem count_le (us : Unique s) (ut : Unique t) (keep : ∀ p, Leaf s o p → Leaf t o p) :
    (storeHandles s).count o ≤ (storeHandles t).count o := by
  have le := HandleCells.count_le (d := {}) _ us ut List.nodup_nil (Nat.le_refl _) fun q h => .inl (keep q h)
  have empty : (storeHandles {}).count o = 0 := rfl
  omega

theorem count_lt (us : Unique s) (ut : Unique t) (keep : ∀ p, Leaf s o p → Leaf t o p)
    {p : Place} (more : Leaf t o p) (fresh : ¬ Leaf s o p) :
    (storeHandles s).count o < (storeHandles t).count o := by
  obtain ⟨b, ub, fewer, stay⟩ := HandleCells.taken ut more
  have := count_le us ub fun q hq => (stay q).mpr ⟨keep q hq, by
    cases cover : p.covers q with
    | false => rfl
    | true => exact (fresh (more.bottom (keep q hq) cover ▸ hq)).elim⟩
  omega

end Kernel.HandleLeaves
