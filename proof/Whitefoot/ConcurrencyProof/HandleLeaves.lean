import Whitefoot.ConcurrencyProof.StorePut
import Whitefoot.ConcurrencyProof.MemberHandles
import Whitefoot.OwnProofs.HandleCount
import Whitefoot.OwnProofs.Overlap

/-! # Handles and the places that hold them

A value that holds a handle of an object has a place under it that is the
handle (`leaf`), so a store whose handles of an object lie at places of a
second store too holds no more of them than the second (`count_le`), and
fewer where the second has one more place (`count_lt`). The proofs of what a
member's step leaves outside the member (`OutsideHandles.lean`) compare the
stores before and after a step by these.
-/

namespace Kernel.HandleLeaves

open HandleCount

mutual
theorem leaf {o : ObjId} : ∀ v : Owned, o ∈ v.handles → ∃ path, v.at? path = some (.handle o)
  | .handle q, h => by
    have eq : o = q := by simpa [Owned.handles] using h
    exact ⟨[], by rw [eq]; rfl⟩
  | .agg _ _ ps, h => by
    obtain ⟨i, w, part, path, found⟩ := partLeaf ps (by simpa [Owned.handles] using h)
    exact ⟨i :: path, by simp only [Owned.at?, part]; exact found⟩
  | .keyed s, h => by
    obtain ⟨i, w, part, path, found⟩ := cellLeaf s (by simpa [Owned.handles] using h)
    exact ⟨i :: path, by simp only [Owned.at?, part]; exact found⟩
  | .int .., h => by simp [Owned.handles] at h
  | .float .., h => by simp [Owned.handles] at h
  | .unit, h => by simp [Owned.handles] at h

theorem partLeaf {o : ObjId} : ∀ ps : Parts, o ∈ ps.handles →
    ∃ i w, ps.get? i = some (some w) ∧ ∃ path, w.at? path = some (.handle o)
  | .nil, h => by simp [Parts.handles] at h
  | .vacant r, h => by
    obtain ⟨i, w, part, rest⟩ := partLeaf r (by simpa [Parts.handles] using h)
    exact ⟨i + 1, w, by simpa [Parts.get?] using part, rest⟩
  | .full v r, h => by
    simp only [Parts.handles, List.mem_append] at h
    rcases h with here | later
    · exact ⟨0, v, by simp [Parts.get?], leaf v here⟩
    · obtain ⟨i, w, part, rest⟩ := partLeaf r later
      exact ⟨i + 1, w, by simpa [Parts.get?] using part, rest⟩

theorem cellLeaf {o : ObjId} : ∀ s : Sparse, o ∈ s.handles →
    ∃ i w, s.get i = some w ∧ ∃ path, w.at? path = some (.handle o)
  | .nil, h => by simp [Sparse.handles] at h
  | .cell k ps r, h => by
    simp only [Sparse.handles, List.mem_append] at h
    rcases h with here | later
    · obtain ⟨i, w, part, path, found⟩ := partLeaf ps here
      refine ⟨k, .agg false 1 ps, ?_, i :: path, by simp only [Owned.at?, part]; exact found⟩
      cases ps with
      | nil => simp [Parts.handles] at here
      | vacant | full => simp [Sparse.get, Sparse.find?, Sparse.unpack]
    · obtain ⟨i, w, part, rest⟩ := cellLeaf r later
      refine ⟨i + (k + 1), w, ?_, rest⟩
      have n1 : ¬ (i + (k + 1) < k) := by omega
      have n2 : i + (k + 1) ≠ k := by omega
      simpa only [Sparse.get, Sparse.find?, n1, n2, ↓reduceIte, Nat.add_sub_cancel] using part
end

/-- The place is a handle of the object. -/
def Leaf (s : Store) (o : ObjId) (p : Place) : Prop := s.get? p = some (.owned (.handle o))

variable {s t : Store} {o q : ObjId} {p r : Place}

/-- A place that holds a value with the handle has the handle below it. -/
theorem below {v : Owned} (get : s.get? p = some (.owned v)) (has : o ∈ v.handles) :
    ∃ r, p.covers r = true ∧ Leaf s o r := by
  obtain ⟨path, found⟩ := leaf v has
  obtain ⟨w, root, sub'⟩ := rel_get?_owned (s := s) (r := p.root) (path := p.path) get
  refine ⟨⟨p.root, p.path ++ path⟩, ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩, ?_⟩
  exact rel_get?_of_root root (by rw [rel_at?_append, sub']; exact found)

theorem root_of_mem {r : Root} {h : Held} (unique : Unique s) (mem : (r, h) ∈ s.roots) :
    s.root? r = some h := by
  unfold Store.root?
  cases found : s.roots.find? (·.1 == r) with
  | none =>
    have := List.find?_eq_none.mp found _ mem
    simp at this
  | some e =>
    have key : e.1 = r := by simpa using List.find?_some found
    have there := List.mem_of_find?_eq_some found
    have eq : e = (r, h) := by
      have all : ∀ xs : List (Root × Held), (xs.map Prod.fst).Nodup → e ∈ xs → (r, h) ∈ xs →
          e = (r, h) := by
        intro xs
        induction xs with
        | nil => intro _ no; cases no
        | cons x xs ih =>
          intro nodup a b
          simp only [List.map_cons, List.nodup_cons] at nodup
          rcases List.mem_cons.mp a with rfl | a' <;> rcases List.mem_cons.mp b with b' | b'
          · exact b'.symm
          · exact (nodup.1 (List.mem_map.mpr ⟨_, b', key.symm⟩)).elim
          · subst b'
            exact (nodup.1 (List.mem_map.mpr ⟨_, a', key⟩)).elim
          · exact ih nodup.2 a' b'
      exact all _ unique there mem
    rw [eq]
    rfl

theorem stored (has : o ∈ storeHandles s) (unique : Unique s) : ∃ p, Leaf s o p := by
  obtain ⟨⟨r, h⟩, mem, inside⟩ := List.mem_flatMap.mp has
  have look := root_of_mem unique mem
  cases h with
  | owned v =>
    obtain ⟨p, _, found⟩ := below (s := s) (p := ⟨r, []⟩) (by rw [Store.get?_root]; exact look) inside
    exact ⟨p, found⟩
  | ref | range => simp [Held.handleList] at inside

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

/-- Taking a handle out of its place succeeds and leaves every other place
that is a handle. -/
theorem Leaf.take (h : Leaf s o p) (unique : Unique s) :
    ∃ t, s.put p none = some t ∧ Unique t ∧
      (storeHandles t).count o + 1 = (storeHandles s).count o ∧
      ∀ q r, r ≠ p → (Leaf t q r ↔ Leaf s q r) := by
  obtain ⟨t, put⟩ : ∃ t, s.put p none = some t := by
    obtain ⟨pr, path⟩ := p
    rcases rel_nil_or_snoc path with rfl | ⟨l, i, rfl⟩
    · exact ⟨_, Store.put_root _ _ _⟩
    · obtain ⟨v, root, sub'⟩ := rel_get?_owned h
      rw [rel_at?_append] at sub'
      obtain ⟨c, parent, part⟩ := Option.bind_eq_some_iff.mp sub'
      have takes : (c.setAt [i] none).isSome = true := by
        cases c with
        | agg a b ps =>
          apply StateProof.setAt_lt
          cases slot : ps.get? i with
          | none => simp [Owned.at?, slot] at part
          | some x => exact rel_parts_get?_lt _ _ _ slot
        | keyed e => simp [Owned.setAt, Sparse.set?, Sparse.pack]
        | _ => simp [Owned.at?] at part
      obtain ⟨w, set⟩ := Option.isSome_iff_exists.mp
        ((StateProof.setAt_isSome l v i none).2 ⟨c, parent, takes⟩)
      refine ⟨s.setRoot pr (some (.owned w)), ?_⟩
      cases l <;> simp only [List.cons_append, List.nil_append] at set root ⊢ <;>
        simp [Store.put, root, set]
  have uniq : Unique t := by
    obtain ⟨_, eq, _⟩ := put_root_value put
    rw [eq]
    exact unique_set unique _ _
  refine ⟨t, put, uniq, ?_, ?_⟩
  · have := put_count unique put o
    rw [h] at this
    simpa [heldCount, Held.handleList, Owned.handles] using this
  · intro q r ne
    by_cases over : p.overlaps r = true
    · simp only [Place.overlaps, Bool.or_eq_true] at over
      constructor
      · intro leafT
        rcases over with down | up
        · obtain ⟨root, d, path⟩ := ov_covers_iff.mp down
          have gone := StorePut.get?_append t p d
          rw [StateProof.get?_put_self put] at gone
          have same : (⟨p.root, p.path ++ d⟩ : Place) = r := by
            obtain ⟨rr, rp⟩ := r
            dsimp only at root path
            rw [root, path]
          rw [same, leafT] at gone
          cases d <;> cases gone
        · exact (ne (above put leafT up)).elim
      · intro leafS
        rcases over with down | up
        · exact (ne (h.bottom leafS down)).elim
        · exact (ne (Leaf.bottom leafS h up).symm).elim
    · have apart : p.overlaps r = false := by simpa using over
      unfold Leaf
      rw [StateProof.get?_put_apart put apart]

/-- A store whose handles of an object all lie at places of another store
holds no more of them. -/
theorem count_le (us : Unique s) (ut : Unique t) (keep : ∀ p, Leaf s o p → Leaf t o p) :
    (storeHandles s).count o ≤ (storeHandles t).count o := by
  generalize size : (storeHandles s).count o = n
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    have has : o ∈ storeHandles s := List.count_pos_iff.mp (by omega)
    obtain ⟨p, leaf⟩ := stored has us
    obtain ⟨a, put, ua, ca, sa⟩ := leaf.take us
    obtain ⟨b, _, ub, cb, sb⟩ := (keep p leaf).take ut
    have := ih ua ub (fun q hq => by
      by_cases eq : q = p
      · subst q
        rw [Leaf, StateProof.get?_put_self put] at hq
        cases hq
      · exact (sb o q eq).mpr (keep q ((sa o q eq).mp hq))) (by omega)
    omega

theorem count_lt (us : Unique s) (ut : Unique t) (keep : ∀ p, Leaf s o p → Leaf t o p)
    {p : Place} (more : Leaf t o p) (fresh : ¬ Leaf s o p) :
    (storeHandles s).count o < (storeHandles t).count o := by
  obtain ⟨b, _, ub, cb, sb⟩ := more.take ut
  have := count_le us ub (fun q hq => (sb o q (fun eq => fresh (eq ▸ hq))).mpr (keep q hq))
  omega

end Kernel.HandleLeaves
