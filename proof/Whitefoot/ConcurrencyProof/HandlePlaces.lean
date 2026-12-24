import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.ConcurrencyProof.MemberHandles
import Whitefoot.ConcurrencyProof.StorePut
import Whitefoot.OwnProofs.HandleCount

/-! # The places that hold a store's handles (#1964)

Every handle a store holds stands at a place (`storeAt`), and no place that
holds a handle stands under another. So where each place at which one store
holds a handle of an object holds one in one of two other stores, the two hold
at least as many together (`count_le`). `HandleRoom.lean` compares the store
before a step with the store after it and the store after another step.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel.HandlePlaces

open HandleCount

variable {o : ObjId}

/-! ## Where a value holds its handles -/

mutual
theorem ownedAt : ∀ v : Owned, o ∈ v.handles → ∃ l, v.at? l = some (.handle o)
  | .handle x, h => ⟨[], by
      have e : o = x := by simpa [Owned.handles] using h
      rw [e]
      rfl⟩
  | .agg _ _ ps, h => by
    obtain ⟨i, w, l, part, there⟩ := partsAt ps h
    refine ⟨i :: l, ?_⟩
    simp only [Owned.at?, part]
    exact there
  | .keyed s, h => by
    obtain ⟨i, w, l, part, there⟩ := sparseAt s h
    refine ⟨i :: l, ?_⟩
    simp only [Owned.at?, part]
    exact there
  | .int .., h => by simp [Owned.handles] at h
  | .float .., h => by simp [Owned.handles] at h
  | .unit, h => by simp [Owned.handles] at h

theorem partsAt : ∀ ps : Parts, o ∈ ps.handles →
    ∃ i w l, ps.get? i = some (some w) ∧ w.at? l = some (.handle o)
  | .nil, h => by simp [Parts.handles] at h
  | .vacant r, h => by
    obtain ⟨i, w, l, part, there⟩ := partsAt r h
    exact ⟨i + 1, w, l, part, there⟩
  | .full v r, h => by
    rcases List.mem_append.mp (show o ∈ v.handles ++ r.handles from h) with h | h
    · obtain ⟨l, there⟩ := ownedAt v h
      exact ⟨0, v, l, rfl, there⟩
    · obtain ⟨i, w, l, part, there⟩ := partsAt r h
      exact ⟨i + 1, w, l, part, there⟩

theorem sparseAt : ∀ s : Sparse, o ∈ s.handles →
    ∃ i w l, s.get i = some w ∧ w.at? l = some (.handle o)
  | .nil, h => by simp [Sparse.handles] at h
  | .cell k ps tail, h => by
    rcases List.mem_append.mp (show o ∈ ps.handles ++ tail.handles from h) with h | h
    · obtain ⟨i, w, l, part, there⟩ := partsAt ps h
      refine ⟨k, .agg false 1 ps, i :: l, ?_, ?_⟩
      · cases ps with
        | nil => simp [Parts.get?] at part
        | _ => simp [Sparse.get, Sparse.find?, Sparse.unpack]
      · simp only [Owned.at?, part]
        exact there
    · obtain ⟨i, w, l, part, there⟩ := sparseAt tail h
      refine ⟨i + (k + 1), w, l, ?_, there⟩
      have below : ¬ (i + (k + 1) < k) := by omega
      have other : i + (k + 1) ≠ k := by omega
      unfold Sparse.get at part ⊢
      rw [← part]
      simp only [Sparse.find?, below, other, ↓reduceIte, Nat.add_sub_cancel]
end

theorem lookup {r : Root} {w : Held} : ∀ {L : List (Root × Held)}, (L.map Prod.fst).Nodup → (r, w) ∈ L →
    (L.find? (·.1 == r)).map (·.2) = some w
  | [], _, h => by cases h
  | (r', w') :: L, nd, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with e | h
    · cases e
      simp
    · have ne : r' ≠ r := fun e => nd.1 (List.mem_map.mpr ⟨(r, w), h, e.symm⟩)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact lookup nd.2 h

/-- The held value of a handle of `o`. -/
abbrev handleOf (o : ObjId) : Option Held := some (.owned (.handle o))

/-- A handle a store holds stands at a place. -/
theorem storeAt {s : Store} (unique : Unique s) (has : o ∈ storeHandles s) : ∃ q, s.get? q = handleOf o := by
  obtain ⟨⟨r, w⟩, mem, has⟩ := List.mem_flatMap.mp has
  have root : s.root? r = some w := lookup unique mem
  cases w with
  | owned v =>
    obtain ⟨l, there⟩ := ownedAt v has
    refine ⟨⟨r, l⟩, ?_⟩
    rw [PlaceFrame.get?_root_owned root, there]
    rfl
  | ref => simp [Held.handleList] at has
  | range => simp [Held.handleList] at has

/-- A place that holds a handle shows that the store holds one. -/
theorem count_pos {s : Store} {q : Place} {h : Held} (get : s.get? q = some h) (has : o ∈ h.handleList) :
    0 < (storeHandles s).count o := by
  obtain ⟨w, mem, there⟩ := Store.handleAtRoot get has
  exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨(q.root, w), mem, there⟩)

/-! ## A handle taken from its place -/

/-- A place that holds a value can be left with none. -/
theorem emptied {s : Store} {q : Place} {v : Owned} (get : s.get? q = some (.owned v)) :
    ∃ t, s.put q none = some t := by
  obtain ⟨r, path⟩ := q
  obtain ⟨w, root, there⟩ := rel_get?_owned get
  rcases rel_nil_or_snoc path with e | ⟨l, i, e⟩
  · subst path
    exact ⟨_, Store.put_root _ _ _⟩
  · subst path
    rw [rel_at?_append] at there
    cases parent : w.at? l with
    | none =>
      rw [parent] at there
      cases there
    | some u =>
      rw [parent] at there
      have there : u.at? [i] = some v := there
      have takes : (u.setAt [i] none).isSome = true := by
        cases u with
        | agg h tag ps =>
          refine StateProof.setAt_lt (c := .agg h tag ps) ?_ none
          cases part : ps.get? i with
          | none => simp [Owned.at?, part] at there
          | some x => exact rel_parts_get?_lt ps i x part
        | keyed entries => rfl
        | _ => cases there
      obtain ⟨w', set⟩ := Option.isSome_iff_exists.mp
        ((StateProof.setAt_isSome l w i none).2 ⟨u, parent, takes⟩)
      refine ⟨s.setRoot r (some (.owned w')), ?_⟩
      cases l <;> simp only [List.cons_append, List.nil_append] at set ⊢ <;> simp [Store.put, root, set]

theorem same_handle {s t : Store} {q : Place} (h : (s.get? q).map Held.shape = (t.get? q).map Held.shape)
    (get : s.get? q = handleOf o) : t.get? q = handleOf o := by
  rw [get] at h
  cases there : t.get? q with
  | none =>
    rw [there] at h
    cases h
  | some x =>
    rw [there] at h
    have e : (Held.owned (.handle o)).shape = x.shape := Option.some.inj h
    exact congrArg some (PlaceFrame.held_of_shape e (by simp) (by simp)).symm

/-- Under a place left with no value nothing stands. -/
theorem nothing_below {s t : Store} {q q' : Place} (put : s.put q none = some t) (cv : q.covers q' = true) :
    t.get? q' = none := by
  obtain ⟨root, ⟨d, path⟩⟩ := ov_covers_iff.mp cv
  have at_ : t.get? ⟨q.root, q.path ++ d⟩ = StorePut.descend (t.get? q) d := StorePut.get?_append t q d
  rw [StateProof.get?_put_self put] at at_
  have eq : q' = ⟨q.root, q.path ++ d⟩ := by
    obtain ⟨r', l'⟩ := q'
    cases root
    cases path
    rfl
  rw [eq, at_]
  cases d <;> rfl

/-- Leaving a place that holds a handle with no value takes that handle from
the store and leaves every other place that holds one as it was. -/
theorem taken {s : Store} {q : Place} (unique : Unique s) (get : s.get? q = handleOf o) :
    ∃ t, Unique t ∧ (storeHandles t).count o + 1 = (storeHandles s).count o ∧
      ∀ q', t.get? q' = handleOf o ↔ s.get? q' = handleOf o ∧ q.covers q' = false := by
  obtain ⟨t, put⟩ := emptied get
  refine ⟨t, ?_, ?_, fun q' => ⟨fun h => ?_, fun ⟨h, away⟩ => ?_⟩⟩
  · obtain ⟨v, eq, _⟩ := put_root_value put
    rw [eq]
    exact unique_set unique _ _
  · have count := put_count unique put o
    rw [get] at count
    have one : heldCount o (handleOf o) = 1 := by simp [heldCount, Held.handleList, Owned.handles]
    rw [one] at count
    exact count
  · have away : q.covers q' = false := by
      cases cv : q.covers q' with
      | false => rfl
      | true =>
        rw [nothing_below put cv] at h
        cases h
    exact ⟨same_handle (congrArg Prod.snd (PlaceFrame.put_observe put away)).symm h, away⟩
  · exact same_handle (congrArg Prod.snd (PlaceFrame.put_observe put away)) h

/-- Where each place at which `a` holds a handle of `o` holds one in `b` or in
`d`, the two hold at least as many as `a`. -/
theorem count_le : ∀ (k : Nat) {a b d : Store}, Unique a → Unique b → Unique d →
    (storeHandles a).count o ≤ k →
    (∀ q, a.get? q = handleOf o → b.get? q = handleOf o ∨ d.get? q = handleOf o) →
    (storeHandles a).count o ≤ (storeHandles b).count o + (storeHandles d).count o
  | 0, _, _, _, _, _, _, le, _ => by omega
  | k + 1, a, b, d, ua, ub, ud, le, places => by
    by_cases some_ : 0 < (storeHandles a).count o
    · obtain ⟨q, get⟩ := storeAt ua (List.count_pos_iff.mp some_)
      obtain ⟨a', ua', fewer, stay⟩ := taken ua get
      rcases places q get with there | there
      · obtain ⟨b', ub', fewer', stay'⟩ := taken ub there
        have := count_le k ua' ub' ud (by omega) fun q' h => by
          obtain ⟨h, away⟩ := (stay q').mp h
          exact (places q' h).imp (fun h => (stay' q').mpr ⟨h, away⟩) id
        omega
      · obtain ⟨d', ud', fewer', stay'⟩ := taken ud there
        have := count_le k ua' ub ud' (by omega) fun q' h => by
          obtain ⟨h, away⟩ := (stay q').mp h
          exact (places q' h).imp id (fun h => (stay' q').mpr ⟨h, away⟩)
        omega
    · omega

end Kernel.HandlePlaces
