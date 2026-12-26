import Whitefoot.DescribeStatements
import Whitefoot.StateProof.Header.Places

/-!
# Two contents alike but at some paths (part L8, #2010)

`ownedAlike` compares two contents at the paths they list. Here that is the
comparison at every path (`ownedAlike_iff`), in which a write is followed: one of
the same value at the same path of both keeps two contents alike
(`alike_both`), and one in the second alone does where the paths admitted cover
it (`alike_second`). `versionsFollow` asks this of the version of each
reference parameter's referent.
-/

namespace Kernel
namespace StateProof
namespace AlikeProof

open HeaderPlaces (setAt_nil)

variable {free : Path → Bool}

theorem freeAt_iff {q : Path} : freeAt free q = true ↔ ∃ p, p <+: q ∧ free p = true := by
  simp only [freeAt, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨n, _, h⟩
    exact ⟨q.take n, List.take_prefix n q, h⟩
  · rintro ⟨p, ⟨r, rfl⟩, h⟩
    exact ⟨p.length, by simp only [List.length_append]; omega, by rw [List.take_left]; exact h⟩

/-! ## The listed paths -/

theorem nil_listed (w : Owned) : [] ∈ w.nodePaths := by cases w <;> simp [Owned.nodePaths]

/-- A path of a part is a path of the parts, under the part's index. -/
theorem parts_listed {w : Owned} {l : Path} (mem : l ∈ w.nodePaths) :
    ∀ (ps : Parts) (k i : Nat), ps.get? i = some (some w) → (k + i) :: l ∈ Parts.nodePaths k ps
  | .nil, _, _, h => by simp [Parts.get?] at h
  | .vacant _, _, 0, h => by simp [Parts.get?] at h
  | .vacant r, k, i + 1, h => by
    have rest := parts_listed mem r (k + 1) i h
    rw [show k + 1 + i = k + (i + 1) by omega] at rest
    simpa only [Parts.nodePaths] using rest
  | .full v r, k, 0, h => by
    have same : v = w := by simpa [Parts.get?] using h
    subst same
    simp only [Parts.nodePaths]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨l, mem, rfl⟩)
  | .full v r, k, i + 1, h => by
    have rest := parts_listed mem r (k + 1) i h
    rw [show k + 1 + i = k + (i + 1) by omega] at rest
    simp only [Parts.nodePaths]
    exact List.mem_append_right _ rest

/-- A cell of a map is listed under its index, and so is each path of its
payload. -/
theorem cell_listed {ps : Parts} {l : Path} (mem : l = [] ∨ l ∈ Parts.nodePaths 0 ps) :
    ∀ (s : Sparse) (k i : Nat), s.find? i = some ps → (k + i) :: l ∈ Sparse.nodePaths k s
  | .nil _, _, _, h => by simp [Sparse.find?] at h
  | .cell gap qs r, k, i, h => by
    simp only [Sparse.find?] at h
    simp only [Sparse.nodePaths]
    split at h
    · cases h
    · rename_i ge
      split at h
      · rename_i eq
        obtain rfl := Option.some.inj h
        subst eq
        refine List.mem_append_left _ ?_
        rcases mem with rfl | mem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, mem, rfl⟩))
      · rename_i ne
        have rest := cell_listed mem r (k + gap + 1) (i - (gap + 1)) h
        rw [show k + gap + 1 + (i - (gap + 1)) = k + i by omega] at rest
        exact List.mem_append_right _ rest

/-- What an index with no cell holds has one part at most. -/
theorem absent_listed {k : EntryDefault} {n : Nat} {q : Path} (h : q ∈ (Sparse.absent k n).nodePaths) :
    q = [] ∨ q = [0] := by
  revert h
  cases k with
  | map b => cases b <;> simp +contextual [Sparse.absent, Owned.nodePaths, Parts.nodePaths]
  | filled w => cases w <;> simp +contextual [Sparse.absent, EntryFill.parts, Owned.nodePaths, Parts.nodePaths]

/-- Where an index is listed of a map, so is the first part under it. -/
theorem first_listed : ∀ (s : Sparse) (k i : Nat), [i] ∈ Sparse.nodePaths k s → [i, 0] ∈ Sparse.nodePaths k s
  | .nil _, _, _, h => by simp [Sparse.nodePaths] at h
  | .cell gap ps r, k, i, h => by
    simp only [Sparse.nodePaths] at h ⊢
    rcases List.mem_append.1 h with here | later
    · refine List.mem_append_left _ ?_
      have eq : i = k + gap := by
        rcases List.mem_cons.1 here with e | here
        · exact (List.cons.inj e).1
        rcases List.mem_cons.1 here with e | here
        · exact (List.cons.inj e).1
        · obtain ⟨_, _, e⟩ := List.mem_map.1 here
          exact (List.cons.inj e).1.symm
      rw [eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_append_right _ (first_listed r _ i later)

/-- A path listed of a part is listed of the whole under the part's index, but for
an index of a map with no cell. -/
theorem part_listed {w a : Owned} {i : Nat} {q : Path} (h : w.at? [i] = some a) (mem : q ∈ a.nodePaths) :
    i :: q ∈ w.nodePaths ∨ (∃ s, w = .keyed s) ∧ (q = [] ∨ q = [0]) := by
  cases w with
  | agg heap tag ps =>
    rw [Owned.at?] at h
    split at h
    · rename_i v hv
      obtain rfl : v = a := by simpa [Owned.at?] using h
      have rest := parts_listed mem ps 0 i hv
      rw [Nat.zero_add] at rest
      simp only [Owned.nodePaths]
      exact .inl (List.mem_cons_of_mem _ rest)
    · cases h
  | keyed s =>
    rw [Owned.at?] at h
    split at h
    · rename_i v hv
      obtain rfl : v = a := by simpa [Owned.at?] using h
      unfold Sparse.get at hv
      cases found : s.find? i with
      | none =>
        rw [found] at hv
        obtain rfl := Option.some.inj hv
        exact .inr ⟨⟨s, rfl⟩, absent_listed mem⟩
      | some ps =>
        rw [found] at hv
        by_cases empty : ps = .nil
        · subst empty
          cases hv
        rw [Sparse.unpack_present empty] at hv
        obtain rfl := Option.some.inj hv
        have inside : q = [] ∨ q ∈ Parts.nodePaths 0 ps := by
          rcases Sparse.present_cases s.numbers ps with eq | ⟨eq, _⟩
          · rw [eq] at mem
            simpa only [Owned.nodePaths, List.mem_cons] using mem
          · rw [eq] at mem
            simp only [Owned.nodePaths, Parts.nodePaths, List.mem_singleton] at mem
            exact .inl mem
        have listed := cell_listed inside s 0 i found
        rw [Nat.zero_add] at listed
        simp only [Owned.nodePaths]
        exact .inl (List.mem_cons_of_mem _ listed)
    · cases h
  | _ => simp [Owned.at?] at h

/-- Where an index is listed of one of two contents with one node, so is each path
of the part either has there. -/
theorem below_listed {x y a : Owned} {i : Nat} {q : Path} (node : x.node = y.node)
    (listed : [i] ∈ x.nodePaths ++ y.nodePaths) (h : x.at? [i] = some a) (mem : q ∈ a.nodePaths) :
    i :: q ∈ x.nodePaths ++ y.nodePaths := by
  rcases part_listed h mem with inside | ⟨⟨s, rfl⟩, rfl | rfl⟩
  · exact List.mem_append_left _ inside
  · exact listed
  · have first : ∀ t : Sparse, [i] ∈ (Owned.keyed t).nodePaths → [i, 0] ∈ (Owned.keyed t).nodePaths := by
      intro t here
      simp only [Owned.nodePaths] at here ⊢
      rcases List.mem_cons.1 here with e | here
      · cases e
      · exact List.mem_cons_of_mem _ (first_listed t 0 i here)
    rcases List.mem_append.1 listed with here | here
    · exact List.mem_append_left _ (first s here)
    · cases y with
      | keyed t => exact List.mem_append_right _ (first t here)
      | _ => simp [Owned.node] at node

/-- A part that is not listed is none, but for an index of a map with no cell,
which holds the map's default. -/
theorem unlisted (w : Owned) (i : Nat) (h : [i] ∉ w.nodePaths) :
    w.at? [i] = match w with
      | .keyed s => some (Sparse.absent s.numbers i)
      | _ => none := by
  cases w with
  | agg heap tag ps =>
    simp only [Owned.at?]
    split
    · rename_i v hv
      have listed := parts_listed (nil_listed v) ps 0 i hv
      rw [Nat.zero_add] at listed
      simp only [Owned.nodePaths] at h
      exact absurd (List.mem_cons_of_mem _ listed) h
    · rfl
  | keyed s =>
    cases found : s.find? i with
    | none => simp [Owned.at?, Sparse.get, found, Sparse.unpack]
    | some ps =>
      have listed := cell_listed (.inl rfl) s 0 i found
      rw [Nat.zero_add] at listed
      simp only [Owned.nodePaths] at h
      exact absurd (List.mem_cons_of_mem _ listed) h
  | _ => simp [Owned.at?]

/-- Two values with one node hold alike at an index neither lists. -/
theorem unlisted_same {a b : Owned} {i : Nat} (node : a.node = b.node) (ha : [i] ∉ a.nodePaths)
    (hb : [i] ∉ b.nodePaths) : a.at? [i] = b.at? [i] := by
  rw [unlisted a i ha, unlisted b i hb]
  cases a <;> cases b <;> simp_all [Owned.node]

/-! ## The comparison at every path -/

/-- Two contents hold alike at the path `q`, or `free` admits it or one above
it. -/
abbrev At (free : Path → Bool) (x y : Owned) (q : Path) : Prop :=
  (∃ p, p <+: q ∧ free p = true) ∨ (x.at? q).map Owned.node = (y.at? q).map Owned.node

/-- Two contents that hold alike at the paths they list do at every path. -/
theorem listed_alike : ∀ (q : Path) (g : Path → Bool) (x y : Owned),
    (∀ r ∈ x.nodePaths ++ y.nodePaths, At g x y r) → At g x y q
  | [], _, x, _, h => h [] (List.mem_append_left _ (nil_listed x))
  | i :: q, g, x, y, h => by
    by_cases whole : g [] = true
    · exact .inl ⟨[], List.nil_prefix, whole⟩
    have node : x.node = y.node := by
      rcases h [] (List.mem_append_left _ (nil_listed x)) with ⟨p, above, f⟩ | same
      · obtain rfl := List.prefix_nil.1 above
        exact absurd f whole
      · simpa [Owned.at?] using same
    have cut : ∀ w : Owned, w.at? (i :: q) = (w.at? [i]).bind fun v => v.at? q := fun w => rel_at?_append w [i] q
    by_cases mem : [i] ∈ x.nodePaths ++ y.nodePaths
    · rcases h [i] mem with ⟨p, above, f⟩ | here
      · exact .inl ⟨p, above.trans (List.prefix_append [i] q), f⟩
      cases hx : x.at? [i] with
      | none =>
        cases hy : y.at? [i] with
        | none => exact .inr (by rw [cut, cut, hx, hy])
        | some b => simp [hx, hy] at here
      | some a =>
        cases hy : y.at? [i] with
        | none => simp [hx, hy] at here
        | some b =>
          have other : [i] ∈ y.nodePaths ++ x.nodePaths := List.mem_append.2 (List.mem_append.1 mem).symm
          have inner := listed_alike q (fun p => g (i :: p)) a b fun r hr => by
            have listed : i :: r ∈ x.nodePaths ++ y.nodePaths := by
              rcases List.mem_append.1 hr with hr | hr
              · exact below_listed node mem hx hr
              · exact List.mem_append.2 (List.mem_append.1 (below_listed node.symm other hy hr)).symm
            rcases h (i :: r) listed with ⟨p, above, f⟩ | same
            · cases p with
              | nil => exact absurd f whole
              | cons j p =>
                obtain ⟨rfl, above⟩ := List.cons_prefix_cons.1 above
                exact .inl ⟨p, above, f⟩
            · refine .inr ?_
              rw [show x.at? (i :: r) = (x.at? [i]).bind fun v => v.at? r from rel_at?_append x [i] r,
                show y.at? (i :: r) = (y.at? [i]).bind fun v => v.at? r from rel_at?_append y [i] r, hx, hy] at same
              exact same
          rcases inner with ⟨p, above, f⟩ | same
          · exact .inl ⟨i :: p, List.cons_prefix_cons.2 ⟨rfl, above⟩, f⟩
          · refine .inr ?_
            rw [cut, cut, hx, hy]
            exact same
    · have apart := unlisted_same node (fun inside => mem (List.mem_append_left _ inside))
        fun inside => mem (List.mem_append_right _ inside)
      exact .inr (by rw [cut, cut, apart])

theorem ownedAlike_iff {x y : Owned} : ownedAlike free x y = true ↔ ∀ q, At free x y q := by
  constructor
  · intro h q
    refine listed_alike q free x y fun r mem => ?_
    rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.1 h r mem) with f | same
    · exact .inl (freeAt_iff.1 f)
    · exact .inr (of_decide_eq_true same)
  · intro h
    refine List.all_eq_true.2 fun q _ => ?_
    rcases h q with f | same
    · exact (Bool.or_eq_true _ _).mpr (.inl (freeAt_iff.2 f))
    · exact (Bool.or_eq_true _ _).mpr (.inr (decide_eq_true same))

theorem ownedAlike_refl (x : Owned) : ownedAlike free x x = true := ownedAlike_iff.2 fun _ => .inr rfl

/-! ## A write into one or both -/

/-- A put of a part leaves the node of the value it is put into. -/
theorem setAt_node {a b : Owned} {i : Nat} {rest : Path} {y : Option Owned} (h : a.setAt (i :: rest) y = some b) :
    b.node = a.node := by
  cases a
  case agg heap tag ps =>
    obtain ⟨qs, rfl, len⟩ := setAt_agg h
    simp only [Owned.node, len]
  case keyed s =>
    rcases setAt_tag h with ⟨t, ht, _⟩ | ⟨m, n, eq, rfl⟩
    · simp [Owned.tag?] at ht
    · obtain rfl : s = m := by cases eq; rfl
      simp only [Owned.node, setAt_numbers h]
  all_goals simp [Owned.setAt] at h

/-- Above the part it sets, a put leaves each node. -/
theorem setAt_node_above {a b : Owned} {q r : Path} {y : Option Owned} (h : a.setAt q y = some b) (above : r <+: q)
    (ne : r ≠ q) : (b.at? r).map Owned.node = (a.at? r).map Owned.node := by
  obtain ⟨t, rfl⟩ := above
  cases t with
  | nil => exact absurd (List.append_nil r).symm ne
  | cons i t =>
    obtain ⟨c, d, hc, hd, hs⟩ := setAt_above r i t a b y h
    rw [hc, hd, Option.map_some, Option.map_some, setAt_node hs]

/-- Neither at nor below the part it sets, a put leaves each node. -/
theorem setAt_node_beside {a b : Owned} {q r : Path} {y : Option Owned} (h : a.setAt q y = some b)
    (beside : ¬ q <+: r) : (b.at? r).map Owned.node = (a.at? r).map Owned.node := by
  by_cases above : r <+: q
  · exact setAt_node_above h above fun e => beside (by subst e; exact List.prefix_refl _)
  · cases q with
    | nil => exact absurd List.nil_prefix beside
    | cons i q => rw [(setAt_reads q i a b y h).2 r beside above]

/-- One value put at one path of both contents keeps them alike. -/
theorem alike_both {x y x' y' : Owned} {q : Path} {w : Option Owned} (h : ownedAlike free x y = true)
    (hx : x.setAt q w = some x') (hy : y.setAt q w = some y') : ownedAlike free x' y' = true := by
  refine ownedAlike_iff.2 fun r => ?_
  by_cases below : q <+: r
  · refine .inr ?_
    obtain ⟨t, rfl⟩ := below
    cases q with
    | nil =>
      rw [setAt_nil] at hx
      cases hx
    | cons i q =>
      rw [rel_at?_append, rel_at?_append, (setAt_reads q i x x' w hx).1, (setAt_reads q i y y' w hy).1]
  · rcases ownedAlike_iff.1 h r with f | same
    · exact .inl f
    · exact .inr (by rw [setAt_node_beside hx below, setAt_node_beside hy below]; exact same)

/-- A value put into the second content at or below a path `free` admits keeps
the two alike. -/
theorem alike_second {x y y' : Owned} {p q : Path} {w : Option Owned} (h : ownedAlike free x y = true)
    (hy : y.setAt q w = some y') (above : p <+: q) (admitted : free p = true) : ownedAlike free x y' = true := by
  refine ownedAlike_iff.2 fun r => ?_
  by_cases below : q <+: r
  · exact .inl ⟨p, above.trans below, admitted⟩
  · rcases ownedAlike_iff.1 h r with f | same
    · exact .inl f
    · exact .inr (by rw [setAt_node_beside hy below]; exact same)

/-- More admitted paths keep two contents alike. -/
theorem alike_mono {free' : Path → Bool} (more : ∀ p, free p = true → free' p = true) {x y : Owned}
    (h : ownedAlike free x y = true) : ownedAlike free' x y = true := by
  refine ownedAlike_iff.2 fun r => ?_
  rcases ownedAlike_iff.1 h r with ⟨p, above, f⟩ | same
  · exact .inl ⟨p, above, more p f⟩
  · exact .inr same

end AlikeProof
end StateProof
end Kernel
