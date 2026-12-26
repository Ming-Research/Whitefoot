import Whitefoot.RowActsStatements
import Whitefoot.StateProof.Writes.Observations

/-!
# A row that consumes keeps the complete values (part L8)

`ExpressionsTake` asks that the complete values the row can read, where it
comes to a walk, are in the arrival's store (`KeepsComplete`). A row that
consumes before its acts do has a store that lacks a value the acts still
have. `KeepsComplete.of_consume` proves that such a store meets it: a place
above what was consumed holds a value with a hole, which is not complete.
-/

namespace Kernel
namespace DescribeProof

/-! ## A value with a hole is not complete -/

theorem parts_incomplete : ∀ (ps : Parts) (i : Nat) (x : Option Owned) (ys : Parts),
    ps.set? i x = some ys → (∀ v, x = some v → v.complete = false) → ys.complete = false
  | .nil, _, _, _, h, _ => by simp [Parts.set?] at h
  | .vacant _, 0, none, _, h, _ | .full _ _, 0, none, _, h, _ => by
    simp only [Parts.set?, Option.some.injEq] at h
    subst h
    rfl
  | .vacant _, 0, some v, _, h, hole | .full _ _, 0, some v, _, h, hole => by
    simp only [Parts.set?, Option.some.injEq] at h
    subst h
    simp [Parts.complete, hole v rfl]
  | .vacant r, i + 1, x, ys, h, _ => by
    rw [Parts.set?] at h
    obtain ⟨zs, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | .full v r, i + 1, x, ys, h, hole => by
    rw [Parts.set?] at h
    obtain ⟨zs, set, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Parts.complete, parts_incomplete r i x zs set hole]

theorem entries_incomplete (qs : Parts) (hole : (qs.length != 0 && qs.complete) = false) :
    ∀ (s : Sparse) (i : Nat), (s.put i (some qs)).complete = false
  | .nil _, i => by
    simp only [Sparse.put, Sparse.complete, hole, Bool.false_and]
  | .cell k ps tail, i => by
    unfold Sparse.put
    split
    · simp only [Sparse.complete, hole, Bool.false_and]
    · split
      · simp only [Sparse.complete, hole, Bool.false_and]
      · simp only [Sparse.complete, entries_incomplete qs hole tail (i - (k + 1)), Bool.and_false]

/-- What an index with no cell holds is complete. -/
theorem absent_complete (numbers : Bool) (i : Nat) : (Sparse.absent numbers i).complete = true := by
  cases numbers <;> simp [Sparse.absent, Owned.complete, Parts.complete]

theorem entry_incomplete {s : Sparse} {i : Nat} {x : Option Owned} {w : Owned} (h : s.set? i x = some w)
    (hole : ∀ v, x = some v → v.complete = false) : w.complete = false := by
  unfold Sparse.set? at h
  obtain ⟨qs, packed, rfl⟩ := Option.map_eq_some_iff.mp h
  show (s.put i qs).complete = false
  unfold Sparse.pack at packed
  split at packed
  · cases packed
    exact entries_incomplete _ rfl s i
  · cases packed
    have part := hole _ rfl
    simp only [Owned.complete] at part
    exact entries_incomplete _ (by rw [part, Bool.and_false]) s i
  · cases packed
    exact entries_incomplete _ (by simp [Parts.complete]) s i
  · split at packed
    · rename_i eq
      have part := hole _ rfl
      rw [eq, absent_complete] at part
      cases part
    · cases packed

/-- A value a part of which was consumed is not complete. -/
theorem consumed_incomplete : ∀ (rest : Path) (i : Nat) (w w' : Owned),
    w.setAt (i :: rest) none = some w' → w'.complete = false
  | [], i, w, w', h => by
    cases w
    case agg hp tg ps =>
      simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte] at h
      obtain ⟨ys, set, rfl⟩ := Option.map_eq_some_iff.mp h
      exact parts_incomplete ps i none ys set (fun _ e => nomatch e)
    case keyed s =>
      simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte] at h
      exact entry_incomplete h (fun _ e => nomatch e)
    all_goals simp [Owned.setAt] at h
  | k :: ks, i, w, w', h => by
    cases w
    case agg hp tg ps =>
      simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · rename_i c' below
          obtain ⟨ys, set, rfl⟩ := Option.map_eq_some_iff.mp h
          refine parts_incomplete ps i (some c') ys set fun v e => ?_
          cases e
          exact consumed_incomplete ks k _ _ below
        · cases h
      · cases h
    case keyed s =>
      simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · rename_i c' below
          refine entry_incomplete h fun v e => ?_
          cases e
          exact consumed_incomplete ks k _ _ below
        · cases h
      · cases h
    all_goals simp [Owned.setAt] at h

/-! ## The store after a consumption -/

theorem get?_below {s : Store} {r : Root} {path : Path} (gone : s.get? ⟨r, path⟩ = none) (rest : Path) :
    s.get? ⟨r, path ++ rest⟩ = none := by
  cases path with
  | nil =>
    have root : s.root? r = none := by simpa [Store.get?] using gone
    cases rest <;> simp [Store.get?, root]
  | cons i path =>
    cases root : s.root? r with
    | none => simp [Store.get?, root]
    | some held =>
      cases held with
      | owned v =>
        have none_ : v.at? (i :: path) = none := by simpa [Store.get?, root] using gone
        have below : v.at? (i :: path ++ rest) = none := by rw [rel_at?_append, none_, Option.bind_none]
        simpa [Store.get?, root] using below
      | _ => simp [Store.get?, root]

/-- A root that holds an owned value after a consumption held one before it. -/
theorem kinds_of_consume {s t : Store} {p : Place} (h : s.put p none = some t) (r : Root) (x y : Held)
    (after : t.root? r = some x) (before : s.root? r = some y) (none_ : x.targets = none) : y.targets = none := by
  obtain ⟨q, path⟩ := p
  by_cases same : r = q
  · subst same
    cases path with
    | nil =>
      have gone := StateProof.get?_put_self h
      simp only [Store.get?] at gone
      rw [gone] at after
      cases after
    | cons i rest =>
      obtain ⟨_, v, _, _, there, _, _⟩ := StateProof.put_part h
      obtain rfl := Option.some.inj (there.symm.trans before)
      rfl
  · have apart : (⟨q, path⟩ : Place).overlaps ⟨r, []⟩ = false := by
      simp [Place.overlaps, Place.covers, same, Ne.symm same]
    have kept := StateProof.get?_put_apart h apart
    simp only [Store.get?] at kept
    rw [after, before] at kept
    rw [← Option.some.inj kept]
    exact none_

/-- Every complete value that is there after a consumption was there before
it. -/
theorem KeepsComplete.of_consume {s t : Store} {p : Place} (h : s.put p none = some t) : KeepsComplete t s := by
  refine ⟨?_, kinds_of_consume h⟩
  intro q x got whole
  cases apart : p.overlaps q with
  | false => rw [← StateProof.get?_put_apart h apart]; exact got
  | true =>
    obtain ⟨r, path⟩ := p
    obtain ⟨r', tail⟩ := q
    have gone := StateProof.get?_put_self h
    simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.isPrefixOf_iff_prefix] at apart
    rcases apart with ⟨rfl, rest, rfl⟩ | ⟨rfl, rest, rfl⟩
    · rw [get?_below gone rest] at got
      cases got
    · cases rest with
      | nil =>
        rw [List.append_nil] at gone
        rw [gone] at got
        cases got
      | cons i rest =>
        exfalso
        cases tail with
        | nil =>
          obtain ⟨y, v, v', none_, _, set, rfl⟩ := StateProof.put_part h
          cases y with
          | some _ => cases none_
          | none =>
            simp only [Store.get?, Store.root?_setRoot_self, Option.some.injEq] at got
            subst got
            have hole := consumed_incomplete rest i v v' set
            simp only [Held.complete, hole] at whole
            cases whole
        | cons k ks =>
          obtain ⟨y, v, v', none_, _, set, rfl⟩ := StateProof.put_part h
          cases y with
          | some _ => cases none_
          | none =>
            simp only [Store.get?, Store.root?_setRoot_self] at got
            rcases StateProof.Writes.put_child (List.cons_ne_nil k ks) set with ⟨e, _⟩ | ⟨a, b, _, there, _, below⟩
            · cases e
            · rw [there] at got
              simp only [Option.map_some, Option.some.injEq] at got
              subst got
              have hole := consumed_incomplete rest i a b below
              simp only [Held.complete, hole] at whole
              cases whole

end DescribeProof
end Kernel
