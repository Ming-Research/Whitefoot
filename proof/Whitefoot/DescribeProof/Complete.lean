module

public import Whitefoot.RowActsStatements.Common
public import Whitefoot.StateProof.TypedPath
public import Whitefoot.StateProof.Writes.Observations

/-!
# A row that consumes keeps the complete values (part L8)

`ExpressionsTake` asks that the complete values the row can read, where it
comes to a walk, are in the arrival's store (`KeepsComplete`). A row that
consumes before its acts do has a store that lacks a value the acts still
have. `KeepsComplete.of_consume` proves that such a store meets it: a place
above what was consumed holds a value with a hole, which is not complete.
-/

@[expose] public section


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

/-- What an index with no cell holds is complete, but for a mark's copy. -/
theorem absent_complete {numbers : EntryDefault} (some_ : numbers ≠ .filled .hole) (i : Nat) :
    (Sparse.absent numbers i).complete = true := by
  cases numbers with
  | map b => cases b <;> simp [Sparse.absent, Owned.complete, Parts.complete]
  | filled w =>
    cases w with
    | hole => exact absurd rfl some_
    | _ => simp [Sparse.absent, EntryFill.parts, Owned.complete, Parts.complete]

/-- A mark's copy, whose absent entries hold no value, is not complete. -/
theorem holes_incomplete : ∀ s : Sparse, s.numbers = .filled .hole → s.complete = false
  | .nil _, h => by simpa [Sparse.complete, Sparse.numbers] using h
  | .cell _ _ tail, h => by
    simp only [Sparse.complete, holes_incomplete tail h, Bool.and_false]

/-- What is stored for `Some` with an incomplete payload leaves the entries
incomplete. -/
theorem stored_incomplete {s : Sparse} {i : Nat} {qs : Parts} (part : qs.complete = false) :
    (s.put i (Sparse.stored s.numbers qs)).complete = false := by
  by_cases holes : s.numbers = .filled .hole
  · exact holes_incomplete _ ((Sparse.numbers_put s i _).trans holes)
  have kept : Sparse.stored s.numbers qs = some qs := by
    cases kind : s.numbers with
    | map b => rfl
    | filled w =>
      have ne : qs ≠ w.parts := by
        rintro rfl
        cases w with
        | hole => exact holes kind
        | _ => simp [EntryFill.parts, Owned.complete, Parts.complete] at part
      simp [Sparse.stored, ne]
  rw [kept]
  exact entries_incomplete _ (by rw [part, Bool.and_false]) s i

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
    exact stored_incomplete part
  · cases packed
    exact stored_incomplete (by simp [Parts.complete])
  · have part := hole _ rfl
    cases kind : s.numbers with
    | map b =>
      rw [kind] at packed
      simp only [Sparse.packOther] at packed
      split at packed
      · rename_i eq
        rw [eq, absent_complete (by simp)] at part
        cases part
      · cases packed
    | filled w =>
      rw [kind] at packed
      simp only [Sparse.packOther] at packed
      split at packed
      · rename_i eq
        rw [eq] at part
        simp [Owned.complete, Parts.complete] at part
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

/-- What a store holds at a place after a consumption is apart from it, or the
place is above it and held the value whose part was consumed. -/
theorem at_consumed {s t : Store} {p q : Place} {x : Held} (h : s.put p none = some t) (got : t.get? q = some x) :
    p.overlaps q = false ∨ ∃ (i : Nat) (rest : Path) (v v' : Owned), s.get? q = some (.owned v) ∧ x = .owned v' ∧
      v.setAt (i :: rest) none = some v' := by
  cases apart : p.overlaps q with
  | false => exact .inl rfl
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
        refine .inr ⟨i, rest, ?_⟩
        cases tail with
        | nil =>
          obtain ⟨y, v, v', none_, there, set, rfl⟩ := StateProof.put_part h
          cases y with
          | some _ => cases none_
          | none =>
            simp only [Store.get?, Store.root?_setRoot_self, Option.some.injEq] at got
            exact ⟨v, v', there, got.symm, set⟩
        | cons k ks =>
          obtain ⟨y, v, v', none_, root, set, rfl⟩ := StateProof.put_part h
          cases y with
          | some _ => cases none_
          | none =>
            simp only [Store.get?, Store.root?_setRoot_self] at got
            rcases StateProof.Writes.put_child (List.cons_ne_nil k ks) set with
              ⟨e, _⟩ | ⟨a, b, before, there, _, below⟩
            · cases e
            · rw [there] at got
              simp only [Option.map_some, Option.some.injEq] at got
              exact ⟨a, b, by simp [Store.get?, root, before], got.symm, below⟩

theorem entry_parts {s : Sparse} {i : Nat} {x : Option Owned} {w : Owned} (h : s.set? i x = some w) :
    (Held.owned w).isLeaf = false := by
  unfold Sparse.set? at h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- Only a value with parts has a part to consume, and it has its other parts
after. -/
theorem consumed_parts {v v' : Owned} {i : Nat} {rest : Path} (h : v.setAt (i :: rest) none = some v') :
    (Held.owned v).isLeaf = false ∧ (Held.owned v').isLeaf = false := by
  cases v with
  | agg hp tg ps =>
    refine ⟨rfl, ?_⟩
    simp only [Owned.setAt] at h
    split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    · split at h
      · split at h
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
          rfl
        · cases h
      · cases h
  | keyed s =>
    refine ⟨rfl, ?_⟩
    simp only [Owned.setAt] at h
    split at h
    · exact entry_parts h
    · split at h
      · split at h
        · exact entry_parts h
        · cases h
      · cases h
  | _ => simp [Owned.setAt] at h

/-- A root that holds a reference is not one a change below it is made at. -/
theorem reference_apart {s t : Store} {p : Place} {w : Option Held} (h : s.put p w = some t) {r : Root} {x : Held}
    (there : s.root? r = some x) (is : x.targets.isNone = false) :
    t.root? r = some x ∨ p = ⟨r, []⟩ := by
  obtain ⟨r', path⟩ := p
  by_cases same : r = r'
  · subst same
    cases path with
    | nil => exact .inr rfl
    | cons i rest =>
      obtain ⟨_, v, _, _, root, _⟩ := StateProof.put_part h
      rw [there] at root
      cases root
      cases is
  · refine .inl ?_
    cases path with
    | nil =>
      obtain rfl := Option.some.inj (show some (s.setRoot r' w) = some t from h)
      rw [Store.root?_setRoot_other _ _ same, there]
    | cons i rest =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := StateProof.put_part h
      rw [Store.root?_setRoot_other _ _ same, there]

/-- A root that holds a reference after a change held it before, or the change
put it there. -/
theorem reference_before {s t : Store} {p : Place} {w : Option Held} (h : s.put p w = some t) {r : Root} {x : Held}
    (there : t.root? r = some x) (is : x.targets.isNone = false) :
    s.root? r = some x ∨ p = ⟨r, []⟩ ∧ w = some x := by
  obtain ⟨r', path⟩ := p
  by_cases same : r = r'
  · subst same
    cases path with
    | nil =>
      obtain rfl := Option.some.inj (show some (s.setRoot r w) = some t from h)
      rw [Store.root?_setRoot_self] at there
      exact .inr ⟨rfl, there⟩
    | cons i rest =>
      obtain ⟨_, _, v', _, _, _, rfl⟩ := StateProof.put_part h
      rw [Store.root?_setRoot_self] at there
      cases there
      cases is
  · refine .inl ?_
    cases path with
    | nil =>
      obtain rfl := Option.some.inj (show some (s.setRoot r' w) = some t from h)
      rwa [Store.root?_setRoot_other _ _ same] at there
    | cons i rest =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := StateProof.put_part h
      rwa [Store.root?_setRoot_other _ _ same] at there

/-- A place that holds something after a consumption is not under the one
consumed. -/
theorem consumed_off {s t : Store} {p q : Place} {x : Held} (h : s.put p none = some t) (got : t.get? q = some x) :
    p.covers q = false := by
  refine Bool.eq_false_iff.2 fun over => ?_
  obtain ⟨r, path⟩ := p
  obtain ⟨r', tail⟩ := q
  simp only [Place.covers, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at over
  obtain ⟨rfl, rest, rfl⟩ := over
  rw [get?_below (StateProof.get?_put_self h) rest] at got
  cases got

/-- An owned value that is at a place after a consumption had its tag there
before. -/
theorem consumed_tag {s t : Store} {p q : Place} {y : Owned} (h : s.put p none = some t)
    (got : t.get? q = some (.owned y)) : ∃ x, s.get? q = some (.owned x) ∧ x.tag? = y.tag? := by
  have same := StateProof.TypedPath.tag_put h (consumed_off h got)
  have now : ownedAt t q = some y := by
    unfold ownedAt
    rw [got]
  rw [now, Option.map_some] at same
  obtain ⟨x, there, tag⟩ := Option.map_eq_some_iff.1 same
  exact ⟨x, StateProof.ownedAt_get there, tag⟩

/-- Every complete value that is there after a consumption was there before
it, and every reference before it is there after, the consumption being of an
owned value. -/
theorem _root_.Kernel.KeepsComplete.of_consume {s t : Store} {p : Place} (h : s.put p none = some t)
    (owned : ∀ x, s.get? p = some x → x.targets = none) : KeepsComplete t s := by
  refine ⟨?_, fun r x there is => (reference_apart h there is).elim id fun same => ?_, ?_, fun q x y got before => by
    obtain ⟨z, there, tag⟩ := consumed_tag h got
    cases there.symm.trans before
    exact tag.symm⟩
  rotate_left
  · rw [owned x (by rw [same, Store.get?_root]; exact there)] at is
    cases is
  rotate_left
  · intro q x got whole
    rcases at_consumed h got with apart | ⟨i, rest, v, v', _, rfl, set⟩
    · rw [← StateProof.get?_put_apart h apart]
      exact got
    · simp only [Held.complete, consumed_incomplete rest i v v' set] at whole
      cases whole
  · intro q x y got before leaf
    rcases at_consumed h got with apart | ⟨i, rest, v, v', there, rfl, set⟩
    · rw [StateProof.get?_put_apart h apart, before] at got
      exact (Option.some.inj got).symm
    · obtain rfl := Option.some.inj (there.symm.trans before)
      rw [(consumed_parts set).1] at leaf
      cases leaf

/-- A row and an act that consume the same part keep what the arrival has of
the row's store. -/
theorem _root_.Kernel.KeepsComplete.consume {s t s' t' : Store} {p : Place} (keeps : KeepsComplete s t)
    (one : s.put p none = some s') (two : t.put p none = some t') : KeepsComplete s' t' := by
  refine ⟨?_, fun r x there is => ?_, ?_, fun q x y got there => by
    obtain ⟨x', gotOld, tag⟩ := consumed_tag one got
    obtain ⟨y', thereOld, tag'⟩ := consumed_tag two there
    exact tag.symm.trans ((keeps.tags q x' y' gotOld thereOld).trans tag')⟩
  rotate_left
  · rcases reference_before two there is with before | ⟨_, none_⟩
    · rcases reference_apart one (keeps.references r x before is) is with after | same
      · exact after
      · subst same
        obtain rfl := Option.some.inj (show some (t.setRoot r none) = some t' from two)
        rw [Store.root?_setRoot_self] at there
        cases there
    · cases none_
  rotate_left
  · intro q x got whole
    rcases at_consumed one got with apart | ⟨i, rest, v, v', _, rfl, set⟩
    · rw [StateProof.get?_put_apart one apart] at got
      rw [StateProof.get?_put_apart two apart]
      exact keeps.kept q x got whole
    · simp only [Held.complete, consumed_incomplete rest i v v' set] at whole
      cases whole
  · intro q x y got there leaf
    rcases at_consumed two there with apart | ⟨i, rest, v, v', _, rfl, set⟩
    · rw [StateProof.get?_put_apart one apart] at got
      rw [StateProof.get?_put_apart two apart] at there
      exact keeps.leaves q x y got there leaf
    · rw [(consumed_parts set).2] at leaf
      cases leaf

/-- Where the row's store holds an owned value at a root, the arrival holds no
reference there. -/
theorem _root_.Kernel.KeepsComplete.kinds {s t : Store} (keeps : KeepsComplete s t) (r : Root) (h h' : Held)
    (here : s.root? r = some h) (there : t.root? r = some h') (none_ : h.targets = none) : h'.targets = none := by
  cases leaf : h'.isLeaf with
  | true =>
    rw [← keeps.leaves ⟨r, []⟩ h h' (by rw [Store.get?_root]; exact here) (by rw [Store.get?_root]; exact there) leaf]
    exact none_
  | false =>
    cases h' with
    | owned _ => rfl
    | _ => cases leaf

end DescribeProof
end Kernel
