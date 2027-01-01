module

public import Whitefoot.DescribeProof.BodyWrites
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.OpProof.WindowFacts
public import Whitefoot.Sparse

/-!
# Returning to the place of an in-place update (part L8, #2187)

The machine can leave the destination vacant while the callee runs.
The caller's version still contains the old value. Overwriting the
destination in either store gives the same root, even for a part
nested inside a sparse value.
-/

@[expose] public section


namespace Kernel.DescribeProof.WriteBack

open FormsProof StrandLocal

private theorem replace_part {ps qs : Parts} {i : Nat} {x : Option Owned}
    (put : ps.set? i x = some qs) (y : Option Owned) : qs.set? i y = ps.set? i y := by
  induction i generalizing ps qs with
  | zero =>
    cases ps <;> cases x <;> simp [Parts.set?] at put
    all_goals subst qs; cases y <;> rfl
  | succ i ih =>
    cases ps <;> simp only [Parts.set?, reduceCtorEq] at put
    all_goals
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp put
      simp only [Parts.set?, ih hr]

private theorem replace_key {s t : Sparse} {i : Nat} {x : Option Owned}
    (put : s.set? i x = some (.keyed t)) (y : Option Owned) : t.set? i y = s.set? i y := by
  obtain ⟨p, _, eq⟩ := Option.map_eq_some_iff.mp put
  cases eq
  have twice (q : Option Parts) : (s.put i p).put i q = s.put i q := by
    apply Sparse.find_ext
    · simp only [Sparse.numbers_put]
    · intro j
      simp only [Sparse.find_put]
      split <;> rfl
  simp only [Sparse.set?, Sparse.numbers_put, twice]

private theorem replace_value {v t : Owned} {path : Path} (clear : v.setAt path none = some t)
    (y : Owned) : t.setAt path (some y) = v.setAt path (some y) := by
  induction path generalizing v t with
  | nil => simp [Owned.setAt] at clear
  | cons i rest ih =>
    by_cases keyed : ∃ s, v = .keyed s
    · obtain ⟨s, rfl⟩ := keyed
      obtain ⟨x, put, edit⟩ := RowKept.edit_keyed clear
      obtain ⟨u, rfl, get⟩ := Sparse.set_spec put
      have again := replace_key put
      rcases edit with ⟨rfl, _⟩ | ⟨a, b, part, rfl, changed⟩
      · exact again (some y)
      · have ne : rest.isEmpty = false := by
          cases rest with
          | nil => simp [Owned.setAt] at changed
          | cons => rfl
        have next : u.get i = some b := by simpa using get i
        simp only [Owned.setAt, ne, Bool.false_eq_true, ↓reduceIte, next, part, ih changed, again]
    obtain ⟨hp, tag, ps, qs, x, rfl, rfl, put, edit⟩ :=
      RowKept.edit_part clear (fun s h => keyed ⟨s, h⟩)
    have again := replace_part put
    rcases edit with ⟨rfl, _⟩ | ⟨a, b, part, rfl, changed⟩
    · simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte, again]
    · have ne : rest.isEmpty = false := by
        cases rest with
        | nil => simp [Owned.setAt] at changed
        | cons => rfl
      have next := WinFacts.get?_set?_self _ _ _ _ put
      simp only [Owned.setAt, ne, Bool.false_eq_true, ↓reduceIte, next, part, ih changed, again]

private theorem replace_root {h z : Option Held} {path : Path} (clear : FormsProof.leftAt h path none = some z)
    (y : Owned) : FormsProof.leftAt z path (some (.owned y)) = FormsProof.leftAt h path (some (.owned y)) := by
  cases path with
  | nil => rfl
  | cons i rest =>
    rcases h with _ | h
    · cases clear
    cases h with
    | ref | range => cases clear
    | owned v =>
      simp only [FormsProof.leftAt] at clear
      obtain ⟨w, set, rfl⟩ := Option.map_eq_some_iff.mp clear
      simp only [FormsProof.leftAt, replace_value set y]

private theorem left_emptied (u : Store) (p : Place) (y : Owned) :
    FormsProof.leftAt ((u.emptied [p]).root? p.root) p.path (some (.owned y)) =
      FormsProof.leftAt (u.root? p.root) p.path (some (.owned y)) := by
  change FormsProof.leftAt (((u.put p none).getD u).root? p.root) _ _ = _
  rw [put_eq]
  cases h : FormsProof.leftAt (u.root? p.root) p.path none with
  | none => rfl
  | some z =>
    change FormsProof.leftAt ((u.setRoot p.root z).root? p.root) _ _ = _
    rw [Store.root?_setRoot_self]
    exact replace_root h y

/-- The store put required by the symbolic write exists whenever the
machine's put does, and both leave the caller's readable roots alike. -/
theorem store_on {Z : Root → Prop} {u v t : Store}
    {p : Place} {y : Owned} {empty : List Place} (vacant : empty = [] ∨ empty = [p])
    (kept : SameOn Z (u.emptied empty) v)
    (reads : Z p.root)
    (put : v.put p (some (.owned y)) = some t) :
    ∃ w, u.put p (some (.owned y)) = some w ∧ SameOn Z w t := by
  rw [put_eq, kept.root p.root reads] at put
  have left : FormsProof.leftAt ((u.emptied empty).root? p.root) p.path (some (.owned y)) =
      FormsProof.leftAt (u.root? p.root) p.path (some (.owned y)) := by
    rcases vacant with rfl | rfl
    · rfl
    · exact left_emptied u p y
  rw [left] at put
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp put
  rw [put_eq, hz, Option.map_some]
  refine ⟨_, rfl, fun r hr => ?_, fun a x hx => ?_⟩
  · by_cases eq : r = p.root
    · rw [eq, Store.root?_setRoot_self, Store.root?_setRoot_self]
    rw [Store.root?_setRoot_other _ _ eq, Store.root?_setRoot_other _ _ eq, kept.root r hr]
    refine emptied_apart (q := ⟨r, []⟩) empty u ?_
    intro q hq
    rcases vacant with rfl | rfl
    · cases hq
    obtain rfl := List.mem_singleton.mp hq
    exact ov_overlaps_of_root (Ne.symm eq)
  · rw [FrameStep.setRoot_acts, FrameStep.setRoot_acts, kept.act a x hx, emptied_acts]

/-- A body return first drops the callee's activation. -/
theorem store {s : StrandId} {holding : List ObjId} {callee : ActId} {u v t : Store}
    {p : Place} {y : Owned} {empty : List Place} (vacant : empty = [] ∨ empty = [p])
    (same : SameOn (KeptRoot s holding callee) v (u.emptied empty))
    (reads : KeptRoot s holding callee p.root)
    (put : (v.dropActivation callee).put p (some (.owned y)) = some t) :
    ∃ w, u.put p (some (.owned y)) = some w ∧ SameOn (KeptRoot s holding callee) w t := by
  exact store_on vacant (drop_kept same) reads put

/-- A body call saves one destination for an update. Its return writes
the packed value there, and the end of its activation is apart from
the caller's roots. -/
theorem update {s : StrandId} {holding : List ObjId} {callee : ActId} {u original : Store}
    {P : Type} {m atEnd M : Machine P} {o o' : StrandId} {p : Place} {rs : List Owned}
    (same : SameOn (KeptRoot s holding callee) atEnd.store
      (u.emptied ([p].filter fun d => (original.get? d).isNone)))
    (reads : KeptRoot s holding callee p.root)
    (size : [p] ≠ [] → rs.length = [p].length)
    (puts : StepShares.Puts (atEnd.store.dropActivation callee) ([p].zip (rs.map Held.owned)) m.store)
    (events : m.trace = Creation.appendEvents (Creation.appendEvents atEnd.trace s o (activationEnd M callee))
      s o' (([p].zip (rs.map Held.owned)).map fun z => .access { kind := .write, place := z.1 })) :
    ∃ w, u.put p (some (.owned (packResults rs))) = some w ∧ SameOn (KeptRoot s holding callee) w m.store ∧
      Arrivals.JoinWrite (KeptRoot s holding callee) atEnd.trace m.trace p := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (size (List.cons_ne_nil _ _))
  obtain ⟨t, _, put, rest⟩ := puts
  change m.store = t at rest
  subst t
  obtain ⟨w, wrote, agreed⟩ := store (p := p) (y := x) (by
    cases h : original.get? p <;> simp [h]) same reads put
  exact ⟨w, wrote, agreed, body_write (M := M) events⟩

end Kernel.DescribeProof.WriteBack
