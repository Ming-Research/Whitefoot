module

public import Whitefoot.CallProof.AccessCauses
public import Whitefoot.ConcurrencyProof.SerialJoins

/-! # A join writes a marked cell only where a copy has a value (#2409)

The join of a mark reads each member's copy and writes the cell where one of them
has a value. The parts it combines before that one change other roots than the
copies, so the copy has the value before the join already (`join_wrote`).

Nothing here formalizes a sentence of the specification: it is proof machinery for
the statements of `StatementCover.lean`.
-/

@[expose] public section


namespace Kernel.CallProof

open ReplaySides (Adds Still activationEnd_still)

section
variable {P : Type} {m n u : Machine P} {s : StrandId} {r : StrandReach} {acts : List ActId}

/-- The write an access of a join is: of a cell it combines, and for a mark only
where one of the copies has a value at the join. -/
def JoinWrite (m : Machine P) (r : StrandReach) (acts : List ActId) (parts : List CellPart) (a : Access) : Prop :=
  a.writes = true → ∃ part ∈ parts, a.place = part.cell.redirectBy r.redirect ∧
    ∀ v, part.family = .mark v → ∃ act ∈ acts, (m.store.get? (part.copy act)).isSome = true

private theorem part_wrote {parts : List CellPart} {part : CellPart} (mem : part ∈ parts)
    (h : Adds (Among (JoinWrite m r acts parts)) m n)
    (kept : ∀ act ∈ acts, ∀ i, n.store.root? (copyPlace act i).root = m.store.root? (copyPlace act i).root)
    (ok : reduceCell n s r acts part = .ok u) : Adds (Among (JoinWrite m r acts parts)) m u := by
  have reads : ∀ act ∈ acts, JoinWrite m r acts parts { kind := .read, place := part.copy act } :=
    fun _ _ write => absurd (show false = true from write) Bool.false_ne_true
  by_cases marked : ∀ v, part.family = .mark v → ∃ act ∈ acts, (m.store.get? (part.copy act)).isSome = true
  · exact (reduced_accesses h reads (fun _ place _ _ => ⟨part, mem, place, marked⟩) ok).1
  obtain ⟨v, family, none_⟩ : ∃ v, part.family = .mark v ∧
      ¬ ∃ act ∈ acts, (m.store.get? (part.copy act)).isSome = true := by
    obtain ⟨v, no⟩ := Classical.not_forall.mp marked
    obtain ⟨family, none_⟩ := Classical.not_imp.mp no
    exact ⟨v, family, none_⟩
  have empty : acts.any (fun act => (n.store.get? (part.copy act)).isSome) = false := by
    rw [List.any_eq_false]
    intro act mem some_
    refine none_ ⟨act, mem, ?_⟩
    rw [← FrameStep.get?_of_root (q := part.copy act) (kept act mem part.index)]
    exact some_
  simp only [reduceCell, family, empty, Bool.false_eq_true, ↓reduceIte] at ok
  cases ok
  refine h.emit fun k hk => ?_
  obtain ⟨act, child, rfl⟩ := List.mem_map.mp hk
  exact .one (reads act child)

private theorem parts_wrote {parts : List CellPart}
    (away : ∀ act ∈ acts, ∀ i, ∀ part ∈ parts, (copyPlace act i).root ≠ (part.cell.redirectBy r.redirect).root)
    (h : Adds (Among (JoinWrite m r acts parts)) m n)
    (same : ∀ act ∈ acts, ∀ i, n.store.root? (copyPlace act i).root = m.store.root? (copyPlace act i).root)
    (ok : reduceParts n s r acts parts = .ok u) : Adds (Among (JoinWrite m r acts parts)) m u := by
  refine (reduceParts_keeps (R := fun u : Machine P => Adds (Among (JoinWrite m r acts parts)) m u ∧
    ∀ act ∈ acts, ∀ i, u.store.root? (copyPlace act i).root = m.store.root? (copyPlace act i).root)
    ok ⟨h, same⟩ ?_).1
  intro a b part mem ⟨adds, kept⟩ one
  refine ⟨part_wrote mem adds kept one, fun act child i => ?_⟩
  exact ((SerialJoins.changed_cell one).roots _ (away act child i part mem)).trans (kept act child i)

variable {C : Type} [Code C P] {c : C} {env : Env} {x : Strand P} {ids : List StrandId} {cells : List Cell}
  {next : P} {k : Nat} {a : Access}

/-- Each write of a join whose members send no result is of a cell it combines, and
of a marked one only where a member's copy has a value at the join. -/
theorem join_wrote (step : stepBy c env m s = some n) (look : m.strand? s = some x) (idle : x.pending = [])
    (mode : x.mode = .joining ids cells next)
    (silent : ∀ i ∈ ids, ∀ y, m.strand? i = some y → y.resultTo = none)
    (away : ∀ act ∈ ids.map (fun i => (i, 0)), ∀ i, ∀ part ∈ joinedParts m.store (ids.map fun i => (i, 0)) 0 cells,
      (copyPlace act i).root ≠ (part.cell.redirectBy x.reach.redirect).root)
    (here : (stepAccesses m n)[k]? = some (s, a)) (write : a.writes = true) :
    ∃ part ∈ joinedParts m.store (ids.map fun i => (i, 0)) 0 cells, a.place = x.reached part.cell ∧
      ∀ v, part.family = .mark v → ∃ z ∈ ids, ∃ h, m.store.get? (part.copy (z, 0)) = some h := by
  suffices adds : Adds (Among (JoinWrite m x.reach (ids.map fun i => (i, 0))
      (joinedParts m.store (ids.map fun i => (i, 0)) 0 cells))) m n by
    obtain ⟨es, tr, each⟩ := adds
    obtain ⟨_, e, he, _, kind⟩ := access_at tr here
    obtain ⟨part, mem, place, marked⟩ := each e he a kind write
    refine ⟨part, mem, place, fun v family => ?_⟩
    obtain ⟨act, child, some_⟩ := marked v family
    obtain ⟨z, listed, rfl⟩ := List.mem_map.mp child
    exact ⟨z, listed, Option.isSome_iff_exists.mp some_⟩
  obtain ⟨b, es, raw⟩ := stepBy_next step
  have whole : n.trace = b.trace := by
    simp only [stepBy, raw] at step
    split at step
    · cases step
      rfl
    · cases step
  refine Adds.same ?_ whole
  obtain ⟨hend, ⟨y, look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = y := Option.some.inj (look.symm.trans look')
  simp only [stepStrand, hend, look, active, room, idle, mode, Bool.false_eq_true, ↓reduceIte] at raw
  split at raw
  · cases raw
  split at raw <;> try contradiction
  rename_i first
  split at raw <;> try contradiction
  rename_i second
  cases raw
  have joins : ∀ k ∈ ids.map EvKind.join, Among (JoinWrite m x.reach (ids.map fun i => (i, 0))
      (joinedParts m.store (ids.map fun i => (i, 0)) 0 cells)) k := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    exact fun _ e => nomatch e
  have store : (m.emit s (ids.map EvKind.join)).store = m.store := FrameStep.emit_store _ _ _
  unfold reduceCells at first
  rw [store] at first
  have strands := (parts_reduced (S := fun _ => True) (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ => True.intro)
    (Adds.refl _) first).2
  have cellsDone := parts_wrote away (((Adds.refl m).emit joins).emit fun k hk => by
      obtain ⟨_, _, _, rfl⟩ := familyReads_mem hk
      exact .one fun write => absurd (show false = true from write) Bool.false_ne_true)
    (fun _ _ _ => by rw [FrameStep.emit_store, store]) first
  have after := result_accesses (ids₀ := ids)
    (fun i mem y d look to _ => by cases (silent i mem y look).symm.trans to)
    (fun _ mem => mem) (fun i => (strands i).trans ((emit_strand _ _ _ _).trans (emit_strand _ _ _ _))) cellsDone second
  refine Adds.set ?_ _
  refine Adds.same (after.emit (s := s) (ks := (ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd _))
    fun k hk => ?_) rfl
  obtain ⟨act, _, hk⟩ := List.mem_flatMap.mp hk
  exact .still (activationEnd_still _ _ k hk)

end

#print axioms join_wrote

end Kernel.CallProof
