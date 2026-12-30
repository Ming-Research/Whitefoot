import Whitefoot.ConcurrencyProof.CellWriteValues
import Whitefoot.ConcurrencyProof.SerialReturn

/-! # Values installed by nested reductions [WAIT-2, PAR-4]

A reduction reads the copies directly. Its write goes through the
starter's redirects. Track the declaration of each part separately
from the destination of that write.
-/

namespace Kernel.CellWriteValues

open FrameStep SerialJoins

variable {P : Type} {m n : Machine P} {y : StrandId} {r : StrandReach} {acts : List ActId}
  {x : CellPart} {T : CellPart → Owned → Prop}

/-- Only the values actually read need a type here. Availability of the
inputs at a pending join is a separate conclusion. -/
def Inputs (T : CellPart → Owned → Prop) (r : StrandReach) (acts : List ActId)
    (s : Store) (x : CellPart) : Prop :=
  match x.family with
  | .mark v => T x v
  | .op e op =>
    (AccRow.mk op e).Lawful (T x) ∧
    (∀ v, s.get? (x.cell.redirectBy r.redirect) = some (.owned v) → T x v) ∧
    (∀ a ∈ acts, ∀ v, s.get? (x.copy a) = some (.owned v) → T x v)

private theorem installed {p : Place} {hs : List ObjId} {v : Owned}
    (put : lifecycleWrite m y hs p (.owned v) = .ok n) :
    m.store.put p (some (.owned v)) = some n.store := by
  unfold lifecycleWrite at put
  split at put
  · rename_i t _ done
    cases put
    rw [FrameStep.emit_store]
    exact done
  · cases put

private theorem combined {s : Store} {op : Owned → Owned → Owned} {e first : Owned}
    (law : (AccRow.mk op e).Lawful (T x)) (start : T x first)
    (copies : ∀ a ∈ acts, ∀ v, s.get? (x.copy a) = some (.owned v) → T x v) :
    T x ((copyValues s acts x).foldl op first) := by
  refine foldl_closed (AccRow.mk op e) (T x) law.2.1 _ first start ?_
  intro v mem
  unfold copyValues at mem
  obtain ⟨a, ha, get⟩ := List.mem_filterMap.mp mem
  unfold operand at get
  split at get
  · rename_i _ hw
    cases get
    exact copies a ha _ hw
  · cases get

/-- A mark that no child made leaves the store alone. All other
successful reductions install a typed value, even if equal to the old one. -/
theorem reduced (inputs : Inputs T r acts m.store x) (run : reduceCell m y r acts x = .ok n) :
    ((∃ v, x.family = .mark v) ∧
      (acts.any fun a => (m.store.get? (x.copy a)).isSome) = false ∧ n.store = m.store) ∨
    ∃ v, T x v ∧ m.store.put (x.cell.redirectBy r.redirect) (some (.owned v)) = some n.store := by
  unfold Inputs at inputs
  cases fam : x.family with
  | op e op =>
    rw [fam] at inputs
    obtain ⟨law, target, copies⟩ := inputs
    obtain ⟨v, got, _, _⟩ := reduced_op fam run
    rw [reduce_op fam got] at run
    split at run
    · cases run
    · have put := installed run
      rw [FrameStep.emit_store] at put
      exact .inr ⟨_, combined (T := T) law (target v got) copies, put⟩
  | mark v =>
    rw [fam] at inputs
    rw [reduce_mark fam] at run
    split at run
    · have put := installed run
      rw [FrameStep.emit_store] at put
      exact .inr ⟨v, inputs, put⟩
    · rename_i none_
      cases run
      exact .inl ⟨⟨v, rfl⟩, Bool.eq_false_iff.mpr none_, FrameStep.emit_store _ _ _⟩

/-- Each edit carries the part that supplied its type. -/
def FromPart (T : CellPart → Owned → Prop) (r : StrandReach) (parts : List CellPart)
    (p : Place) (w : Option Held) : Prop :=
  ∃ x ∈ parts, p = x.cell.redirectBy r.redirect ∧ ∃ v, w = some (.owned v) ∧ T x v

variable {parts : List CellPart} {s t : Store}

/-- Earlier reductions leave later operands and all child copies intact.
A write to the same part preserves its type. -/
theorem inputsKept (before : Inputs T r acts s x) (mem : x ∈ parts)
    (apart : PartsApart r parts) (outside : CopiesApart r acts parts)
    (ed : ∀ root, Edits (FromPart T r parts) root s t) : Inputs T r acts t x := by
  unfold Inputs at before ⊢
  cases fam : x.family with
  | mark => rwa [fam] at before
  | op e op =>
    rw [fam] at before
    obtain ⟨law, target, copies⟩ := before
    refine ⟨law, ?_, ?_⟩
    · intro v get
      have same := kept (q := x.cell.redirectBy r.redirect) (T := T x) (ed _) (by
        rintro p w ⟨z, hz, rfl, val⟩ hit
        by_cases eq : z = x
        · subst z
          exact ⟨rfl, val⟩
        · rw [apart z hz x mem eq] at hit
          cases hit)
      rcases same with old | ⟨w, new, typed⟩
      · exact target v (old.symm.trans get)
      · cases new.symm.trans get
        exact typed
    · intro d hd v get
      apply copies d hd v
      by_cases eq : t.get? (x.copy d) = s.get? (x.copy d)
      · exact eq.symm.trans get
      obtain ⟨_, _, ⟨z, hz, rfl, _⟩, hit⟩ := (ed _).changes (q := x.copy d) rfl eq
      have off : (z.cell.redirectBy r.redirect).overlaps (x.copy d) = false :=
        ov_overlaps_of_root (outside z hz d hd x.index)
      rw [off] at hit
      cases hit

theorem reductionEdits {cells : List Cell}
    (list : parts = joinedParts m.store acts 0 cells)
    (typed : ∀ x ∈ parts, Inputs T r acts m.store x)
    (apart : PartsApart r parts) (outside : CopiesApart r acts parts)
    (run : reduceCells m y r acts 0 cells = .ok n) :
    ∀ root, Edits (FromPart T r parts) root m.store n.store := by
  unfold reduceCells at run
  rw [← list] at run
  refine reduceParts_keeps (R := fun u => ∀ root, Edits (FromPart T r parts) root m.store u.store)
    run ?_ ?_
  · rw [FrameStep.emit_store]
    exact fun _ => .refl
  · intro u v z mem prior one root
    have ready := inputsKept (typed z mem) mem apart outside prior
    rcases reduced ready one with ⟨_, _, eq⟩ | ⟨w, value, put⟩
    · rw [eq]
      exact prior root
    · exact (prior root).trans (Edits.of_put put ⟨z, mem, rfl, w, rfl, value⟩ root)

/-- Transfer a reduction to an enclosing target using the two launches'
agreement on the declaration. An untouched key retains its own value. -/
theorem enclosing {q : Place} {U : Owned → Prop}
    (ed : Edits (FromPart T r parts) q.root s t)
    (same : ∀ x ∈ parts, (x.cell.redirectBy r.redirect).overlaps q = true →
      x.cell.redirectBy r.redirect = q ∧ ∀ v, T x v → U v) :
    t.get? q = s.get? q ∨ ∃ v, t.get? q = some (.owned v) ∧ U v := by
  apply kept ed
  rintro p w ⟨z, hz, rfl, v, rfl, val⟩ hit
  obtain ⟨eq, typed⟩ := same z hz hit
  exact ⟨eq, v, rfl, typed v val⟩

#print axioms reduced
#print axioms reductionEdits
#print axioms enclosing

end Kernel.CellWriteValues
