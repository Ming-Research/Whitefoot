module

public import Whitefoot.DescribeProof.Forms.HeldOffsets
public import Whitefoot.DescribeProof.Forms.SecondStatement

/-!
# Operands evaluated after a part move (#2122)

The temporary bindings used by the rewritten statement occur in
the actual operands, including the offsets of a borrow.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof.RootTypes

theorem replaced_operands {e : Tree} (W : DescribeProof.RootTypes.Written e) (nonempty : operandsOf e ≠ [])
    {ops : List Tree}
    (len : ops.length = (operandsOf e).length) (atoms : ∀ a ∈ ops, a.prod = "atom") :
    operandsOf (withOperands e ops) = ops := by
  have many : ops ≠ [] := by
    rintro rfl
    exact nonempty (List.length_eq_zero_iff.mp len.symm)
  unfold operandsOf at len
  split at len
  · next a op b kids =>
    have two : ops.length = 2 := len
    cases ops with
    | nil => cases two
    | cons x xs =>
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj two)
      unfold withOperands
      rw [kids]
      rfl
  · next ak kids =>
    have one : ops.length = 1 := len
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
    obtain ⟨ks, rfl⟩ := node_of (atoms x List.mem_cons_self) (by decide)
    unfold withOperands
    rw [kids]
    rfl
  · next row rest kids =>
    unfold withOperands
    rw [kids]
    exact refill_filter rest ops len (fun a h => beq_iff_eq.2 (atoms a h))
  · next ck kids =>
    unfold withOperands
    rw [kids]
    rw [List.length_map] at len
    exact call_operands_moved (W.call ck kids) atoms len
  · exact (many (List.length_eq_zero_iff.mp len)).elim

/-- The second row evaluates the replacement that contains every
held binding, in the order in which the first row collected them. -/
theorem second_operands {s e : Tree} {scope : List (String × String)} {move : PartMove}
    (moves : partMove? scope s = some move) (kids : RowKids e s) (W : DescribeProof.RootTypes.Written e) :
    ∀ z ∈ move.held, ∃ a ∈ operandsOf ((rowExprs move.stmt).headD e), UsesSlot z.1 a := by
  obtain ⟨ops, shape, len, atoms, slots⟩ := second_uses_slots moves kids.rows W
  have moved : RowKids (withOperands e ops) move.stmt := by
    rw [shape]
    refine kids.moved W.prod fun c eq => ?_
    rw [eq]
    exact withOperands_one c ops
  rw [moved.rows]
  change ∀ z ∈ move.held, ∃ a ∈ operandsOf (withOperands e ops), UsesSlot z.1 a
  obtain ⟨a, mem, _⟩ := part_moved moves kids.rows
  have nonempty : operandsOf e ≠ [] := by intro eq; rw [eq] at mem; cases mem
  rw [replaced_operands W nonempty len atoms]
  exact slots

end Kernel.FormsProof
