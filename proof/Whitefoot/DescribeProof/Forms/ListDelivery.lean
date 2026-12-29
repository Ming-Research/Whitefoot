import Whitefoot.DescribeProof.Formed.Keys
import Whitefoot.DescribeProof.BodyKept

/-!
# Delivering one result to a list slot (#2122)

The earlier slots are compared to the store before the row, even for a
control that changes another root after writing the result. The type is
that of the original item, before a part move rewrites the expression.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof

section
variable {act : ActId} {i : Nat} {u t : Store} {h : Held}

/-- Only the slot at the current ordinal can change. -/
theorem earlier_slot (put : u.put (listSlot act i) (some h) = some t) {j : Nat} (lt : j < i) :
    t.get? (listSlot act j) = u.get? (listSlot act j) := by
  apply StateProof.get?_put_apart put
  unfold listSlot Place.binding
  have apart : Root.binding act s!"#list{i}" ≠ Root.binding act s!"#list{j}" := by
    intro eq
    have same : i = j := Nat.repr_inj.mp (Formed.append_cancel "#list" (Root.binding.inj eq).2)
    exact (Nat.ne_of_lt lt) same.symm
  simp [Place.overlaps, Place.covers, apart, Ne.symm apart]

end

def Earlier (act : ActId) (i : Nat) (before after : Store) : Prop :=
  ∀ j, j < i → after.get? (listSlot act j) = before.get? (listSlot act j)

def Filled (σ : StateSetting) (act : ActId) (i : Nat) (before after : Store) (ty : Option σ.Ty) : Prop :=
  Earlier act i before after ∧ ∃ w, after.get? (listSlot act i) = some (.owned w) ∧
    ∀ t, ty = some t → typedHeld σ (.owned w) t = true

variable {σ : StateSetting} {act : ActId} {i : Nat} {before u written after : Store} {ty : Option σ.Ty}

theorem Earlier.emptied (same : Earlier act i before u) {owed : List Place}
    (apart : ∀ j, j < i → ∀ p ∈ owed, p.overlaps (listSlot act j) = false) :
    Earlier act i before (u.emptied owed) :=
  fun j lt => (emptied_apart owed u (apart j lt)).trans (same j lt)

/-- The result evidence for an in-row operation is supplied at delivery.
No facts about the execution after the write are required. -/
theorem delivery_filled {w : Owned} (same : Earlier act i before u)
    (typed : ∀ t, ty = some t → typedHeld σ (.owned w) t = true)
    (put : u.put (listSlot act i) (some (.owned w)) = some written) :
    Filled σ act i before written ty :=
  ⟨fun j lt => (earlier_slot put lt).trans (same j lt), w, StateProof.get?_put_self put, typed⟩

theorem Filled.kept (filled : Filled σ act i before written ty)
    (kept : ∀ j, j ≤ i → after.get? (listSlot act j) = written.get? (listSlot act j)) :
    Filled σ act i before after ty := by
  obtain ⟨same, w, got, typed⟩ := filled
  exact ⟨fun j lt => (kept j (Nat.le_of_lt lt)).trans (same j lt),
    w, (kept i (Nat.le_refl i)).trans got, typed⟩

theorem Filled.emptied (filled : Filled σ act i before written ty) {owed : List Place}
    (apart : ∀ j, j ≤ i → ∀ p ∈ owed, p.overlaps (listSlot act j) = false) :
    Filled σ act i before (written.emptied owed) ty :=
  filled.kept fun j le => emptied_apart owed written (apart j le)

end Kernel.FormsProof.ListStage
