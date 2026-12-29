import Whitefoot.Concurrency
import Whitefoot.ConcurrencyProof.StepWalk

/-! # The frames and member keys installed by one in-order launch -/

namespace Kernel
namespace OrderedMember

variable {P : Type}

private theorem prior (o : StrandId) (site : Nat) (xs : List (P × List (String × Held)))
    (m : Machine P) (i j : Nat) (lt : j < m.members.length) :
    (inOrderMembers m o site i xs).1.members[j]? = m.members[j]? := by
  induction xs generalizing m i with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨pt, args⟩
    rw [inOrderMembers_cons]
    rw [ih (inOrderNext m o site i args) (i + 1) (by
      simp only [inOrderNext, Machine.setCounts, List.length_append, List.length_singleton]
      omega)]
    simp only [inOrderNext, Machine.setCounts, List.getElem?_append_left lt]

/-- The member record and initial frame have the same offset as the
entry and arguments. This also computes both lookups beyond the list. -/
theorem installed (o : StrandId) (site : Nat) (xs : List (P × List (String × Held)))
    (m : Machine P) (i k : Nat) :
    let out := inOrderMembers m o site i xs
    let y := o ++ [(m.counts o).started + k]
    out.1.members[m.members.length + k]? =
        xs[k]?.map (fun _ => (y, (⟨o, site, i + k, false⟩ : MemberKey))) ∧
      out.2[k]? = xs[k]?.map (fun a => { point := a.1, act := (y, 0), origin := y }) := by
  induction xs generalizing m i k with
  | nil => simp [inOrderMembers, List.getElem?_eq_none (Nat.le_add_right m.members.length k)]
  | cons a xs ih =>
    rcases a with ⟨pt, args⟩
    simp only [inOrderMembers_cons]
    have len : (inOrderNext m o site i args).members.length = m.members.length + 1 := by
      simp [inOrderNext, Machine.setCounts]
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem?_cons_zero, Option.map_some]
      refine ⟨?_, rfl⟩
      rw [prior _ _ _ _ _ _ (by omega)]
      simp only [inOrderNext, Machine.setCounts]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    | succ k =>
      have count : ((inOrderNext m o site i args).counts o).started = (m.counts o).started + 1 := by
        simp only [inOrderNext, StepWalk.counts_setCounts]
      have h := ih (inOrderNext m o site i args) (i + 1) k
      simp only [len, count] at h
      simpa only [List.getElem?_cons_succ, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 k] using h

theorem iff_entry (m : Machine P) (o y : StrandId) (k : Nat) (xs : List (P × List (String × Held))) :
    OrderedMember m (inOrderMembers m o (m.counts o).sites 0 xs).1 o y k ↔
      k < xs.length ∧ y = o ++ [(m.counts o).started + k] := by
  unfold OrderedMember
  rw [(installed o (m.counts o).sites xs m 0 k).1]
  by_cases h : k < xs.length
  · simp [h, List.getElem?_eq_getElem h, eq_comm]
  · simp [h, List.getElem?_eq_none (Nat.le_of_not_lt h)]

end OrderedMember

theorem BeforeMember.reaches {C P : Type} [Code C P] {c : C} {env : Env} {s : StrandId}
    {stack : List (Frame P)} {m n : Machine P} (h : BeforeMember c env s stack m n) :
    Reaches c env m n := by
  induction h with
  | here => exact .refl _
  | earlier _ _ _ src _ _ _ _ _ step _ ih => exact .step _ _ _ src step ih

end Kernel
