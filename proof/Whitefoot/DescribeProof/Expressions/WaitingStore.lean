import Whitefoot.DescribeProof.Expressions.WaitingTransfer
import Whitefoot.DescribeProof.FormalsApart

/-!
# Reading through an atomic prefix

Follow the witness at the cut backwards. A declaration or an opening
changes only the root it places. If each such name occurs once, its
placement can be read at the cut even when later acts have intervened.
-/

namespace Kernel.DescribeProof.WaitingCuts

variable {σ : StateSetting}

def installed : Act σ → Option String
  | .atomic r .. | .declare _ r .. => some r
  | _ => none

def nonWriting : Act σ → Prop
  | .write .. | .through .. => False
  | _ => True

private theorem one {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {act : Act σ}
    (took : ActTaken σ st v a b act) (safe : nonWriting act) (q : Place)
    (away : ∀ r p, installed act = some r → b.place r = some p → q.root ≠ p.root) :
    b.store.get? q = a.store.get? q ∧ ∀ r, installed act ≠ some r → b.place r = a.place r := by
  cases act with
  | write .. | through .. => cases safe
  | atomic root ver ty site =>
    obtain ⟨p, ⟨placed, _⟩, _, _, _, other, same, _⟩ := took
    exact ⟨same q (away root p rfl placed), fun r ne => other r fun eq => ne (congrArg some eq.symm)⟩
  | declare x root val ver =>
    obtain ⟨p, placed, put, _, _, other, _⟩ := took
    exact ⟨StateProof.get?_put_apart put (FormalsApart.apart_of_root (away root p rfl placed).symm),
      fun r ne => other r fun eq => ne (congrArg some eq.symm)⟩
  | leave root =>
    have eq := took.1
    exact ⟨congrArg (fun t : ArrivalAt σ => t.store.get? q) eq,
      fun r _ => congrArg (fun t : ArrivalAt σ => t.place r) eq⟩
  | branch .. => rw [took.2.2]; exact ⟨rfl, fun _ _ => rfl⟩
  | _ => rw [took.1]; exact ⟨rfl, fun _ _ => rfl⟩

theorem prefix_store {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {inputs held : SValuation → Prop} (taken : ActsTaken σ st acts a b inputs held)
    (safe : ∀ act ∈ acts, nonWriting act) (once : (acts.filterMap installed).Nodup)
    (q : Place) (away : ∀ r ∈ acts.filterMap installed, ∀ p, b.place r = some p → q.root ≠ p.root)
    (witness : ∃ v, held v) :
    b.store.get? q = a.store.get? q ∧
    (∀ r, r ∉ acts.filterMap installed → b.place r = a.place r) ∧ ∃ v, inputs v := by
  induction taken with
  | nil => exact ⟨rfl, fun _ _ => rfl, witness⟩
  | cons st act acts a mid b inputs out _ _ ih =>
    have tail : ∀ r ∈ acts.filterMap installed, r ∈ (act :: acts).filterMap installed := by
      intro r hr
      obtain ⟨y, hy, eq⟩ := List.mem_filterMap.mp hr
      exact List.mem_filterMap.mpr ⟨y, List.mem_cons_of_mem _ hy, eq⟩
    have nd : (acts.filterMap installed).Nodup := by
      cases h : installed act with
      | none => simpa [List.filterMap_cons, h] using once
      | some r =>
        simp [List.filterMap_cons, h] at once
        exact once.2
    obtain ⟨same, kept, _, v, batch, hv, _, _, took, _⟩ := ih
      (fun y hy => safe y (List.mem_cons_of_mem _ hy)) nd (fun r hr => away r (tail r hr)) witness
    have head : ∀ r, installed act = some r → r ∈ (act :: acts).filterMap installed :=
      fun r eq => List.mem_filterMap.mpr ⟨act, List.mem_cons_self, eq⟩
    obtain ⟨read, other⟩ := one took (safe act List.mem_cons_self) q fun r p eq placed => by
      have fresh : r ∉ acts.filterMap installed := by
        simp [List.filterMap_cons, eq] at once
        exact once.1
      exact away r (head r eq) p ((kept r fresh).trans placed)
    exact ⟨same.trans read, fun r hr => (kept r (fun h => hr (tail r h))).trans
      (other r fun eq => hr (head r eq)), v, hv⟩

end Kernel.DescribeProof.WaitingCuts
