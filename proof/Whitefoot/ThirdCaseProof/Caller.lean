module

public import Whitefoot.ThirdCaseExecution

/-! The caller and its objects remain at the end of the root list. No
binding of the entry or one of its callees can be among those roots. -/

@[expose] public section

namespace Kernel.HeapCase

variable {start : EntryStart} {a : ActId}

def Apart (start : EntryStart) (a : ActId) : Prop :=
  ∀ x h, (Root.binding a x, h) ∉ start.roots

theorem apart_of_entry (args : start.args = []) (later : start.act.2 ≤ a.2) :
    Apart start a := by
  intro x h mem
  have held := EntryStart.holds_of_mem mem
  generalize he : Root.binding a x = r at held
  cases held with
  | arg m => simp [args] at m
  | caller m =>
    cases he
    rw [EntryStart.act_of_caller (List.mem_map_of_mem (f := Prod.fst) m)] at later
    exact Nat.not_succ_le_zero _ later
  | @object i obj _ => cases hk : obj.kind <;> simp [hk, ObjKind.root] at he

def retain (start : EntryStart) (s : Store) : Store :=
  { s with roots := s.roots ++ start.roots }

theorem Apart.other (apart : Apart start a) (x : String)
    (p : Root × Held) (mem : p ∈ start.roots) : p.1 ≠ .binding a x := by
  obtain ⟨r, h⟩ := p
  change r ≠ _
  rintro rfl
  exact apart x h mem

theorem Apart.read (apart : Apart start a) (s : Store) (x : String) :
    (retain start s).root? (.binding a x) = s.root? (.binding a x) := by
  have no : start.roots.find? (·.1 == Root.binding a x) = none := by
    apply List.find?_eq_none.mpr
    intro p mem
    simpa using apart.other x p mem
  simp [Store.root?, retain, List.find?_append, no]

theorem Apart.write (apart : Apart start a) (s : Store) (x : String) (v : Option Held) :
    (retain start s).setRoot (.binding a x) v = retain start (s.setRoot (.binding a x) v) := by
  have keep : start.roots.filter (·.1 != Root.binding a x) = start.roots := by
    apply List.filter_eq_self.mpr
    intro p mem
    simpa using apart.other x p mem
  cases v <;> simp [Store.setRoot, retain, List.filter_append, keep]

theorem Apart.drop (apart : Apart start a) (s : Store) :
    (retain start s).dropActivation a = retain start (s.dropActivation a) := by
  simp only [retain, Store.dropActivation, List.filter_append]
  simp only [Store.mk.injEq, and_true, List.append_cancel_left_eq]
  apply List.filter_eq_self.mpr
  rintro ⟨r, h⟩ mem
  cases r with
  | binding b x =>
    have ne : b ≠ a := by rintro rfl; exact apart x h mem
    simp [ne]
  | _ => rfl

theorem Apart.bindings (apart : Apart start a) (s : Store) :
    (retain start s).activationRoots a = s.activationRoots a := by
  simp only [retain, Store.activationRoots, List.filterMap_append]
  suffices (start.roots.filterMap fun (r, _) => match r with
    | .binding b _ => if b == a then some r else none
    | _ => none) = [] by rw [this, List.append_nil]
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨r, h⟩ mem
  cases r with
  | binding b x =>
    have ne : b ≠ a := by rintro rfl; exact apart x h mem
    simp [ne]
  | _ => rfl

theorem Apart.held (apart : Apart start a) (s : Store) (copies : List Place) :
    (retain start s).held a copies = s.held a copies := by
  simp only [retain, Store.held, List.filterMap_append]
  suffices (start.roots.filterMap fun (r, h) => match r with
    | .binding b _ => if b == a && !copies.any (·.root == r) then some h else none
    | _ => none) = [] by rw [this, List.append_nil]
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨r, h⟩ mem
  cases r with
  | binding b x =>
    have ne : b ≠ a := by rintro rfl; exact apart x h mem
    simp [ne]
  | _ => rfl

/-- Only bindings introduced during execution contribute to the count. -/
theorem allocations_retain (m : M)
    (fresh : ∀ p ∈ m.store.roots, p.1 ∉ start.roots.map Prod.fst) :
    allocations { m with store := retain start m.store } start = allocations m := by
  let count := fun p : Root × Held => match p.2 with
    | .owned v => v.allocations
    | _ => 0
  let live := fun p : Root × Held =>
    if (start.roots.map Prod.fst).contains p.1 then 0 else count p
  have programCount : m.store.roots.map live = m.store.roots.map count := by
    apply List.map_congr_left
    intro p mem
    simp [live, fresh p mem]
  have callerCount : start.roots.map live = start.roots.map (fun _ => 0) := by
    apply List.map_congr_left
    intro p mem
    have prior := List.mem_map_of_mem (f := Prod.fst) mem
    simp [live, prior]
  change ((m.store.roots ++ start.roots).map live).sum = _
  rw [List.map_append, programCount, callerCount, List.sum_append]
  have zero (xs : List (Root × Held)) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, Nat.zero_add]
  rw [zero, Nat.add_zero]
  rfl

end Kernel.HeapCase
