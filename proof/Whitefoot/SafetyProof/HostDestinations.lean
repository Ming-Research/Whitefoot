import Whitefoot.SafetyProof.SourceFirst

namespace Kernel.MemberEntry

/-- A later write needs the shape of its proper ancestors. Replacing the
slot itself, even by a different value, does not change those ancestors. -/
theorem Writable.afterPut {s u : Store} {p q : Place} {allowed : List ObjId}
    {h : Option Held} {v : Owned} (ready : Writable s allowed q (.owned v))
    (put : s.put p h = some u)
    (kept : p.covers q = true → q.path.length ≤ p.path.length) :
    Writable u allowed q (.owned v) := by
  refine ⟨(PlaceFrame.put_exists_of_not_above put kept).trans ready.1, ready.2.1, ?_⟩
  have same : s.selectsEntry q = u.selectsEntry q := by
    by_cases empty : q.path = []
    · simp [Store.selectsEntry, empty]
    apply StorePut.entryKept put
    cases above : p.covers ⟨q.root, q.path.dropLast⟩ with
    | false => rfl
    | true =>
      have le := kept (ov_covers_trans above (StorePut.parentCovers q))
      have len : p.path.length ≤ q.path.dropLast.length := (ov_covers_iff.mp above).2.length_le
      rw [List.length_dropLast] at len
      have pos := List.length_pos_iff.mpr empty
      omega
  change u.takesAt q v = true
  rw [Store.takesAt, ← same]
  exact ready.2.2

/-- The earlier writes are compared with the remaining places after
redirection. No comparison of the values of two writes is needed. -/
theorem HostSlots.ofOrdered {σ : StateSetting} {child : Strand SourcePt} {dest : Place}
    {result : σ.Ty} {targets : List (Place × σ.Ty)} {t : Store}
    (last : ∀ v, typedHeld σ (.owned v) result = true → Writable t child.writes dest (.owned v))
    (initial : ∀ x ∈ targets, ∀ v, typedHeld σ (.owned v) x.2 = true →
      Writable t child.writes (child.reached x.1) (.owned v))
    (preserve : ∀ x ∈ targets, (child.reached x.1).covers dest = true →
      dest.path.length ≤ (child.reached x.1).path.length)
    (order : targets.Pairwise fun x y => (child.reached x.1).covers (child.reached y.1) = true →
      (child.reached y.1).path.length ≤ (child.reached x.1).path.length) :
    HostSlots σ child dest result targets t := by
  induction targets generalizing t with
  | nil => exact last
  | cons x xs ih =>
    obtain ⟨p, ty⟩ := x
    obtain ⟨front, tail⟩ := List.pairwise_cons.mp order
    refine ⟨last, fun v fit => ⟨initial _ List.mem_cons_self v fit, ?_⟩⟩
    intro u put
    exact ih (fun w hw => (last w hw).afterPut put (preserve _ List.mem_cons_self))
      (fun y hy w hw => (initial y (List.mem_cons_of_mem _ hy) w hw).afterPut put (front y hy))
      (fun y hy => preserve y (List.mem_cons_of_mem _ hy)) tail

#print axioms HostSlots.ofOrdered

end Kernel.MemberEntry
