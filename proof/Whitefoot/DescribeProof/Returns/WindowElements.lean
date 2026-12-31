module

public import Whitefoot.TypeProof.Domains
public import Whitefoot.DescribeProof.Returns.WindowOperands
public import Whitefoot.OpProof.WindowFacts

/-! # The element lookup at each reference ordinal of an admitted row -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open WinFacts

/-- The application types exclude a run as an owned element, including
inside the content of a box. This concerns types even at zero capacity. -/
def OwnedElements (ts : List Ty) : Prop :=
  ∀ t ∈ ts, ∀ u, (u = t ∨ boxContent t = some u) →
    ∀ e, winElem u = some e → (partMode e).isSome = true

variable {I : ChapterInput} {ts : List Ty}

theorem concrete_elements {inv : Inventory} (types : ∀ t ∈ ts, L3.Concrete inv t) :
    OwnedElements ts := by
  intro t mem u content e element
  have noRun := (types t mem).2.2.1
  have plain : ∀ b v, Ty.run b v ∉ u.withArgs := by
    rcases content with rfl | box
    · exact noRun
    unfold boxContent at box
    split at box <;> cases box
    intro b v h
    exact noRun b v (by simp [Ty.withArgs, Ty.withArgsList, h])
  cases e with
  | run b v =>
    unfold winElem at element
    split at element <;> cases element
    exact (plain b v (by simp [Ty.withArgs, Ty.withArgsList])).elim
  | _ => rfl

private theorem element_at (valid : OwnedElements ts) {t u : Ty} {s : WinShape}
    (mem : t ∈ ts) (content : u = t ∨ boxContent t = some u) (shape : shapeOf u = some s) :
    (I.element (.owned u)).isSome = true := by
  have el := valid t mem u content
  unfold shapeOf at shape
  split at shape <;> cases shape
  all_goals exact el _ rfl

theorem selectable_of_admits (I : ChapterInput) {row : WindowRow} (listed : row ∈ windowRows)
    (admits : (row.admits ts).isSome = true) (valid : OwnedElements ts) :
    I.selectableWindows row ts = true := by
  simp only [windowRows, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t, _, _, rfl, shape⟩ := placeBack_admits admits
    change ((I.element (.owned t)).isSome && true) = true
    rw [Bool.and_true]
    exact element_at valid List.mem_cons_self (.inl rfl) shape
  · obtain ⟨t, _, rfl, shape⟩ := takeBack_admits admits
    change ((I.element (.owned t)).isSome && true) = true
    rw [Bool.and_true]
    exact element_at valid List.mem_cons_self (.inl rfl) shape
  · obtain ⟨t, _, _, _, rfl, shape⟩ := insertAt_admits admits
    change ((I.element (.owned t)).isSome && true) = true
    rw [Bool.and_true]
    exact element_at valid List.mem_cons_self (.inl rfl) shape
  · obtain ⟨t, _, _, rfl, shape⟩ := removeAt_admits admits
    change ((I.element (.owned t)).isSome && true) = true
    rw [Bool.and_true]
    exact element_at valid List.mem_cons_self (.inl rfl) shape
  · obtain ⟨t, u, _, _, rfl, shape, other⟩ := append_admits admits
    change ((I.element (.owned t)).isSome && ((I.element (.owned u)).isSome && true)) = true
    rw [Bool.and_true, Bool.and_eq_true]
    exact ⟨element_at valid List.mem_cons_self (.inl rfl) shape,
      element_at valid (t := u) (by simp) (.inl rfl) other⟩
  · obtain ⟨t, u, _, _, rfl, shape, other⟩ := splitOff_admits admits
    change ((I.element (.owned t)).isSome && ((I.element (.owned u)).isSome && true)) = true
    rw [Bool.and_true, Bool.and_eq_true]
    exact ⟨element_at valid List.mem_cons_self (.inl rfl) shape,
      element_at valid (t := u) (by simp) (.inl rfl) other⟩
  · simp only [winGrow] at admits
    split at admits <;> try contradiction
    rename_i b c
    split at admits <;> try contradiction
    rename_i u inner
    split at admits <;> try contradiction
    rename_i ok
    have shape := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ok).1
    change ((boxContent b).any (fun t => (I.element (.owned t)).isSome) && true) = true
    rw [inner, Option.any_some, Bool.and_true]
    exact element_at valid List.mem_cons_self (.inr inner) shape
  · simp only [winGrowPaged] at admits
    split at admits <;> try contradiction
    rename_i b c
    split at admits <;> try contradiction
    rename_i u inner
    split at admits <;> try contradiction
    rename_i ok
    have shape := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ok).1
    change ((boxContent b).any (fun t => (I.element (.owned t)).isSome) && true) = true
    rw [inner, Option.any_some, Bool.and_true]
    exact element_at valid List.mem_cons_self (.inr inner) shape
  · obtain ⟨t, _, _, rfl, shape, _⟩ := placeFront_admits admits
    change ((I.element (.owned t)).isSome && true) = true
    rw [Bool.and_true]
    exact element_at valid List.mem_cons_self (.inl rfl) shape
  · obtain ⟨t, _, rfl, shape, _⟩ := takeFront_admits admits
    change ((I.element (.owned t)).isSome && true) = true
    rw [Bool.and_true]
    exact element_at valid List.mem_cons_self (.inl rfl) shape
  · obtain ⟨t, _, rfl, shape⟩ := clear_admits admits
    change ((I.element (.owned t)).isSome && true) = true
    rw [Bool.and_true]
    exact element_at valid List.mem_cons_self (.inl rfl) shape
  · rfl

end Kernel.DescribeProof.Returns
