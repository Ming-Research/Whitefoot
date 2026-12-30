import Whitefoot.ChapterSettingProof.WindowSelection
import Whitefoot.Prelude.LinkedWindows
import Whitefoot.StateProof.Entry
import Whitefoot.Safety

/-! # The entry operands of an executed window operation -/

namespace Kernel.ChapterInput

variable {I : ChapterInput} {sig : EntrySig I.chapterSetting} {a : ArrivalAt I.chapterSetting}

private theorem entry_held (met : EntryMeets I.chapterSetting sig a)
    {e : RootEntry I.relSetting} (mem : e ∈ (entryFrame I.chapterSetting sig a).roots) :
    typedHeld I.chapterSetting e.held e.ty = true ∧
    ∀ p ks, e.held = .ref p ks → ∃ ty v, I.chapterSetting.referent e.ty = some ty ∧
      ownedAt a.entry p = some v ∧ typedHeld I.chapterSetting (.owned v) ty = true := by
  obtain ⟨⟨x, ty, ref⟩, param, _, place, located, got, _, type⟩ :=
    StateProof.entryFrame_name mem
  obtain ⟨q, h, at_, held, typed, value, capture⟩ := met.1 x ty ref param
  obtain rfl := Option.some.inj (located.symm.trans at_)
  obtain rfl := Option.some.inj (got.symm.trans held)
  rw [type]
  refine ⟨typed, ?_⟩
  intro p ks eq
  cases ref with
  | false =>
    obtain ⟨_, own⟩ := value rfl
    rw [eq] at own
    cases own
  | true =>
    obtain ⟨_, _, rty, _, referent, cap⟩ := capture rfl
    rw [eq] at cap
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at cap
    obtain ⟨⟨_, same⟩, v, found, fit⟩ := cap
    rw [beq_iff_eq.mp same] at found
    exact ⟨rty, v, referent, found, fit⟩

private theorem operand_type (met : EntryMeets I.chapterSetting sig a)
    {e : RootEntry I.relSetting} (mem : e ∈ (entryFrame I.chapterSetting sig a).roots)
    {o : MT × Owned} (read : storeOperand I.chapterSetting a.entry e = some o) :
    I.typed o.2 o.1 = true ∧ o.1.ownedTy? = some (Prelude.actualType e.ty) := by
  obtain ⟨typed, target⟩ := entry_held met mem
  cases held : e.held with
  | range => simp [storeOperand, held] at read
  | owned w =>
    rw [held] at typed
    simp only [typedHeld, Bool.and_eq_true] at typed
    have fit : I.typed w e.ty = true := typed.2
    have eq : (e.ty, w) = o := by simpa [storeOperand, held] using read
    subst o
    refine ⟨fit, ?_⟩
    change MT.ownedTy? e.ty = _
    generalize e.ty = t at fit ⊢
    cases t <;> first | rfl | cases fit
  | ref p ks =>
    obtain ⟨ty, v, referent, got, fit⟩ := target p ks held
    have eq : (ty, v) = o := by simpa [storeOperand, held, referent, got] using read
    subst o
    simp only [typedHeld, Bool.and_eq_true] at fit
    refine ⟨fit.2, ?_⟩
    change MT.ownedTy? ty = _
    generalize e.ty = t at referent ⊢
    cases t with
    | ref k => cases k <;> cases referent <;> rfl
    | owned | unread => cases referent

/-- No assumption on the result of the row, or on the clause reads of
the caller. A successful storeOperand list keeps parameter order. -/
theorem entry_operand_types (met : EntryMeets I.chapterSetting sig a) {os : List (MT × Owned)}
    (read : (entryFrame I.chapterSetting sig a).roots.mapM (storeOperand I.chapterSetting a.entry) = some os) :
    os.all (fun x => I.typed x.2 x.1) = true ∧
      os.mapM (fun x => MT.ownedTy? x.1) =
        some ((entryFrame I.chapterSetting sig a).roots.map fun p => Prelude.actualType p.ty) := by
  suffices ∀ ps : List (RootEntry I.relSetting), (∀ p ∈ ps, p ∈ (entryFrame I.chapterSetting sig a).roots) →
      ∀ ys : List (MT × Owned), ps.mapM (storeOperand I.chapterSetting a.entry) = some ys →
        ys.all (fun x => I.typed x.2 x.1) = true ∧
        ys.mapM (fun x => MT.ownedTy? x.1) = some (ps.map fun p => Prelude.actualType p.ty) from
    this _ (fun _ mem => mem) os read
  intro ps
  induction ps with
  | nil =>
    intro _ ys eq
    cases Option.some.inj eq
    exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    intro mem ys eq
    rw [List.mapM_cons] at eq
    obtain ⟨o, head, eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨rest, tail, eq⟩ := Option.bind_eq_some_iff.mp eq
    cases Option.some.inj eq
    obtain ⟨fit, ty⟩ := operand_type met (mem p (List.mem_cons_self ..)) head
    obtain ⟨fits, types⟩ := ih (fun x hx => mem x (List.mem_cons_of_mem _ hx)) rest tail
    constructor
    · simp only [List.all_cons, fit, fits, Bool.and_self]
    · rw [List.mapM_cons, types, ty]
      rfl

end Kernel.ChapterInput
