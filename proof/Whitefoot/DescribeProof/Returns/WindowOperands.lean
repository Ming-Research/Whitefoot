module

public import Whitefoot.DescribeProof.Returns.WindowEvaluation
public import Whitefoot.Safety

/-! # Reading the ordered operands at a retained-window entry -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

variable {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ}

def bindingAt (a : ArrivalAt σ) : String × σ.Ty × Bool → Option (RootEntry σ.toRelSetting)
  | (x, ty, _) =>
    match a.place x with
    | some p => (a.store.get? p).map fun h => { name := x, root := p.root, held := h, ty }
    | none => none

/-- A construction can have a range parameter, as in box_segments_filled.
Its elements are not separate window outputs, even for a singleton range. -/
theorem construction_places (met : EntryMeets σ sig a)
    (ranges : ∀ x ty, (x, ty, true) ∈ sig.params → ∃ mode, sig.ranges.lookup x = some mode) :
    windowPlaces (entryFrame σ sig a).roots = [] := by
  unfold windowPlaces
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  change e ∈ sig.params.filterMap (bindingAt a) at he
  obtain ⟨⟨x, ty, ref⟩, mem, binding⟩ := List.mem_filterMap.mp he
  obtain ⟨p, h, place, get, _, value, reference⟩ := met.1 x ty ref mem
  simp only [bindingAt, place, get, Option.map_some, Option.some.injEq] at binding
  subst e
  cases ref with
  | false =>
    obtain ⟨w, rfl⟩ := value rfl
    rfl
  | true =>
    obtain ⟨_, _, _, _, _, capture⟩ := reference rfl
    obtain ⟨mode, lookup⟩ := ranges x ty mem
    cases h with
    | owned => rfl
    | range => rfl
    | ref => simp [captureTyped, lookup] at capture

/-- The type of the value the machine reads, including the content
of a reference. A range is not a single window. -/
def operandType (σ : StateSetting) (p : String × σ.Ty × Bool) : Option σ.Ty :=
  if p.2.2 then σ.referent p.2.1 else some p.2.1

private theorem binding_operand (met : EntryMeets σ sig a)
    {x : String} {ty : σ.Ty} {ref : Bool} (mem : (x, ty, ref) ∈ sig.params)
    (one : ref = true → sig.ranges.lookup x = none) :
    ∃ e t w, bindingAt a (x, ty, ref) = some e ∧ operandType σ (x, ty, ref) = some t ∧
      storeOperand σ a.entry e = some (t, w) ∧ σ.typed w t = true := by
  obtain ⟨p, h, place, get, typed, value, reference⟩ := met.1 x ty ref mem
  refine ⟨{ name := x, root := p.root, held := h, ty }, ?_⟩
  cases ref with
  | false =>
    obtain ⟨w, rfl⟩ := value rfl
    refine ⟨ty, w, by simp [bindingAt, place, get], rfl, ?_, ((Bool.and_eq_true _ _).mp typed).2⟩
    simp [storeOperand]
  | true =>
    obtain ⟨_, q, t, _, referent, capture⟩ := reference rfl
    rw [one rfl] at capture
    cases h with
    | owned => cases capture
    | range => simp [captureTyped] at capture
    | ref target keys =>
      simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at capture
      obtain ⟨⟨_, same⟩, w, stored, fits⟩ := capture
      rw [beq_iff_eq.mp same] at stored
      refine ⟨t, w, by simp [bindingAt, place, get], referent, ?_, ((Bool.and_eq_true _ _).mp fits).2⟩
      simp [storeOperand, referent, stored]

/-- No failed binding is silently dropped by the entry frame's filter.
Both traversals have the order and length of the parameter list. -/
theorem entry_operands (met : EntryMeets σ sig a)
    (single : ∀ x ty, (x, ty, true) ∈ sig.params → sig.ranges.lookup x = none) :
    ∃ os, (entryFrame σ sig a).roots.mapM (storeOperand σ a.entry) = some os ∧
      os.all (fun x => σ.typed x.2 x.1) = true ∧
      sig.params.mapM (operandType σ) = some (os.map Prod.fst) ∧ os.length = sig.params.length := by
  suffices list : ∀ ps : List (String × σ.Ty × Bool), ps ⊆ sig.params →
      ∃ os, (ps.filterMap (bindingAt a)).mapM (storeOperand σ a.entry) = some os ∧
        os.all (fun x => σ.typed x.2 x.1) = true ∧
        ps.mapM (operandType σ) = some (os.map Prod.fst) ∧ os.length = ps.length from
    list sig.params (fun _ h => h)
  intro ps
  induction ps with
  | nil => exact fun _ => ⟨[], rfl, rfl, rfl, rfl⟩
  | cons p ps ih =>
    intro sub
    obtain ⟨x, ty, ref⟩ := p
    have mem := sub List.mem_cons_self
    obtain ⟨e, t, w, bound, typeAt, read, typed⟩ :=
      binding_operand met mem (by intro eq; subst ref; exact single x ty mem)
    obtain ⟨os, reads, valid, types, len⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    refine ⟨(t, w) :: os, ?_⟩
    simp [bound, List.mapM_cons, read, reads, typed, valid, typeAt, types, len]

private theorem owned_types {I : ChapterInput} {os : List (MT × Owned)}
    (valid : os.all (fun x => I.typed x.2 x.1) = true) :
    ∃ ts, os.mapM (fun x => MT.ownedTy? x.1) = some ts ∧ ts.map MT.owned = os.map Prod.fst := by
  induction os with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons o os ih =>
    obtain ⟨ty, w⟩ := o
    obtain ⟨fits, rest⟩ := Bool.and_eq_true _ _ |>.mp (show
      (I.typed w ty && os.all (fun x => I.typed x.2 x.1)) = true from valid)
    obtain ⟨ts, read, eq⟩ := ih rest
    cases ty with
    | owned t =>
      exact ⟨t :: ts, by rw [List.mapM_cons, read]; rfl, by simp [eq]⟩
    | _ => cases fits

/-- The same ordered list supplies both evaluator guards. The parameter
types after dereferencing are exactly the owned operand types. -/
theorem chapter_operands {I : ChapterInput} {sig : EntrySig I.chapterSetting}
    {a : ArrivalAt I.chapterSetting} (met : EntryMeets I.chapterSetting sig a)
    (single : ∀ x ty, (x, ty, true) ∈ sig.params → sig.ranges.lookup x = none) :
    ∃ (os : List (MT × Owned)) (ts : List Ty),
      (entryFrame I.chapterSetting sig a).roots.mapM (storeOperand I.chapterSetting a.entry) = some os ∧
      os.all (fun x => I.typed x.2 x.1) = true ∧
      os.mapM (fun x => MT.ownedTy? x.1) = some ts ∧
      sig.params.mapM (operandType I.chapterSetting) = some (ts.map MT.owned) ∧
      os.length = sig.params.length := by
  obtain ⟨os, read, valid, types, count⟩ := entry_operands met single
  obtain ⟨ts, owned, eq⟩ := owned_types (I := I) (os := os) valid
  exact ⟨os, ts, read, valid, owned, by rw [eq]; exact types, count⟩

end Kernel.DescribeProof.Returns
