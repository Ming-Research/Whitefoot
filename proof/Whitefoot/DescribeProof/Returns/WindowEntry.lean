module

public import Whitefoot.DescribeProof.Returns.WindowElements

/-! # The retained operation at the same entry as its operands -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

/-- Values read by the machine, without the type annotations used by
the state chapter. A range cannot supply one owned window. -/
def windowValue (s : Store) : Held → Option Owned
  | .owned w => some w
  | .ref p _ => ownedAt s p
  | .range .. => none

theorem operand_values {σ : StateSetting} {s : Store} {params : List (RootEntry σ.toRelSetting)}
    {os : List (σ.Ty × Owned)} (read : params.mapM (storeOperand σ s) = some os) :
    (params.map (·.held)).mapM (windowValue s) = some (os.map Prod.snd) := by
  induction params generalizing os with
  | nil => cases read; rfl
  | cons e es ih =>
    rw [List.mapM_cons] at read
    cases first : storeOperand σ s e with
    | none => simp [first] at read
    | some pair =>
      cases tail : es.mapM (storeOperand σ s) with
      | none => simp [first, tail] at read
      | some rest =>
        simp [first, tail] at read
        subst os
        have value : windowValue s e.held = some pair.2 := by
          cases held : e.held with
          | owned w =>
            simp [storeOperand, held] at first
            subst pair
            rfl
          | range => simp [storeOperand, held] at first
          | ref p ks =>
            cases ty : σ.referent e.ty with
            | none => simp [storeOperand, held, ty] at first
            | some t =>
              simp only [storeOperand, held, ty] at first
              obtain ⟨w, atPlace, rfl⟩ := Option.map_eq_some_iff.mp first
              exact atPlace
        rw [List.map_cons, List.mapM_cons, value, ih tail]
        rfl

/-- Once execution supplies the values, result and count, the entry
gives all typed operands in that order. No row agreement is assumed. -/
theorem entry_windows {I : ChapterInput} {sig : EntrySig I.chapterSetting}
    {a : ArrivalAt I.chapterSetting} {op : String} {row : WindowRow}
    {ts : List Ty} {vs : List Owned} {out : WinResult}
    (met : EntryMeets I.chapterSetting sig a)
    (single : ∀ x ty, (x, ty, true) ∈ sig.params → sig.ranges.lookup x = none)
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (boundary : sig.params.mapM (operandType I.chapterSetting) = some (ts.map MT.owned))
    (concrete : ∀ t ∈ ts, L3.Concrete I.inv t)
    (admits : (row.admits ts).isSome = true)
    (values : ((entryFrame I.chapterSetting sig a).roots.map (·.held)).mapM (windowValue a.entry) = some vs)
    (ran : row.eval Layouts.machine ts vs = some out)
    (count : out.windows.length = (windowPlaces (entryFrame I.chapterSetting sig a).roots).length) :
    storeGives I.chapterSetting op a.entry (entryFrame I.chapterSetting sig a).roots =
      some (out.windows, out.result) ∧
    completeWindows I.chapterSetting op a.entry (entryFrame I.chapterSetting sig a).roots = true := by
  obtain ⟨os, tys, read, typed, types, names, _⟩ := chapter_operands met single
  have eq := Option.some.inj (names.symm.trans boundary)
  obtain rfl := (List.map_inj_right (f := MT.owned) (fun _ _ => MT.owned.inj)).mp eq
  have actual := Option.some.inj ((operand_values read).symm.trans values)
  rw [← actual] at ran
  exact stored_windows found read typed types admits
    (selectable_of_admits I (List.mem_of_find?_eq_some found) admits (concrete_elements concrete)) ran count

end Kernel.DescribeProof.Returns
