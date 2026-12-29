import Whitefoot.StateCode
import Whitefoot.ChapterSettingProof.Stored

/-! # Evaluation and output count for retained windows -/

namespace Kernel.DescribeProof.Returns

/-- Additional evidence for a retained-window operation. Use this with
the original row check at the same entry and return. -/
def completeWindows (σ : StateSetting) (op : String) (before : Store)
    (params : List (RootEntry σ.toRelSetting)) : Bool :=
  (storeGives σ op before params).any fun out => out.1.length == (windowPlaces params).length

theorem window_outputs {σ : StateSetting} {name op : String} {before after : Store}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (selected : σ.rowOp name = some op)
    (complete : completeWindows σ op before params = true)
    (ran : rowExecuted σ name params result before after = true) :
    ∃ ws r, storeGives σ op before params = some (ws, r) ∧
      ws.length = (windowPlaces params).length ∧ ownedOf (some result.held) = some r ∧
      ∀ i p, (windowPlaces params)[i]? = some p →
        ∃ w, ws[i]? = some w ∧ ownedAt after p = some w := by
  unfold completeWindows at complete
  generalize ev : storeGives σ op before params = value at complete
  cases value with
  | none => contradiction
  | some out =>
    obtain ⟨ws, r⟩ := out
    have count : ws.length = (windowPlaces params).length := eq_of_beq complete
    simp only [rowExecuted, selected, ev, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at ran
    refine ⟨ws, r, ev, count, ran.1, ?_⟩
    intro i p place
    have lt : i < ws.length := by rw [count]; exact (List.getElem?_eq_some_iff.mp place).1
    have atSlot := List.getElem?_eq_getElem lt
    have pair : (p, ws[i]) ∈ (windowPlaces params).zip ws :=
      List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.mpr ⟨place, atSlot⟩)
    exact ⟨_, atSlot, of_decide_eq_true (List.all_eq_true.mp ran.2 _ pair)⟩

/-- Pass the successful machine result through the chapter evaluator.
The count comes from the writes, independently of the zipped row check. -/
theorem stored_windows {I : ChapterInput} {op : String} {before : Store}
    {params : List (RootEntry I.chapterSetting.toRelSetting)} {os : List (MT × Owned)}
    {row : WindowRow} {ts : List Ty} {out : WinResult}
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (operands : params.mapM (storeOperand I.chapterSetting before) = some os)
    (typed : os.all (fun x => I.typed x.2 x.1) = true)
    (types : os.mapM (fun x => MT.ownedTy? x.1) = some ts)
    (admits : (row.admits ts).isSome = true) (elements : I.selectableWindows row ts = true)
    (ev : row.eval Layouts.machine ts (os.map (·.2)) = some out)
    (count : out.windows.length = (windowPlaces params).length) :
    storeGives I.chapterSetting op before params = some (out.windows, out.result) ∧
      completeWindows I.chapterSetting op before params = true := by
  have gives : storeGives I.chapterSetting op before params = some (out.windows, out.result) := by
    unfold storeGives
    rw [operands, Option.bind_some]
    change I.rowStored op os = _
    rw [ChapterInput.stored_eval found typed types admits elements, ev]
    rfl
  refine ⟨gives, ?_⟩
  simp [completeWindows, gives, count]

end Kernel.DescribeProof.Returns
