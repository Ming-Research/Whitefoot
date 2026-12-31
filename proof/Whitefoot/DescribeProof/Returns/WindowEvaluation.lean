module

public import Whitefoot.StateCode
public import Whitefoot.ChapterSettingProof.Stored
public import Whitefoot.DescribeStatements.SuppliedTables

/-! # Evaluation and output count for retained windows -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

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
    rw [operands]
    change I.rowStored op os = _
    rw [ChapterInput.stored_eval found typed types admits elements, ev]
    rfl
  refine ⟨gives, ?_⟩
  simp [completeWindows, gives, count]

end Kernel.DescribeProof.Returns
