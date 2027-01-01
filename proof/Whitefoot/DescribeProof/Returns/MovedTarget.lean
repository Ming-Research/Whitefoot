module

public import Whitefoot.DescribeProof.Returns.Taken
public import Whitefoot.DescribeProof.Returns.TargetWords
public import Whitefoot.DescribeProof.WaysKept.Written

/-!
# The writes of a call beside the target it is written back to

Every place a call writes lies under what one of the parameters it writes refers to. Where
the row took the target's value before it entered the callee, those referents are apart
from the target, so each write is (`call_beside`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites _root_.Kernel.WaysKept

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {rt : Root → Option T} {st : State σ} {info : CallInfo σ}
  {v : SValuation} {s : Store} {sent : List (RootEntry σ.toRelSetting)} {dest : Place}

theorem call_beside (wf : StateProof.Extend.WF st) (formed : info.formedIn st = true) (args : ReturnArgs σ st info v sent)
    (passed : ∀ e ∈ sent, (∃ row, (e.name, row) ∈ σ.rowWrites info.callee) → ∀ q ∈ heldPlaces e.held,
      (RowEdit.addressTy tc s rt q).isSome = true ∧ dest.overlaps q = false) :
    WrittenBeside tc s rt (Listed (callPlaces σ st info v s)) dest := by
  rintro d ⟨name, mem⟩
  obtain ⟨e, he, row, written, q, hq, over⟩ := written_argument wf formed args mem
  obtain ⟨typed, off⟩ := passed e he ⟨row, written⟩ q hq
  exact ⟨q, over, typed, off⟩

end Kernel.DescribeProof.Returns
