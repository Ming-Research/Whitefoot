module

public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.RootTypes.Rowed

/-!
# The name read by every exit at a position (#2124)

A list stage never exits. For a part move, the first row only holds
operands and the second adds leaves without changing the exit. Thus the
same statement supplies the name at all phases of the return.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting} {fn : SourceFn} {pt : SourcePt} {s0 : Tree}

private theorem list_exits (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) {x : Option SymExit} :
    ExitsAs x (listEdges prm sp src fn pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, ExitsAs x (value rd e leaves) := by
    intro rd e leaves
    simp only [value]
    split
    · split
      · exact continues_mk
      · exact continues_nil
    · split
      · exact continues_map _ (fun _ => rfl) continues_mk
      · exact continues_nil
    · exact continues_nil
    · split
      · exact continues_mk
      · exact continues_nil
  split
  · exact continues_nil
  · split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact continues_mk
        · exact continues_nil

theorem symEdges_exit (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (stands : stmtAt fn.body pt.pos = some s0) :
    ExitsAs (statementExit prm sp src fn pt.pos (RootTypes.rowStmt fn pt.pos s0))
      (symEdgesOf prm sp src fn pt) := by
  unfold symEdgesOf
  simp only [stands]
  split
  · exact list_exits _ _ _ _ _ _ _ _
  · cases move : partMove? (scopeAt fn pt.pos) s0.stmt with
    | none =>
      rw [RootTypes.rowStmt_none move]
      exact stmtEdges_exit _ _ _ _ _
    | some m =>
      rw [RootTypes.rowStmt_some move]
      dsimp only
      split
      · split
        · intro e mem
          obtain rfl := List.mem_singleton.1 mem
          intro x eq
          cases eq
        · exact continues_nil
      · split
        · refine continues_map _ ?_ (stmtEdges_exit _ _ _ _ _)
          intro e
          split <;> rfl
        · exact stmtEdges_exit _ _ _ _ _

theorem exit_name {R : Reader} {src : SourceProgram} {pos : SPos}
    (reads : R.Reads src) (hf : fn ∈ (R.source src).fns) (stands : stmtAt fn.body pos = some s0)
    {y : ExitPoint (R.setting src)} (mem : y ∈ (R.symbolic src).exits)
    (named : y.point.fn = fn.name) (here : y.point.pos = pos) :
    ∃ x, statementExit (R.params src) (R.stateParams src) (R.source src) fn pos (RootTypes.rowStmt fn pos s0) =
      some x ∧ y.value = x.value := by
  obtain ⟨e, edge, atPos, exit⟩ := ending_at reads hf mem named
  have at_ : e.src.pos = pos := atPos.trans here
  rw [← at_] at stands ⊢
  exact ⟨_, symEdges_exit _ _ _ (pt := e.src) stands e edge _ exit, rfl⟩

end Kernel.FormsProof
