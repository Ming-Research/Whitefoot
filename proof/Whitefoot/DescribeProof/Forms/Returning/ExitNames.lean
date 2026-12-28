import Whitefoot.DescribeProof.Forms.Landing
import Whitefoot.DescribeProof.RootTypes.Rowed

/-!
# The name read by every exit at a position (#2124)

A list stage never exits. For a part move, the first row only holds
operands and the second adds leaves without changing the exit. Thus the
same statement supplies the name at all phases of the return.
-/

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
      · exact exits_mk
      · exact exits_nil
    · split
      · exact exits_map _ (fun _ => rfl) exits_mk
      · exact exits_nil
    · exact exits_nil
    · split
      · exact exits_mk
      · exact exits_nil
  split
  · exact exits_nil
  · split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact exits_mk
        · exact exits_nil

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
          exact .inl rfl
        · exact exits_nil
      · split
        · refine exits_map _ ?_ (stmtEdges_exit _ _ _ _ _)
          intro e
          split <;> rfl
        · exact stmtEdges_exit _ _ _ _ _

theorem exit_name {R : Reader} {src : SourceProgram} {pos : SPos}
    (reads : R.Reads src) (hf : fn ∈ (R.source src).fns) (stands : stmtAt fn.body pos = some s0)
    {y : ExitPoint (R.setting src)} (mem : y ∈ (R.symbolic src).exits)
    (named : y.point.fn = fn.name) (here : y.point.pos = pos) :
    ∃ x, statementExit (R.params src) (R.stateParams src) (R.source src) fn pos (RootTypes.rowStmt fn pos s0) =
      some x ∧ y.value = x.value := by
  rw [symbolic_exits] at mem
  obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨settled, eq⟩ := part_exits R src g
  rw [eq] at mem
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  obtain ⟨e, he, name, atPos, x, exit, value⟩ := exits_at entry mem
  obtain ⟨edge, gfn, _⟩ := edge_from (R := R) (src := src) (.inr he)
  have same : g = fn := same_of_nodup_map reads.functionKeys g hg fn hf
    (gfn.symm.trans (name.symm.trans named))
  subst g
  have at_ : e.src.pos = pos := atPos.symm.trans here
  rw [← at_] at stands ⊢
  rcases symEdges_exit _ _ _ (pt := e.src) stands e edge with no | out
  · rw [exit] at no
    cases no
  exact ⟨x, out.symm.trans exit, value⟩

end Kernel.FormsProof
