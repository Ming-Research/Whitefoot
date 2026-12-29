import Whitefoot.DescribeProof.Forms.Landing
import Whitefoot.DescribeProof.RootTypes.Rowed

/-!
# Reading the statement at an exit (part L8, #2189)

A list stage only computes one component. A part move can end the
activation on its second row, where the statement reads the held values.
The exit description uses that statement even after the scopes are left.
-/

namespace Kernel.DescribeProof.CalleeEnds

open FormsProof RootTypes

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {f : SourceFn} {pt : SourcePt} {s0 : Tree}

theorem list_continues {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool}
    {allowed : Option SymExit} :
    ExitsAs allowed (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have each : ∀ reads e leaves, ExitsAs allowed (value reads e leaves) := by
    intro reads e leaves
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
    · exact each _ _ _
    · split
      · exact each _ _ _
      · split
        · exact continues_mk
        · exact continues_nil

theorem row_exit (here : stmtAt f.body pt.pos = some s0) :
    ExitsAs (statementExit prm sp src f pt.pos (RootTypes.rowStmt f pt.pos s0)) (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  rw [here]
  dsimp only
  split
  · exact list_continues
  · split
    · next plain =>
      rw [rowStmt_none plain]
      exact stmtEdges_exit _ _ _ _ _
    · next m moved =>
      simp only [RootTypes.rowStmt, moved]
      split
      · split
        · intro e he x eq
          cases List.mem_singleton.1 he
          cases eq
        · exact continues_nil
      · split
        · apply continues_map
          · intro e
            cases e.call <;> rfl
          · exact stmtEdges_exit (pt := { pt with phase := 0 }) _ _ _ _ _
        · exact stmtEdges_exit _ _ _ _ _

theorem recorded_exit {R : Reader} {program : SourceProgram} (reads : R.Reads program)
    (hf : f ∈ (R.source program).fns) {x : ExitPoint (R.setting program)}
    (hx : x ∈ (R.symbolic program).exits) (same : x.point.fn = f.name)
    (here : stmtAt f.body x.point.pos = some s0) :
    statementExit (R.params program) (R.stateParams program) (R.source program) f x.point.pos
      (RootTypes.rowStmt f x.point.pos s0) = some ⟨x.value, x.info⟩ := by
  obtain ⟨e, he, pos, exit⟩ := ending_at reads hf hx same
  rw [← pos] at here ⊢
  exact row_exit here e he _ exit

end Kernel.DescribeProof.CalleeEnds
