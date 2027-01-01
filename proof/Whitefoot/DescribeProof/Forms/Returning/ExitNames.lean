module

public import Whitefoot.SourceStarts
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
  · dsimp only
    split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact continues_mk
        · exact continues_nil

private theorem many_exit (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (fn : SourceFn) (pos : SPos) {s : Tree} (kind : s.prod = "return_stmt")
    (many : 2 ≤ (s.kids.filter (·.prod == "expr")).length) :
    statementExit prm sp src fn pos s =
      (sp.declared fn.name).map fun _ => { value := s!"{pos}.0 {"values"}", info := { mayHold := none } } := by
  simp only [statementExit, kind, beq_self_eq_true, ↓reduceIte]
  split
  · next e eq => rw [eq] at many; simp at many
  · cases sp.declared fn.name <;> rfl

/-- Both spellings have several results, even when the whole-statement
rewrite would save different operands from the individual items. -/
theorem staged_counts {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {bound : List (String × Owned)} {pos : SPos} (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (stands : stmtAt fn.body pos = some s0) (listed : (stagedList? prm src fn.name s0.stmt).isSome = true) :
    s0.stmt.prod = "return_stmt" ∧ 2 ≤ (s0.stmt.kids.filter (·.prod == "expr")).length ∧
      2 ≤ ((RootTypes.rowStmt fn pos s0).kids.filter (·.prod == "expr")).length := by
  have kind : s0.stmt.prod = "return_stmt" := by
    apply Classical.byContradiction
    intro other
    simp [stagedList?, other] at listed
  have many : 2 ≤ (s0.stmt.kids.filter (·.prod == "expr")).length := by
    unfold stagedList? at listed
    simp only [kind, beq_self_eq_true, ↓reduceIte] at listed
    split at listed
    · next test => exact of_decide_eq_true (Bool.and_eq_true_iff.mp test).1
    · cases listed
  have count : 2 ≤ ((RootTypes.rowStmt fn pos s0).kids.filter (·.prod == "expr")).length := by
    cases raw : partMove? (scopeAt fn pos) s0.stmt with
    | none => rw [RootTypes.rowStmt_none raw]; exact many
    | some m =>
      have root := RootTypes.root_of (RootTypes.stmt_derived reads hf stands)
      obtain ⟨_, es, stmt, _, all⟩ := RootTypes.partMove_restored raw fun e he => RootTypes.row_written root he
      rw [RootTypes.rowStmt_some raw, stmt, SourceStarts.return_refill kind]
      exact Nat.le_trans many (Nat.le_of_eq (SourceStarts.refill_count (is := (·.prod == "expr")) s0.stmt.kids es
        (fun e he => by simpa using all e he)).symm)
  exact ⟨kind, many, count⟩

/-- Packing a staged list names the same exit as the source row. -/
theorem staged_exit {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {bound : List (String × Owned)} {pos : SPos} (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (stands : stmtAt fn.body pos = some s0) (listed : (stagedList? prm src fn.name s0.stmt).isSome = true) :
    statementExit prm sp src fn pos (RootTypes.rowStmt fn pos s0) = statementExit prm sp src fn pos s0.stmt := by
  obtain ⟨kind, many, count⟩ := staged_counts reads hf stands listed
  exact (many_exit prm sp src fn pos ((RootTypes.rowStmt_prod fn pos s0).trans kind) count).trans
    (many_exit prm sp src fn pos kind many).symm

theorem symEdges_exit {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (stands : stmtAt fn.body pt.pos = some s0) :
    ExitsAs (statementExit prm sp src fn pt.pos (RootTypes.rowStmt fn pt.pos s0))
      (symEdgesOf prm sp src fn pt) := by
  unfold symEdgesOf
  simp only [stands]
  split
  · exact list_exits _ _ _ _ _ _ _ _
  · cases move : statementMove? prm src fn.name (scopeAt fn pt.pos) s0.stmt with
    | none =>
      unfold statementMove? at move
      split at move
      · next listed =>
        rw [staged_exit reads hf stands listed]
        exact stmtEdges_exit _ _ _ _ _
      · rw [RootTypes.rowStmt_none move]
        exact stmtEdges_exit _ _ _ _ _
    | some m =>
      rw [RootTypes.rowStmt_some (statementMove_some move)]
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
  exact ⟨_, symEdges_exit reads hf (pt := e.src) stands e edge _ exit, rfl⟩

end Kernel.FormsProof
