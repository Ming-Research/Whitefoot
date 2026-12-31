module

public import Whitefoot.DescribeProof.RootTypes.Roots
public import Whitefoot.DescribeProof.RootTypes.Wants

/-!
# The argument of a call that makes an object (part L8, #2123)

Such a call is the one expression of its statement's row, and its arguments are
atoms of the statement's own. The reading types each at the statement's position,
as it types the call (`object_argument`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.RootTypes

/-- A call that is an expression of a statement's row is typed with the statement,
and so are its arguments, which are atoms. -/
theorem call_operands {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns)
    {pos : SPos} {s0 : Tree} (here : pos ∈ fnPositions f) (stands : stmtAt f.body pos = some s0)
    (named : s0.stmt.prod ≠ "") (free : s0.stmt.prod ∉ guardNames) {e : Tree} (mem : e ∈ rowExprs s0.stmt)
    {ck : List Tree} (kids : e.kids = [.node "call" ck]) :
    Own s0.stmt (.node "call" ck) ∧ (pos, e) ∈ typedExprs f ∧
      ∀ a ∈ (callArgs ck).map (·.2), (∃ ak, a = .node "atom" ak) ∧ (pos, atomExpr a) ∈ typedExprs f := by
  have R := root_of (stmt_derived reads hf stands)
  have typed : ∀ {x}, x ∈ typedTrees s0.stmt → (pos, x) ∈ typedExprs f := fun h =>
    Listed.typed_at here stands (by rw [Listed.no_guard named (no_when R.derived free)]; exact h)
  have S : Sourced s0.stmt e := by
    rcases row_sourced R mem with S | ⟨w, k, _, _, _, rfl⟩
    · exact S
    · simp [Tree.kids] at kids
  have shape : e = atomExpr (.node "call" ck) := by
    obtain ⟨ks, eq⟩ := node_of (row_written R mem).prod (by decide)
    rw [eq] at kids ⊢
    have kids : ks = [.node "call" ck] := kids
    rw [kids]
    rfl
  have operands : operandsOf e = (callArgs ck).map (·.2) := by
    unfold operandsOf
    rw [kids]
    rfl
  have own := S.own (.node "call" ck) (by rw [kids]; exact List.mem_cons_self) (show "call" ∈ exprNames by decide)
  refine ⟨own, ?_, fun a ha => ?_⟩
  · rw [shape]
    exact typed (Listed.trees_atom own (.inr rfl))
  · obtain ⟨own, is⟩ := operands_own R S a (by rw [operands]; exact ha)
    exact ⟨node_of is (by decide), typed (Listed.trees_atom own (.inl is))⟩

/-- An expression of a statement's row that makes an object or shares a handle is
typed with the statement, and so are its arguments, which are atoms. -/
theorem object_argument {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns)
    {pos : SPos} {s0 : Tree} (here : pos ∈ fnPositions f) (stands : stmtAt f.body pos = some s0)
    (named : s0.stmt.prod ≠ "") (free : s0.stmt.prod ∉ guardNames) {e : Tree} (mem : e ∈ rowExprs s0.stmt)
    {op : ObjectOp} {as : List Tree} (object : objectOf prm src e = some (op, as)) :
    (pos, e) ∈ typedExprs f ∧ ∀ a ∈ as, (∃ ak, a = .node "atom" ak) ∧ (pos, atomExpr a) ∈ typedExprs f := by
  obtain ⟨ck, kids, args⟩ : ∃ ck, e.kids = [.node "call" ck] ∧ as = (callArgs ck).map (·.2) := by
    unfold objectOf at object
    split at object
    · next ck kids =>
      split at object
      · cases object
      · split at object
        · cases object
          exact ⟨ck, kids, rfl⟩
        · cases object
    · cases object
  subst args
  exact (call_operands reads hf here stands named free mem kids).2

end FormsProof

end Kernel
