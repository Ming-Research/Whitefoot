module

public import Whitefoot.DescribeProof.Formed.Edges

/-!
# The statement a position's rows run

It is the position's own, or what a part move leaves of it.
-/

@[expose] public section

namespace Kernel.DescribeProof.RootTypes

open _root_.Kernel.DescribeProof.Formed (partMove_prod)

variable {f : SourceFn} {m : PartMove} {pos : SPos} {s0 : Tree}

/-- The statement of a position's rows: what a part move leaves of it, or its
own. -/
def rowStmt (f : SourceFn) (pos : SPos) (s0 : Tree) : Tree :=
  match partMove? (scopeAt f pos) s0.stmt with
  | some m => m.stmt
  | none => s0.stmt

theorem rowStmt_none (h : partMove? (scopeAt f pos) s0.stmt = none) : rowStmt f pos s0 = s0.stmt := by
  unfold rowStmt
  rw [h]

theorem rowStmt_some (h : partMove? (scopeAt f pos) s0.stmt = some m) : rowStmt f pos s0 = m.stmt := by
  unfold rowStmt
  rw [h]

theorem rowStmt_prod (f : SourceFn) (pos : SPos) (s0 : Tree) : (rowStmt f pos s0).prod = s0.stmt.prod := by
  cases h : partMove? (scopeAt f pos) s0.stmt with
  | none => rw [rowStmt_none h]
  | some m => rw [rowStmt_some h, partMove_prod h]

end Kernel.DescribeProof.RootTypes
