module

public import Whitefoot.Delivery
public import Whitefoot.RowExpressions

/-! # The callee token at the point of a call or start

The declaration reading and the proof about the executed row use
the same occurrence, including the phase of a staged result list.
-/

@[expose] public section


namespace Kernel.DescribeProof

namespace CallEdges

/-- The statement whose first row a point's row is, where it makes a call: the
statement at the position, the one its second row carries out where it
moves a part, or the test of an atomic statement's guard (`guardTest`). -/
def Rowed (f : SourceFn) (pt : SourcePt) (s0 s : Tree) : Prop :=
  pt.phase = 0 ∧ partMove? (scopeAt f pt.pos) s0.stmt = none ∧ s = s0.stmt ∨
    pt.phase = afterPartMove ∧ (∃ m, partMove? (scopeAt f pt.pos) s0.stmt = some m ∧ s = m.stmt) ∨
    pt.phase = guardCallPhase ∧ s0.stmt.prod = "atomic_stmt" ∧ ∃ g,
      atomicGuard? s0.stmt = some g ∧ g.prod = "expr" ∧ s = guardTest g

end CallEdges

namespace EntryCalls

open CallEdges

/-- Where the row at the point `p` of the statement `s0` evaluates `e`: the
statement's first row, or a stage of its result list. -/
def Placed (prm : RowParams) (src : Source) (f : SourceFn) (p : SourcePt) (s0 e : Tree) : Prop :=
  (∃ s, Rowed f p s0 s ∧ RowCall s e) ∨
    ∃ es i second, listStage? prm src f.name s0.stmt p.phase = some (es, i, second) ∧
      listedExpr (scopeAt f p.pos) es i second = some e

/-- A lookup uses the token of the expression this row evaluates.
The caller name alone does not identify a binding. -/
def AtToken (prm : RowParams) (src : Source) (p : SourcePt) (offset : Nat) (path : List String) : Prop :=
  ∃ f s e ck c tok, src.fn? p.fn = some f ∧ stmtAt f.body p.pos = some s ∧
    Placed prm src f p s e ∧ e.kids = [.node "call" ck] ∧
    ck.find? (·.prod == "callee") = some c ∧ c.tokens.head? = some tok ∧
    tok.start = offset ∧ calleePath (c.tokens.length * 4 + 8) c = path

end EntryCalls
end Kernel.DescribeProof
