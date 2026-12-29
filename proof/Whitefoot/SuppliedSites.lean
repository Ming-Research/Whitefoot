import Whitefoot.Delivery
import Whitefoot.Rows

/-! # The callee token at the point of a call or start

The declaration reading and the proof about the executed row use
the same occurrence, including the phase of a staged result list.
-/

namespace Kernel.DescribeProof

/-- The expression `e` is one whose call the first row of the statement `s`
makes, by the statement's form. -/
inductive RowCall (s : Tree) : Tree → Prop
  | tuple {c : Tree} (kind : s.prod = "let_stmt") (form : (formOf s).map (·.2) = some "tuple")
      (call : s.kids.find? (·.prod == "call") = some c) : RowCall s (.node "expr" [c])
  | value {v e : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = some v)
      (expr : v.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | bound {rhs e : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = none)
      (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
      (expr : rhs.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | passed {rhs e : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = none)
      (right : s.kids.find? (·.prod == "propagate_let_rhs") = some rhs)
      (expr : rhs.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | tested {e : Tree} (kind : s.prod = "if_stmt" ∨ s.prod = "match_stmt" ∨ s.prod = "value_if" ∨ s.prod = "value_match")
      (expr : s.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | assigned {e : Tree} (kind : s.prod = "set_stmt") (expr : s.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | given {e : Tree} (kind : s.prod = "give_stmt") (expr : s.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | alone {c : Tree} {rest : List Tree} (kind : s.prod = "expr_stmt") (kids : s.kids = c :: rest) :
      RowCall s (.node "expr" [c])
  | returned {e : Tree} (kind : s.prod = "return_stmt") (exprs : s.kids.filter (·.prod == "expr") = [e]) :
      RowCall s e

/-- The expression `e` is one whose marked call the first row of the
statement `s` starts. -/
inductive RowStart (s : Tree) : Tree → Prop
  | bound {rhs e : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = none)
      (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
      (expr : rhs.kids.find? (·.prod == "expr") = some e) : RowStart s e
  | alone {c : Tree} {rest : List Tree} (kind : s.prod = "expr_stmt") (kids : s.kids = c :: rest) :
      RowStart s (.node "expr" [c])

/-- The expression of a result list whose value the row of its stage makes:
none where the stage ends a part's owner first. -/
def listedExpr (scope : List (String × String)) (es : List Tree) (i : Nat) (second : Bool) : Option Tree :=
  es[i]?.bind fun e =>
    match partMove? scope (.node "return_stmt" [e]) with
    | none => some e
    | some m => if second then some ((rowExprs m.stmt).headD e) else none

namespace CallEdges

/-- The statement whose first row a point's row is, where it makes a call: the
statement at the position, or the one its second row carries out where it
moves a part. -/
def Rowed (f : SourceFn) (pt : SourcePt) (s0 s : Tree) : Prop :=
  pt.phase = 0 ∧ partMove? (scopeAt f pt.pos) s0.stmt = none ∧ s = s0.stmt ∨
    pt.phase = afterPartMove ∧ ∃ m, partMove? (scopeAt f pt.pos) s0.stmt = some m ∧ s = m.stmt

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
