module

public import Whitefoot.Rows

/-!
# Call expressions selected by source rows

The reading and the proofs of a row's control use the same classification
of calls, starts and stages of result lists.
-/

@[expose] public section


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

end Kernel.DescribeProof
