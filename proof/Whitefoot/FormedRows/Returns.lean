module

public import Whitefoot.FormedRows.Branches

/-! # Returning directly, after a release, or through a self-tail transfer -/

@[expose] public section


namespace Kernel.FormedRows

variable {prm : RowParams} {src : Source} {act : ActId} {f : SourceFn} {pos : SPos} {ph : Nat}
  {pi : PosInfo} {tail : Prop} {info : PosLookup}

theorem fixed_arrival (h : Phase prm src f pos ph) :
    Arrivals prm src f (some ((pos, ph), [])) := by
  intro a eq
  cases eq
  exact h

macro "returnStep " arrival:ident : tactic =>
  `(tactic| first
    | commonPhase $arrival
    | with_reducible refine writes_ends ?_
    | (with_reducible refine edge_ends (fixed_arrival ?_)
       exact Phase.low))

private theorem singleton_expr {xs : List Tree} {e : Tree} {fuel : Nat}
    (exprs : ∀ x ∈ xs, Expression fuel x) (one : xs = [e]) : Expression fuel e :=
  exprs e (by rw [one]; exact List.mem_cons_self)

set_option maxHeartbeats 6000000 in
theorem return_ends (formed : SourceFormed prm src) (kind : pi.stmt.prod = "return_stmt")
    (found : src.fn? f.name = some f) (allowed : tail)
    (exprs : ∀ e ∈ pi.stmt.kids.filter (·.prod == "expr"), Expression pi.fuel e)
    (arrival : Arrivals prm src f pi.next) :
    StatementFlows prm src f tail info pos ph act pi := by
  simp only [StatementFlows, stmtRow, routeReturn, kind]
  refine flow_if (edge_ends arrival.test) ?_
  splitStatement
  all_goals repeat' first
    | returnStep arrival
    | (with_reducible refine exprs_ends formed exprs ?_; intro)
    | (rename_i one
       have expr := singleton_expr exprs one
       split
       all_goals repeat' first
         | returnStep arrival
         | (with_reducible refine tail_ends found allowed ?_
            exact expr.tail_args (by assumption))
         | evaluateOne formed using expr
         | dsimp only
         | split)
    | dsimp only
    | split

end Kernel.FormedRows
