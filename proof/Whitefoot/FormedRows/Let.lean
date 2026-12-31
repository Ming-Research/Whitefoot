module

public import Whitefoot.FormedRows.BindParts
public import Whitefoot.FormedRows.Returns

/-! # Rows of the five binding forms -/

@[expose] public section


namespace Kernel.FormedRows

open DescribeProof.Formed (prodAt)

variable {prm : RowParams} {src : Source} {act : ActId} {f : SourceFn} {pos : SPos} {ph : Nat}
  {pi : PosInfo} {tail : Prop} {info : PosLookup} {target : Option Arrival}

theorem Arrivals.point (h : Arrivals prm src f target) :
    ∀ q, target.map (fun a => ({ fn := f.name, pos := a.1.1, phase := a.1.2 } : SourcePt)) = some q →
      Next prm src f q := by
  intro q found
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨rfl, rfl, h _ ha⟩

macro "spawnArgs " expr:ident " then " resume:term : tactic =>
  `(tactic| (rename_i hit
             have spawned := Expression.spawn_of $expr hit
             with_reducible refine args_ends spawned.atoms ?_
             intro args
             repeat' first
               | (with_reducible refine .outside _ ?_; decide +kernel)
               | (with_reducible refine .finish _ ?_
                  exact ⟨.function spawned.found, $resume _ (by assumption)⟩)
               | dsimp only
               | split))

macro "letStart " arrival:ident : tactic =>
  `(tactic| (refine flow_if (edge_ends (Arrivals.test $arrival)) ?_
             splitStatement))

set_option maxHeartbeats 12000000 in
theorem let_ends (formed : SourceFormed prm src) (kind : pi.stmt.prod = "let_stmt")
    (ready : BindingReady pi.fuel pi.stmt) (arrival : Arrivals prm src f pi.next)
    (other : prodAt f.body pos ≠ some "return_stmt") :
    StatementFlows prm src f tail info pos ph act pi := by
  cases ready with
  | ordinary mode value rhs sel =>
    obtain ⟨e, right, expr⟩ := sel
    simp only [StatementFlows, stmtRow, kind, mode, value, rhs, right]
    letStart arrival
    all_goals repeat' first
      | returnStep arrival
      | (with_reducible refine SourceCall.ends ?_ arrival.resume
         exact expr.call_of (by assumption))
      | spawnArgs expr then arrival.point
      | (with_reducible refine Supplied.ends ?_ ?_ arrival.resume
         all_goals first
           | exact (expr.instance_of formed (marker := none) (by assumption)).2
           | exact (expr.instance_of formed (marker := none) (by assumption)).1)
      | (with_reducible refine Supplied.start ?_ ?_ arrival.point
         all_goals first
           | exact (expr.instance_of formed (marker := some "spawn") (by assumption)).2
           | exact (expr.instance_of formed (marker := some "spawn") (by assumption)).1)
      | (with_reducible refine make_ends expr ?_ ?_
         · assumption
         · exact arrival.resume _ (by assumption))
      | (with_reducible refine Expression.ends formed expr ?_; intro)
      | dsimp only
      | split
  | propagate mode value no rhs sel =>
    obtain ⟨e, right, expr⟩ := sel
    simp only [StatementFlows, stmtRow, routeReturn, kind, mode, value, no, rhs, right]
    letStart arrival
    all_goals repeat' first
      | returnStep arrival
      | evaluateOne formed using expr
      | (with_reducible refine propagate_ends formed ?_ ?_ _ <;> intro)
      | dsimp only
      | split
  | value mode value sel =>
    obtain ⟨e, right, expr⟩ := sel
    simp only [StatementFlows, stmtRow, kind, mode, value, right]
    letStart arrival
    all_goals repeat' first
      | returnStep arrival
      | evaluateOne formed using expr
      | (with_reducible refine Expression.ends formed expr.dispatched ?_; intro)
      | (rename_i found; exact choose_ends arrival other found)
      | (with_reducible refine Path.ends ?_ ?_
         · exact expr.through (by assumption)
         intro)
      | (with_reducible refine .outside _ ?_; exact select_other (by assumption))
      | dsimp only
      | split
  | @tuple ck mode found call =>
    have expr : Expression pi.fuel (.node "expr" [.node "call" ck]) := .call call
    simp only [StatementFlows, stmtRow, kind, mode, found, Option.bind_some]
    letStart arrival
    all_goals repeat' first
      | returnStep arrival
      | (with_reducible refine SourceCall.ends ?_ arrival.resume
         exact expr.call_of (by assumption))
      | evaluateOne formed using expr
      | dsimp only
      | split
  | destruct mode found path =>
    simp only [StatementFlows, stmtRow, kind, mode, found]
    letStart arrival
    all_goals repeat' first
      | returnStep arrival
      | (with_reducible refine Path.ends path ?_; intro)
      | (with_reducible refine .consume _ _ ?_; intro)
      | dsimp only
      | split

end Kernel.FormedRows
