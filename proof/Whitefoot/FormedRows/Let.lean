import Whitefoot.FormedRows.BindParts
import Whitefoot.FormedRows.Returns

/-! # Rows of the five binding forms -/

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

theorem SourceCall.start {g : SourceFn} {as : List (String × Tree)} {fuel : Nat}
    {scope : List (String × String)} {slot : Option Place} {resume : Option SourcePt} {pt : SourcePt}
    (h : SourceCall src fuel g as) (ok : ∀ q, resume = some q → Next prm src f q) :
    Flows src tail (Next prm src f) (withArgs prm src act scope fuel as fun args =>
      match ownedAll (args.map (·.2)) with
      | none => .outside "a starting call's argument that is a reference"
      | some _ =>
        match resume with
        | some r =>
          let walk := if slot.isNone then prm.resultRelease pt g else none
          .finish (.start (entryOf g) args slot r walk)
        | none => .outside whyNormalExit) := by
  apply args_ends h.atoms
  intro vs
  split
  · exact .outside _ (by decide +kernel)
  cases resume with
  | none => exact .outside _ (by decide +kernel)
  | some r => exact .finish _ ⟨.function h.found, ok r rfl⟩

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
      | (refine SourceCall.start (pt := {fn := f.name, pos := pos, phase := _}) ?_ arrival.point
         exact expr.spawn_of (by assumption))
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
    simp only [StatementFlows, stmtRow, kind, mode, value, no, rhs, right]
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
