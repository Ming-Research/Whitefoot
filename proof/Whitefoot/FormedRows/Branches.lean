module

public import Whitefoot.FormedRows.Store

/-! # Successors selected by tests, matches and loops -/

@[expose] public section


namespace Kernel.FormedRows

open DescribeProof.Formed (prodAt)

variable {prm : RowParams} {src : Source} {act : ActId} {f : SourceFn} {pos : SPos} {ph : Nat}
  {pi : PosInfo} {tail : Prop} {info : PosLookup} {target : Option Arrival}

abbrev StatementFlows (prm : RowParams) (src : Source) (f : SourceFn) (tail : Prop)
    (info : PosLookup) (pos : SPos) (ph : Nat) (act : ActId) (pi : PosInfo) :=
  Flows src tail (Next prm src f)
    (stmtRow (fun q _ => q) prm src info {fn := f.name, pos := pos, phase := ph} act f pi)

theorem choose_ends {s : Tree} {k : Nat} {established : List String} {q : Arrival}
    (arrival : Arrivals prm src f target) (kind : prodAt f.body pos ≠ some "return_stmt")
    (found : testTarget info f pos ph established s k (testEdge f.body pos s target k) = some q) :
    Flows src tail (Next prm src f)
      (.finish (.goto { fn := f.name, pos := q.1.1, phase := q.1.2 })) :=
  .finish _ ⟨rfl, rfl, arrival.test.choose kind q found⟩

local macro "branchRows " formed:ident " with " expr:ident " at " arrival:ident " using " other:ident : tactic =>
  `(tactic| (refine flow_if (edge_ends (Arrivals.test $arrival)) ?_
             splitStatement
             all_goals repeat' first
               | commonPhase $arrival
               | evaluateOne $formed using $expr
               | (with_reducible refine Expression.ends $formed (Expression.dispatched $expr) ?_; intro)
               | (rename_i found; exact choose_ends $arrival $other found)
               | with_reducible refine writes_ends ?_
               | (with_reducible refine Path.ends ?_ ?_
                  · exact Expression.through $expr (by assumption)
                  intro)
               | (with_reducible refine .outside _ ?_; exact select_other (by assumption))
               | dsimp only
               | split))

set_option maxHeartbeats 6000000 in
theorem branch_ends (formed : SourceFormed prm src)
    (kind : pi.stmt.prod ∈ ["if_stmt", "value_if", "match_stmt"])
    (selected : Selected pi.fuel pi.stmt) (arrival : Arrivals prm src f pi.next)
    (other : prodAt f.body pos ≠ some "return_stmt") :
    StatementFlows prm src f tail info pos ph act pi := by
  obtain ⟨e, right, expr⟩ := selected
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with kind | kind | kind <;>
    simp only [StatementFlows, stmtRow, kind, right] <;>
    branchRows formed with expr at arrival using other

set_option maxHeartbeats 4000000 in
theorem counted_ends (kind : pi.stmt.prod = "for_stmt")
    (checked : Within pi.fuel pi.stmt) (arrival : Arrivals prm src f pi.next)
    (other : prodAt f.body pos ≠ some "return_stmt") :
    StatementFlows prm src f tail info pos ph act pi := by
  obtain ⟨ks, eq⟩ := DescribeProof.RootTypes.node_of kind (by decide)
  rw [eq] at checked
  obtain ⟨b, lo, hi, found, ends, lower, upper⟩ := checked.counted
  have binding : pi.stmt.kids.find? (·.prod == "for_binding") = some b := by rw [eq]; exact found
  simp only [StatementFlows, stmtRow, kind, binding, ends]
  refine flow_if (edge_ends arrival.test) ?_
  splitStatement
  all_goals repeat' first
    | commonPhase arrival
    | (rename_i found; exact choose_ends arrival other found)
    | (with_reducible refine Operand.ends lower ?_; intro)
    | (with_reducible refine Operand.ends upper ?_; intro)
    | dsimp only
    | split

theorem counted_next (kind : ((stmtAt f.body pos).map (·.stmt.prod) == some "for_stmt") = true) :
    Arrivals prm src f (some ((pos, 3), [])) := by
  intro a found
  cases found
  exact Phase.counted (eq_of_beq kind)

set_option maxHeartbeats 6000000 in
theorem simple_ends (kind : pi.stmt.prod ∈ ["loop_stmt", "invariant_stmt", "break_stmt", "continue_stmt"])
    (placed : statementPlaced f pos pi.stmt = true) (arrival : Arrivals prm src f pi.next) :
    StatementFlows prm src f tail info pos ph act pi := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with kind | kind | kind | kind <;>
    simp only [StatementFlows, stmtRow, kind] <;>
    refine flow_if (edge_ends arrival.test) ?_
  all_goals splitStatement
  all_goals repeat' first
    | commonPhase arrival
    | with_reducible exact edge_ends enter_ok
    | with_reducible exact edge_ends following_ok
    | with_reducible exact edge_ends (counted_next (by assumption))
    | dsimp only
    | split
  all_goals simp_all [statementPlaced]


set_option maxHeartbeats 4000000 in
theorem give_ends (formed : SourceFormed prm src) (kind : pi.stmt.prod = "give_stmt")
    (selected : Selected pi.fuel pi.stmt) (arrival : Arrivals prm src f pi.next)
    (placed : (enclosingInit f.body pos).isSome = true) :
    StatementFlows prm src f tail info pos ph act pi := by
  obtain ⟨e, right, expr⟩ := selected
  obtain ⟨⟨q, x⟩, found⟩ := Option.isSome_iff_exists.mp placed
  have dest : Arrivals prm src f (followingWith f.body q) := following_ok
  simp only [StatementFlows, stmtRow, kind, right, found]
  refine flow_if (edge_ends arrival.test) ?_
  splitStatement
  all_goals repeat' first
    | commonPhase arrival
    | with_reducible exact edge_ends dest
    | (with_reducible refine Expression.ends formed expr ?_; intro)
    | (with_reducible refine SourceCall.ends ?_ dest.resume
       exact expr.call_of (by assumption))
    | (with_reducible refine Supplied.ends ?_ ?_ dest.resume
       all_goals first
         | exact (expr.instance_of formed (marker := none) (by assumption)).2
         | exact (expr.instance_of formed (marker := none) (by assumption)).1)
    | (with_reducible refine make_ends expr ?_ ?_
       · assumption
       · exact dest.resume _ (by assumption))
    | dsimp only
    | split

end Kernel.FormedRows
