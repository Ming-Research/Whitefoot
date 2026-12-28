import Whitefoot.DescribeProof.Forms.Returning.CallRows
import Whitefoot.DescribeProof.Forms.Returning.DirectOutcome
import Whitefoot.DescribeProof.Forms.Returning.Group
import Whitefoot.DescribeProof.Forms.Returning.ListComplete
import Whitefoot.DescribeProof.Forms.Returning.ListRows
import Whitefoot.DescribeProof.Forms.Returning.Resuming
import Whitefoot.DescribeProof.Forms.Returning.SecondOutcome
import Whitefoot.DescribeProof.Forms.Returning.SpentReturn
import Whitefoot.DescribeProof.Forms.Returning.SpentValues
import Whitefoot.DescribeProof.Forms.Returning.Waiting

/-!
# The rows of the returning group take their steps (#2124)

`returning_takes` splits the points of the group by `returning_row` and
`returning_phase`, and gives each the step theorem of its form. `RowsLeft`
names the rows whose steps are proved apart from this split: an expression
that calls, a row after a part has moved, and the items of a returned list.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

variable (R src env start received m prior) in
/-- The rows of the group at one machine that `returning_takes` leaves.

- `calls`: the one expression of a return or a propagation is a call, and its
  row stops.
- `first`: the first item of a list is a call, and its row stops.
- `moved`: the row reads what an earlier row moved out of a part, and the one
  expression it returns or propagates is a call, and the row stops.
- `spent`: no valid reference goes into what a return of several values held,
  once its row ends, where one of the values is given by an exchange of two
  places.
- `items`: what the calls of a list that enter no body leave in its slots
  (`ListCallsFill`). -/
structure RowsLeft : Prop where
  calls : ∀ {s f strand fn s0 st0 inputs pi rd fuel written e dc},
    Here R src m prior s f strand fn s0 st0 inputs →
    ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written →
    f.point.phase = 0 → rd = actReads (R.params src) (R.stateParams src) (R.source src) fn f.point →
    openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name pi.stmt = .returning →
    pi.stmt.prod = "return_stmt" ∧ pi.stmt.kids.filter (·.prod == "expr") = [e] ∨
      propagated? pi.stmt = some e →
    declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc →
    ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
      stuckOwner why = some .operations → R.SiteReached src
  first : ∀ {s f strand fn s0 st0 inputs es e dc},
    Here R src m prior s f strand fn s0 st0 inputs → f.point.phase = 0 →
    listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = some (es, 0, false) →
    es[0]? = some e → partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = none →
    declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc →
    ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
      stuckOwner why = some .operations → R.SiteReached src
  moved : ∀ {s f strand fn s0 st0 inputs move e dc},
    Here R src m prior s f strand fn s0 st0 inputs →
    listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none →
    partMove? (scopeAt fn f.point.pos) s0.stmt = some move → f.point.phase = afterPartMove →
    openingGroup (R.params src) (R.stateParams src) (R.source src) f.point.fn move.stmt = .returning →
    move.stmt.prod = "return_stmt" ∧ move.stmt.kids.filter (·.prod == "expr") = [e] ∨
      propagated? move.stmt = some e →
    declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc →
    ∀ why, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why →
      stuckOwner why = some .operations → R.SiteReached src
  spent : ∀ {s f strand fn s0 st0 inputs move},
    Here R src m prior s f strand fn s0 st0 inputs →
    listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none →
    partMove? (scopeAt fn f.point.pos) s0.stmt = some move → f.point.phase = afterPartMove →
    openingGroup (R.params src) (R.stateParams src) (R.source src) f.point.fn move.stmt = .returning →
    s0.stmt.prod = "return_stmt" → (move.stmt.kids.filter (·.prod == "expr")).length ≠ 1 →
    (∃ e ∈ move.stmt.kids.filter (·.prod == "expr"), ∃ ck, e.kids = [.node "call" ck] ∧
      resolveCall (R.params src) (R.source src) (.node "call" ck) = .exchange) →
    HeldSpent R src m s f strand move
  items : ∀ m prior, DescribedSoFar (R := R) src env start received m prior → ListCallFills R src env start m prior

theorem Here.returning_step {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
    {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (now : R.Described src env start (m :: prior))
    (parts : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      OthersKeep R src env n earlier ∧ ExpressionsTake R src env start n earlier ∧ WritesTake R src env start n earlier)
    (left : RowsLeft R src env start received m prior)
    (group : pointGroup (R.params src) (R.stateParams src) (R.source src) f.point = .returning)
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  have ex := so.execution
  obtain ⟨others, expressions, writes⟩ := parts m prior so
  have values : s0.stmt.prod = "return_stmt" → ∀ e ∈ s0.stmt.kids.filter (·.prod == "expr"),
      borrowedOutright e = none :=
    premises.reads.returned fn h.mem (f.point.pos, s0) (List.mem_filterMap.2
      ⟨f.point.pos, (h.listed premises.accepts premises.reads).2.2, by rw [h.stands]; rfl⟩)
  rcases returning_row h.caller h.fn_ h.stands group with
    ⟨pi, rd, fuel, written, read, statement, first⟩ | ⟨x, stage, first, simple⟩ | ⟨move, none_, moves, at_, opening⟩
  · have kinds := read.group.trans group
    rw [h.named] at kinds
    rcases returning_phase kinds with ⟨zero, opening⟩ | (four | nine | fourteen | packing) | ⟨joined, kind⟩ | ⟨one, kind⟩
    · rcases (returning_opening opening).2 with ret | passes
      · by_cases single : (pi.stmt.kids.filter (·.prod == "expr")).length = 1
        · obtain ⟨e, only⟩ := List.length_eq_one_iff.1 single
          by_cases plain : callOf (R.params src) (R.source src) e = none ∧
              declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none
          · exact h.single_step premises free ex expressions writes read statement zero opening ret only
              plain.1 plain.2 (values (read.kind.symm.trans ret)) jumps
          · exact h.first_call premises.accepts premises.reads read statement zero opening (.inl ⟨ret, only⟩) plain
              fun _ => left.calls h read zero (first zero) opening (.inl ⟨ret, only⟩)
        · exact h.several_step premises free ex expressions writes read statement zero (first zero) ret rfl single
            (values (read.kind.symm.trans ret)) jumps
      · obtain ⟨e, passed⟩ := Option.isSome_iff_exists.1 passes
        by_cases plain : callOf (R.params src) (R.source src) e = none ∧
            declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none
        · exact h.direct_outcome premises free ex expressions writes read statement zero (first zero) opening passed
            plain.1 plain.2 others jumps
        · exact h.first_call premises.accepts premises.reads read statement zero opening (.inr passed) plain
            fun _ => left.calls h read zero (first zero) opening (.inr passed)
    · exact h.late_step premises free ex expressions writes read (.inl four) jumps
    · exact h.late_step premises free ex expressions writes read (.inr (.inl nine)) jumps
    · exact h.late_step premises free ex expressions writes read (.inr (.inr fourteen)) jumps
    · have ret := (h.packing_return premises.accepts premises.reads premises.laws packing).1
      have known : (R.source src).fn? fn.name = some fn := by
        have here := h.fn_
        rw [h.named] at here
        exact here
      exact h.listed_step premises free so now expressions writes read statement packing rfl
        (ListStage.arrivals_of_items premises covered free parts known h.stands ret rfl left.items) jumps
    · exact h.past_step premises read joined kind jumps
    · exact h.resumed_step premises free ex others expressions writes read statement one kind jumps
  · refine h.first_list premises expressions (machine_plain premises free (newest_reached ex)) stage first simple ?_
      (by obtain ⟨_, _, _⟩ := x; exact values (ListStage.stage (pt := f.point) (s0 := s0) stage).1) jumps
    intro es e dc eq item whole declared
    exact left.first h first (stage.trans (congrArg some eq)) item whole declared
  · have opening' : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .returning := by
      rw [← h.named]
      exact opening
    rcases (returning_opening opening').2 with ret | passes
    · have kind := (partMove_prod moves).symm.trans ret
      by_cases single : (move.stmt.kids.filter (·.prod == "expr")).length = 1
      · obtain ⟨e, only⟩ := List.length_eq_one_iff.1 single
        by_cases plain : callOf (R.params src) (R.source src) e = none ∧
            declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none
        · have spent : HeldSpent R src m s f strand move :=
            h.spent_return premises free (newest_reached ex) expressions writes none_ moves at_ kind only plain.1
              plain.2 ((returning_opening opening').1 e (by simp [rowExprs, ret, only])).1 jumps
          refine h.second_return premises free ex others expressions writes none_ moves at_ kind opening' ?_
            (values kind) spent jumps
          intro e' only'
          obtain rfl : e = e' := (List.cons.inj (only.symm.trans only')).1
          exact plain
        · exact h.second_call premises.accepts premises.reads none_ moves at_ opening' (.inl ⟨ret, only⟩) plain
            fun _ => left.moved h none_ moves at_ opening (.inl ⟨ret, only⟩)
      · have spent : HeldSpent R src m s f strand move := by
          by_cases swaps : ∃ e ∈ move.stmt.kids.filter (·.prod == "expr"), ∃ ck, e.kids = [.node "call" ck] ∧
              resolveCall (R.params src) (R.source src) (.node "call" ck) = .exchange
          · exact left.spent h none_ moves at_ opening kind single swaps
          · exact h.spent_several premises free (newest_reached ex) expressions writes none_ moves at_ kind single
              (fun e mem ck call is => swaps ⟨e, mem, ck, call, is⟩) jumps
        exact h.second_return premises free ex others expressions writes none_ moves at_ kind opening'
          (fun e only => (single (by rw [only]; rfl)).elim) (values kind) spent jumps
    · obtain ⟨e, passed⟩ := Option.isSome_iff_exists.1 passes
      by_cases plain : callOf (R.params src) (R.source src) e = none ∧
          declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none
      · exact h.second_outcome premises free ex others expressions writes none_ moves at_ opening' passed plain.1
          plain.2 jumps
      · exact h.second_call premises.accepts premises.reads none_ moves at_ opening' (.inr passed) plain
          fun _ => left.moved h none_ moves at_ opening (.inr passed)

/-- The group takes the acts of its edges once `RowsLeft` holds. -/
theorem returning_takes (premises : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (parts : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      OthersKeep R src env n earlier ∧ ExpressionsTake R src env start n earlier ∧ WritesTake R src env start n earlier)
    (left : RowsLeft R src env start received m prior) : GroupTakesEdges .returning R src env start m prior := by
  obtain ⟨others, _, writes⟩ := parts m prior so
  refine returning_group premises free (newest_reached so.execution) others writes ?_
  intro now s f ready inSource group strand at_ jumps
  obtain ⟨strand', fn, s0, st0, inputs, h⟩ := here_of premises covered free so now ready inSource
  obtain rfl := Option.some.inj (at_.symm.trans h.at_)
  exact ⟨fn, s0, st0, inputs, h, h.returning_step premises covered free so now parts left group jumps⟩

end Kernel.FormsProof
