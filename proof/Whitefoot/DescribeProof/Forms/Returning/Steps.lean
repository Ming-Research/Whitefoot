module

public import Whitefoot.DescribeProof.Forms.Returning.CallOutcome
public import Whitefoot.DescribeProof.Forms.Returning.CallRows
public import Whitefoot.DescribeProof.Forms.Returning.DirectOutcome
public import Whitefoot.DescribeProof.Forms.Returning.Group
public import Whitefoot.DescribeProof.Forms.Returning.ListComplete
public import Whitefoot.DescribeProof.Forms.Returning.ListRows
public import Whitefoot.DescribeProof.Forms.Returning.Resuming
public import Whitefoot.DescribeProof.Forms.Returning.SecondOutcome
public import Whitefoot.DescribeProof.Forms.Returning.SpentReturn
public import Whitefoot.DescribeProof.Forms.Returning.SpentValues
public import Whitefoot.DescribeProof.Forms.Returning.Transfer
public import Whitefoot.DescribeProof.Forms.Returning.Waiting

/-!
# The rows of the returning group take their steps (#2124)

`returning_forms_reach_edges` splits the points of the group by `returning_row` and
`returning_phase`, and gives each the step theorem of its form. Calls use the current
description for argument stops and earlier histories for completed items.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

theorem Here.returning_step {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
    {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (now : R.Described src env start (m :: prior))
    (parts : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      OthersKeep R src env n earlier ∧ ExpressionsTake R src env start n earlier ∧ WritesTake R src env start n earlier)
    (H : CallTaken.Known w permits src env start received m prior)
    (items : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      ListCallFills R src env start n earlier)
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
    rw [h.named] at kinds statement
    rcases returning_phase kinds with ⟨zero, opening⟩ | (four | nine | fourteen | packing) | ⟨joined, kind⟩ | ⟨one, kind⟩
    · have statement := statement.resolve_right fun active => active.1 zero
      rcases (returning_opening opening).2 with ret | passes
      · by_cases single : (pi.stmt.kids.filter (·.prod == "expr")).length = 1
        · obtain ⟨e, only⟩ := List.length_eq_one_iff.1 single
          cases self : tailArgs (R.params src) (R.source src) fn e
          case some as =>
            exact h.first_transfer premises read statement zero opening ret only self
              (h.return_call_stops H now (by rw [zero]; decide) (e := e)
                (by rw [statement]; exact ret) (by rw [statement]; exact only)) jumps
          by_cases plain : callOf (R.params src) (R.source src) e = none ∧
              declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none
          · exact h.single_step premises free ex expressions writes read statement zero opening ret only self
              plain.1 plain.2 (values (read.kind.symm.trans ret)) jumps
          · exact h.first_call premises.accepts premises.reads read statement zero opening (.inl ⟨ret, only⟩) plain
              (h.return_call_stops H now (by rw [zero]; decide) (e := e)
                (by rw [statement]; exact ret) (by rw [statement]; exact only))
        · exact h.several_step premises free ex expressions writes read statement zero (first zero) ret rfl single
            (values (read.kind.symm.trans ret)) jumps
      · obtain ⟨e, passed⟩ := Option.isSome_iff_exists.1 passes
        by_cases plain : callOf (R.params src) (R.source src) e = none ∧
            declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none
        · exact h.direct_outcome premises free ex expressions writes read statement zero (first zero) opening passed
            plain.1 plain.2 others jumps
        · exact h.first_call premises.accepts premises.reads read statement zero opening (.inr passed) plain
            (h.propagation_stops H now (by rw [zero]; decide) (e := e) (by rw [statement]; exact passed))
    · exact h.late_step premises free ex expressions writes read (.inl four) jumps
    · exact h.late_step premises free ex expressions writes read (.inr (.inl nine)) jumps
    · exact h.late_step premises free ex expressions writes read (.inr (.inr fourteen)) jumps
    · have ret := (h.packing_return premises.accepts premises.reads premises.laws packing).1
      have known : (R.source src).fn? fn.name = some fn := by
        have here := h.fn_
        rw [h.named] at here
        exact here
      exact h.listed_step premises free so now expressions writes read
        (statement.imp_right fun active => ⟨packing, active.2⟩) packing rfl
        (ListStage.arrivals_of_items premises covered free parts known h.stands ret rfl items) jumps
    · exact h.past_step premises read joined kind jumps
    · exact h.resumed_step premises free ex others expressions writes read statement one kind jumps
  · refine h.first_list premises expressions (reached_plain premises free (newest_reached ex)) stage first simple H now
      (by obtain ⟨_, _, _⟩ := x; exact values (ListStage.stage (pt := f.point) (s0 := s0) stage).1) jumps
  · have opening' : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .returning := by
      rw [← h.named]
      exact opening
    rcases (returning_opening opening').2 with ret | passes
    · have kind := (partMove_prod moves).symm.trans ret
      by_cases single : (move.stmt.kids.filter (·.prod == "expr")).length = 1
      · obtain ⟨e, only⟩ := List.length_eq_one_iff.1 single
        cases self : tailArgs (R.params src) (R.source src) fn e
        case some as =>
          exact h.second_transfer premises expressions writes none_ moves at_ opening' ret only self
            (h.return_call_stops H now (by rw [at_]; decide) (e := e)
              (by rw [RootTypes.rowStmt_some moves]; exact ret) (by rw [RootTypes.rowStmt_some moves]; exact only)) jumps
        by_cases plain : callOf (R.params src) (R.source src) e = none ∧
            declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none
        · have spent : HeldSpent R src m s f strand move :=
            h.spent_return premises free (newest_reached ex) expressions writes none_ moves at_ kind only self plain.1
              plain.2 ((returning_opening opening').1 e (by simp [rowExprs, ret, only])).1 jumps
          refine h.second_return premises free ex others expressions writes none_ moves at_ kind opening' ?_ ?_
            (values kind) spent jumps
          all_goals
            intro e' only'
            obtain rfl : e = e' := (List.cons.inj (only.symm.trans only')).1
          · exact plain
          · exact self
        · exact h.second_call premises.accepts premises.reads none_ moves at_ opening' (.inl ⟨ret, only⟩) plain
            (h.return_call_stops H now (by rw [at_]; decide) (e := e)
              (by rw [RootTypes.rowStmt_some moves]; exact ret) (by rw [RootTypes.rowStmt_some moves]; exact only))
      · have spent : HeldSpent R src m s f strand move :=
          h.spent_several premises free (newest_reached ex) expressions writes none_ moves at_ kind single jumps
        exact h.second_return premises free ex others expressions writes none_ moves at_ kind opening'
          (fun e only => (single (by rw [only]; rfl)).elim) (fun e only => (single (by rw [only]; rfl)).elim) (values kind) spent jumps
    · obtain ⟨e, passed⟩ := Option.isSome_iff_exists.1 passes
      by_cases plain : callOf (R.params src) (R.source src) e = none ∧
          declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none
      · exact h.second_outcome premises free ex others expressions writes none_ moves at_ opening' passed plain.1
          plain.2 jumps
      · exact h.second_call premises.accepts premises.reads none_ moves at_ opening' (.inr passed) plain
          (h.propagation_stops H now (by rw [at_]; decide) (e := e) (by rw [RootTypes.rowStmt_some moves]; exact passed))

/-- The remaining walk premises and the non-body list step are supplied
by the common composition and the in-place call proof. -/
theorem returning_forms_reach_edges (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (fills : ListCallsFill) : ReturningFormsReachEdges := by
  intro covered formed typed ways references referents known alike keys writes expressions others R w permits
    src env start received premises free m prior so
  have H := CallTaken.Known.of_walks places forms entries selections whole covered formed typed ways references referents known alike
    keys writes others premises free so
  have items := fills covered formed typed ways references referents alike keys writes expressions others
    R w permits src env start received premises free
  have parts : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      OthersKeep R src env n earlier ∧ ExpressionsTake R src env start n earlier ∧ WritesTake R src env start n earlier :=
    fun n earlier history =>
      ⟨others covered formed R w permits src env start received premises free n earlier history,
       expressions covered formed typed ways references referents known alike keys writes others R w permits
         src env start received premises free n earlier history,
       writes R w permits src env start received premises free n earlier history⟩
  obtain ⟨kept, _, written⟩ := parts m prior so
  refine returning_group premises free (newest_reached so.execution) kept written ?_
  intro now s f ready inSource group strand at_ jumps
  obtain ⟨strand', fn, s0, st0, inputs, h⟩ :=
    here_of (premises.runsAt free (newest_reached so.execution)) covered now ready inSource
  obtain rfl := Option.some.inj (at_.symm.trans h.at_)
  exact ⟨fn, s0, st0, inputs, h, h.returning_step premises covered free so now parts H items group jumps⟩

#print axioms returning_forms_reach_edges

end Kernel.FormsProof
