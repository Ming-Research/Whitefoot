module

public import Whitefoot.CallProof.Arguments
public import Whitefoot.DescribeStatements.Common

/-!
# The judgment of a call at one machine

`comparedCallsApart` gives `ComparedCallsApart` at a machine from the answers
of the states there and from what the rows say of a whole call
(`RowRangesApartHoldsAt`). An induction over an execution takes it at each machine
once it has the answers there.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

variable {R : Reader}

theorem comparedCallsApart {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    (laid : letI := R.bodyTypes src; CallProof.Laid (R.functions src) (R.started src start received) (w.realization src))
    (realized : RealizesCalls (R.started src start received) env (R.functions src) (w.realization src))
    (paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src))
    (cells : ∀ fn i, LawfulCells ((w.realization src).states fn i).tc)
    (answers : AnswersHoldAt (R.started src start received) env (w.realization src) m) (held : ReferencesHeldAt (R.started src start received) env m)
    (ranges : letI := R.bodyTypes src; RowRangesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m) :
    ComparedCallsApart w src env start received m := by
  intro s st fr fn i site callee store evs ctl args run at_ node resolved ran passed
  obtain ⟨f, b, hf, hb, call⟩ := node
  letI := R.bodyTypes src
  exact CallProof.argumentsApart laid realized paths cells answers held ranges run at_ hf hb
    call resolved ran passed

/-- The host side of the same judgment. No position of a newly
entered frame is used, so this part needs no value-argument realization. -/
theorem comparedHostPaths {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    (laid : letI := R.bodyTypes src; CallProof.Laid (R.functions src) (R.started src start received) (w.realization src))
    (paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src))
    (cells : ∀ fn i, LawfulCells ((w.realization src).states fn i).tc)
    (answers : AnswersHoldAt (R.started src start received) env (w.realization src) m) (held : ReferencesHeldAt (R.started src start received) env m)
    (ranges : letI := R.bodyTypes src; RowRangesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m) :
    ComparedHostPaths w src env start received m := by
  intro s st fr fn i f b site actual store events host args waits dest writes next run node call resolved _
  letI := R.bodyTypes src
  exact CallProof.comparedPathsApartAt laid paths cells answers held ranges
    run node.site node.fn node.body call resolved

end DescribeProof
end Kernel
