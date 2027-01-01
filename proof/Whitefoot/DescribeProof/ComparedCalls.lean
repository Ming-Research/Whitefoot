module

public import Whitefoot.CallProof.Arguments
public import Whitefoot.DescribeStatements.Common

/-!
# The judgment of a call at one machine

`comparedCallsApart` gives `ComparedCallsApart` at a machine from the answers
of the states there and of the functions' rows: `RowApartHoldsAt`, which
`rowApartSound` gives where no parallel group's permission was taken
(`KeptRowApartAt.all`), and `RowRangesApartHoldsAt` of the ranges a window's
length has passed. The activation history supplies the ordinary roots of writing arguments
from the checked routes up to that machine.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

variable {R : Reader}

theorem comparedCallsApart {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed}
    {ms : Nat → Machine SourcePt} {n : Nat} {e : EntryCall R.BodyTy}
    (setting : letI := R.bodyTypes src;
      CallProof.Setting (R.functions src) (R.started src start received) (w.realization src) env e ms n)
    (checked : letI := R.bodyTypes src;
      CallProof.CheckedRoutes (R.functions src) (R.started src start received) (w.realization src) env e ms n)
    (own : ∀ s st fr, RunningFrame (R.started src start received) env (ms n) s st fr → fr.readAct = fr.act)
    (realized : RealizesCalls (R.started src start received) env (R.functions src) (w.realization src))
    (written : letI := R.bodyTypes src; ∀ f ∈ R.functions src, f.boundary.NamesNoSummary)
    (answers : AnswersHoldAt (R.started src start received) env (w.realization src) (ms n)) (held : ReferencesHeldAt (R.started src start received) env (ms n))
    (targets : CoverTargetsHeldAt (R.started src start received) env (R.functions src) (w.realization src) (ms n))
    (rows : letI := R.bodyTypes src; RowApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) (ms n))
    (ranges : letI := R.bodyTypes src; RowRangesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) (ms n)) :
    ComparedCallsApart w src env start received (ms n) := by
  intro s st fr fn i site callee store evs ctl args run at_ node resolved ran passed
  obtain ⟨f, b, hf, hb, call⟩ := node
  letI := R.bodyTypes src
  exact CallProof.argumentsApart setting.laid.accepted realized setting.paths setting.cells written answers held
    targets rows ranges run at_ hf hb call resolved ran passed
    (.read (own s st fr run) (setting.callWrites checked run ⟨at_, hf, hb⟩ call resolved))

/-- The host side of the same judgment. No position of a newly
entered frame is used, so this part needs no value-argument realization. -/
theorem comparedHostPaths {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed}
    {ms : Nat → Machine SourcePt} {n : Nat} {e : EntryCall R.BodyTy}
    (setting : letI := R.bodyTypes src;
      CallProof.Setting (R.functions src) (R.started src start received) (w.realization src) env e ms n)
    (checked : letI := R.bodyTypes src;
      CallProof.CheckedRoutes (R.functions src) (R.started src start received) (w.realization src) env e ms n)
    (own : ∀ s st fr, RunningFrame (R.started src start received) env (ms n) s st fr → fr.readAct = fr.act)
    (written : letI := R.bodyTypes src; ∀ f ∈ R.functions src, f.boundary.NamesNoSummary)
    (answers : AnswersHoldAt (R.started src start received) env (w.realization src) (ms n)) (held : ReferencesHeldAt (R.started src start received) env (ms n))
    (targets : CoverTargetsHeldAt (R.started src start received) env (R.functions src) (w.realization src) (ms n))
    (rows : letI := R.bodyTypes src; RowApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) (ms n))
    (ranges : letI := R.bodyTypes src; RowRangesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) (ms n)) :
    ComparedHostPaths w src env start received (ms n) := by
  intro s st fr fn i f b site actual store events host args waits dest writes next run node call resolved _
  letI := R.bodyTypes src
  exact CallProof.comparedPathsApartAt setting.laid.accepted setting.paths setting.cells written answers held targets
    rows ranges run node.site node.fn node.body call resolved
    (.read (own s st fr run) (setting.callWrites checked run ⟨node.site, node.fn, node.body⟩ call resolved))

end DescribeProof
end Kernel
