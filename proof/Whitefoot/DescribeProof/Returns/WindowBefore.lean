module

public import Whitefoot.DescribeProof.ReferentVersions.WindowOperands
public import Whitefoot.DescribeProof.Returns.ObservationRestored

/-! # Selected windows at the caller's argument valuation -/

@[expose] public section


namespace Kernel.DescribeProof.Returns.ObservationCall

open StateProof ReferentVersions

/-- The caller's row covers each selected window. Only earlier calls
need a completed observation proof. This call uses its argument trace. -/
theorem window_values {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (b : ObservationCall R src m prior)
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    {v : SValuation} (given : b.args v) (cover : CoversUnder (R.setting src) b.state b.a1 v)
    {op : String} (table : (R.setting src).rowOp b.info.callee = some op) :
    WindowValues b.state b.info op v b.a1.store := by
  obtain ⟨g, hg, name, body, row, _, _, _⟩ := b.observation_start h covered free so given
  have targets : EarlierTargets R src g body := fun _ _ _ run point _ _ _ _ _ _ _ into state taken =>
    row.run_windowCuts h.static hg run point into state taken
  have past := (b.auxiliary_at_arguments h covered free so hg name row targets given cover).2.2
  have cuts := row.windowCuts h.static hg b.at_.traced name b.at_.into b.at_.state b.at_.taken v given cover
  exact windows_before h.laws (b.observation_roots h).2 cover (auxiliary_standard past)
    (observations_match (a := b.a1) (cuts := standardCuts body.row) (fun _ _ mem _ _ _ _ => mem))
    cuts table

end Kernel.DescribeProof.Returns.ObservationCall

namespace Kernel.DescribeProof.Returns.BodyReturn

open StateProof ReferentVersions

theorem window_values {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (b : BodyReturn R src m prior)
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    {v : SValuation} (given : b.args v) (cover : CoversUnder (R.setting src) b.state b.a1 v)
    {op : String} (table : (R.setting src).rowOp b.info.callee = some op) :
    WindowValues b.state b.info op v b.a1.store := by
  let call : ObservationCall R src m prior :=
    ⟨b.s, b.f, b.made, b.earlier, b.g, b.strand, b.store, b.events, b.control, b.q, b.before,
      b.info, b.after, b.st, b.inputs, b.a1, b.args, b.row, b.at_⟩
  exact call.window_values h covered free so given cover table

end Kernel.DescribeProof.Returns.BodyReturn
