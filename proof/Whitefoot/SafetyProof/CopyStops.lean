module

public import Whitefoot.SafetyProof.Contexts
public import Whitefoot.ConcurrencyProof.SourceCopyProgress

/-! # The missing-copy stop under the premises of the safety theorem [WAIT-2]

This stands apart from `SafetyProof/Contexts.lean`, which the proofs of a
row's values import. -/

@[expose] public section


namespace Kernel

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- No join of an overlap site misses a member's copy, once each step in
an active member's subtree has its source writes. The other inputs are
those the safety theorem already has, without `ReductionsAreDefined`, whose
first reason is this conclusion. No reduction is assumed to succeed. -/
theorem ContextFacts.copyStops (h : ContextFacts w src env start received) (plain : start.CallerPlain)
    (accepts : R.Accepts src) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (choice : PermittedLaunches (R.started src start received) env (R.judges src) (R.views src)
      (Machine.start (R.started src start received)))
    (source : RaceFreeRuns (R.started src start received) env →
      ∀ last b z k m n turn, JoinCopies.IntervalStep (R.started src start received) env last b z k m n turn →
      Lineage.Active m z → z <+: turn.concerns → ∀ x : CellPart, x.In b.cells →
      ∀ e f, x.family = .op e f → JoinCopies.SourceWrites x z m n) :
    NoneStuckFor (P := SourcePt) (R.started src start received) env ["a member's copy holds no value"] := by
  letI := R.bodyTypes src
  refine JoinCopies.sourceProgress (J := R.judges src) (views := R.views src)
    (den := fun m => denotesAt (R.started src start received) env
      (CallProof.physical (R.started src start received) (R.views src) (launchDenotes (w.launchReading src))) m)
    (siteCode_rowsSettle (c := R.started src start received) (sourceJudged accepts) h.sites
      (sitesFollow_of_formed h.sites) texts once)
    choice (h.faithful plain accepts texts choice) ?_
  intro free _ last _ _ _ _ b z k m n turn step active under x part e f op
  have endpoint := (h.redirectInputs plain accepts texts choice).endpoint m n turn step.before
    (free m step.before) step.step
  exact step.sourceWrites endpoint part (source free last b z k m n turn step active under x part e f op)

#print axioms ContextFacts.copyStops

end Kernel
