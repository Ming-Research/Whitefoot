module

public import Whitefoot.DescribeProof.LedTransfers
public import Whitefoot.DescribeProof.LedEntryRuns
public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# The two starting arrivals for a path comparison (#2191)

A continuation has a new history and no state equation at the old
point. Recover constants from the valuation of its argument acts.
The store typing used below is always at the end of the taken prefix.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof FormsProof StateProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {frame : Frame SourcePt} {p : SPt} {act : ActId}
  {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
  {inputs out : SValuation → Prop} {done uses : List (Act (R.setting src))} {v : SValuation}
  {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}

theorem folds_at_point (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (pr : DescribePremises w permits src env start received)
    (stands : R.Standing src m prior s act p a inputs) (exists_ : ∃ u, inputs u) :
    StoresFold a := by
  refine storesFold_of_run (c := R.symbolic src) (derives := R.derives src) ?_ (standing_run stands) exists_
  intro q b args run _ _
  obtain ⟨state, u, at_, held, covers, _⟩ :=
    covered (R.setting src) (R.symbolic src) (R.derives src) q b args pr.laws pr.sound
      pr.accepts.headers (formed R src pr.accepts pr.reads) run
  exact ⟨state, u, at_, held, covers⟩

theorem folds_at_edge (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (pr : DescribePremises w permits src env start received)
    (edge : EdgeFrom R src m prior s frame st a inputs) (exists_ : ∃ u, inputs u) :
    StoresFold a := by
  cases edge with
  | point _ _ _ stands => exact folds_at_point covered formed pr stands exists_
  | called _ _ _ _ _ _ _ _ _ _ _ _ _ stands taken _ _ _ =>
    obtain ⟨_, ⟨u, hu, _⟩, _⟩ := exists_
    obtain ⟨prior_, entry, constants⟩ := acts_keepConstants taken hu
    exact storesFold_kept (folds_at_point covered formed pr stands prior_) entry constants

/-- The actual starting valuation retains the original parameters
also when the arithmetic after a call uses a fresh entry read. -/
theorem entries_at_edge (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (fn : (SPt.of frame.point).fn = f.name)
    (edge : EdgeFrom R src m prior s frame st a inputs) : EntryAt st a inputs f.params := by
  cases edge with
  | point _ _ state stands => exact (entries_run know hf (standing_run stands) fn _ state).1
  | called q before after info initial _ _ _ _ _ _ into state stands taken _ _ _ =>
    obtain ⟨call, transfer⟩ := CallWriteApart.call_formed accepts know.reads into state
    have ready := transfers_formed R src accepts know.reads _ initial before transfer
    have well := know.states _ _ state
    have point := (entries_run know hf (standing_run stands) fn _ state).1
    exact (point.acts know.laws taken well ready).call know.laws (acts_wellFormed know.laws well ready) call _ _

end Kernel.LedAlike
