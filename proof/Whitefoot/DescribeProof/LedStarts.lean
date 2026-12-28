import Whitefoot.DescribeProof.LedTransfers
import Whitefoot.DescribeProof.LedEntryRuns
import Whitefoot.DescribeProof.CallWriteApart
import Whitefoot.DescribeProof.Forms.Taken
import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# The two starting arrivals for a path comparison (#2191)

A continuation has a new history and no state equation at the old
point. Recover constants from the valuation of its argument acts.
The store typing used below is always at the end of the taken prefix.
-/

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
  | called _ _ _ _ _ _ _ _ _ _ _ _ _ stands taken _ _ =>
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
  | called q before after info initial _ _ _ _ _ _ into state stands taken _ _ =>
    obtain ⟨call, transfer⟩ := CallWriteApart.call_formed accepts know.reads into state
    have ready := transfers_formed R src accepts know.reads _ initial before transfer
    have well := know.states _ _ state
    have point := (entries_run know hf (standing_run stands) fn _ state).1
    exact (point.acts know.laws taken well ready).call know.laws (acts_wellFormed know.laws well ready) call _ _

/-- The ordinary case obtains store typing from the same standing
arrival and the same prefix as the version conditions. -/
theorem at_point (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (roots : SourceRootsTyped) (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect)
    (typed : ReferentsTyped) (known : ReferentsKnown)
    (pr : DescribePremises w permits src env start received)
    (race : RaceFreeRuns (R.started src start received) env)
    (soFar : DescribedSoFar (R := R) src env start received m prior)
    (stands : R.Standing src m prior s act p a inputs)
    (transfer : (p, some st, done ++ uses) ∈ (R.symbolic src).transfers (R.derives src))
    (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st done a b inputs out)
    (held : out v) (covers : CoversUnder (R.setting src) (st.applyAll done) b v)
    (bases : ReferentsHeld (R.setting src) (st.applyAll done) v b uses)
    (projected : ProjectedElementsHeld (R.setting src) (st.applyAll done) v b uses)
    (live : ∀ r, (b.store.root? r).isSome = true → b.store.rootExists r = true)
    (paths : ∀ f ∈ (R.source src).fns, p.fn = f.name → PathInputs f st done uses v) :
    ledAlike (R.setting src) (st.applyAll done) v b uses = true := by
  obtain ⟨f, hf, part⟩ := RootTypes.transfers_parts R src transfer
  have fn : p.fn = f.name := ((RootTypes.part_coded R src pr.accepts pr.reads pr.laws hf).2 _ part).1
  have types : TypesAt (st.applyAll done) v b :=
    typed covered formed roots ways selects R w permits src env start received pr race m prior soFar
      s act p a inputs stands st _ done uses transfer state rfl b out taken v held covers
  have folds := folds_at_point covered formed pr stands (acts_keepConstants taken held).1
  have entry := (entries_run (FormalsApart.runsKnown covered formed pr) hf (standing_run stands) fn st state).1
  exact on_transfer (done := done) (uses := uses) (rest := []) pr.accepts pr.reads pr.laws pr.sound pr.parts roots known hf
    (by rw [List.append_nil]; exact transfer) fn taken folds held covers types bases projected live entry (paths f hf fn)

/-- The second transfer after a call, or a row stopping before the
end of either transfer. Only the acts of the row need versions. -/
theorem at_edge (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (roots : SourceRootsTyped) (known : ReferentsKnown)
    (pr : DescribePremises w permits src env start received)
    (edge : OnEdge R src m prior s frame uses st b out)
    (held : out v) (covers : CoversUnder (R.setting src) st b v)
    (types : TypesAt st v b)
    (bases : ReferentsHeld (R.setting src) st v b uses)
    (projected : ProjectedElementsHeld (R.setting src) st v b uses)
    (live : ∀ r, (b.store.root? r).isSome = true → b.store.rootExists r = true)
    (paths : ∀ (initial : State (R.setting src)) (done rest : List (Act (R.setting src))),
      (SPt.of frame.point, some initial, done ++ uses ++ rest) ∈ (R.symbolic src).transfers (R.derives src) →
      st = initial.applyAll done → ∀ f ∈ (R.source src).fns, (SPt.of frame.point).fn = f.name →
      PathInputs f initial done uses v) :
    ledAlike (R.setting src) st v b uses = true := by
  obtain ⟨initial, a, done, rest, inputs, transfer, rfl, from_, taken⟩ := edge
  obtain ⟨f, hf, part⟩ := RootTypes.transfers_parts R src transfer
  have fn : (SPt.of frame.point).fn = f.name :=
    ((RootTypes.part_coded R src pr.accepts pr.reads pr.laws hf).2 _ part).1
  have folds := folds_at_edge covered formed pr from_ (acts_keepConstants taken held).1
  have entry := entries_at_edge (FormalsApart.runsKnown covered formed pr) pr.accepts hf fn from_
  exact on_transfer pr.accepts pr.reads pr.laws pr.sound pr.parts roots known hf transfer fn taken
    folds held covers types bases projected live entry (paths initial done rest transfer rfl f hf fn)

end Kernel.LedAlike
