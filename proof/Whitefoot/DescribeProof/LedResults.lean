import Whitefoot.DescribeProof.LedCode

/-!
# Comparing all paths at a reading cut (#2191)

The transfer supplies the paths, the offset producers and the checks.
The evaluation of an offset gives the type of its value.
-/

namespace Kernel.LedAlike

open DescribeProof FormsProof StateProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {frame : Frame SourcePt} {p : SPt} {act : ActId}
  {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
  {inputs out : SValuation → Prop} {done uses : List (Act (R.setting src))} {v : SValuation}
  {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}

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
    (offsets : OffsetsTyped (R.setting src) (st.applyAll done) v uses) :
    ledAlike (R.setting src) (st.applyAll done) v b uses = true := by
  obtain ⟨f, hf, part⟩ := RootTypes.transfers_parts R src transfer
  have fn : p.fn = f.name := ((RootTypes.part_coded R src pr.accepts pr.reads pr.laws hf).2 _ part).1
  have types : TypesAt (st.applyAll done) v b :=
    typed covered formed roots ways selects R w permits src env start received pr race m prior soFar
      s act p a inputs stands st _ done uses transfer state rfl b out taken v held covers
  have folds := folds_at_point covered formed pr stands (acts_keepConstants taken held).1
  have entry := (entries_run (FormalsApart.runsKnown covered formed pr) hf (standing_run stands) fn st state).1
  have paths := PathInputs.of_transfer (pre := done) (later := uses) (tail := [])
    pr.accepts pr.reads pr.laws hf fn (by rw [List.append_nil]; exact transfer) offsets
  exact on_transfer (done := done) (uses := uses) (rest := []) pr.accepts pr.reads pr.laws pr.sound pr.parts roots known hf
    (by rw [List.append_nil]; exact transfer) fn taken folds held covers types bases projected live entry paths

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
    (offsets : OffsetsTyped (R.setting src) st v uses) :
    ledAlike (R.setting src) st v b uses = true := by
  obtain ⟨initial, a, done, rest, inputs, transfer, rfl, from_, taken⟩ := edge
  obtain ⟨f, hf, part⟩ := RootTypes.transfers_parts R src transfer
  have fn : (SPt.of frame.point).fn = f.name :=
    ((RootTypes.part_coded R src pr.accepts pr.reads pr.laws hf).2 _ part).1
  have folds := folds_at_edge covered formed pr from_ (acts_keepConstants taken held).1
  have entry := entries_at_edge (FormalsApart.runsKnown covered formed pr) pr.accepts hf fn from_
  have paths := PathInputs.of_transfer pr.accepts pr.reads pr.laws hf fn transfer offsets
  exact on_transfer pr.accepts pr.reads pr.laws pr.sound pr.parts roots known hf transfer fn taken
    folds held covers types bases projected live entry paths

end Kernel.LedAlike

namespace Kernel

theorem referentsLedAlike : ReferentsLedAlike := by
  intro covered formed roots ways selects typed known R w permits src env start received pr race m prior soFar
    s act p a inputs stands st acts pre post transfer state split b out taken v held covers bases projected offsets live
  subst split
  exact LedAlike.at_point covered formed roots ways selects typed known pr race soFar stands transfer state taken
    held covers bases projected live offsets

#print axioms referentsLedAlike
#print axioms LedAlike.at_edge

end Kernel
