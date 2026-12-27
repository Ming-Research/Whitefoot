import Whitefoot.DescribeProof.Expressions.OperationTaken
import Whitefoot.DescribeProof.Expressions.UpdateGiven
import Whitefoot.DescribeProof.InPlaceReturns

/-!
# Calls and starts take the acts of their arguments (part L8, #2154)

A continuation identifies the calling statement. A start is listed at
its own point, before any join. The machine's control distinguishes
evaluating a call from reading the outer references of a site there.
-/

namespace Kernel.DescribeProof

namespace CallTaken

private theorem runs_here {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {e : Tree} {dc : DeclaredCall σ}
    (declared : declaredCall? prm sp src e = some dc) (none_ : callOf prm src e = none) :
    dc.enters = false := by
  unfold declaredCall? at declared
  split at declared
  · rename_i _ _ entered
    rw [none_] at entered
    cases entered
  split at declared
  · split at declared
    · cases declared
    · dsimp only at declared
      split at declared
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 declared
        rfl
      · cases declared
  · cases declared

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

theorem calls_take (H : Known w permits src env start received m prior) : CallsTake R src env start m prior where
  calls := by
    intro _ s f strand ready found q before info after st inputs into state traced store events c ran evaluates
    have caller := Others.ready_plain H.base H.free H.reach ready
    rcases CallPoints.call_at H.base.reads caller into with five |
        ⟨fn, tree, rd, fuel, written, at_, e, dc, call, declared, read⟩
    · rw [InPlaceCalls.source_at_join (c := R.code src) caller five] at ran
      have no := own_execRow_finishes strand.reach (sourceRow_join five) ran
      exact absurd (evaluates.symm.trans no) (by decide)
    · refine ⟨call_opens H ready at_ call declared, ?_⟩
      have listed := List.mem_append_left (R.symbolic src).starts (EntryRows.into_listed H.base.accepts H.base.reads into)
      have stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs :=
        ⟨_, traced, .inl rfl⟩
      rcases read with ⟨plain, nm, result, site, read⟩ | ⟨u, nm, result, site, ver, put, kind, update, read, names⟩
      · cases is : callOf (R.params src) (R.source src) e with
        | some pair =>
          obtain ⟨g, args⟩ := pair
          exact entered_given H ready found at_ state stands listed call declared is plain read ran evaluates
        | none =>
          exact operation_taken H ready found at_ state stands listed call declared (runs_here declared is) read ran evaluates
      · exact updated_given H ready found at_ state stands listed call declared kind update read names ran evaluates
  starts := by
    intro _ s f strand ready found before info st inputs listed state traced store events entry args dest next walk ran
    exact starts_take H ready found listed state traced ran rfl

end CallTaken

/-- The call clause under the premises of expression evaluation. #2200
supplies the place step for the induction on the argument expressions. -/
theorem callsTake_of_places (places : PlacesStep) (forms : ReferencesForm)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect) (referents : ReferentsTyped)
    (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (writes : EveryDescribed WritesTake)
    (others : OthersAndAtomic) : EveryDescribed CallsTake := by
  intro R w permits src env start received h free m prior so
  exact CallTaken.calls_take (w := w) (permits := permits) (received := received)
    ⟨h, free, so, covered, formed, typed, others,
      ways R w permits src env start received h free m prior so,
      references covered formed ways R w permits src env start received h free m prior so,
      referents covered formed typed ways references R w permits src env start received h free m prior so,
      led covered formed typed ways references R w permits src env start received h free m prior so,
      keys R w permits src env start received h free m prior so,
      writes R w permits src env start received h free m prior so, places, forms⟩

#print axioms callsTake_of_places

end Kernel.DescribeProof
