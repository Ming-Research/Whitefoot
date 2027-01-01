module

public import Whitefoot.DescribeProof.Expressions.OperationTaken
public import Whitefoot.DescribeProof.Expressions.StageTaken
public import Whitefoot.DescribeProof.Expressions.TransferGiven
public import Whitefoot.DescribeProof.Expressions.UpdateGiven
public import Whitefoot.DescribeProof.InPlaceReturns

/-!
# Calls and starts take the acts of their arguments (part L8, #2154)

A continuation identifies the calling statement. A start is listed at
its own point, before any join. The machine's control distinguishes
evaluating a call from reading the outer references of a site there.
-/

@[expose] public section


namespace Kernel.DescribeProof

namespace CallTaken

/-- An assignment the reading takes as no update is none for the row either,
but for an instance without a parameter. -/
theorem not_updated {prm : RowParams} {src : Source} {who : String} {s : Tree}
    (h : updatedBy? prm src who s = none) :
    updateOf prm src s = none ∧ ∀ u, targetUpdateOf? prm src who s = some u → u.target.params = [] := by
  unfold updatedBy? at h
  split at h
  · cases h
  · rename_i source
    refine ⟨source, fun u target => ?_⟩
    rw [target, Option.bind_some] at h
    cases ps : u.target.params with
    | nil => rfl
    | cons p rest =>
      rw [ps] at h
      cases h

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

theorem calls_take (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch) (H : Known w permits src env start received m prior) :
    CallsTake R src env start m prior where
  calls := by
    intro described s f strand ready found q before info after st inputs into state traced store events c ran evaluates
    have caller := Others.ready_plain H.runs ready
    have listed := List.mem_append_left (R.symbolic src).starts (EntryRows.into_listed H.base.accepts H.base.reads into)
    have stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs :=
      ⟨_, traced, .inl rfl⟩
    rcases CallPoints.call_at H.base.reads caller into with five |
        ⟨fn, mem, ed, stage, acts, called, is, given⟩ | ⟨fn, tree, rd, fuel, written, e, dc, call⟩ |
        ⟨fn, tree, rd, fuel, written, at_, e, dc, call, declared, read⟩
    · rw [InPlaceCalls.source_at_join (c := R.code src) caller five] at ran
      have no := own_execRow_finishes strand.reach (sourceRow_join five) ran
      exact absurd (evaluates.symm.trans no) (by decide)
    · subst acts given
      obtain ⟨rd, fuel, written, e, dc, call⟩ := CallPoints.stage_call H.base.reads caller mem stage is
      exact ⟨by rw [statement_plain H ready]; exact call.opens,
        stage_taken borrows matchHost H described ready found mem call state stands listed ran evaluates⟩
    · obtain ⟨nm, result, site, read⟩ := call.args
      exact ⟨by rw [statement_plain H ready]; exact call.opens,
        transfer_taken H ready found call.found call.phase call.kind call.sole call.made call.outside call.mem
          call.listed state stands listed (fun _ => call.stands) call.origin read ran evaluates⟩
    · refine ⟨call_opens H ready at_ call declared, ?_⟩
      rcases read with ⟨plain, nm, result, site, read⟩ | ⟨u, nm, result, site, ver, put, kind, update, read, names⟩
      · rcases declared_cases declared with ⟨g, as, _, is, _⟩ | ⟨t, ts, _, _, inst, _⟩ |
            ⟨ck, op, d, as, _, _, _, _, _, _, eq⟩
        · exact entered_given H ready found at_ state stands listed call declared is
            (fun kind => (not_updated (plain kind)).1) read ran evaluates
        · refine instance_given borrows matchHost H described ready found at_ state stands listed call declared inst
            (fun kind => ?_) read ran evaluates
          cases target : targetUpdateOf? (R.params src) (R.source src) fn.name tree with
          | none => rfl
          | some u =>
            obtain ⟨e', a, expr, inst', _⟩ := target_update target
            obtain rfl := EntryCalls.rowCall_same at_.one call (.assigned kind expr)
            have count := at_.arity (.inl ⟨rfl, call⟩) inst'
            rw [(not_updated (plain kind)).2 u target] at count
            cases count
        · exact operation_taken H ready found at_ state stands listed call (by rw [at_.name]; exact declared)
            (by rw [eq]; rfl) read ran evaluates
      · cases source : updateOf (R.params src) (R.source src) tree with
        | some v =>
          unfold updatedBy? at update
          rw [source] at update
          obtain rfl := Option.some.inj update
          exact updated_given H ready found at_ state stands listed call declared kind source read names ran evaluates
        | none =>
          unfold updatedBy? at update
          rw [source] at update
          obtain ⟨v, target, update⟩ := Option.bind_eq_some_iff.1 update
          obtain ⟨p, first, rfl⟩ := Option.map_eq_some_iff.1 update
          exact instance_updated borrows matchHost H described ready found at_ state stands listed call declared kind source
            target (param := p.1) (by rw [first]; rfl) read names ran evaluates
  starts := by
    intro _ s f strand ready found before info st inputs listed state traced store events entry args dest next walk ran
    exact starts_take H ready found listed state traced ran rfl

end CallTaken

/-- The call clause under the premises of expression evaluation. #2259 closes
the place step for the induction on the argument expressions (from #2200's
conditional step), the formation of references (from `references_form_of`) and
that of the length of selected entries. #2231 gives the targets of the direct
borrows passed to a host. `HostReferencesMatch` connects the evaluated
references to the final event of the same host call. -/
theorem callsTake_of_places (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect) (referents : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (writes : EveryDescribed WritesTake) (others : OthersAndAtomic) : EveryDescribed CallsTake := by
  intro R w permits src env start received h free m prior so
  exact CallTaken.calls_take (w := w) (permits := permits) (received := received) borrows matchHost
    (CallTaken.Known.of_walks places forms entries selections whole covered formed typed ways references referents known led keys writes others
      h free so)

#print axioms callsTake_of_places

end Kernel.DescribeProof
