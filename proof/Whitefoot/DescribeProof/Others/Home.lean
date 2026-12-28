import Whitefoot.DescribeProof.Others

/-!
# A frame of today's executions is read at home (part L8, #2021)

In today's executions no overlap site has begun its members, so each frame is at a
point that saves no calling activation and is read in its own activation (`at_home`).

The proof of `OthersAndAtomic` takes the same restriction in a second form: that
the origin of each frame's activation is the strand's own, which chapter 7's
`ExitHistory.frame_ids` gives. `Holds.lean` (`keeps`, `act_own`),
`Parameters.lean` (`given`), `Forms/Came.lean`, `Forms/Inside.lean` (`ready_id`,
`binding_since`) and `others_kept` take it there. Both forms change with #1890.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

namespace Kernel.DescribeProof.Home

open ReadyArrivalsProof Others

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

/-- A frame is read in its own activation, at a point that saves no calling activation.

The calls-only prefix excludes preparatory launch frames. For calls, it holds because `RealizesProgram` admits no node for an overlap site, so that no
site has begun its members (`barePoints`). #1890 lets it admit one. A member's
points then save the caller, so they are not of this form; and the restriction
reaches a member's callees too: they stand at points without a caller, so this
theorem holds of them, but their activations have the member's origin, so
`ExitHistory.frame_ids` no longer gives the strand's own. `Origins.placed_origin` says what holds of all of them. -/
theorem at_home {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m) {s : StrandId} {st : Strand SourcePt}
    (calls : m.CallsOnly (R.code src))
    (found : m.strand? s = some st) {f : Frame SourcePt} (frame : f ∈ st.frames) :
    f.readAct = f.act ∧ SPt.of f.point = SPt.of { f.point with caller := none } := by
  have bare := barePoints (c := R.started src entryStart received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once
    (codeRealizes h.accepts h.ownership free) reach st (List.mem_of_find?_eq_some found) f frame
  have plain : f.point.caller = none := by
    rcases (calls st (List.mem_of_find?_eq_some found) f frame).1 with plain | ⟨act, call⟩
    · exact plain
    · rcases bare with none_ | ⟨_, _, launch, _⟩
      · rw [call] at none_
        contradiction
      · rw [call] at launch
        contradiction
  exact ⟨(SourcePt.reading_plain plain).1 f.act, by simp [SPt.of, SourcePt.callAct?, SourcePt.sourcePhase, plain]⟩

/-- The same of the frame a strand executes a row of next. -/
theorem ready_home {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) : f.readAct = f.act ∧ f.point.caller = none := by
  have plain := ready_plain h free reach ready
  exact ⟨(SourcePt.reading_plain plain).1 f.act, plain⟩

end Kernel.DescribeProof.Home
