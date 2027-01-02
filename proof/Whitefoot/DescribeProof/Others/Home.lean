module

public import Whitefoot.DescribeProof.Others

/-!
# Before the first launch a frame is read at home (part L8, #2021)

Where no executed row began an overlap site (`LandsAt.launchFree`), each frame is at a
point that saves no calling activation and is read in its own activation (`at_home`).

The proof of `OthersAndAtomic` takes the same restriction in a second form: that
the origin of each frame's activation is the strand's own, which chapter 7's
`ExitHistory.frame_ids` gives. `Holds.lean` (`keeps`, `act_own`),
`Parameters.lean` (`given`), `Forms/Came.lean`, `Forms/Inside.lean` (`ready_id`,
`binding_since`) and `others_since` take it there. Both forms change with #2482.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel.DescribeProof.Home

open ReadyArrivalsProof Others

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

/-- A frame is read in its own activation, at the source's own point: one that saves
no calling activation, or the statement or header a site is launched from.

It holds because no executed row began a site (`barePoints`): the premises of a
described program say that none launches a group (`DescribePremises.unlaunched`),
which #2482 removes. A member's
points then save the caller, so they are not of this form; and the restriction
reaches a member's callees too: they stand at points without a caller, so this
theorem holds of them, but their activations have the member's origin, so
`ExitHistory.frame_ids` no longer gives the strand's own. `Origins.placed_origin` says what holds of all of them. -/
theorem at_home {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m) {s : StrandId} {st : Strand SourcePt}
    (found : m.strand? s = some st) {f : Frame SourcePt} (frame : f ∈ st.frames) :
    f.readAct = f.act ∧ SPt.of f.point = SPt.of { f.point with phase := f.point.sourcePhase, caller := none } := by
  have bare := barePoints (c := R.started src entryStart received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once
    h.reaches h.launchFree st (List.mem_of_find?_eq_some found) f frame
  have apart : f.point.callAct? = none ∧ f.point.inside = none := by
    rcases bare with plain | ⟨_, _, launch, _⟩
    · simp only [SourcePt.callAct?, SourcePt.inside, plain, and_self]
    · simp only [SourcePt.callAct?, SourcePt.inside, launch, and_self]
  refine ⟨?_, ?_⟩
  · show f.point.callAct?.getD ((f.point.inside.map (·.base)).getD f.act) = f.act
    rw [apart.1, apart.2]
    rfl
  · rw [SPt.of_plain (pt := { f.point with phase := f.point.sourcePhase, caller := none }) rfl]
    simp [SPt.of, apart.1]

/-- The same of the frame a strand executes a row of next. -/
theorem ready_home {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : RunsAt w permits src env entryStart received m) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) : f.readAct = f.act ∧ f.point.caller = none := by
  have plain := ready_plain h ready
  exact ⟨(SourcePt.reading_plain plain).1 f.act, plain⟩

end Kernel.DescribeProof.Home
