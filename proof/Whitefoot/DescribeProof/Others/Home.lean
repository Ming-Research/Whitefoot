import Whitefoot.DescribeProof.Others

/-!
# A frame of today's executions is read at home (part L8, #2021)

Today's restriction to executions that began no member enters the proof of
`OthersAndAtomic` here alone (`at_home`): each frame is at a point that saves no
caller, so it is read in its own activation, whose origin is the strand's.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

namespace Kernel.DescribeProof.Home

open ReadyArrivalsProof Others

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

/-- A frame is read in its own activation, at a point that saves no caller.

It holds because `RealizesProgram` admits no node for an overlap site, so that no
site has begun its members (`plainPoints`). #1890 lets it admit one. A member's
points then save the caller, so they are not of this form; and the restriction
reaches a member's callees too, which stand at points without a caller but in
activations of the member's origin, so that the strand's name is no longer their
origin. `Origins.placed_origin` says what holds of all of them. -/
theorem at_home {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m) {s : StrandId} {st : Strand SourcePt}
    (found : m.strand? s = some st) {f : Frame SourcePt} (frame : f ∈ st.frames) :
    f.readAct = f.act ∧ f.point.caller = none :=
  have plain := plainPoints (c := R.started src entryStart received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts (codeRealizes h.accepts h.ownership free) reach st
    (List.mem_of_find?_eq_some found) f frame
  ⟨(SourcePt.reading_plain plain).1 f.act, plain⟩

/-- The same of the frame a strand executes a row of next. -/
theorem ready_home {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) : f.readAct = f.act ∧ f.point.caller = none := by
  obtain ⟨_, st, found, _, _, _, callers, frames⟩ := ready
  exact at_home h free reach found (by rw [frames]; exact List.mem_cons_self)

end Kernel.DescribeProof.Home
