import Whitefoot.DescribeProof.EdgeBegins
import Whitefoot.DescribeProof.FormalsApart
import Whitefoot.DescribeProof.Transfers
import Whitefoot.RowActsStatements

/-!
# The versions follow the store after each write (part L8, #2010)

`writes_follow` is `WritesTake.follows`. An act on an edge of a frame's point
that changes the store is formed in its state and is taken from an arrival the
state covers, so `StateProof/Follows.lean` gives what the versions hold after
it, whichever arrival the act leaves. What that asks of the activation's own
bindings, that a write at one reaches no referent, is
`FormalsApart.Separate.beside`.
-/

namespace Kernel
namespace DescribeProof

open StateProof StateProof.FollowsProof FormalsApart

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

theorem writes_follow (covered : StepStaysCovered) (codeFormed : AcceptedCodeFormed) {w : Witness R}
    {permits : HostPermits} (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) {act : Act (R.setting src)}
    (changes : act.changesStore = true) : FollowsAfter R src m prior s f act := by
  intro st a held on a1 out taken before v hv covers
  have know := runsKnown covered codeFormed h
  obtain ⟨st0, a0, pre, post, inputs, listed, rfl, from_, came⟩ := on
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at formed
  obtain ⟨⟨formedPre, formedAct⟩, _⟩ := formed
  simp only [State.actsFormed, Bool.and_true] at formedAct
  obtain ⟨wf0, apart0⟩ := begins_apart know h.accepts (EntryRecords.reading_outside h free ex ready) from_
  have wf := FormsProof.acts_wellFormed know.laws wf0 formedPre
  cases taken with
  | cons _ _ _ _ _ _ _ _ _ rest =>
    cases rest
    obtain ⟨u, batch, hu, coversU, fresh, one, keeps, _⟩ := hv
    obtain ⟨begun, hbegun, _⟩ := Identities.acts_keep know.laws came wf0 formedPre u hu
    have apart := (acts_apart know.laws came wf0 formedPre ⟨u, hu⟩).2 (apart0 ⟨begun, hbegun⟩)
    have supplied := coversUnder_supply batch fresh coversU
    have was := versionsFollow_val (evalAll_supply u _ batch fresh) (before u hu coversU)
    cases act with
    | write root place wk ver =>
      have known : wk ≠ .effect := by simpa [Act.changesStore] using changes
      have rooted := formedAct
      simp only [Act.formedIn, Bool.and_eq_true] at rooted
      exact follows_write know.laws wf supplied formedAct known one keeps covers
        (apart.beside know.laws wf supplied rooted.2) was
    | through ref place wk ver =>
      have known : wk ≠ .effect := by simpa [Act.changesStore] using changes
      have rooted := formedAct
      simp only [Act.formedIn, Bool.and_eq_true] at rooted
      exact follows_through know.laws wf supplied formedAct known one keeps covers
        (apart.beside know.laws wf supplied rooted.1.2) was
    | declare x root y ver => exact follows_declare know.laws wf supplied formedAct one keeps covers was
    | _ => cases changes

end DescribeProof
end Kernel
