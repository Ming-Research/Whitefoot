module

public import Whitefoot.DescribeProof.Executed
public import Whitefoot.OwnProofs.ReadsTyped
public import Whitefoot.OwnProofs.ReferenceTracking
public import Whitefoot.SafetyProof.StarterFacts

/-! # A first launch meets what a launch takes of its starter

Chapter 7's results hold up to the first machine where a site is launched
(`LandsAt`), whether or not the members then overlap. For a launch with none
before it they give the facts of `StarterFacts.lean`, so those facts can be
met. A launch after another needs them from elsewhere: after one whose members
ran in order (#2253), or one whose members overlapped (#2118). -/

@[expose] public section

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {ms : Nat → Machine SourcePt} {j : Nat}

/-- A machine before the launch was stepped from on the way there. -/
theorem steppedBefore (run : RunTo (R.started src start received) env ms j) {n : Nat} (lt : n < j) :
    StrictlyBefore (R.started src start received) env (ms j) (ms n) := by
  obtain ⟨by_, step⟩ := run.2 n lt
  exact ⟨run.started (Nat.le_of_lt lt), ms (n+1), by_, step, run.reaches lt (Nat.le_refl j)⟩

/-- Every row before a first launch is typed. -/
theorem rowsOfLanded (landed : LandsAt w permits src env start received (ms j))
    (run : RunTo (R.started src start received) env ms j) (attempts : AttemptsMatch w src env start received)
    (keys : KeysFollowTheirNode (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src)
      w.nodeOf w.types w.ownVal w.keyOrigins) (st : Strand SourcePt) :
    StarterRows w src (R.started src start received) env ms j st := by
  intro n lt parent frame fs look frames idle mode step
  have here := landed.before (steppedBefore run lt)
  have reach := (steppedBefore run lt).1
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨x, look', active⟩, _⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (look.symm.trans look')
  have running : (w.realized src env start received).run.Running (ms n) st.id parent frame :=
    Realized.run_running.mpr ⟨reach, live, look, idle, mode, fs, frames⟩
  obtain ⟨fn, i, cx, input, node, there, found, answers⟩ :=
    rowTypedAt (runs := w.types.runs) partBoundariesHold here.source attempts.attempts here.ownership.named running
      fun fn i b point body => (referencesKindedAt attempts.attempts here.ownership.named here.rows.references
        here.source (fun u at_ => here.counted u (Realized.run_passedBy.mp at_)) live look frames point body
        fun _ => running).2 mode
  have aligned := ((keys (ms n) st.id parent frame fs fn i cx input node reach live look active idle frames there
    found).1 mode).1
  exact ⟨fn, i, cx, input, node, _, _, there, found, aligned.expansion, answers⟩

#print axioms rowsOfLanded

end Kernel.MemberEntry
