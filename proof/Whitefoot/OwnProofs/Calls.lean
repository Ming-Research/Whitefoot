import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F, part 1 (#819): the steps a realized run does not take

`OtherStepsAgree` of a sequential program
(`otherStepsAgree_of_sequential`). A realized run of a sequential
program has one strand, which runs rows or waits on the host, each of its
frames at a point of a node (`reached_shape`, `OwnProofs/Strands.lean`): at
the nodes of such a program `controlMatches` admits no control that starts,
joins or overlaps a context or reaches an atomic statement
(`stepRealizes_realizable`). So a step that is neither a step the strand owes,
nor a row step that ends with a control, nor the resume of a host call
(`HostResumeAgrees`) is a row step of a strand with no frame or whose row
is not defined, which gives no machine. Of a program that starts a strand,
`OtherStepsAgree` speaks of the step of a strand that joins, which this proof
leaves open.

Part 2 covers `WritesUnderRow` and `EffectCover` in `Cover.lean` (#929).
Part 3 covers `CallEntryAgrees` (#1796) and, for sequential programs,
`ReturnAgrees` (#930) in `CallSteps.lean`, which joins `CallEntry.lean`,
`CallHistory.lean`, `CallWaits.lean`, `CallReturn.lean` and
`UpdateReturn.lean`. The last is the return to a caller waiting at an update
(`UpdateReturnAgrees`, #1674).
Part 4 shares the argument and resume-edge corrections (#931) between
the waiting and call aliasing proofs. The call checks and lemmas in
`Waiting.lean` (#1082) support the stack order (#1146) used by
`SuspendedFramesAgree` (#1144) and by `createKeepsSuspended` (#1145), which
`WaitingCreate.lean` proves of every program.
`CallAliasing` in `Aliasing.lean` (#1147) uses what one call selects for
its callee in `CallCover.lean` (#1148).
`research/investigations/spec-redesign/LEAN-L4.md`, "Block F's parts", gives
what each proves and may take as a premise.
-/

namespace Kernel

/-- Of a sequential program, every step that is neither
a step a strand owes, nor a row step ending with a control, nor the resume of
a host call keeps the invariant: there is none. The strand that steps is the
run's one strand, which runs rows (`reached_shape`); with no step owed its step is its row step
(`stepStrand_row`), which gives no machine for a strand with no frame or a
row that is not defined. -/
theorem otherStepsAgree_of_sequential {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (hseq : R.prog.sequential = true) {m m' : Machine P} {s : StrandId} {st : Strand P}
    (hfrom : R.StepFrom m s st m') (hpend : st.pending = [])
    (hrow : ¬ (st.mode = .run ∧ ∃ f callers store evs ctl, st.frames = f :: callers ∧
        R.result m st f = .ok store evs ctl)) (runs : ¬ st.atHost) : R.AllAgree m' := by
  obtain ⟨⟨hreal, _, hreach, _⟩, _, hst, hstep, _⟩ := hfrom
  obtain ⟨x, hsts, hxm, _⟩ := reached_shape hseq hreal hreach
  have hstx := RunShape.strand_eq hsts hst
  subst hstx
  have hxm : st.mode = .run := hxm.resolve_right runs
  exfalso
  apply hrow
  refine ⟨hxm, ?_⟩
  obtain ⟨m'', e, hss⟩ := stepBy_next hstep
  obtain ⟨hend, ⟨st', hst', hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  rw [hst] at hst'
  cases hst'
  rw [stepStrand_row hend hst hcomp hexh hpend hxm] at hss
  have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  unfold rowStep at hss
  rw [hreach] at hss
  cases hfr : st.frames with
  | nil => simp [hfr] at hss
  | cons f callers =>
    cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
    | stuck why => simp [hfr, hex] at hss
    | ok store evs ctl => exact ⟨f, callers, store, evs, ctl, rfl, hex⟩

end Kernel
