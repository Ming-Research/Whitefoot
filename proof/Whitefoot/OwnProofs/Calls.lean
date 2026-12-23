import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F, part 1 (#819): the steps a realized run does not take

`OtherStepsAgree` of a sequential program
(`otherStepsAgree_of_sequential`), and `HostStepsAgree` and `HostStepsShare`
of every program (`hostStepsAgree`, `hostStepsShare`), each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. A realized run of a sequential
program has one strand, in the mode that runs rows, each of its frames at a
point of a node (`reached_shape`, `OwnProofs/Strands.lean`): at the nodes of
such a program `controlMatches` admits only `goto`, `scopeExit`, `call`,
`ret` and the creation of a shared object (`stepRealizes_realizable`), so no
step starts, joins or overlaps a context, or reaches a host or atomic
statement. So a step that is neither a step the strand owes nor a row step
that ends with a control is a row step of a strand with no frame or whose row
is not defined, which gives no machine. Of a program that starts a strand,
`OtherStepsAgree` speaks of the step of a strand that joins, which this proof
leaves open. Every strand of a machine any realized run reaches runs rows or
waits at a join or at an atomic statement (`reached_strands`), so the host
produces no outcome in it
(`produceStep` needs a strand that waits on the host), and its termination
ends the execution, after which the invariant asks only that the machine keep
its trace, and the second invariant (`Realized.AllShare`) nothing.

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
a step a strand owes nor a row step ending with a control keeps the
invariant: there is none. The strand that steps is the run's one strand,
which runs rows (`reached_shape`); with no step owed its step is its row step
(`stepStrand_row`), which gives no machine for a strand with no frame or a
row that is not defined. -/
theorem otherStepsAgree_of_sequential {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (hseq : R.prog.sequential = true) {m m' : Machine P} {s : StrandId} {st : Strand P}
    (hfrom : R.StepFrom m s st m') (hpend : st.pending = [])
    (hrow : ¬ (st.mode = .run ∧ ∃ f callers store evs ctl, st.frames = f :: callers ∧
        R.result m st f = .ok store evs ctl)) : R.AllAgree m' := by
  obtain ⟨⟨hreal, _, hreach, _⟩, _, hst, hstep, _⟩ := hfrom
  obtain ⟨x, hsts, hxm, _⟩ := reached_shape hseq hreal hreach
  have hstx := RunShape.strand_eq hsts hst
  subst hstx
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

/-- Every step of the host keeps the invariant. Every strand of a machine a
realized run reaches runs rows or waits at a join or at an atomic statement
(`reached_strands`), so the host produces no outcome in it (`produceStep` needs a strand that waits on the
host); the termination ends the execution and keeps the trace's recording, so
the invariant asks nothing more of the machine after it. -/
theorem hostStepsAgree : HostStepsAgree := by
  intro C P Ty _ _ R m m' src hreached hq hsrc hstep
  obtain ⟨hreal, _, hr, _⟩ := hreached
  cases src with
  | strand s => exact absurd rfl (hsrc s)
  | host s => exact (Strands.StrandsShape.no_production (reached_strands hreal hr) hstep).elim
  | terminate =>
    obtain ⟨_, hend, hrec, _, _, _⟩ := stepAt_terminate hstep
    refine ⟨hrec.trans hq.1, ?_⟩
    intro h
    simp [hend] at h

/-- Every step of the host keeps the second invariant: the host produces no
outcome in a realized run (`reached_strands`), and the termination ends the
execution, after which `Realized.AllShare` asks nothing. -/
theorem hostStepsShare : HostStepsShare := by
  intro C P Ty _ _ R m m' src hreached _ hsrc hstep
  obtain ⟨hreal, _, hr, _⟩ := hreached
  cases src with
  | strand s => exact absurd rfl (hsrc s)
  | host s => exact (Strands.StrandsShape.no_production (reached_strands hreal hr) hstep).elim
  | terminate =>
    obtain ⟨_, hend, _, _, _, _⟩ := stepAt_terminate hstep
    intro h
    simp [hend] at h

end Kernel
