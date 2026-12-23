import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F, part 1 (#819): the steps of the host

`HostStepsAgree` and `HostStepsShare` of every program (`hostStepsAgree`,
`hostStepsShare`), each a theorem of namespace `Kernel` whose type is the
statement, listed in `Whitefoot/theorems.txt` under this file. Every strand of
a machine any realized run reaches runs rows or waits at a join or at an atomic
statement (`reached_strands`), so the host produces no outcome in it
(`produceStep` needs a strand that waits on the host), and its termination
ends the execution, after which the invariant asks only that the machine keep
its trace, and the second invariant (`Realized.AllShare`) nothing.
`OtherSteps.lean` proves `OtherStepsAgree` (#1811).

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
