import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F, part 1 (#819): the steps a realized run does not take

The proofs of `OtherStepsAgree` and `HostStepsAgree`, each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. A realized
run has one strand, in the mode that runs rows, each of its frames at a point
of a node (`reached_shape`, `OwnProofs/Common.lean`): `controlMatches` admits
only `goto`, `scopeExit`, `call`, `ret` and the creation of a shared object,
so no step starts, joins or overlaps a context, or reaches a host or atomic
statement. So a step that is neither a step the strand owes nor a row step
that ends with a control is a row step of a strand with no frame or whose row
is not defined, which gives no machine. The host's production of an outcome
needs a strand that waits on the host, which a realized run has none of, and
its termination ends the execution, after which the invariant asks only that
the machine keep its trace.

Block F's other statements are proved in three parts, each an item with a file
of its own: `WritesUnderRow` and `EffectCover` in `Cover.lean` (#929),
`CallEntryAgrees` and `ReturnAgrees` in `CallSteps.lean` (#930), and
`SuspendedFramesAgree` and `CallAliasing` in `Waiting.lean` (#931).
`research/investigations/spec-redesign/LEAN-L4.md`, "Block F's parts", gives
what each proves and may take as a premise.
-/

namespace Kernel

/-- Every step that is neither a step a strand owes nor a row step ending
with a control keeps the invariant: there is none. The strand that steps is
the run's one strand, which runs rows (`reached_shape`); with no step owed its
step is its row step (`stepStrand_row`), which gives no machine for a strand
with no frame or a row that is not defined. -/
theorem otherStepsAgree : OtherStepsAgree := by
  intro C P Ty _ _ R m m' s st hfrom hpend hrow
  obtain ⟨⟨hreal, _, hreach, _⟩, _, hst, hstep⟩ := hfrom
  obtain ⟨x, hsts, hxm, _⟩ := reached_shape hreal hreach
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

/-- Every step of the host keeps the invariant. A realized run's one strand
runs rows (`reached_shape`), so the host produces no outcome in it
(`produceStep` needs a strand that waits on the host); the termination ends
the execution and keeps the trace's recording, so the invariant asks nothing
more of the machine after it. -/
theorem hostStepsAgree : HostStepsAgree := by
  intro C P Ty _ _ R m m' src hreached hq hsrc hstep
  obtain ⟨hreal, _, hr, _⟩ := hreached
  obtain ⟨x, hsts, hxm, _⟩ := reached_shape hreal hr
  cases src with
  | strand s => exact absurd rfl (hsrc s)
  | host s =>
    exfalso
    simp only [stepAt] at hstep
    split at hstep
    · unfold produceStep at hstep
      cases hs : m.strand? s with
      | none => simp [hs] at hstep
      | some st =>
        have hstx := RunShape.strand_eq hsts hs
        subst hstx
        simp [hs, hxm] at hstep
    · cases hstep
  | terminate =>
    simp only [stepAt] at hstep
    split at hstep
    · cases ht : R.env.inputs.termination with
      | none => simp [terminateStep, ht] at hstep
      | some ks =>
        obtain ⟨k, status⟩ := ks
        simp only [terminateStep, ht] at hstep
        by_cases hk : k ≤ m.hostDone
        · simp only [if_pos hk] at hstep
          obtain rfl := Option.some.inj hstep
          refine ⟨?_, ?_⟩
          · first | exact hq.1 | simpa [commit] using hq.1
          · intro h
            simp [commit] at h
        · simp [hk] at hstep
    · cases hstep

end Kernel
