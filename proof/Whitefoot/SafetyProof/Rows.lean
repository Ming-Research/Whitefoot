module

public import Whitefoot.SafetyProof.Contexts
public import Whitefoot.SafetyProof.OwnershipContents
public import Whitefoot.OwnProofs.ReferenceTracking
public import Whitefoot.OwnProofs.ReadsTyped

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The ownership premises and the check of the reference table give the
facts each event needs to type its reads, in an execution that launches no
parallel group. -/
theorem readsOfRuns (accepts : R.Accepts src) (h : ChapterPremises w src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (never : LaunchesNone (R.started src start received) env) :
    ReadsTyped (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.types :=
  have plain : (w.realized src env start received).MemberFree :=
    memberFree accepts h.contexts.sites h.rows.texts h.rows.once never
  have reached : ∀ m, Reaches (R.started src start received) env (Machine.start (R.started src start received)) m →
      (w.realized src env start received).run.Reached m := fun m reach => (reached_of_realizes (R := w.realized src env start received)
    plain (codeRealizes accepts h.ownership free) (h.ownership.holds free) h.ownership.constants
    (h.ownership.handles free) (h.ownership.quiet free) (h.ownership.walks free) (h.ownership.starts free)
    h.ownership.waits (h.ownership.contents accepts free) (h.ownership.types free) h.ownership.literals m reach).1
  readsTyped_of (R := w.realized src env start received) partBoundariesHold plain reached (h.ownership.attempts free)
    (h.ownership.headers free) (h.ownership.keys free) h.ownership.named
    (referencesKinded plain reached (h.ownership.attempts free) h.ownership.named (h.ownership.counted free) h.rows.references)

end Kernel
