import Whitefoot.SafetyProof.Ownership
import Whitefoot.OwnProofs.ReferenceTracking

namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The ownership premises and the check of the reference table give the
facts each event needs to type its reads. -/
theorem readsOfRuns (accepts : R.Accepts src) (h : ChapterPremises w src env start received)
    (free : RaceFreeRuns (R.started src start received) env) :
    ReadsTyped (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.types.runs :=
  have reached : ∀ m, Reaches (R.started src start received) env (Machine.start (R.started src start received)) m →
      (w.realized src env start received).run.Reached m := fun m reach => (reached_of_realizes (R := w.realized src env start received)
    (codeRealizes accepts h.ownership free) (h.ownership.holds free) h.ownership.constants
    (h.ownership.handles free) (h.ownership.quiet free) (h.ownership.walks free) (h.ownership.starts free)
    h.ownership.waits (h.ownership.contents free) (h.ownership.types free) h.ownership.literals m reach).1
  readsTyped_of (R := w.realized src env start received) partBoundariesHold reached (h.ownership.attempts free)
    (h.ownership.headers free) h.ownership.transfers h.ownership.named
    (referencesKinded reached (h.ownership.attempts free) h.ownership.named (h.ownership.counted free) h.rows.references)

end Kernel
