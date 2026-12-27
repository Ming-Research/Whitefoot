import Whitefoot.SafetyProof.Ownership

namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- Each read of the code gives a value of its place's kind: the ownership
premises give what chapter 7's statement of one event's reads asks. -/
theorem readsOfRuns (eventReads : EventReadsTyped) (accepts : R.Accepts src) (h : ChapterPremises w src env start received)
    (free : RaceFreeRuns (R.started src start received) env) :
    ReadsTyped (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.types.runs :=
  readsTyped_of (R := w.realized src env start received) eventReads partBoundariesHold
    (fun m reach => (reached_of_realizes (R := w.realized src env start received)
      (codeRealizes accepts h.ownership free) (h.ownership.holds free) h.ownership.constants
      (h.ownership.handles free) (h.ownership.quiet free) (h.ownership.walks free) (h.ownership.starts free)
      h.ownership.waits (h.ownership.contents free) (h.ownership.types free) h.ownership.literals m reach).1)
    (h.ownership.attempts free) (h.ownership.headers free) h.ownership.transfers h.ownership.named
    (h.rows.references free)

end Kernel
