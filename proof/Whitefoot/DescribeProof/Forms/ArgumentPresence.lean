import Whitefoot.DescribeProof.Expressions.Operations
import Whitefoot.DescribeProof.Forms.ArgumentUpdate
import Whitefoot.RowActsStatements.ArgumentBorrows

/-!
# Presence for the argument walk of a stopped row (#2122)

Each caller supplies the direct borrows on the actual prefix.
For an update that took its target, use the same cuts in the store
where the acts have only read it.
-/

namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {strand : Strand SourcePt} {names : List (String × String)}
  {fuel : Nat} {args : List (String × Tree)} {k : List (String × Held) → Row SourcePt}
  {t u : Store} {acc : List RowEvent}

/-- Ordinary calls, starts and updates use the same list induction. Only
a moved target needs replay, and only up to the operation that stopped. -/
theorem operands_present (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (plain : strand.reach.redirect = []) (writes : WritesTake R src env start m prior)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withArgs (R.params src) (R.source src) f.readAct names fuel args k) u acc)
    (present : PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel args k u acc)
    (stores : t = u ∨ ∃ q, DescribeProof.Took q acc ∧ SameOff q t u)
    {why : String} (ran : execRow strand.reach
      (withArgs (R.params src) (R.source src) f.readAct names fuel args k) u acc = .stuck why)
    (owner : stuckOwner why = some .operations) :
    OperandsPresent (rowWalking h free reach ready found plain writes False)
      (R.params src) (R.source src) names fuel (args.map (·.2)) t := by
  have atWalk : PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel args k t acc := by
    rcases stores with rfl | ⟨q, took, off⟩
    · exact present
    · exact present.update path (takes_apart h free reach ready found q) took off ran owner
  refine prefix_present atWalk (OperandsPresent (rowWalking h free reach ready found plain writes False)
    (R.params src) (R.source src) names fuel) ?_ ?_
  · intro store
    rw [OperandsPresent]
    trivial
  · intro a rest store borrow later
    rw [OperandsPresent]
    exact ⟨borrow, later⟩

/-- The common input to the three groups at a stopped call. The source
and the actual prefix are enough for the caller. The ownership proof
of the earlier borrows is shared. -/
theorem site_operands_present (borrows : ArgumentBorrowsPresent)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (soFar : DescribedSoFar (R := R) src env start received m prior)
    (described : R.Described src env start (m :: prior))
    (site : Kernel.ArgumentSite R src m s f strand names fuel args k u acc)
    (plain : strand.reach.redirect = []) (writes : WritesTake R src env start m prior)
    (stores : t = u ∨ ∃ q, DescribeProof.Took q acc ∧ SameOff q t u) :
    OperandsPresent (rowWalking h free (newest_reached soFar.execution) site.ready site.found plain writes False)
      (R.params src) (R.source src) names fuel (args.map (·.2)) t := by
  obtain ⟨why, ran, owner⟩ := site.stop
  exact operands_present h free (newest_reached soFar.execution) site.ready site.found plain writes site.path
    (borrows R w permits src env start received h free m prior soFar described s f strand names fuel args k u acc site)
    stores ran owner

end Kernel.FormsProof
