import Whitefoot.DescribeProof.Returns.SuppliedComparison
import Whitefoot.DescribeProof.Returns.SuppliedRegions
import Whitefoot.DescribeProof.ClauseReads.Return

/-! # Listing edits of a supplied call independently of the valuation -/

namespace Kernel.DescribeProof.Returns.SuppliedInput

open StateProof.CallWrites

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {b : BodyReturn R src m prior} {env : Env} {start : EntryStart} {sig : EntrySig (R.setting src)}

/-- A write by this activation on a caller root during the interval.
Include the last row before delivery of the result. -/
def Edited (input : SuppliedInput b env start sig) (d : Place) : Prop :=
  KeptRoot b.s b.under.holding b.k.act d.root ∧ (∀ x, d.root ≠ .constant x) ∧
    ∃ n later st f store events ctl,
      (input.next :: b.made :: b.earlier) <:+ (n :: later) ∧ (n :: later) <:+ prior ∧
      SuppliedRuns (R := R) src env start input.next b.s input.strand input.first n b.s st f
        b.info.callee sig input.result input.written ∧
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) n.store [] = .ok store events ctl ∧
      ∃ a ∈ RowEvent.accesses events, a.writes = true ∧ a.place = d

/-- Every such edit is below the caller's written places, for each
valuation in which the writes resolve. -/
theorem listed {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (input : SuppliedInput b env start sig) (valid : sig.formed = true)
    (slots : WindowSlotsFixed (R.setting src))
    (shapes : ∀ x r, (x, r) ∈ (R.setting src).rowWrites b.info.callee →
      SuppliedRegion ((R.setting src).rowOp b.info.callee) r)
    (well : b.state.WellFormed = true)
    (v : SValuation) (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    (one : ∀ x ∈ callWrites (R.setting src) b.info b.state.canon, ∃ t qs, chosenTargets b.state v x = [t] ∧
      rowPlaces (R.setting src) b.state v b.a1.store x.1 t x.2 = some qs) :
    ListedAt input.Edited b.state b.info b.a1 v := by
  intro d edit
  obtain ⟨kept, mutable, n, later, st, f, store, events, ctl, _, _, run, row, a, mem, write, rfl⟩ := edit
  have act := run.act.trans input.same
  obtain ⟨p, covers, ⟨origin⟩⟩ := supplied_write h.base.definitions run row mem write
    (held := b.under.holding) (by rw [act]; exact kept) mutable input.parts
  have written := origin.in_row valid
  rw [input.named] at written
  have formed := ClauseReads.continuation_formed (acceptedCodeFormed R src h.accepts h.reads) b.at_.into b.at_.state
  have args := return_args b.k.act input.bound.distinct (b.given.2.2.2.2.2 v hv cov)
  obtain ⟨root, listed⟩ := origin.call_place valid input.named slots (shapes _ _ written) well formed args one
  exact ⟨(root, p.place), listed, covers⟩

end Kernel.DescribeProof.Returns.SuppliedInput
