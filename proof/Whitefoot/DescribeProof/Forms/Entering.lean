import Whitefoot.DescribeProof.Expressions.GuardWalks
import Whitefoot.DescribeProof.Forms.Taken
import Whitefoot.DescribeProof.Forms.Waiting

/-!
# The walks of the edge into an atomic statement's block (part L8, #2123)

The strand that tests a statement's guard runs no row: it found the handle's
place by the row that began the statement and waits since. The edge into the block
finds that place again, from the reading of the machine that tests the guard. The
run that stands there (`waiting_run`) starts the edge with no record of a row, as
`ExpressionsTake.handles` asks (`waiting_inRow`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

/-- A run that stands at the point of a strand's frame takes the first acts of an
edge from there with no record of a row, whatever the strand does there. -/
theorem waiting_inRow (reads : ReadsTrace (R.setting src) (R.history src)) {st0 : State (R.setting src)}
    {inputs : SValuation → Prop} {acts : List (Act (R.setting src))}
    (state : R.stateAt src (SPt.of f.point) = some st0)
    (stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (admits : ∃ v, inputs v ∧ CoversUnder (R.setting src) st0 (R.reading src m prior s f) v) (strand : Strand SourcePt)
    (edge : OnEdge R src f st0 acts) :
    InRow R src m prior s f [] acts st0 (R.reading src m prior s f) inputs :=
  (Along.start state stands admits).inRow
    (Stood.start (st0 := st0) (prior := prior) (strand := strand) reads).valid.validWith edge

/-- Recover the frame and the source test for a guard that stopped. The
waiting history supplies the frame even though there is no running row. -/
theorem waiting_test {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (live : m.ended = none)
    {st : Strand SourcePt} {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (found : m.strand? s = some st) (idle : st.pending = []) (mode : st.mode = .atomic o header seen next)
    (alone : ∀ y ∈ m.strands, y.id ≠ s → o ∉ y.holding) :
    ∃ f callers, st.frames = f :: callers ∧
      m.strands.any (fun y => y.id != st.id && y.holding.contains o) = false ∧
      header = atomicHeaderAt (R.params src) (R.source src) f.point f.readAct ∧ header.held o = [o] := by
  obtain ⟨_, _, _, f, callers, _, _, _, _, _, _, frames, _⟩ :=
    waited prior m so.execution st seen found mode
  have clear : m.strands.any (fun y => y.id != st.id && y.holding.contains o) = false := by
    rw [ExitOthers.strand_id found]
    refine List.any_eq_false.mpr fun y mem hit => ?_
    simp only [Bool.and_eq_true] at hit
    obtain ⟨other, held⟩ := hit
    exact alone y mem (bne_iff_ne.mp other) (List.contains_iff_mem.mp held)
  have same := (guard_checked h free (newest_reached so.execution) live found idle mode frames clear).1
  refine ⟨f, callers, frames, clear, same, ?_⟩
  rw [same]
  unfold atomicHeaderAt
  rw [← atomicHeaderBy_beside posInfo (R.params src) (R.source src) f.point f.readAct]
  rfl

end FormsProof

end Kernel
