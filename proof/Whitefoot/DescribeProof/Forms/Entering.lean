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

end FormsProof

end Kernel
