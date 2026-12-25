import Fixtures.RowPrograms

namespace Probe.TypedRows

open Kernel RowPoints

/-- What the header does with its two reads' values. -/
def body2 (row : Row SourcePt) (i u : Held) : Row SourcePt :=
  match row with
  | .read _ k =>
    match k i with
    | .read _ k' => k' u
    | r => r
  | r => r

theorem header_reads (act : ActId) : loops.rowAt headerPt act =
    .read (Place.binding act (binderName "index" [1, 0])) fun i =>
      .read (Place.binding act (binderName "%upper" [1])) fun u => body2 (loops.rowAt headerPt act) i u := by
  kernel_rfl

end Probe.TypedRows
