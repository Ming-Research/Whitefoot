import Fixtures.RowPrograms

namespace Probe.TypedRows

open Kernel RowPoints

/-- The row after its first two reads give two words. -/
def after (row : Row SourcePt) (a b : Int) : Row SourcePt :=
  match row with
  | .read _ k =>
    match k (.owned (.int 64 false a)) with
    | .read _ k' => k' (.owned (.int 64 false b))
    | r => r
  | r => r

/-- The header reads the binder and the upper endpoint, and enters the body or
leaves the loop. -/
theorem header_row (act : ActId) : loops.rowAt headerPt act =
    .read (Place.binding act (binderName "index" [1, 0])) fun i =>
      .read (Place.binding act (binderName "%upper" [1])) fun u =>
        match i, u with
        | .owned (.int 64 false iv), .owned (.int 64 false uv) =>
          if iv < uv then after (loops.rowAt headerPt act) 0 1 else after (loops.rowAt headerPt act) 0 0
        | _, _ => .outside "a counted loop binder that is no u64" := by
  kernel_rfl


end Probe.TypedRows
