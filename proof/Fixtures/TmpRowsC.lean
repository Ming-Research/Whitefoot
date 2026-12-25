import Fixtures.RowPrograms

namespace Probe.TypedRows

open Kernel RowPoints

theorem header_reached : Reached loops ({} : Env).unordered headerPt :=
  reached_of_within (n := 20) (by decide +kernel)
end Probe.TypedRows
