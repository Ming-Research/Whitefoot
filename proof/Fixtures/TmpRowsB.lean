import Fixtures.RowPrograms

namespace Probe.TypedRows

open Kernel RowPoints

theorem return_reached : Reached calls ({} : Env).unordered returnPt :=
  reached_of_within (n := 40) (by decide +kernel)
end Probe.TypedRows
