import Fixtures.RowPrograms

namespace Probe.TypedRows

open Kernel RowPoints

theorem member_reached : Reached calls overlapTaken.unordered memberPt :=
  reached_of_within (n := 8) (by decide +kernel)
end Probe.TypedRows
