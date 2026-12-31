import Fixtures.PendingTerm

namespace MemberProbe.CopyCases.Pending
open Kernel DerivedSites
set_option maxHeartbeats 0

theorem source_eq : program.source = src := by kernel_rfl

end MemberProbe.CopyCases.Pending
