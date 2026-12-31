import Fixtures.PendingTerm

namespace MemberProbe.CopyCases.Pending
open Kernel DerivedSites
set_option maxHeartbeats 0

theorem permits : ((sites[1]?).map viewOf).any (fun v => v.permits termCode.code.judges) = true := by decide +kernel

end MemberProbe.CopyCases.Pending
