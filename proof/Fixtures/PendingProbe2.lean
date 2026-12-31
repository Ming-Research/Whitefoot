import Fixtures.PendingTerm

namespace MemberProbe.CopyCases.Pending
open Kernel DerivedSites
set_option maxHeartbeats 0

theorem sites_eq : sitesOf base.params src = sites := by decide +kernel

end MemberProbe.CopyCases.Pending
