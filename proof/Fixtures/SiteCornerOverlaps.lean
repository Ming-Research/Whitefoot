import Fixtures.SiteCornersTesting

namespace SiteCornersTesting
open Kernel DerivedSites MemberProbe
open SiteCertificates (fill guarded)

#eval show IO Unit from do
  for (what, body) in unproved ++ overlapping do
    let v := verdictOf (fill [] body helpers)
    unless v matches some (.rejected _) do throw <| IO.userError s!"{what} gave {reprStr v}"

end SiteCornersTesting
