import Fixtures.SiteCornersTesting

namespace SiteCornersTesting
open Kernel DerivedSites MemberProbe
open SiteCertificates (fill guarded)

#eval show IO Unit from do
  for (what, src, p, form) in refused do
    if src.fns.isEmpty then throw <| IO.userError s!"{what} does not read"
    if hasSite src p form then throw <| IO.userError s!"{what} has a site"

end SiteCornersTesting
