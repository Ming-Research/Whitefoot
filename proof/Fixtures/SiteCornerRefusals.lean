import Fixtures.SiteCornersTesting

namespace SiteCornersTesting
open Kernel DerivedSites MemberProbe
open SiteCertificates (fill guarded)

#eval show IO Unit from do
  for (what, src, p, form) in refused do
    let start ← IO.monoMsNow
    if src.fns.isEmpty then throw <| IO.userError s!"{what} does not read"
    if hasSite src p form then throw <| IO.userError s!"{what} has a site"
    IO.println s!"{what} took {(← IO.monoMsNow) - start} ms"

end SiteCornersTesting
