import Fixtures.SiteCornersTesting

namespace SiteCornersTesting
open Kernel DerivedSites MemberProbe
open SiteCertificates (fill guarded)

#eval show IO Unit from do
  for (what, steps, body, first) in allowed ++ byResults.map (fun (what, body) => (what, [], body, [])) do
    let start ← IO.monoMsNow
    let v := verdictOf (fill steps body helpers (first := first))
    unless v == some .holds do throw <| IO.userError s!"{what} gave {reprStr v}"
    IO.println s!"{what} took {(← IO.monoMsNow) - start} ms"
  for (what, body, first) in single do
    let v := verdictOf (fill [] body helpers (first := first) (clause := ["  requires count <= 1_u64;"]))
    unless v == some .holds do throw <| IO.userError s!"{what} gave {reprStr v}"

end SiteCornersTesting
