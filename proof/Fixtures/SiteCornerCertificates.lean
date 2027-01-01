import Whitefoot.SiteInstances
import Fixtures.SiteCornersTesting

namespace SiteCornersTesting
open Kernel DerivedSites MemberProbe
open SiteCertificates (fill guarded)

#eval show IO Unit from do
  for (what, steps, body, first) in allowed ++ byResults.map (fun (what, body) => (what, [], body, [])) do
    let v := verdictOf (fill steps body helpers (first := first))
    unless v == some .holds do throw <| IO.userError s!"{what} gave {reprStr v}"
  for (what, body, first) in single do
    let v := verdictOf (fill [] body helpers (first := first) (clause := ["  requires count <= 1_u64;"]))
    unless v == some .holds do throw <| IO.userError s!"{what} gave {reprStr v}"

end SiteCornersTesting

namespace SiteCornersTesting
open Kernel DerivedSites

/-- Locate the real subscript of the pre-loop quotient. The same
comparison can follow from other bounds, so inspect the selected
facts of the subscript question itself. -/
def inheritedQuotient : Option (List String) := do
  let (_, steps, body, first) ← allowed.find? fun x =>
    x.2.2.2 == ["  let h = words / 2_u64;"]
  let src := SiteCertificates.fill steps body helpers (first := first)
  let [cert] := certifiedOf src | none
  let view ← cert.view params src
  let read ← view.iteration.accesses.find? fun a =>
    !a.own && !a.use.writes && a.place.any fun p => p.offsets.any fun o =>
      match o with
      | .value r _ => r == binderName "h" [0]
      | _ => false
  let p ← read.place
  let pair ← sitePairOf src p p
  let (entry, _) ← pair.launch params src
  let states := pair.states params src false
  let here ← states.lookup p.point
  let family ← entry.facts.find? fun f => (rowFamily f).isSome
  let (clause, x, q) ← rowFamily family
  let name ← (here.rootVer (binderName "h" [0])).bind here.valueOf
  guard (q == .name name && family.plain && here.facts.any (Fact.same family))
  let code := withheldCode params src pair.f p.path p.withheld
  let (_, _, acts) ← (siteEdges code states).find? fun (pt, _, acts) =>
    pt == p.point && acts.any fun a => a.place?.any fun path => !path.path.subscripts.isEmpty
  let wanted := quotientInstance family clause x 63
  let root ← here.names.lookup "words"
  let dividend ← (here.rootVer root).bind here.valueOf
  let unrelated := { family with id := family.id ++ " unrelated" }
  let ask := fun (old : Fact) (s : SiteState src) (o : Obligation) =>
    SiteSteps.inheritedDivision entry here s o old.id dividend name 2 63
  let check := fun old => acts.zipIdx.flatMap fun (act, i) =>
    act.place?.toList.flatMap (judgeSubscriptsWith (ask old) siteActs here (acts.take i))
  guard (check family).isEmpty
  guard (!(check unrelated).isEmpty)
  guard (!here.facts.any (Fact.same wanted))
  return [family.id, wanted.id]

#eval show IO Unit from do
  let some ids := inheritedQuotient | throw <| IO.userError "missing pre-loop quotient at the guarded read"
  IO.println s!"inherited quotient at a^[h]: {reprStr ids}"

end SiteCornersTesting
