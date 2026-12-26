import Whitefoot.StopStatements

/-!
# Every reason of chapter 7's has a site, a group and a ground (#1878)

`stopSites` names, for each reason `stopTable` gives chapter 7, the steps that
give it and what excludes it there. A reason added to either table alone
fails here.
-/

namespace Kernel.StopSitesTest

/-- Chapter 7's reasons in `stopTable`. -/
def owned : List ReasonText := ((stopTable.find? (·.1 == .ownership)).map (·.2)).getD []

/-- The reasons of a table of sites. -/
def sited (entries : List StopEntry) : List ReasonText := (entries.map (.exact ·.why)).eraseDups

/-- The reasons one list has and the other has not, both ways. -/
def difference (a b : List ReasonText) : List ReasonText :=
  a.filter (!b.contains ·) ++ b.filter (!a.contains ·)

#guard owned.length == 24
#guard difference owned (sited stopSites) == []

-- A reason missing from the table of sites, or extra in it, is found.
#guard difference owned (sited (stopSites.filter (·.why != whyReturnRef))) == [.exact whyReturnRef]
#guard difference owned (sited (⟨.row, "a new reason", .rows, .rules []⟩ :: stopSites)) == [.exact "a new reason"]

-- Each entry's group is the one its site puts its reason in, no pair is listed
-- twice, and each entry has a ground.
#guard stopSites.all fun e => siteGroup e.site e.why == e.group
#guard (stopSites.map fun e => (e.site, e.why)).eraseDups.length == stopSites.length
#guard stopSites.all fun e => match e.ground with
  | .rules names => !names.isEmpty
  | .machine fact => !fact.isEmpty
  | .notTaken because => !because.isEmpty

-- The groups the reasons are divided among: every reason but those two steps
-- share is in one.
#guard (owned.filter fun
  | .exact t => ((stopSites.filter (·.why == t)).map (·.group)).eraseDups.length > 1
  | _ => false) ==
  [.exact whyTailRelease, .exact whyWriteUndefined,
   .exact "a release of a place whose root does not admit its consumption",
   .exact "the end of a handle of no object", .exact "the end of a handle of an object that has none"]

end Kernel.StopSitesTest
