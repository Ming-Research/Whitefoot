import Fixtures.OverlapOracle
import Whitefoot.SourceSites

/-!
# Where a view's place is read

`SeparationSound` takes what a view's place stands for (`Denotes`) as a
parameter. Two ways to read a place that names a window's part are compared
on the oracle's cells.

Read in the store just before each access of the member's own run, the
statement is false: a member that removes the last element moves `len`, so
its later `next` is the slot the other member's `w[1]` names, though the
judgment, whose state proves `1 < len` at the launch, separates the two
(`readAtAccess_unsound`). The pair of members is refused for other places,
`last` against `w[1]`, so no such site overlaps.

Read in the launch's store with a last `next` taken as `free` and a last
`last` as `filled` (`widened`), what the callee's successive steps reach is
covered [WIN-2, EFF-2], and each pair of the oracle's places the judgment
separates stays separated.
-/

namespace OwnFixture

open Kernel

/-- The window of three slots with its first `n` filled. -/
def windowOf (n : Nat) : Owned :=
  storage n 3 0 ((List.range 3).map fun i => if i < n then some (eVal i) else none)

/-- The store in which binding `w` holds that window. -/
def windowStore (n : Nat) : Store :=
  { roots := [(.binding oracleAct "w", .owned (windowOf n))], acts := [oracleAct] }

/-- Symbol 0 stands for the subscript 1. -/
def subscriptOne : Valuation := fun s => if s == 0 then 1 else s.own

/-- The places a resolved place selects while the window holds `n` elements. -/
def windowSel (n : Nat) (p : RPlace T) : List Place := selPlaces cells subscriptOne (windowStore n) oracleAct p

/-- OWN-7's judgment in the state of a launch at which the window holds two
elements, with every query true there proved. -/
def launchSeparate (p q : RPlace T) : Derived :=
  if judge cells (fun x => x.holds cells subscriptOne (windowStore 2) oracleAct) p q == .disjoint then .proved
  else .unproved

/-- Judges that read only that judgment. -/
def launchJudges : Judges (RPlace T) where
  separate := launchSeparate
  obligations := fun _ => .proved
  separateWith := fun _ => launchSeparate
  steps := fun _ => noSteps
  basis := fun _ _ => false
  identity := fun _ _ => false
  body := fun _ => []
  callees := []
  next := fun _ => []
  oneWord := fun _ => true
  nodes := []
  holdsHandle := fun _ => false

/-- What a place stands for when it is read where the member reaches it:
member 0 has removed the last element, member 1 has done nothing. -/
def readAtAccess : Denotes (RPlace T) := fun _ _ k p x => x ∈ windowSel (if k = 0 then 1 else 2) p

def appendSlot : RPlace T := at_ "w" [.part tW .next]
def lastSlot : RPlace T := at_ "w" [.part tW .last]
def elementOne : RPlace T := at_ "w" [.index tW 0]

#guard launchSeparate appendSlot elementOne == .proved
#guard windowSel 1 appendSlot == windowSel 2 elementOne
#guard (windowSel 2 elementOne).length == 1
-- The two members are refused for the removal itself.
#guard launchSeparate lastSlot elementOne == .unproved

/-- The slot both name. -/
def sharedSlot : Place := (Place.binding oracleAct "w").below [Layout.slots, 1]

/-- `SeparationSound` is false of judges that answer as OWN-7 does and of
places read in the store before each access. -/
theorem readAtAccess_unsound : ¬SeparationSound launchJudges (fun _ _ => .run []) readAtAccess := by
  intro h
  have apart := h [] 0 0 1 appendSlot elementOne sharedSlot sharedSlot (by decide)
    (show sharedSlot ∈ windowSel 1 appendSlot by decide +kernel)
    (show sharedSlot ∈ windowSel 2 elementOne by decide +kernel)
    (.inl (show launchSeparate appendSlot elementOne = .proved by decide +kernel))
  exact absurd apart (by decide +kernel)

/-- A place with a last `next` read as `free` and a last `last` as `filled`:
every slot the callee's successive appends, or removals, reach. -/
def widened (p : RPlace T) : RPlace T :=
  { p with
    steps := p.steps.dropLast ++ (p.steps.getLast?.map fun
      | .part t .next => .part t .free
      | .part t .last => .part t .filled
      | s => s).toList }

#guard widened appendSlot == at_ "w" [.part tW .free]
#guard widened lastSlot == at_ "w" [.part tW .filled]
#guard (oraclePlaces.filter fun p => widened p != p).length == 4
-- Every pair the judgment separates stays separated when both are widened.
#guard oracleVals.all fun v => oraclePlaces.all fun p => oraclePlaces.all fun q =>
  judge cells (oraclePr v) p q != .disjoint || judge cells (oraclePr v) (widened p) (widened q) == .disjoint
-- Appends only raise `len` and removals only lower it, so `next` after appends
-- and `last` after removals lie in what the widened places name at the launch.
#guard (List.range 4).all fun launch => (List.range 4).all fun now =>
  (now < launch || (windowSel now appendSlot).all (windowSel launch (widened appendSlot)).contains) &&
  (launch < now || (windowSel now lastSlot).all (windowSel launch (widened lastSlot)).contains)
-- After both, every slot lies under one of the two.
#guard (List.range 4).all fun launch => (List.range 4).all fun now =>
  (windowSel now appendSlot ++ windowSel now lastSlot).all
    (windowSel launch (widened appendSlot) ++ windowSel launch (widened lastSlot)).contains

end OwnFixture
