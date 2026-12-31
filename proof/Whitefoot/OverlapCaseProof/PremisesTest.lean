module

public import Whitefoot.OverlapCaseWalk
public import Whitefoot.PremiseForms

/-!
# What the walks of the overlap case with the premises' forms test

The test at each machine (`OverlapCasePremisesWalk.lean`) and the parts the
kernel checks the longer walk in. `PremisesPart0.lean` and `PremisesPart1.lean`
check them and import none of each other; within a file the checks run one
after another, so that a process holds one part's machines at once.
-/

@[expose] public section


namespace Kernel

/-- The views of the case's sites and the places their places stand for. -/
def overlapCaseSitesOf : SitesOf SitePlace := { view := overlapCaseCode.views, place := sitePlace? }

/-- The test at each machine of the case's code under the choice `e`: the
premises' forms, orders naming one host effect and one end cover it, and,
until it has ended, it has taken no ordered effect, so that the host's
termination of it is covered too. -/
def overlapCasePremisesNode (e : Env) (m : Machine SourcePt) : Bool :=
  premisesAt overlapCaseCode overlapCaseCode.judges overlapCaseSitesOf e ([], 0) m && ordersWithin 0 1 1 m &&
    (m.ended.isSome || ordersWithin 0 0 0 m)

/-- The number of parts. -/
def overlapPremisesParts : Nat := 12

/-- The walk of the steps left from the machines of the `k`-th part of
`overlapCaseFrontier`. -/
def overlapPremisesPart : Nat → Bool :=
  walkPart overlapCaseCode overlapTaken.unordered (overlapCasePremisesNode overlapTaken)
    (fun _ _ => ()) (fun _ _ => true) (overlapCaseWalkSteps - overlapCaseSplit) ()
    (Machine.start overlapCaseCode) overlapCaseFrontier overlapPremisesParts

end Kernel
