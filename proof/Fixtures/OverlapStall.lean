import Fixtures.OverlapCase
import Whitefoot.WalkClosure

/-!
# Runs of the variant whose first member never returns

Probes of the machines the variant's executions reach with their traces and
counts of steps set aside.
-/

namespace OverlapStallProbe

open Kernel OverlapCaseProbe

/-- How many machines `closureOf` gathers under `e` with every order open, if
it closes within 2000. -/
def closureSize (c : SiteCode) (e : Env) : Option Nat :=
  match closureOf c e.unordered (fun _ => true) 2000 with
  | .closed S => some S.length
  | _ => none

/-- Whether a step from a machine and from it with its trace and counts set
aside give alike results, compared by `Machine.sameB` once both are set
aside. -/
def forgetAgrees (c : SiteCode) (e : Env) (m : Machine SourcePt) : Bool :=
  m.strands.all fun st =>
    match stepBy c e m.forget st.id, stepBy c e m st.id with
    | some x, some y => x.forget.sameB y.forget
    | none, none => true
    | _, _ => false

-- Within 14 steps under both choices, a step from each machine and from it
-- with its trace and counts set aside agree.
#guard stallCode?.any fun c =>
  allWithin c overlapTaken.unordered (forgetAgrees c overlapTaken.unordered) 14 (Machine.start c)
#guard stallCode?.any fun c =>
  allWithin c ({} : Env).unordered (forgetAgrees c ({} : Env).unordered) 14 (Machine.start c)

-- The gathered machines are finitely many under both choices, and closed.
#guard stallCode?.any fun c => (closureSize c overlapTaken).isSome
#guard stallCode?.any fun c => (closureSize c {}).isSome
#guard stallCode?.any fun c => closes c overlapTaken.unordered (fun _ => true) 2000
#guard stallCode?.any fun c => closes c ({} : Env).unordered (fun _ => true) 2000

-- How many, bracketed.
#guard stallCode?.any fun c => (closureSize c overlapTaken).all (· ≤ 25)
#guard stallCode?.any fun c => (closureSize c overlapTaken).all (· ≤ 50)
#guard stallCode?.any fun c => (closureSize c overlapTaken).all (· ≤ 100)
#guard stallCode?.any fun c => (closureSize c overlapTaken).all (· ≤ 200)
#guard stallCode?.any fun c => (closureSize c overlapTaken).all (· ≤ 500)
#guard stallCode?.any fun c => (closureSize c {}).all (· ≤ 10)
#guard stallCode?.any fun c => (closureSize c {}).all (· ≤ 20)
#guard stallCode?.any fun c => (closureSize c {}).all (· ≤ 50)
#guard stallCode?.any fun c => (closureSize c {}).all (· ≤ 200)

end OverlapStallProbe
