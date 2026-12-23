import Fixtures.Relations
import Whitefoot.StateJoin

/-!
# The bounds a combination of comparisons states [STATE-4, REL-1]

A bound that `Rel.asBounds` gives has to hold wherever the relation does, by
the truth rows and `Cmp.eval` alone; and a comparison, a conjunction of what
states one and the denial of a disjunction say no less than the relation:
where every bound holds, so does it. Each case pairs a relation over `x` and
`y` with what it means, and is decided at every point of a small box.
-/

namespace CombinedBounds

open Kernel

abbrev Case := Rel × (Int → Int → Bool)

/-- Each comparison of `x` with `y`, and of `2 * x` with `y + 1`. -/
def ofCmp (op : Cmp) : List Case :=
  [(.cmp op (.name "x") (.name "y"), fun x y => op.eval x y),
    (.cmp op (.mul (.lit 64 false 2) (.name "x")) (.add (.name "y") (.lit 64 false 1)),
      fun x y => op.eval (2 * x) (y + 1))]

def no (c : Case) : Case := (.truth1 .bnot c.1, fun x y => !c.2 x y)
def both (c d : Case) : Case := (.truth2 .band c.1 d.1, fun x y => c.2 x y && d.2 x y)
def either (c d : Case) : Case := (.truth2 .bor c.1 d.1, fun x y => c.2 x y || d.2 x y)
def oneOf (c d : Case) : Case := (.truth2 .bxor c.1 d.1, fun x y => c.2 x y != d.2 x y)

def side : List Int := [-2, -1, 0, 1, 2, 3]
def points : List (Int × Int) := side.flatMap fun x => side.map fun y => (x, y)

def boundHolds (l : Lin) (x y : Int) : Bool :=
  decide (l.terms.foldl (fun acc (t, c) => acc + c * (if t.beq (.name "x") then x else y)) l.k ≤ 0)

def bounds (c : Case) : List Lin := c.1.asBounds RelProbe.setting
def sound (c : Case) : Bool :=
  points.all fun (x, y) => !c.2 x y || (bounds c).all (boundHolds · x y)
def exact (c : Case) : Bool :=
  points.all fun (x, y) => c.2 x y == (bounds c).all (boundHolds · x y)

def leaves : List Case := [Cmp.eq, .ne, .lt, .le, .gt, .ge].flatMap ofCmp
def pairs (cs ds : List Case) : List Case :=
  cs.flatMap fun c => ds.flatMap fun d => [both c d, either c d, oneOf c d]
def once : List Case := leaves.map no ++ pairs leaves leaves
def twice : List Case := once.map no ++ pairs (once.take 60) (leaves.take 8)

#guard leaves.all sound
#guard once.all sound
#guard twice.all sound

/-- What states as much as it means, and what denies as much. -/
def stated : List Case :=
  [Cmp.eq, .lt, .le, .gt, .ge].flatMap ofCmp ++ ([Cmp.ne, .lt, .le, .gt, .ge].flatMap ofCmp).map no
def denied : List Case :=
  [Cmp.ne, .lt, .le, .gt, .ge].flatMap ofCmp ++ ([Cmp.eq, .lt, .le, .gt, .ge].flatMap ofCmp).map no

#guard stated.all exact
#guard stated.all fun c => stated.all fun d => exact (both c d)
#guard denied.all fun c => denied.all fun d => exact (no (either c d))
#guard stated.all fun c => exact (no (no c)) && exact (both c (no (either (denied.headD c) (no c))))

-- No other combination states one.
#guard leaves.all fun c => leaves.all fun d =>
  [either c d, oneOf c d, no (both c d), no (oneOf c d), no (no (either c d))].all fun e => (bounds e).isEmpty

end CombinedBounds
