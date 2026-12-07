import Fixtures.Relations

/-!
# A bound variable that shares its name with a root

`evalVal` and `RelFrame.tyOf` read a range clause's bound variable before a
root of the same name, while `readAt` reads the root. A frame whose bound
variable `y` is also a root of a type with fields then gives the read `y` the
bound integer as its value and the integer type as its type, while a field
selection on `y` follows the root's aggregate. `InstanceIsSubstitution`
(`Whitefoot/RelStatements.lean`) binds `x` to the value `y` gives, an
integer, so a field selection on `x` is not defined, while the same selection
on `y` after the substitution is. The probes' setting gives no integer value a
measure (`tMeasure` is `none` at every `.int`), so this instance is not the
measure instance of `RelationCounterexamples.lean` (item #509).
-/

namespace RelSubst

open Kernel RelProbe

/-- A frame whose root `y` holds the pair (1, 2, 3) and whose bound variable
`y` is 0. -/
def shadowFrame : RelFrame setting :=
  { entry := {}, now := {}, history := [],
    roots := [entryOf "y" .pair (.owned (pairV 1 2 3))], bound := [("y", 0)] }

/-- The root `x` bound to the value the read `y` gives in `shadowFrame`. -/
def xInt : RootEntry setting :=
  { name := "x", root := rootOf "x", held := .owned (.int 64 true 0), ty := .int 64 true }

def loOfX : Rel := .cmp .eq (.field (n "x") "lo") (lit 1)

/-- Whether a type of the setting is `i64`. -/
def isI64 (t : T) : Bool := t == .int 64 true

-- The hypotheses: `y` is a read whose value is x's value and whose type is
-- x's; no read of the relation has an entry former; x is no bound variable.
#guard (n "y").isRead
#guard match evalVal setting shadowFrame (n "y") with
  | some (.int 0) => true
  | _ => false
#guard match typeOf setting shadowFrame.tyOf (n "y") with
  | some t => isI64 t
  | none => false
#guard loOfX.reads.all (·.hasEntry == false)
#guard (List.lookup "x" shadowFrame.bound).isNone
-- The conclusion fails: with x bound to the integer, the field selection is
-- not defined; with `y` in place of x, it reads the root's field `lo`.
#guard evalRel setting { shadowFrame with roots := xInt :: shadowFrame.roots } loOfX == none
#guard evalRel setting shadowFrame (loOfX.substMany [("x", n "y")]) == some true

end RelSubst
