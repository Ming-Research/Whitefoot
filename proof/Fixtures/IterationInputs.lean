import Fixtures.SelectedReferences

/-!
# Values a loop's entering state has that no arrival settles

`IterationKeeps` (`Whitefoot/HeaderStatements.lean`) compares what a valuation gives the
state on entering a loop at two passages of the loop's header. A join's state keeps the
nodes of every input. The result a call gave in an arm the run did not take is one of
them, and nothing at an arrival fixes its value: a valuation covers the arrival whatever
it gives that name. So two valuations that cover two passages need not agree there.

Here the run passes a loop twice after such an arm. At each arrival of `main` the value
of each name of its own is replaced by another, and the names are kept for which the
state still covers the arrival and has another content.
-/

namespace IterationInputs

open Kernel Fixture DeclaredPlaces StatementInstances SelectedReferences

private def fourDecl : String := "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n"

/-- A loop after a conditional, one of whose arms calls `four`. -/
def afterArm (taken : Bool) : String := program fourDecl
  ["  let k = 1_u64;", "  let z = four();", s!"  if z == {if taken then "5" else "4"}_u64 \{", "    set k = 2_u64;", "  } else {",
   "    set k = four();", "  }", "  for (i in 0_u64..2_u64) {", "    let b = k;", "  }", "  let e = k;"]

/-- A valuation with another value for one name. -/
def altered (v : SValuation) (x : String) : SValuation :=
  { v with own := fun y => if y == x then some (.owned (.int 64 false 77)) else v.own y }

structure At where
  pos : SPos
  /-- Whether the state covers the arrival under the run's own valuation. -/
  covered : Bool
  /-- The names of values of their own that may have another value. -/
  free : List String
  /-- Those that may not. -/
  settled : List String
  deriving Repr

def valuesAlong (prm : RowParams) (text : String) : Except String (List At) := do
  let r ← followRun prm text
  let found ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := atPoint k.prev | return []
    if f.point.fn != "main" || f.point.phase != 0 then return []
    let st ← r.stateOf f
    let a := r.read k f
    let v := r.value k f
    let own := (st.nodes.filter fun n => decide (n.kind = .val .own)).map (·.name)
    let free := fun x => coversB st a (altered v x) && !keepsB st (placed v a) (placed (altered v x) a)
    return [{ pos := f.point.pos, covered := coversB st a v, free := own.filter free, settled := own.filter fun x => !free x }]
  return found.flatten

/-- The names free at every arrival at a position, with the number of arrivals. -/
def freeAt (pos : SPos) (found : List At) : Nat × List String :=
  let here := found.filter (·.pos == pos)
  (here.length, ((here.flatMap (·.free)).eraseDups).filter fun x => here.all (·.free.contains x))

-- The arm with the call is skipped: before the loop and at both passages of its body one
-- name is free, the same at each.
#eval expectRun "the skipped arm" (fun found => found.all (·.covered) &&
    (freeAt [3] found).1 > 0 && (freeAt [3, 0, 0] found).1 == 2 &&
    (freeAt [3] found).2.any fun x => (freeAt [3, 0, 0] found).2.contains x)
  (valuesAlong DeclaredPlaces.params (afterArm false))

-- The same arm taken: the store settles the call's result, and no name is free.
#eval expectRun "the taken arm" (fun found => found.all (·.covered) &&
    (freeAt [3, 0, 0] found).1 == 2 && (freeAt [3, 0, 0] found).2.isEmpty)
  (valuesAlong DeclaredPlaces.params (afterArm true))

#eval (valuesAlong DeclaredPlaces.params (afterArm false)).toOption.map (·.map fun x => (x.pos, x.free, x.settled))

end IterationInputs
