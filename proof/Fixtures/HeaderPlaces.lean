import Fixtures.SelectedReferences

/-!
# Where the roots are at a loop's header, from one iteration to the next

A root's place is the same at every passage of a loop's header where the state
there has the root. A root the body opens is not in that state, and its place
need not be: before the first passage the root of an atomic statement's state is
at the activation's binding of its name, and after it at the state of the object
the statement's handle reached (`placesAt`, `openedAfter`).

The loop here opens the state of one object in each iteration. Between the
header and the first statement of its body no act changes a place, and `Settles`
keeps every place, so the reading there has the places of the header's arrival.
-/

namespace HeaderPlaces

open Kernel Fixture DeclaredPlaces StatementInstances SelectedReferences

def opening : String := waiting ""
  ["  let a = 1_u64;", "  let p = &a;", "  let cell = shared_new::<u64>(value: 3_u64);", "  for (i in 0_u64..3_u64) {",
   "    atomic value = &cell {", "      set value^ = 7_u64;", "    }", "    set p = &a;", "  }", "  let e = a;"]

/-- The root of the state the loop's atomic statement opens. -/
def opened : String := referentName (binderName "value" [3, 0, 0, 0])

/-- At each arrival at the first statement of the loop's body: the place of the
root the atomic statement opens, whether the state there has that root, and the
place of each root it has. -/
def passages (prm : RowParams) (text : String) :
    Except String (List (Option Place × Bool × List (String × Option Place))) := do
  let r ← followRun prm text
  let found ← r.carries.mapM fun (k : FactsCarry) => do
    let some f := atPoint k.prev | return []
    if f.point.pos != [3, 0, 0] || f.point.phase != 0 then return []
    let st ← r.stateOf f
    let a := r.read k f
    return [(a.place opened, st.roots.any (·.1 == opened), st.roots.map fun (root, _) => (root, a.place root))]
  return found.flatten

-- Three passages, whose state never has the root.
#eval expectRun "passages" (fun l => l.length == 3 && l.all fun (_, has, roots) => !has && !roots.isEmpty)
  (passages atomicParams opening)

-- The counter has a root of the state.
#eval expectRun "the counter's root" (fun l => l.all fun (_, _, roots) => roots.any (·.1 == binderName "i" [3, 0]))
  (passages atomicParams opening)

-- Each root of the state stays where it was, the roots of the state on entering
-- the loop and its counter's among them: what `UnwrittenKept` asks of places.
#eval expectRun "roots of the state" (fun l => (l.zip (l.drop 1)).all fun ((_, _, x), (_, _, y)) => x == y)
  (passages atomicParams opening)

-- The root the body opens does not, so the same asked of every name would be
-- false from the first passage to the second: it is a binding at the first alone.
#eval expectRun "the opened root" (fun l => match l.map (·.1) with
    | [some x, some y, some z] => x == Place.binding ([], 0) opened && x != y && y == z
    | _ => false)
  (passages atomicParams opening)

end HeaderPlaces
