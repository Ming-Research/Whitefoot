import Whitefoot.ReadProgram.WindowCalls
import Fixtures.ProgramCorrespondenceDefs

/-!
# Which calls apply a window row themselves (OP-17)

`main` clears a window by the prelude's function and then by a function of the
source that does the same. Only the first call is marked in `main`, and the
wrapper's own call in the wrapper.
-/

namespace ProgramWindows
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

private def cleared := bundle "fn wipe(w: &Slots<u64, 4>) -> result: unit writes(w.len), writes(w.filled) {
  clear(window: &w^);
  return unit;
}

fn main() -> result: unit pure {
  let v = slots_new::<u64, 4>();
  place_back(window: &v, value: 1_u64);
  clear(window: &v);
  place_back(window: &v, value: 2_u64);
  wipe(w: &v);
  return unit;
}
"

private def reading := project (inputs cleared none 64) cleared

/-- The marks that the events of a body call for: each node with a call of an
application that the window table evaluates. -/
private def marks (r : Parallel) (b : Body Ty) : List Nat :=
  let names := r.calls.points.bodies.parts.map Prod.fst
  (b.nodes.zipIdx.filter fun (n,_) => n.evs.any fun e => e.callee.any fun c =>
    (names[c.1]?.bind r.outer.app?).any fun (a,s) => (windowRow? a s).isSome).map Prod.snd

private def body (fn : String) : Option (Body Ty) :=
  ((reading.calls.points.bodies.parts.lookup fn).join).map (·.body)

/-- The number of marked nodes, and of nodes that call any function. -/
private def counted (fn : String) := (body fn).map fun b =>
  (b.rowCalls.length, (b.nodes.filter fun n => n.evs.any fun e => e.callee.isSome).length)

#guard reading.unread.isEmpty
#guard counted "main" == some (3,5)
#guard (reading.calls.points.bodies.parts.map Prod.fst).any fun n =>
  n != "main" && counted n == some (1,1)
#guard reading.calls.points.bodies.parts.all fun (_,part) => part.all fun x => x.body.rowCalls == marks reading x.body

/- A mark left out, and one at the wrapper's call, are not what the events
call for. -/
#guard (body "main").any fun b =>
  let calls := (b.nodes.zipIdx.filter fun (n,_) => n.evs.any fun e => e.callee.isSome).map Prod.snd
  b.rowCalls.drop 1 != marks reading b && (calls.getLast?.any fun j => b.rowCalls ++ [j] != marks reading b)

end ProgramWindows
