import Fixtures.OwnershipAtomicRealizes
import Fixtures.OwnershipAtomicTesting

/-!
# A write through a reference parameter inside an atomic statement (#1666, #1705)

The body begins a statement on the handle `p` refers to, then writes the whole
target of a second reference parameter `q`, whose type has release work, in a
node of the statement, and has an empty node after it, still inside the
statement (`Body.openBinder`). A write through a reference parameter could be
a proper ancestor of the state only if the parameter named the state, and no
parameter names a state the function opens [OWN-7, WAIT-1]. The state's
answer says so (`Query.apart`, `apartGround`), so the statement's binding stays
valid at the empty node (`staticValid`).

Without that answer the judgment, which reads no body, ends the binding's
validity there (`writeEffect`): the answer is what keeps it. The control
writes a primitive leaf, which keeps every witness.
-/

namespace OwnFixture.OpenBinderWriteThroughParam

open Kernel

/-- `begin x on *p`; node 1 writes `q^` whole when `big`, else the `u64` leaf
it holds; node 2 is inside the statement; node 3 ends it. -/
def body (big : Bool) : Body T :=
  { params := [("p", "Shared", .ref), ("q", if big then "Box<u64>" else "u64", .ref)],
    locals := [("x", "u64", .ref)], row := [rowReads "p", rowWrites "q"],
    nodes := [
      nd [.atomicBegin "x" (via "p") {}] [1],
      nd [.assign (via "q") (.leaf (lit (if big then boxed (u 1) else u 1))), .scopeExit []] [2],
      nd [] [3],
      nd [.atomicEnd "x"] [4],
      nd [.scopeExit [["x"]]] [5],
      nd [retUnit] []] }

def lowered (big : Bool) : Lowered := {
  prog := [body big]
  facts := apartBoth 0 ⟨.refParam "p", []⟩ ⟨.state "x", []⟩ ++ apartBoth 0 ⟨.refParam "q", []⟩ ⟨.state "x", []⟩ }

def analysis (big : Bool) : Analysis T :=
  analyzeBody cells ((lowered big).pr 0) (body big)

-- Both bodies have the statement's form, are accepted and are formed, and the
-- label opens the statement on entry to node 2 in both.
#guard (body true).atomicsFormed
#guard (body false).atomicsFormed
#guard accepted cells (lowered true).pr (lowered true).prog
#guard accepted cells (lowered false).pr (lowered false).prog
#guard programFormed cells (lowered true).pr (lowered true).prog
#guard programFormed cells (lowered false).pr (lowered false).prog
#guard (body true).openBinder 2 == some "x"
#guard (body false).openBinder 2 == some "x"

-- Each node is a forward successor of the one before it, so every node is
-- forward reachable from node 0.
#guard (body true).nodes.length == 6
#guard (List.range 5).all fun j => (((body true).nodes[j]?).map (·.succ.contains (j + 1))).getD false

-- The binding is valid on entry to node 2, and the answer is the reason.
#guard staticValid (analysis false) 2 "x"
#guard staticValid (analysis true) 2 "x"
#guard !staticValid (analyzeBody cells (fun _ _ => false) (body true)) 2 "x"

end OwnFixture.OpenBinderWriteThroughParam
