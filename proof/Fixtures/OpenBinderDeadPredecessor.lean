import Fixtures.OwnershipAtomicRealizes
import Fixtures.OwnershipAtomicTesting

/-!
# A dead forward predecessor of a node inside an atomic statement (#1648)

`OpenStateRootTyped` (part L4) is a statement about the stack's type of the
state the statement open on entry to a row holds. A row-local proof of it
types that state by the entry agreement of the analysis's state on entry to
the node (`frameAgrees`), which asks a type only of a reference variable the
state holds valid. These fixtures settle whether the statement open on entry
(`Body.openBinder`, the forward label of `Body.opensOnEntry`) is always held
valid by the analysis's state on entry (`staticValid`).

The analysis runs every node, reached by the forward label or not
(`passStep`), and joins the outputs of all forward predecessors
(`passInput`, `joinEdges`); a predecessor that does not bind a reference
variable has it invalid (`unboundOnEdge`). `Body.atomicsClosed` admits a
predecessor the label does not reach (`leaves`). The body below has such a
predecessor of the node inside its statement. The control differs only by one
edge that makes the predecessor reached.

The function has no own-mode binding, so every node's scope is empty and
`scopesClosed` compares the scopes of the join's predecessors as equal. The
node inside the statement uses no reference, so no use of the invalid
reference is rejected.

Excluding such a predecessor, as the draft's FN-11 does for source programs,
does not make the statement true: `Fixtures/OpenBinderWriteThroughParam.lean`
has every node forward reachable and the binding still invalid on entry.
-/

namespace OwnFixture.OpenBinderDeadPredecessor

open Kernel

/-- `begin x on *p`; node 1 is the predecessor of node 2 that has no
predecessor itself (when `reached` is false) or the successor of the begin
(when it is true); node 2 is inside the statement; node 3 ends it. -/
def body (reached : Bool) : Body T :=
  { params := [("p", "Shared", .ref)], locals := [("x", "u64", .ref)],
    nodes := [
      nd [.atomicBegin "x" (via "p") []] (if reached then [1, 2] else [2]),
      nd [] [2],
      nd [] [3],
      nd [.atomicEnd "x"] [4],
      nd [.scopeExit [["x"]]] [5],
      nd [.ret none none] []] }

def lowered (reached : Bool) : Lowered := { prog := [body reached] }

def analysis (reached : Bool) : Analysis T :=
  analyzeBody cells ((lowered reached).pr 0) (body reached)

-- Both bodies have the statement's form, are accepted and are formed.
#guard (body false).atomicsFormed
#guard (body true).atomicsFormed
#guard accepted cells (lowered false).pr (lowered false).prog
#guard accepted cells (lowered true).pr (lowered true).prog
#guard programFormed cells (lowered false).pr (lowered false).prog
#guard programFormed cells (lowered true).pr (lowered true).prog

-- The label opens the statement on entry to node 2 in both bodies, and node 1
-- is reached by the label only in the second.
#guard (body false).opensOnEntry[1]? == some none
#guard (body true).opensOnEntry[1]? == some (some (some "x"))
#guard (body false).openBinder 2 == some "x"
#guard (body true).openBinder 2 == some "x"

-- The analysis holds the statement's binding valid on entry to node 2 only
-- where every forward predecessor is reached.
#guard staticValid (analysis true) 2 "x"
#guard !staticValid (analysis false) 2 "x"

end OwnFixture.OpenBinderDeadPredecessor
