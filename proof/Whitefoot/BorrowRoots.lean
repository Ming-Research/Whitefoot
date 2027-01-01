module

public import Whitefoot.SiteCells
public import Whitefoot.StateReading

/-!
# Where the source's borrows start [REF-1]

A reference variable names a path and is not storage, so a borrow forms no
reference to one. A borrow whose place starts at a reference variable goes
through its referent, and so does the place of a key set that selects map
entries [OP-4]. This is a condition on the source alone. It names no
execution, no state and no answer of a judgment.
-/

@[expose] public section


namespace Kernel

/-- Whether a place starts at storage: it takes a referent step, or its base is
no reference variable. -/
def startsAtStorage (f : SourceFn) (pos : SPos) (p : Tree) : Bool :=
  match p.kids with
  | .node "pbase" [.leaf x] :: steps =>
    steps.any isReferentStep || ((scopeAt f pos).lookup x.text).all fun r =>
      !isReference f ((fnPositions f).length + 1) r
  | _ => true

/-- Whether the place a borrow's last subscript reads does. A bare reference
variable may stand there as the run of bytes of a key, but not as a key set. -/
def selectsAtStorage (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (p : Tree) : Bool :=
  (placedLast? p).all fun (_, step, offset) =>
    startsAtStorage f pos offset || (offset.kids.length == 1 && decide (prm.key src step ≠ some .set))

/-- Whether an expression, if it is a borrow, forms a reference to storage. -/
def borrowsStorage (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (e : Tree) : Bool :=
  match e.kids with
  | [.node "atom" [.node "borrow_expr" [_, p]]] => startsAtStorage f pos p && selectsAtStorage prm src f pos p
  | _ => true

/-- No borrow in a body starts at a reference variable without going through
its referent [REF-1]. -/
def BorrowsStorage (src : Source) (prm : RowParams) : Prop :=
  ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, borrowsStorage prm src f x.1 x.2 = true

end Kernel
