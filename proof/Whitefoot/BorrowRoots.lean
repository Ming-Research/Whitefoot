module

public import Whitefoot.StateSource
public import Whitefoot.StateTypes

/-!
# Where the source's borrows start [REF-1]

This file names the reference variables a function's statements use
(`isReference`) and says where its borrows may start (`BorrowsStorage`).

A reference variable names a path and is not storage, so a borrow forms no
reference to one. A borrow whose place starts at a reference variable goes
through its referent, and so does the place of a key set that selects map
entries [OP-4]. This is a condition on the source alone. It names no
execution, no state and no answer of a judgment.
-/

@[expose] public section


namespace Kernel

/-! ## Reference variables -/

/-- Only the deliveries for this declaration, each in its own scope.
An assignment supplies no evidence of the variable's type. -/
def initialValues (f : SourceFn) (r : String) : List (SPos × Option Tree) :=
  (fnPositions f).filterMap fun q => do
    let b ← sourceBindingAt f q
    guard (b.declaration.isSome && b.name == r)
    return (q, b.value)

/-- Whether a binding of a function is a reference variable: a reference
parameter, a `let` whose every value is a borrow or another reference variable,
the binding of an atomic statement, or an arm's binder where the match selects
through a reference [REF-1, SHARE-2, OWN-13]. `fuel` bounds the chain of `let`s.
-/
def isReference (f : SourceFn) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, r => f.refParams.contains r || (fnPositions f).any fun p =>
    match stmtAt f.body p with
    | none => false
    | some s =>
      ((bindsAfter s).any (fun x => binderName x p == r) &&
        (let values := initialValues f r
         !values.isEmpty && values.all fun (q, value) => value.any fun e =>
          match e.kids with
          | [.node "atom" [.node "borrow_expr" _]] => true
          | [.node "atom" [.node "place" [.node "pbase" [.leaf y]]]] =>
            ((scopeAt f q).lookup y.text).any fun n => isReference f fuel n
          | _ => false)) ||
      ((s.stmt.prod == "atomic_stmt" ||
          ((((valueForm? s.stmt).getD s.stmt).kids.find? (·.prod == "expr")).bind scrutineeThrough?).isSome) &&
        (List.range (blocksOf s).length).any fun k => (bindsIn s k).any fun x => binderName x (p ++ [k]) == r)

/-! ## Where a borrow starts -/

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
