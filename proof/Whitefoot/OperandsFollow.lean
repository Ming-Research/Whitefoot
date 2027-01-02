module

public import Whitefoot.ArgumentCuts
public import Whitefoot.Attempts
public import Whitefoot.MemberView

/-!
# A direct borrow is its node's argument (#2231)

`RowsAttemptTheirNode` compares accesses, by their index among the node's. A
borrow with no subscript to read makes none, so neither that comparison nor
`RealizesProgram` says which place it names (`Fixtures/CallOperandGap.lean`).
`BorrowsFollowTheirNode` says it: where a row has evaluated a direct borrow
among its arguments, the node's call or update has a reference at that position
of its own arguments, counted from the last, and its place, resolved there, is
the one the row borrowed.

A statement that moves a part out first holds its operands' values, a key
borrowed for a subscript among them. The record of such a write is compared
with the node only where an event forms a reference for a source binding
(`recordsFollow`), so an atomic statement's begin admits a reference to any
place there. The second half says that the node forms the held reference at
that write, at the place the row borrowed.

A member that is not a call keeps the bindings it declares in an activation of
its own, while its node names them in the activation that reached the site. Its
borrows are compared as its statements read them (`Machine.asStatements`).

Neither half says that the place exists or holds anything.
-/

@[expose] public section


namespace Kernel

/-- The arguments of an event that may pass a reference. An update's leave out
its target, as `UpdateCall.rest` does in the source. -/
def Ev.argumentList {Ty : Type} : Ev Ty → Option (List (Arg Ty))
  | .call _ args _ _ _ | .update _ _ args _ => some args
  | _ => none

/-- Whether the `left`-th argument from the last of the node's call or update is
a reference to the place `p`, resolved in the store `now` by the bindings the
row has formed (`refs`). The last argument is where both lists end: an update's
event leaves out its target, which the source lists first. No event before it
makes an access, as the row evaluates its arguments first. -/
def borrowFollows {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (val : Valuation) (entry now : Store)
    (rt : Root → Option Ty) (act : ActId) (refs : List (String × Option Sel)) (st0 : AState Ty)
    (evs : List (Ev Ty)) (left : Nat) (p : Place) : Bool :=
  (List.range evs.length).any fun n =>
    (nodeAccesses (keyWidths val) c st0 (evs.take n)).isEmpty &&
      match (evs[n]?.bind Ev.argumentList).bind
          fun args => if left ≤ args.length then args[args.length - left]? else none with
      | some (.ref q) =>
        match RowEdit.fresh c val entry now rt act refs q with
        | some (.one r) => r == p
        | _ => false
      | _ => false

/-- Whether the access after the first `made` is the write of a formation of the
binding `x`, whose place, resolved in the store `now` by the bindings the row
has formed (`refs`), is `p`. -/
def heldFollows {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (val : Valuation) (entry now : Store)
    (rt : Root → Option Ty) (act : ActId) (refs : List (String × Option Sel)) (st0 : AState Ty)
    (evs : List (Ev Ty)) (made : Nat) (x : String) (p : Place) : Bool :=
  (List.range evs.length).any fun n =>
    (nodeAccesses (keyWidths val) c st0 (evs.take (n + 1))).length == made + 1 &&
      match evs[n]? with
      | some (.formRef y q) => y == x &&
        match RowEdit.fresh c val entry now rt act refs q with
        | some (.one r) => r == p
        | _ => false
      | _ => false

/-- What `BorrowsFollowTheirNode` says at one frame `f`, of its row run in the
store `store` on the strand `st`. The node's places are resolved in the
activation `act` with the types that the frames `frames` give, and `(c, a, node)`
is the frame's node with its input state.

Each direct borrow the row has evaluated among the arguments of a call or an
update is its node's argument with as many after it (`borrowFollows`), whether
or not the row completes. An update that copies its target is read as an update
and as a call that lists the target first (`ArgumentPhase`), and both readings
name the same argument. Of a start, whose callee's parameters are value
parameters [WAIT-3], and of a declared operation the row carries out, it says
that no argument is a direct borrow, since neither has such an event. In the
first row of a statement that moves a part, each direct borrow written to the
binding that holds it is one the node forms there (`heldFollows`). -/
def BorrowsFollowAt {R : Reader} (src : SourceProgram) (D : Realized (Started SiteCode) SourcePt R.BodyTy)
    (store : Store) (frames : List (Frame SourcePt)) (st : Strand SourcePt) (val : Valuation) (f : Frame SourcePt)
    (act : ActId) (c : Ctx R.BodyTy) (a : AState R.BodyTy) (node : Node R.BodyTy) : Prop :=
  (∀ (names : List (String × String)) (fuel : Nat) (args : List Tree) (k : List Held → Row SourcePt) (u : Store)
    (acc : List RowEvent),
    (∃ g tree, (R.source src).fn? f.point.fn = some g ∧
      statementRead (R.params src) (R.source src) g f.point = some (tree, names, fuel) ∧
      ArgumentPhase R src g f.point tree store args u acc) →
    RowPrefix st.reach (Code.rowAt (R.code src) f.point f.act) store
      (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) u acc →
    ∀ (x : Tree) (rest : List Tree) (fin : List Held → Row SourcePt) (t : Store) (evs : List RowEvent),
      FormsProof.ArgumentCut st.reach (R.params src) (R.source src) f.readAct names fuel args k u acc
        (x :: rest) fin t evs →
      borrowedOutright (atomExpr x) ≠ none →
      ∀ (after : Store) (more : List RowEvent) (p : Place) (keys : List Place),
        Walks (Q := SourcePt) st.reach t (withAtom (R.params src) (R.source src) f.readAct names fuel x)
          (.gives after more (.ref p keys)) →
        borrowFollows c val store after (stackRootTy D.prog D.nodeOf frames after) act
          (boundSoFar act (evs ++ more)) a node.evs (x :: rest).length p = true) ∧
  ∀ (names : List (String × String)) (fuel : Nat) (held : List (String × Tree)) (next : Row SourcePt),
    (∃ g pi stmt move, (R.source src).fn? f.point.fn = some g ∧ posInfo g f.point.pos = some pi ∧
      HeldStatement (R.params src) (R.source src) f.point pi stmt ∧ partMove? names stmt = some move ∧
      pi.scope = names ∧ pi.fuel = fuel ∧
        (move.saved (heldIndex (R.params src) (R.source src) f.point pi)).held = held) →
    RowPrefix st.reach (Code.rowAt (R.code src) f.point f.act) store
      (holdAll (R.params src) (R.source src) f.readAct names fuel f.point.pos held next) store [] →
    ∀ (before : List (String × Tree)) (x : String) (e : Tree) (rest : List (String × Tree)) (p : Place)
      (keys : List Place) (u : Store) (acc : List RowEvent),
      held = before ++ (x, e) :: rest → borrowedOutright (atomExpr e) ≠ none →
      RowPrefix st.reach (Code.rowAt (R.code src) f.point f.act) store
        (.write (Place.binding f.readAct (binderName x f.point.pos)) (.ref p keys)
          (holdAll (R.params src) (R.source src) f.readAct names fuel f.point.pos rest next)) u acc →
      heldFollows c val store u (stackRootTy D.prog D.nodeOf frames u) act (boundSoFar act acc) a
        node.evs (RowEvent.accesses acc).length (binderName x f.point.pos) p = true

/-- At every running frame, each direct borrow its row has evaluated is the one
its node has at that position (`BorrowsFollowAt`). Part L2's construct table
owes it, as it owes `RowsAttemptTheirNode`.

`own` is of a frame that reads its own activation, as each does in an execution
that launches no group. `ordered` is of every frame of an execution that has
taken no site, members among them, as the source's statements have it: the frame
is `Frame.asStatement`'s, its row runs in the store of `Machine.asStatements`,
and its node is read in the activation it reads there. Where no frame is a
member's but calls, that is the comparison in the machine's own store
(`borrowsFollowAt_plain`). -/
structure BorrowsFollowTheirNode {R : Reader} (src : SourceProgram)
    (D : Realized (Started SiteCode) SourcePt R.BodyTy) : Prop where
  own : ∀ (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat)
    (c : Ctx R.BodyTy) (a : AState R.BodyTy) (node : Node R.BodyTy),
    RunningFrame D.code D.env m s st f → f.readAct = f.act → D.nodeOf f.point = some (fn, j) →
    nodeAt? D.tc D.prog D.pr fn j = some (c, a, node) →
    BorrowsFollowAt src D m.store st.frames st (D.val m f) f f.act c a node
  ordered : ∀ (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat)
    (c : Ctx R.BodyTy) (a : AState R.BodyTy) (node : Node R.BodyTy),
    OrderedFrame D.code D.env m s st f → D.nodeOf f.point = some (fn, j) →
    nodeAt? D.tc D.prog D.pr fn j = some (c, a, node) →
    BorrowsFollowAt src D (m.asStatements (R.code src)).store
      (readFrames D.nodeOf (st.frames.map (Frame.asStatement (viewNames m.running)))) st (D.val m f)
      (f.asStatement (viewNames m.running)) (f.asStatement (viewNames m.running)).readAct c a node

/-- Without members but calls, a frame is compared as it is, in the machine's
own store and in the activation it reads. -/
theorem borrowsFollowAt_plain {R : Reader} {src : SourceProgram} {D : Realized (Started SiteCode) SourcePt R.BodyTy}
    {code : SiteCode} {m : Machine SourcePt} {st : Strand SourcePt} {f : Frame SourcePt} {c : Ctx R.BodyTy}
    {a : AState R.BodyTy} {node : Node R.BodyTy}
    (plain : ∀ u ∈ m.strands, ∀ g ∈ u.frames, g.point.inside = none) (strand : st ∈ m.strands) (frame : f ∈ st.frames) :
    BorrowsFollowAt src D (m.asStatements code).store
        (readFrames D.nodeOf (st.frames.map (Frame.asStatement (viewNames m.running)))) st (D.val m f)
        (f.asStatement (viewNames m.running)) (f.asStatement (viewNames m.running)).readAct c a node ↔
      BorrowsFollowAt src D m.store (readFrames D.nodeOf st.frames) st (D.val m f) f f.readAct c a node := by
  have frames : st.frames.map (Frame.asStatement (viewNames [])) = st.frames :=
    (List.map_congr_left fun g mem => Frame.asStatement_plain (plain st strand g mem)).trans (List.map_id _)
  rw [Machine.running_plain plain, Frame.asStatement_plain (plain st strand f frame), frames,
    Machine.asStatements_store plain]

end Kernel
