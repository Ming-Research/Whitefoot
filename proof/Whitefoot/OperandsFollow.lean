import Whitefoot.ArgumentCuts
import Whitefoot.Attempts

/-!
# A direct borrow is its node's argument (#2231)

`RowsAttemptTheirNode` compares accesses, by their index among the node's. A
borrow with no subscript to read makes none, so neither that comparison nor
`RealizesProgram` says which place it names (`Fixtures/CallOperandGap.lean`).
`BorrowsFollowTheirNode` says it: where a row has evaluated a direct borrow
among its arguments, the node's call or update has a reference at that position
of its own arguments, and its place, resolved there, is the one the row
borrowed. It does not say that this place exists or holds anything.
-/

namespace Kernel

/-- The arguments of an event that may pass a reference. An update's leave out
its target, as `UpdateCall.rest` does in the source. -/
def Ev.argumentList {Ty : Type} : Ev Ty → Option (List (Arg Ty))
  | .call _ args _ _ _ | .update _ _ args _ => some args
  | _ => none

/-- Whether the node's call or update has at position `i` of its arguments a
reference to the place `p`, resolved in the store `now` by the bindings the row
has formed (`refs`). No event before it makes an access, as the row evaluates
its arguments first. -/
def borrowFollows {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (val : Valuation) (entry now : Store)
    (rt : Root → Option Ty) (act : ActId) (refs : List (String × Option Sel)) (st0 : AState Ty)
    (evs : List (Ev Ty)) (i : Nat) (p : Place) : Bool :=
  (List.range evs.length).any fun n =>
    (nodeAccesses (keyWidths val) c st0 (evs.take n)).isEmpty &&
      match (evs[n]?.bind Ev.argumentList).bind (·[i]?) with
      | some (.ref q) =>
        match RowEdit.fresh c val entry now rt act refs q with
        | some (.one r) => r == p
        | _ => false
      | _ => false

/-- At every running frame, each direct borrow its row has evaluated among the
arguments of a call or an update is its node's argument at that position
(`borrowFollows`), whether or not the row completes. Of a start, whose
callee's parameters are value parameters [WAIT-3], and of a declared operation
the row carries out, it says that no argument is a direct borrow, since neither
has such an event. The frame reads its own
activation, as each does until an overlap site's permission is taken. Part L2's
construct table owes it, as it owes `RowsAttemptTheirNode`. -/
def BorrowsFollowTheirNode {R : Reader} (src : SourceProgram)
    (D : Realized (Started SiteCode) SourcePt R.BodyTy) : Prop :=
  ∀ (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat)
    (c : Ctx R.BodyTy) (a : AState R.BodyTy) (node : Node R.BodyTy),
    RunningFrame D.code D.env m s st f → f.readAct = f.act → D.nodeOf f.point = some (fn, j) →
    nodeAt? D.tc D.prog D.pr fn j = some (c, a, node) →
    ∀ (names : List (String × String)) (fuel : Nat) (args : List Tree) (k : List Held → Row SourcePt) (u : Store)
      (acc : List RowEvent),
      (∃ g tree, (R.source src).fn? f.point.fn = some g ∧
        statementRead (R.params src) (R.source src) g f.point = some (tree, names, fuel) ∧
        ArgumentPhase R src g f.point tree m.store args u acc) →
      RowPrefix st.reach (Code.rowAt (R.code src) f.point f.act) m.store
        (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) u acc →
      ∀ (x : Tree) (rest : List Tree) (fin : List Held → Row SourcePt) (t : Store) (evs : List RowEvent),
        FormsProof.ArgumentCut st.reach (R.params src) (R.source src) f.readAct names fuel args k u acc
          (x :: rest) fin t evs →
        borrowedOutright (atomExpr x) ≠ none →
        ∀ (after : Store) (more : List RowEvent) (p : Place) (keys : List Place),
          Walks (Q := SourcePt) st.reach t (withAtom (R.params src) (R.source src) f.readAct names fuel x)
            (.gives after more (.ref p keys)) →
          borrowFollows c (D.val m f) m.store after (stackRootTy D.prog D.nodeOf st.frames after) f.act
            (boundSoFar f.act (evs ++ more)) a node.evs (args.length - (x :: rest).length) p = true

end Kernel
