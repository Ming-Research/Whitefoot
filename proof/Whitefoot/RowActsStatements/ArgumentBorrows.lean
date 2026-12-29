import Whitefoot.ArgumentCuts
import Whitefoot.DescribeProof.Forms.ArgumentPrefix
import Whitefoot.DescribeProof.RowCalls

/-!
# Earlier direct borrows when a later argument stops (#2231)

A call can stop before its ownership event is complete. The source
identifies the argument list, even when a borrow adds no access to the
prefix. Use the statement over held bindings for a part move's second row.
-/

namespace Kernel

open DescribeProof FormsProof

/-- The row actually executing the source statement, at the cut where
it begins the arguments. The continuation is the one in the row, and
the stop belongs to an operation. -/
structure ArgumentSite (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt)
    (names : List (String × String)) (fuel : Nat) (args : List Tree)
    (k : List Held → Row SourcePt) (u : Store) (acc : List RowEvent) : Prop where
  ready : Ready m s f
  found : m.strand? s = some strand
  source : ∃ fn tree, (R.source src).fn? f.point.fn = some fn ∧
    statementRead (R.params src) (R.source src) fn f.point = some (tree, names, fuel) ∧
    ArgumentPhase R src fn f.point tree m.store args u acc
  path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
    (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) u acc
  stop : ∃ why, execRow strand.reach
    (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) u acc = .stuck why ∧
    stuckOwner why = some .operations

/-- The first row of a part move, from its first held operand to an operation
that stops it. No call is selected yet, and `next` ends the owners. -/
structure HeldSite (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt)
    (names : List (String × String)) (fuel : Nat) (held : List (String × Tree))
    (next : Row SourcePt) : Prop where
  ready : Ready m s f
  found : m.strand? s = some strand
  source : ∃ fn pi stmt move, (R.source src).fn? f.point.fn = some fn ∧ posInfo fn f.point.pos = some pi ∧
    HeldStatement (R.params src) (R.source src) f.point pi stmt ∧ partMove? names stmt = some move ∧
    pi.scope = names ∧ pi.fuel = fuel ∧ move.held = held
  path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
    (holdAll (R.params src) (R.source src) f.readAct names fuel f.point.pos held next) m.store []
  stop : ∃ why, execRow strand.reach
    (holdAll (R.params src) (R.source src) f.readAct names fuel f.point.pos held next) m.store [] = .stuck why ∧
    stuckOwner why = some .operations

/-- Where the row writes a direct borrow it holds, the place borrowed is in
the store of that write and its root holds an owned value
(`Store.borrowedThere`). A borrow among the operands themselves stays in the
second row (`holdOperand`), so one held is an offset of such a borrow: the key
in `&m[&k]`. -/
def HeldPrefixBorrows {P : Type} (r : StrandReach) (prm : RowParams) (src : Source) (act : ActId)
    (names : List (String × String)) (fuel : Nat) (pos : SPos) (start : Row P) (initial : Store)
    (held : List (String × Tree)) (next : Row P) : Prop :=
  ∀ before x a rest p keys u acc, held = before ++ (x, a) :: rest → borrowedOutright (atomExpr a) ≠ none →
    RowPrefix r start initial (.write (Place.binding act (binderName x pos)) (.ref p keys)
      (holdAll prm src act names fuel pos rest next)) u acc →
    u.borrowedThere p = true

/-- Each earlier direct borrow gives a place in the store of its own
cut, under a root that holds an owned value there, with no completion required of the argument list (#2231). The first row
of a part move, which selects no call, is the second part. -/
def ArgumentBorrowsPresent : Prop :=
  EveryDescribed fun R src env start m prior =>
    R.Described src env start (m :: prior) →
    (∀ s f strand names fuel args k u acc,
      ArgumentSite R src m s f strand names fuel args k u acc →
      PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel args k u acc) ∧
    ∀ s f strand names fuel held next, HeldSite R src m s f strand names fuel held next →
      HeldPrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel f.point.pos
        (Code.rowAt (R.code src) f.point f.act) m.store held next

/-- The row actually executing the source statement, at the cut where
it begins the arguments. The continuation is the one in the row, and
the stop belongs to an operation. -/
structure ArgumentSite (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt)
    (names : List (String × String)) (fuel : Nat) (args : List Tree)
    (k : List Held → Row SourcePt) (u : Store) (acc : List RowEvent) : Prop where
  ready : Ready m s f
  found : m.strand? s = some strand
  source : ∃ fn tree, (R.source src).fn? f.point.fn = some fn ∧
    statementRead (R.params src) (R.source src) fn f.point = some (tree, names, fuel) ∧
    ArgumentPhase R src fn f.point tree m.store args u acc
  path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
    (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) u acc
  stop : ∃ why, execRow strand.reach
    (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) u acc = .stuck why ∧
    stuckOwner why = some .operations

/-- The statement whose operands the first of two rows holds: the source
statement at phase 0, or the return of one item of a result list. -/
def HeldStatement (prm : RowParams) (src : Source) (pt : SourcePt) (pi : PosInfo) (stmt : Tree) : Prop :=
  match listStage? prm src pt.fn pi.stmt pt.phase with
  | none => pt.phase = 0 ∧ stmt = pi.stmt
  | some (es, i, second) => second = false ∧ ∃ e, es[i]? = some e ∧ stmt = .node "return_stmt" [e]

/-- The first row of a part move, from its first held operand to an operation
that stops it. No call is selected yet, and `next` ends the owners. -/
structure HeldSite (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt)
    (names : List (String × String)) (fuel : Nat) (held : List (String × Tree))
    (next : Row SourcePt) : Prop where
  ready : Ready m s f
  found : m.strand? s = some strand
  source : ∃ fn pi stmt move, (R.source src).fn? f.point.fn = some fn ∧ posInfo fn f.point.pos = some pi ∧
    HeldStatement (R.params src) (R.source src) f.point pi stmt ∧ partMove? names stmt = some move ∧
    pi.scope = names ∧ pi.fuel = fuel ∧ move.held = held
  path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
    (holdAll (R.params src) (R.source src) f.readAct names fuel f.point.pos held next) m.store []
  stop : ∃ why, execRow strand.reach
    (holdAll (R.params src) (R.source src) f.readAct names fuel f.point.pos held next) m.store [] = .stuck why ∧
    stuckOwner why = some .operations

/-- Where the row writes a direct borrow it holds, the place borrowed is in
the store of that write. A borrow among the operands themselves stays in the
second row (`holdOperand`), so one held is an offset of such a borrow: the key
in `&m[&k]`. -/
def HeldPrefixBorrows {P : Type} (r : StrandReach) (prm : RowParams) (src : Source) (act : ActId)
    (names : List (String × String)) (fuel : Nat) (pos : SPos) (start : Row P) (initial : Store)
    (held : List (String × Tree)) (next : Row P) : Prop :=
  ∀ before x a rest p keys u acc, held = before ++ (x, a) :: rest → borrowedOutright (atomExpr a) ≠ none →
    RowPrefix r start initial (.write (Place.binding act (binderName x pos)) (.ref p keys)
      (holdAll prm src act names fuel pos rest next)) u acc →
    u.borrowedThere p = true

/-- Each earlier direct borrow gives a place in the store of its own
cut, with no completion required of the argument list (#2231). The first row
of a part move, which selects no call, is the second part. -/
def ArgumentBorrowsPresent : Prop :=
  EveryDescribed fun R src env start m prior =>
    R.Described src env start (m :: prior) →
    (∀ s f strand names fuel args k u acc,
      ArgumentSite R src m s f strand names fuel args k u acc →
      PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel args k u acc) ∧
    ∀ s f strand names fuel held next, HeldSite R src m s f strand names fuel held next →
      HeldPrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel f.point.pos
        (Code.rowAt (R.code src) f.point f.act) m.store held next

end Kernel
