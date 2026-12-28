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

/-- Arguments of the source statement at the point. An update starts
its argument walk after taking or reading the target. Other calls and
starts begin in the entry store with no earlier records. -/
inductive ArgumentSource (R : Reader) (src : SourceProgram) (tree : Tree)
    (entry : Store) : List (String × Tree) → Store → List RowEvent → Prop
  | call {e g args} (site : RowCall tree e)
      (called : callOf (R.params src) (R.source src) e = some (g, args)) :
      ArgumentSource R src tree entry args entry []
  | declared {e dc} (site : RowCall tree e)
      (called : declaredCall? (R.params src) (R.stateParams src) (R.source src) e = some dc) :
      ArgumentSource R src tree entry dc.args entry []
  | start {e g args} (site : RowStart tree e)
      (started : spawnOf (R.params src) (R.source src) e = some (g, args)) :
      ArgumentSource R src tree entry args entry []
  | update {u t acc} (kind : tree.prod = "set_stmt")
      (updated : updateOf (R.params src) (R.source src) tree = some u) :
      ArgumentSource R src tree entry u.rest t acc

/-- The row actually executing the source statement, at the cut where
it begins the arguments. The continuation is the one in the row, and
the stop belongs to an operation. -/
structure ArgumentSite (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (s : StrandId) (f : Frame SourcePt) (strand : Strand SourcePt)
    (names : List (String × String)) (fuel : Nat) (args : List (String × Tree))
    (k : List (String × Held) → Row SourcePt) (u : Store) (acc : List RowEvent) : Prop where
  ready : Ready m s f
  found : m.strand? s = some strand
  phase : f.point.phase = 0 ∨ f.point.phase = afterPartMove
  source : ∃ fn tree, (R.source src).fn? f.point.fn = some fn ∧
    statementRead fn f.point = some (tree, names, fuel) ∧
    ArgumentSource R src tree m.store args u acc
  path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
    (withArgs (R.params src) (R.source src) f.readAct names fuel args k) u acc
  stop : ∃ why, execRow strand.reach
    (withArgs (R.params src) (R.source src) f.readAct names fuel args k) u acc = .stuck why ∧
    stuckOwner why = some .operations

/-- Each earlier direct borrow gives a place in the store of its own
cut, with no completion required of the argument list (#2231). -/
def ArgumentBorrowsPresent : Prop :=
  EveryDescribed fun R src env start m prior =>
    R.Described src env start (m :: prior) →
    ∀ s f strand names fuel args k u acc,
      ArgumentSite R src m s f strand names fuel args k u acc →
      PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel args k u acc

end Kernel
