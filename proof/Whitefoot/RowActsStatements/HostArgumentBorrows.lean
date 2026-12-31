module

public import Whitefoot.ArgumentCuts
public import Whitefoot.DescribeProof.Forms.ArgumentPrefix
public import Whitefoot.DescribeProof.RowCalls
public import Whitefoot.DescribeStatements.Premises

/-!
# Direct borrows on a row reaching the host (#2154, #2231)

An unwritten reference disappears when the host control is formed.
Identify the operands at the actual cut instead. For a target update
the cut follows the target read or take. For a list it belongs to the
selected item, with the held names on the second row of a part move.
-/

@[expose] public section


namespace Kernel

open FormsProof

/-- Both host controls at a call site carry a destination, including
the one that ends execution without writing it. -/
def HostArgumentControl : Control SourcePt → Prop
  | .host .. | .endExecution _ _ _ (some _) => True
  | _ => False

/-- The caller supplies the source, the prefix leading to the actual
argument walk and the successful execution of the whole row. -/
structure HostArgumentSite (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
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
  success : ∃ store events c, execRow strand.reach (Code.rowAt (R.code src) f.point f.act)
    m.store [] = .ok store events c ∧ HostArgumentControl c

/-- Each direct borrow has its target in the store just after that
operand, before later operands or the host can change the store. -/
def HostArgumentBorrowsPresent : Prop :=
  EveryDescribed fun R src env start m prior =>
    R.Described src env start (m :: prior) →
    ∀ s f strand names fuel args k u acc,
      HostArgumentSite R src m s f strand names fuel args k u acc →
      PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel args k u acc

end Kernel
