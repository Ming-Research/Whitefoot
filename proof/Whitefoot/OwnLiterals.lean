module

public import Whitefoot.Literal
public import Whitefoot.Ownership

/-!
# Chapter 7's analysis states as literals

`lit%` (`Literal.lean`) turns the states the analysis gives on entry to a
body's nodes into a term, so that a check the kernel makes at each step of a
run reads them and analyzes no body again.
-/

@[expose] public section


namespace Kernel

deriving instance Lean.ToExpr for SRoot
deriving instance Lean.ToExpr for WinPart
deriving instance Lean.ToExpr for StepTag
deriving instance Lean.ToExpr for Sym
deriving instance Lean.ToExpr for StepR
deriving instance Lean.ToExpr for RPlace
deriving instance Lean.ToExpr for PathCrossings
deriving instance Lean.ToExpr for Loc
deriving instance Lean.ToExpr for SelectionDep
deriving instance Lean.ToExpr for Holder
deriving instance Lean.ToExpr for BoundCapture
deriving instance Lean.ToExpr for BoundOperand
deriving instance Lean.ToExpr for CapturedLength
deriving instance Lean.ToExpr for RefSubjects
deriving instance Lean.ToExpr for BoundWrite
deriving instance Lean.ToExpr for AState

end Kernel
