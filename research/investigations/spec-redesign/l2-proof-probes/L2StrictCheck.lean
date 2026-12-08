import Fixtures.L2Strict

/-!
# The strict check on the model's tables and on tables made wrong

A probe of item 504.
-/

namespace L2S

open Kernel

def flag (b : Bool) : String := if b then "1" else "0"

def report (s : String) : IO Unit := throw (IO.userError s)

/-- A flat table with one number replaced. -/
def setNth (xs : List Nat) (i v : Nat) : List Nat := xs.take i ++ v :: xs.drop (i + 1)

#eval
  let flat := flatRules
  let firstL := packTbl first2
  let followL := packTbl follow2
  let unit := 2 * termIndex (.fixed "unit")
  let lit := 2 * termIndex .literal
  let stmt := ntIndex "stmt"
  report ("V1 sizes " ++ flag (wLa == nLa && nNt == ntNames.length && endIx == eofIndex) ++
    " first " ++ flag (checkFirst flat firstL) ++
    " follow " ++ flag (checkFollow flat firstL followL startsM) ++
    " conflicts " ++ flag (checkConflicts flat firstL followL extraM) ++
    " extra " ++ toString extraM ++
    "\nwrong: firstOneCleared " ++ flag (checkFirst flat (setNth firstL (5 * stmt + 1) 0)) ++
    " firstTwoCleared " ++ flag (checkFirst flat (setNth firstL (5 * stmt + 4) 0)) ++
    " followTwoCleared " ++ flag (checkFollow flat firstL (setNth followL (5 * stmt + 4) 0) startsM) ++
    " startCleared " ++ flag (checkFollow flat firstL (setNth followL 4 0) startsM) ++
    " doubledArm " ++ flag (checkConflicts (flat ++ [nNt - 1, 1, 0, nNt - 1, 1, 0]) firstL followL extraM) ++
    " unitLiteralArms " ++ flag (checkConflicts (flat ++ [nNt - 1, 1, unit, nNt - 1, 1, lit]) firstL followL extraM) ++
    " unitLiteralNoExtra " ++ flag (checkConflicts (flat ++ [nNt - 1, 1, unit, nNt - 1, 1, lit]) firstL followL []) ++
    " lastNt " ++ ntNames.getD (nNt - 1) "?")

end L2S
