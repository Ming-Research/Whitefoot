import Lean
import Whitefoot.WalkClosure
import Whitefoot.MachineKey
import Whitefoot.Levels
import Whitefoot.WalkSafe
import Whitefoot.RelayCase
import Whitefoot.OverlapCase
import Whitefoot.FirstCaseFacts
import Whitefoot.FirstCaseProof.Fixed
open Kernel
def say (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush

partial def tally {C P : Type} [Code C P] (c : C) (env : Env) (d : Nat) (acc : Nat × Nat × Nat) (m : Machine P) :
    Nat × Nat × Nat :=
  let ms := nextMachines c env m
  ms.foldl (tally c env (d + 1)) (acc.1 + 1, max acc.2.1 d, acc.2.2 + (if ms.isEmpty then 1 else 0))

def two : Env := overlapTaken.unordered
#eval say s!"COUNT overlap in order {tally overlapCaseCode ({} : Env).unordered 0 (0,0,0) (Machine.start overlapCaseCode)}"
#eval say s!"COUNT overlap plain {tally overlapCasePlainCode ({} : Env).unordered 0 (0,0,0) (Machine.start overlapCasePlainCode)}"
#eval say s!"COUNT overlap taken {tally overlapCaseCode two 0 (0,0,0) (Machine.start overlapCaseCode)}"
#eval say s!"COUNT first {tally firstCaseCode ({} : Env).unordered 0 (0,0,0) (Machine.start firstCaseCode)}"
#eval say s!"COUNT division {tally guardedDivisionCode ({} : Env).unordered 0 (0,0,0) (Machine.start guardedDivisionCode)}"

