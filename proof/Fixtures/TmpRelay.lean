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

def relayFix := Machine.fixUp (atomicHeaderAt relayParams relaySource) firstCaseWalk
def relayWidths : Nat → List (LevelEntry SourcePt) → List Nat
  | 0, _ => []
  | _, [] => [0]
  | n + 1, ls => ls.length :: relayWidths n (levelAfter relayCode ({} : Env).unordered relayFix Machine.sameKeyB ls)
#eval let w := relayWidths 120 (startLevel relayCode); say s!"COUNT relay levels {w.length} machines {w.foldl (·+·) 0} {w}"
