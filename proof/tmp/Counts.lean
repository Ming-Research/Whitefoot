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

def specOf (src : Source) (sym : SrcCode firstCaseStateSetting) : FactsSpec firstCaseStateSetting :=
  { src, sym, derives := firstCaseDerives, hist := fun _ => (), referent := referentBinding }

def keyReport (name : String) (F : FactsSpec firstCaseStateSetting) (c : SourceCodeK) : IO Unit := do
  let env := ({} : Env).unordered
  let fix := Machine.fixUp (atomicHeaderAt firstCaseParams c.source) firstCaseWalk
  match factsClosure F c env fix Machine.sameKeyB 1000 with
  | .outOfFuel => say s!"KEYS {name} more than 1000"
  | .closed S =>
    say s!"KEYS {name} {S.length} closed={closedFacts F c env (envFreeNoCopies c) fix Machine.sameKeyB S}"
    for (e, i) in S.zipIdx do
      let M := fix e.m
      unless keyChecks F c env (envFreeNoCopies c) fix Machine.sameKeyB S e do
        let ready := (readyOf M).map fun sf => (sf.1, reprStr sf.2.point, readyCheck F e.records e.wits M sf.1 sf.2)
        let edges := (strandSteps c env M).map fun sx =>
          (sx.1, stepVisible M sx.2 sx.1, (witsAfter F (edgeKey F e M sx.2).records sx.2 e.wits (stepArrivals M sx.2)).2.length,
            FactsKey.memIn Machine.sameKeyB S (edgeKey F e M sx.2))
        say s!"BAD key {i}: node={envFreeNoCopies c M} ready={ready.filter (!·.2.2.isEmpty)} edges={edges}"

#eval keyReport "first" (specOf firstCaseSource firstCaseSym) firstCaseCode
#eval keyReport "division" (specOf guardedDivisionCode.source (srcCode firstCaseParams (stateParamsOf firstCaseParams guardedDivisionCode.source) guardedDivisionCode.source)) guardedDivisionCode

def relayFix := Machine.fixUp (atomicHeaderAt relayParams relaySource) firstCaseWalk
def relayWidths : Nat → List (LevelEntry SourcePt) → List Nat
  | 0, _ => []
  | _, [] => [0]
  | n + 1, ls => ls.length :: relayWidths n (levelAfter relayCode ({} : Env).unordered relayFix Machine.sameKeyB ls)
#eval let w := relayWidths 120 (startLevel relayCode); say s!"COUNT relay levels {w.length} machines {w.foldl (·+·) 0} {w}"
