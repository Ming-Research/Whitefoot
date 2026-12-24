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

