import Fixtures.FirstCaseStates
import Whitefoot.FactsClosure
import Whitefoot.FirstCaseDivisionFacts

/-!
# A probe for item #1175, not a check

Runs the facts closure natively on the first case, the guarded division
variant and the six wrong codes, with the machines compared as measurement 5
compared them (every field but atomic headers' tests and walks), `fix` the
identity. It reports the numbers as an error, so that one run of the proof
check returns them. Removed once read.
-/

namespace FactsClosureProbe

open Kernel FirstCaseStates

def modeSame : Mode SourcePt → Mode SourcePt → Bool
  | .run, .run => true
  | .joining ids cs next, .joining ids' cs' next' =>
    ids == ids' && cs.map (·.cell) == cs'.map (·.cell) && next == next'
  | .host k d w n v, .host k' d' w' n' v' => k == k' && d == d' && w == w' && n == n' && v == v'
  | .atomic t h seen next, .atomic t' h' seen' next' =>
    t == t' && h.readOnly == h'.readOnly && h.words == h'.words && seen == seen' && next == next'
  | _, _ => false

def pendingSame : Pending → Pending → Bool
  | .release p _, .release p' _ => p == p'
  | .endOfLife o r, .endOfLife o' r' => o == o' && r == r'
  | .drop a, .drop a' => a == a'
  | _, _ => false

def strandSame (x y : Strand SourcePt) : Bool :=
  x.id == y.id && x.frames == y.frames && modeSame x.mode y.mode &&
    listSameB pendingSame x.pending y.pending && x.holding == y.holding &&
    x.readOnly == y.readOnly && x.completed == y.completed && x.member == y.member &&
    x.starter == y.starter && x.redirect == y.redirect && x.within == y.within &&
    x.withinReadOnly == y.withinReadOnly && x.resultTo == y.resultTo && x.result == y.result &&
    x.steps == y.steps

def machineSame (m n : Machine SourcePt) : Bool :=
  m.store == n.store && m.objects == n.objects && listSameB strandSame m.strands n.strands &&
    m.trace == n.trace && m.record == n.record && m.ended == n.ended &&
    m.endedByHost == n.endedByHost && m.shared == n.shared && m.hostDone == n.hostDone &&
    m.ends == n.ends && m.walks.map (·.1) == n.walks.map (·.1) && m.origins == n.origins &&
    m.members == n.members

def env0 : Env := ({} : Env).unordered

def specFor (c : SourceCodeK) (sym : SrcCode firstCaseStateSetting) : FactsSpec firstCaseStateSetting :=
  { src := c.source, sym, derives := firstCaseDerives, hist := fun _ => (), referent := referentBinding }

def pt (p : SourcePt) : String := s!"{p.fn} {p.pos} {p.phase}"

/-- What fails at key `e`. -/
def failure (F : FactsSpec firstCaseStateSetting) (c : SourceCodeK) (S : List FactsKey) (e : FactsKey) :
    List String :=
  let M := e.m
  (if envFree c M then [] else ["node"]) ++
    ((readyOf M).flatMap fun sf =>
      (readyCheck F e.records e.wits M sf.1 sf.2).map fun t => s!"ready {sf.1} at {pt sf.2.point}: {t}") ++
    ((strandSteps c env0 M).flatMap fun sx =>
      (if stepVisible M sx.2 sx.1 then [] else [s!"invisible step of {sx.1}"]) ++
      ((witsAfter F sx.2 e.wits (stepArrivals M sx.2)).2.map fun (s, t) => s!"edge of {s}: {t}") ++
      (if FactsKey.memIn machineSame S (edgeKey F e M sx.2) then [] else [s!"successor of {sx.1} missing"]))

def run (name : String) (c : SourceCodeK) (sym : SrcCode firstCaseStateSetting) : String :=
  let F := specFor c sym
  match factsClosure F c env0 id machineSame 2000 with
  | .outOfFuel => s!"{name}: out of fuel"
  | .closed S =>
    let ok := closedFacts F c env0 (envFree c) id machineSame S
    let fails := S.flatMap (failure F c S)
    let steps := S.foldl (fun n e => n + (strandSteps c env0 e.m).length) 0
    s!"{name}: keys={S.length} edges={steps} closed={ok} problems={fails.length} first={fails.take 2}"

#eval show IO Unit from do
  let lines := [
    run "first case" firstCaseCode firstCaseSym,
    run "guarded division" guardedDivisionCode (codeSym guardedDivisionCode),
    run "noLeave" firstCaseCode noLeave,
    run "guardInverted" firstCaseCode guardInverted,
    run "binderSwapped" firstCaseCode binderSwapped,
    run "noAtomic" firstCaseCode noAtomic,
    run "notConsumed" firstCaseCode notConsumed,
    run "boundAtStart" firstCaseCode boundAtStart]
  throw (IO.userError ("facts closure probe: " ++ " || ".intercalate lines))

end FactsClosureProbe
