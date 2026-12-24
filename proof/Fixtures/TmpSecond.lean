import Whitefoot.SecondCaseStatements
import Whitefoot.FactsStep
import Whitefoot.OpenOrders
import Whitefoot.WalkSafe
import Whitefoot.RaceByEvents
import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# The second whole program's execution (part L14)

The walk checks each machine and accumulates the problems of every ready
frame. A leaf has status 0, only root-strand events and no problems.
Race freedom follows for prefixes because steps append to the trace.
For coverage, follow each execution from the start, keeping the walk's
arrival records equal to the execution's at the same index.
-/

namespace Kernel
namespace SecondCaseWalk

/-- The execution supplies no external history to the symbolic states. -/
def spec (c : SrcCode secondCaseStateSetting) : FactsSpec secondCaseStateSetting :=
  { src := secondCaseSource, sym := c, derives := secondCaseDerives,
    hist := fun _ => (), referent := referentBinding }

/-- A call result is a value of its own even when the caller discards
it. Read it from the returning row before advancing the caller's witness
over the continuation [CALL-6]. -/
private def returnedWitness (c : SrcCode secondCaseStateSetting) (k : FactsCarry) (sa : StepArrival SourcePt) :
    Option (ActId × Wit) := do
  let .back := sa.how | none
  let act := sa.frame.act
  let w ← k.wits.lookup act
  let [edge] := c.arrive w.last sa.frame.point | none
  let name ← edge.result
  let f ← sa.stepped
  let st ← k.prev.strand? sa.strand
  let .ok _ _ (.ret [v]) := execRow st.reach (Code.rowAt secondCaseCode f.point f.act) k.prev.store [] | none
  return (act, { w with own := (name, .owned v) :: w.own.filter (·.1 != name) })

/-- Advance the witnesses and records together. The fixture also runs
this step on a symbolic code with a false entry fact. -/
def advance (c : SrcCode secondCaseStateSetting) (k : FactsCarry) (next : Machine SourcePt) : FactsCarry :=
  let arrivals := stepArrivals k.prev next
  let results := arrivals.filterMap (returnedWitness c k)
  let wits := results ++ k.wits.filter (fun w => (results.lookup w.1).isNone)
  factsFrom (spec c) k.records wits k.problems arrivals next

private def finish (k : FactsCarry) (m : Machine SourcePt) : Bool :=
  k.problems.isEmpty && decide (m.ended = some (.owned (exitStatusValue 0))) &&
    m.trace.toList.all (fun e => e.strand == [])

private def start := factsStart (spec secondCaseSym) (Machine.start secondCaseCode)

partial def go (d : Nat) (k : FactsCarry) (m : Machine SourcePt) : IO Unit := do
  for x in k.problems do
    IO.println s!"PROBLEM second at {d}: {reprStr x.point} {x.arrived} {x.text}"
  let ms := nextMachines secondCaseCode ({} : Env).unordered m
  unless checked secondCaseCode m do IO.println s!"UNCHECKED second at {d}"
  if ms.isEmpty then
    IO.println s!"COUNT second depth {d} finish={finish k m} ended={decide (m.ended = some (.owned (exitStatusValue 0)))} stops={(stopsOf secondCaseCode ({} : Env) m).length}"
  else for m' in ms do go (d + 1) { advance secondCaseSym { k with problems := [] } m' with prev := m' } m'
#eval go 0 start (Machine.start secondCaseCode)
end SecondCaseWalk
end Kernel
