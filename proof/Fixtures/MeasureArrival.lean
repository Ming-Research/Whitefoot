import Fixtures.SecondCase
import Whitefoot.DescribeProof.SiteOnward
import Whitefoot.StateProof.Identities
import Whitefoot.StateProof.Measures

namespace MeasureArrival
open Kernel

private def program (extra : Bool) : Option Source := do
  let lines := secondCaseLines.flatMap fun line =>
    if extra && line.startsWith "  requires count" then [line, "  requires values^.len == 4_u64;"] else [line]
  let .derived tree _ := judgeRecord .source (linesBytes lines) | none
  return readSource tree

private def demanded (st : State secondCaseStateSetting) : List (String × String) :=
  plainMeasures (st.facts.filter fun f => f.id == "entry requirement 1")

private def atEntry (extra : Bool) : Option (List (String × String)) := do
  let src ← program extra
  let sym := secondCaseSymOf src
  let (p, _) ← sym.table.find? fun (p, edge) =>
    p.fn == "fill" && match edge with
    | .entry _ => true
    | _ => false
  return demanded (← stateAt sym secondCaseDerives p)

#guard (atEntry false).any (·.any (·.2 == "len"))
#guard (atEntry true).any (·.any (·.2 == "len"))

example (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) :
    TransfersFormed (R.setting src) (R.symbolic src) (R.derives src) :=
  DescribeProof.acceptedTransfersFormed R src accepts reads laws

example {st : State secondCaseStateSetting} {v : SValuation} (laws : StateLaws secondCaseStateSetting)
    (wf : st.WellFormed = true) (raw : StateProof.Extend.MeasuresTyped secondCaseStateSetting st v) :
    StateProof.Extend.MeasuresTyped secondCaseStateSetting st.readMeasures v :=
  StateProof.measuresTypedForward laws secondCaseMeasureSources wf raw

end MeasureArrival
