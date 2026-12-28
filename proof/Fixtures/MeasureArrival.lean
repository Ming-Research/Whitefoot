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

#guard atEntry false == some []
#guard (atEntry true).any (·.any (·.2 == "len"))

private abbrev arrayType := MT.owned (arrayTy (.int 64 false) 4)

-- The length observation succeeds even on flat storage with no slots.
private def flat := Owned.agg false 0 (Parts.ofList (List.replicate 4 (some (u64V 0))))
#guard lengthOf? arrayType flat == some 4 && !secondCaseTyped flat arrayType

private structure Sample where
  act : ActId
  name : String
  first : Owned


private def sample (src : Source) (sym : SrcCode secondCaseStateSetting) (k : FactsCarry) :
    Option Sample := do
  let (s, f) ← (readyOf k.prev).find? fun sf => sf.2.point.fn == "fill"
  let p := SPt.of f.point
  dbg_trace "point {repr p}"
  match SymCode.into sym p with
  | .entry _ | .header .. => pure ()
  | _ => none
  let st ← stateAt sym secondCaseDerives p
  dbg_trace "reads {repr (demanded st)}"
  let [(name, "len")] := demanded st | none
  let a := arrivalRead secondCaseStateSetting ValidityDigest.ofTrace referentBinding (some k.records) s f k.prev
  let v := witnessValuation src a f.act f.point (← k.wits.lookup f.act)
  let n ← st.node? name
  dbg_trace "node {name}"
  let .owned old ← contentIn (evalAll secondCaseStateSetting v st) name | none
  dbg_trace "old typed {secondCaseTyped old n.ty}"
  let target ← a.place (referentName "values")
  let .owned initial ← a.entry.get? target | none
  let .owned now ← a.store.get? target | none
  dbg_trace "sameTy {MT.same n.ty arrayType} same {old == initial} typed {secondCaseTyped now arrayType} first {old.at? [Layout.slots, 0] == some (u64V 0)}"
  guard (MT.same n.ty arrayType && secondCaseTyped old n.ty && secondCaseTyped now arrayType &&
    old == initial && lengthOf? n.ty old == some 4 && lengthOf? arrayType now == some 4 &&
    old.at? [Layout.slots, 0] == some (u64V 0))
  return ⟨f.act, name, ← now.at? [Layout.slots, 0]⟩

private def probe : Option (List Sample) := do
  let src ← program true
  let code : SourceCodeK := { source := src, params := secondCaseParams }
  let sym := secondCaseSymOf src
  let m :: rest := FirstCaseProbe.picked code {} SecondCaseWalk.secondCaseWalkSteps (Machine.start code) | none
  let start := factsStart { SecondCaseWalk.spec sym with src := src } m
  let (last, samples) := rest.foldl (fun (k, xs) next =>
    let after := SecondCaseWalk.advanceWith code sym k next
    (after, xs ++ (sample src sym after).toList)) (start, ([] : List Sample))
  guard (last.problems.isEmpty && last.prev.ended == some (.owned (exitStatusValue 0)))
  return samples

#eval repr (probe.map fun xs => xs.map fun x => (x.act, x.name))
#guard match probe with
  | some (entry :: head :: back :: _) =>
    entry.act == head.act && head.act == back.act && entry.name == head.name && head.name == back.name &&
    entry.first == u64V 0 && head.first == u64V 0 && back.first == u64V 3
  | _ => false

example (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) :
    TransfersFormed (R.setting src) (R.symbolic src) (R.derives src) :=
  DescribeProof.acceptedTransfersFormed R src accepts reads laws

example {st : State secondCaseStateSetting} {v : SValuation} (laws : StateLaws secondCaseStateSetting)
    (wf : st.WellFormed = true) (raw : StateProof.Extend.MeasuresTyped secondCaseStateSetting st v) :
    StateProof.Extend.MeasuresTyped secondCaseStateSetting st.readMeasures v :=
  StateProof.measuresTypedForward laws secondCaseMeasureSources wf raw

end MeasureArrival
