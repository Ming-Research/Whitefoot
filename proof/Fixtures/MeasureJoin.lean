import Fixtures.MeasureArrival
import Whitefoot.DescribeProof.MeasuredEdges
import Whitefoot.StateProof.MeasuredHeader
import Whitefoot.StateProof.JoinMeasures

namespace MeasureJoin
open Kernel

-- The loop fills four slots. Only the first arm replaces slot zero.
private def source (base : Nat) : Option Source := do
  let lines := secondCaseLines.flatMap fun line =>
    if line.startsWith "  requires count" then [line, "  requires values^.len == 4_u64;"]
    else if line == "  return unit;" then
      ["  let mark = 4_u64;", "  if base == 3_u64 {", "    set mark = 9_u64;",
       "    set values^[0_u64] = mark;", "  }", line]
    else if line.startsWith "  fill(" then
      ["  fill(values: &values, count: 4_u64, base: " ++ toString base ++ "_u64);"]
    else if line.startsWith "  if sum" then
      ["  if sum == " ++ (if base == 3 then "24" else "22") ++ "_u64 {"]
    else [line]
  let .derived tree _ := judgeRecord .source (linesBytes lines) | none
  return readSource tree

private def sample (src : Source) (sym : SrcCode secondCaseStateSetting) (k : FactsCarry) :
    Option (Nat × Bool) := do
  let (s, f) ← (readyOf k.prev).find? fun sf => sf.2.point.fn == "fill" && sf.2.point.pos == [3]
  let j ← sym.joinOf f.point
  let st ← stateAt sym secondCaseDerives (SPt.of f.point)
  let a := arrivalRead secondCaseStateSetting ValidityDigest.ofTrace referentBinding (some k.records) s f k.prev
  let v := witnessValuation src a f.act f.point (← k.wits.lookup f.act)
  let i ← a.took j
  guard (v.took j == some i)
  let ver ← st.rootVer (referentName "values")
  let .owned arr ← contentIn (evalAll secondCaseStateSetting v st) ver | none
  let target ← a.place (referentName "values")
  let .owned now ← a.store.get? target | none
  guard (arr == now && lengthOf? (.owned (arrayTy (.int 64 false) 4)) arr == some 4)
  let mark ← st.rootVer (binderName "mark" [1])
  let read ← st.valueOf mark
  let .owned value ← contentIn (evalAll secondCaseStateSetting v st) read | none
  guard (arr.at? [Layout.slots, 0] == some value)
  let common := st.facts.filter fun g => g.id == "entry requirement 1" && g.plain
  guard (plainMeasures common == [("v entry values^", "len")])
  let bounds := st.facts.filter fun g => g.id.startsWith (j ++ " bound ") && g.plain
  guard (bounds.any fun g => match g.stated with
    | .rel (.cmp .le lhs (.lit _ _ 9)) => lhs.names.contains read
    | _ => false)
  guard (st.has "[2, 0, 0].0 value" && st.facts.any fun g =>
    g.id == "[2, 0, 0].0 value:type0" && g.cond.any fun c => c.join == j && c.input == 1)
  guard (value == u64V 9 || value == u64V 4)
  return (i, value == u64V 9)

private def probe (base : Nat) : Option (List (Nat × Bool)) := do
  let src ← source base
  let code : SourceCodeK := { source := src, params := secondCaseParams }
  let sym := secondCaseSymOf src
  let m :: rest := FirstCaseProbe.picked code {} 100 (Machine.start code) | none
  let start := factsStart { SecondCaseWalk.spec sym with src := src } m
  let (last, samples) := rest.foldl (fun (k, xs) next =>
    let after := SecondCaseWalk.advanceWith code sym k next
    (after, xs ++ (sample src sym after).toList)) (start, [])
  guard (last.problems.isEmpty && last.prev.ended == some (.owned (exitStatusValue 0)))
  return samples

#guard probe 3 == some [(1, true)]
#guard probe 4 == some [(0, false)]

open StateProof.Parts in
example {σ : StateSetting} {fork st : State σ} {remaining : List (Nat × State σ)}
    {ver : JoinedVer σ} {placed : State σ × List (PartKey × String)} {i : Nat}
    {b : PartForm × Int} (hb : b ∈ verBounds σ fork remaining ver placed)
    (hi : (i, st) ∈ remaining) (plain : b.1.route = none) :
    ∃ d, partSup σ st (partEnds placed.1 st ver.2.1 ver.2.2 i placed.2) b.1 = some d ∧ d ≤ b.2 :=
  selectedPartSup hb hi (by simp [partInput, plain])

#print axioms StateProof.MeasuredPoint.entry
#print axioms StateProof.MeasuredPoint.joinEdge
#print axioms StateProof.MeasuredPoint.returned
#print axioms StateProof.LoopInput.withValues
#print axioms StateProof.MeasuredHeader.next

end MeasureJoin
