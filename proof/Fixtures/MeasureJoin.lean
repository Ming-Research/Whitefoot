import Fixtures.MeasureArrival
import Whitefoot.StateProof.JoinParts

namespace MeasureJoin
open Kernel

-- The loop fills four slots. Only the first arm replaces slot zero.
private def source (base : Nat) : Option Source := do
  let lines := secondCaseLines.flatMap fun line =>
    if line.startsWith "  requires count" then [line, "  requires values^.len == 4_u64;"]
    else if line == "  return unit;" then
      ["  if base == 3_u64 {", "    set values^[0_u64] = 9_u64;", "  }", line]
    else if line.startsWith "  fill(" then
      ["  fill(values: &values, count: 4_u64, base: " ++ toString base ++ "_u64);"]
    else if line.startsWith "  if sum" then
      ["  if sum == " ++ (if base == 3 then "24" else "22") ++ "_u64 {"]
    else [line]
  let .derived tree _ := judgeRecord .source (linesBytes lines) | none
  return readSource tree

private def sample (src : Source) (sym : SrcCode secondCaseStateSetting) (k : FactsCarry) :
    Option (Nat × Bool × List String × List (String × Bool)) := do
  let (s, f) ← (readyOf k.prev).find? fun sf => sf.2.point.fn == "fill" && sf.2.point.pos == [2]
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
  return (i, arr.at? [Layout.slots, 0] == some (u64V 9), st.nodes.map (·.name), st.facts.map fun g => (g.id, g.plain))

private def probe (base : Nat) : Option (Nat × Bool × List (Nat × Bool × List String × List (String × Bool))) := do
  let src ← source base
  let code : SourceCodeK := { source := src, params := secondCaseParams }
  let sym := secondCaseSymOf src
  let m :: rest := FirstCaseProbe.picked code {} 100 (Machine.start code) | none
  let start := factsStart { SecondCaseWalk.spec sym with src := src } m
  let (last, samples) := rest.foldl (fun (k, xs) next =>
    let after := SecondCaseWalk.advanceWith code sym k next
    (after, xs ++ (sample src sym after).toList)) (start, [])
  return (last.problems.length, last.prev.ended == some (.owned (exitStatusValue 0)), samples)

#eval probe 3
#eval probe 4

#guard match probe 3, probe 4 with
  | some (0, true, [(i, true, _, _)]), some (0, true, [(k, false, _, _)]) => i != k
  | _, _ => false

open StateProof.Parts in
example {σ : StateSetting} {fork st : State σ} {remaining : List (Nat × State σ)}
    {ver : JoinedVer σ} {placed : State σ × List (PartKey × String)} {i : Nat}
    {b : PartForm × Int} (hb : b ∈ verBounds σ fork remaining ver placed)
    (hi : (i, st) ∈ remaining) (plain : b.1.route = none) :
    ∃ d, partSup σ st (partEnds placed.1 st ver.2.1 ver.2.2 i placed.2) b.1 = some d ∧ d ≤ b.2 :=
  selectedPartSup hb hi (by simp [partInput, plain])

end MeasureJoin
