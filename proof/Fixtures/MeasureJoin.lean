import Fixtures.MeasureArrival
import Whitefoot.DescribeProof.MeasuredTrace
import Whitefoot.SiteStates
import Whitefoot.StateProof.MeasuredHeader
import Whitefoot.StateProof.JoinMeasures

namespace MeasureJoin
open Kernel

-- The loop fills four slots. Only the first arm replaces slot zero.
-- With `kept`, main measures its array after the call returns.
private def source (base : Nat) (kept : Bool := false) : Option Source := do
  let lines := secondCaseLines.flatMap fun line =>
    if line.startsWith "  requires count" then [line, "  requires values^.len == 4_u64;"]
    else if line == "  return unit;" then
      ["  let mark = 4_u64;", "  if base == 3_u64 {", "    set mark = 9_u64;",
       "    set values^[0_u64] = mark;", "  }", line]
    else if line.startsWith "  fill(" then
      ["  fill(values: &values, count: 4_u64, base: " ++ toString base ++ "_u64);"] ++
        (if kept then ["  invariant kept: values.len == 4_u64;"] else [])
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

-- Slot zero of the current version, and of the value a plain fact measures.
private structure Seen where
  place : String
  now : Owned
  measured : Owned
deriving BEq

private def slotZero (value : Option Held) : Option Owned := do
  let .owned arr ← value | none
  let ty := MT.owned (arrayTy (.int 64 false) 4)
  guard (secondCaseTyped arr ty && lengthOf? ty arr == some 4)
  arr.at? [Layout.slots, 0]

-- What the arrival of the step from `before` finds. A machine whose step
-- arrives nowhere gives nothing.
private def seen (src : Source) (sym : SrcCode secondCaseStateSetting) (before : Machine SourcePt)
    (k : FactsCarry) : Option Seen := do
  let [arrival] := stepArrivals before k.prev | none
  let (s, f) := (arrival.strand, arrival.frame)
  let (place, root) ← match f.point.fn, f.point.pos, f.point.phase with
    | "fill", [0], 0 => some ("entry", referentName "values")
    | "fill", [0], 2 => some ("header", referentName "values")
    | "fill", [3], _ => (sym.joinOf f.point).map fun _ => ("join", referentName "values")
    | "main", [3], 0 => some ("return", binderName "values" [0])
    | _, _, _ => none
  let st ← stateAt sym secondCaseDerives (SPt.of f.point)
  let a := arrivalRead secondCaseStateSetting ValidityDigest.ofTrace referentBinding (some k.records) s f k.prev
  let memo := evalAll secondCaseStateSetting (witnessValuation src a f.act f.point (← k.wits.lookup f.act)) st
  let value := contentIn memo (← st.rootVer root)
  guard (sameHeld value (a.store.get? (← a.place root)))
  let facts := st.facts.filter fun g => g.id == "entry requirement 1" || g.source == .invariant
  let [(name, "len")] := (plainMeasures facts).eraseDups | none
  return ⟨place, ← slotZero value, ← slotZero (contentIn memo name)⟩

private def composed (base : Nat) (kept : Bool) : Option (List Seen) := do
  let src ← source base kept
  let code : SourceCodeK := { source := src, params := secondCaseParams }
  let sym := srcCode secondCaseParams
    { secondCaseStateParams src with localInvariant := localRead secondCaseParams src } src
  let m :: rest := FirstCaseProbe.picked code {} 100 (Machine.start code) | none
  let start := factsStart { SecondCaseWalk.spec sym with src := src } m
  let (last, found) := rest.foldl (fun (k, xs) next =>
    let after := SecondCaseWalk.advanceWith code sym k next
    (after, xs ++ (seen src sym k.prev after).toList)) (start, [])
  guard (last.problems.isEmpty && last.prev.ended == some (.owned (exitStatusValue 0)))
  return found

-- In `fill` the measured array stays the one at entry while the loop and the
-- taken arm change slot zero. After the return, main measures the new version.
-- Every length read is four, so the length alone tells none of them apart.
private def path (written atJoin : Nat) : List Seen :=
  [⟨"entry", u64V 0, u64V 0⟩, ⟨"header", u64V 0, u64V 0⟩] ++
    List.replicate 4 ⟨"header", u64V written, u64V 0⟩ ++ [⟨"join", u64V atJoin, u64V 0⟩]

private def visited (base : Nat) (kept : Bool) : Option (List (String × List Nat × Nat × Bool × Bool)) := do
  let src ← source base kept
  let code : SourceCodeK := { source := src, params := secondCaseParams }
  let sym := srcCode secondCaseParams
    { secondCaseStateParams src with localInvariant := localRead secondCaseParams src } src
  let ms := FirstCaseProbe.picked code {} 100 (Machine.start code)
  return (ms.zip (ms.drop 1)).flatMap fun (m, m') => (stepArrivals m m').map fun a =>
    (a.frame.point.fn, a.frame.point.pos, a.frame.point.phase, (sym.joinOf a.frame.point).isSome,
      (stateAt sym secondCaseDerives (SPt.of a.frame.point)).isSome)
private def shown (x : Option (List Seen)) : Option (List (String × List Nat × List Nat)) :=
  let digits := fun (o : Owned) => (List.range 12).filter fun n => o == u64V n
  x.map (·.map fun y => (y.place, digits y.now, digits y.measured))
#eval visited 3 true
#eval shown (composed 3 true)
#eval shown (composed 4 true)
#eval shown (composed 3 false)
#guard composed 3 true == some (path 3 9 ++ [⟨"return", u64V 9, u64V 9⟩])
#guard composed 4 true == some (path 4 4 ++ [⟨"return", u64V 4, u64V 4⟩])
-- Without the clause nothing measures main's array.
#guard composed 3 false == some (path 3 9)

open StateProof StateProof.Extend in
-- Only facts of edges already taken are supplied for the trace up to the cut.
example {R : Reader} {src : SourceProgram} {x : MeasureHistory R src} {row : List RowEntry} {p : SPt}
    {a : ArrivalAt (R.setting src)} {prior : SValuation → Prop} (steps : MeasureSteps x row)
    (rules : MeasureRules R src) (sound : DerivesSound (R.setting src) (R.derives src))
    (trace : R.Traced src x.strand x.act x.turns p a prior) :
    NoneTaken (x.ms x.n) ∧ ∃ st v, stateAt (R.symbolic src) (R.derives src) p = some st ∧ prior v ∧
      CoversUnder (R.setting src) st a v ∧ MeasuresTyped (R.setting src) st v := by
  obtain ⟨_, _, run⟩ := steps.measured rules sound trace
  exact ⟨x.noneTaken, run.point.covered⟩

open StateProof.Parts in
example {σ : StateSetting} {fork st : State σ} {remaining : List (Nat × State σ)}
    {ver : JoinedVer σ} {placed : State σ × List (PartKey × String)} {i : Nat}
    {b : PartForm × Int} (hb : b ∈ verBounds σ fork remaining ver placed)
    (hi : (i, st) ∈ remaining) (plain : b.1.route = none) :
    ∃ d, partSup σ st (partEnds placed.1 st ver.2.1 ver.2.2 i placed.2) b.1 = some d ∧ d ≤ b.2 :=
  selectedPartSup hb hi (by simp [partInput, plain])

#print axioms StateProof.MeasureSteps.measured
#print axioms StateProof.MeasuredPoint.entry
#print axioms StateProof.MeasuredPoint.joinEdge
#print axioms StateProof.MeasuredPoint.returned
#print axioms StateProof.LoopInput.withValues
#print axioms StateProof.MeasuredHeader.next

end MeasureJoin
