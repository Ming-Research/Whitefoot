import Fixtures.DerivedObligations
import Fixtures.SecondCase
import Whitefoot.DescribeProof.TransfersFormed
import Whitefoot.StateProof.Identities
import Whitefoot.StateProof.Measures

/-! # The value measured at entry and after a write through the reference -/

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
  -- The machine points after the symbolic entry and header transfers.
  guard (p.pos == [0] && (p.phase == 0 || p.phase == 2))
  let st ← stateAt sym secondCaseDerives p
  let [(name, "len")] := demanded st | none
  guard (name == "v entry values^")
  let a := arrivalRead secondCaseStateSetting ValidityDigest.ofTrace referentBinding (some k.records) s f k.prev
  let v := witnessValuation src a f.act f.point (← k.wits.lookup f.act)
  let n ← st.node? name
  let .owned old ← contentIn (evalAll secondCaseStateSetting v st) name | none
  let target ← a.place (referentName "values")
  let .owned initial ← a.entry.get? target | none
  let .owned now ← a.store.get? target | none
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
    (after, (sample src sym after).toList ++ xs)) (start, ([] : List Sample))
  guard (last.problems.isEmpty && last.prev.ended == some (.owned (exitStatusValue 0)))
  return samples.reverse

#guard match probe with
  | some [entry, head, back, _, _, _] =>
    entry.act == head.act && head.act == back.act && entry.name == head.name && head.name == back.name &&
    entry.first == u64V 0 && head.first == u64V 0 && back.first == u64V 3
  | _ => false

-- The identity argument takes exactly the formation supplied here.
example (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (q : SPt) (a : ArrivalAt (R.setting src)) (ins : SValuation → Prop) :
    (∀ p e acts h st b prior, SymCode.into (R.symbolic src) p = .header e acts h →
      R.stateAt src e = some st → SymRun (R.setting src) (R.symbolic src) (R.derives src) p b prior →
        ∃ u, prior u ∧ CoversUnder (R.setting src) (header _ (R.derives src) (st.applyAll acts) h) b u) →
    SymRun (R.setting src) (R.symbolic src) (R.derives src) q a ins →
    (∃ sig, SymCode.into (R.symbolic src) q = .entry sig) ∨
      ∀ w, ins w → ∃ p b prior s v, SymRun (R.setting src) (R.symbolic src) (R.derives src) p b prior ∧
        prior v ∧ ComesFrom (R.setting src) (R.symbolic src) (R.derives src) q p s ∧ KeepsInputs s v w := by
  intro covered run
  rcases StateProof.Identities.headIdentitiesKept _ _ _ q a ins laws
    (DescribeProof.acceptedTransfersFormed R src accepts reads laws) covered run with entry | kept
  · exact .inl entry
  right
  intro w hw
  obtain ⟨p, b, prior, s, v, reached, old, from_, same, _⟩ := kept w hw
  exact ⟨p, b, prior, s, v, reached, old, from_, same⟩

example (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) :
    TransfersFormed (R.setting src) (R.symbolic src) (R.derives src) :=
  DescribeProof.acceptedTransfersFormed R src accepts reads laws

theorem secondCaseMeasureSources : StateProof.Extend.MeasureSources secondCaseStateSetting := by
  intro ty m x k src _ r hr y u read
  change r ∈ (match arrayOf? ty with
    | some (_, n) => if m == "len" then [Rel.cmp .eq (.name k) (.lit 64 false n)] else []
    | none => []) at hr
  split at hr
  · split at hr
    · obtain rfl := List.mem_singleton.1 hr
      cases read
    · cases hr
  · cases hr

open DerivedObligations.Capacity in
theorem capacitySources : StateProof.Extend.MeasureSources capSetting := by
  intro ty m x k src h r hr y u read
  change r ∈ (if m == "len" then [Rel.cmp .le (.name k) (.measure src "cap")] else []) at hr
  split at hr
  · obtain rfl := List.mem_singleton.1 hr
    rcases h with rfl | ⟨b, s, z, rfl⟩
    · change (y, u) ∈ [(x, "cap")] at read
      exact congrArg Prod.fst (List.mem_singleton.1 read)
    · cases read
  · cases hr

open DerivedObligations.Capacity in
#guard (plainMeasures st.facts).any fun (y, m) =>
  m == "len" && (st.measureValue? y m).isNone && (st.readMeasures.measureValue? y m).isSome &&
    (st.readMeasures.measureValue? y "cap").isSome &&
    st.readMeasures.readMeasures.nodes.length == st.readMeasures.nodes.length

#guard (({} : State secondCaseStateSetting).readMeasures.nodes.isEmpty)

example {st : State secondCaseStateSetting} {v : SValuation} (laws : StateLaws secondCaseStateSetting)
    (wf : st.WellFormed = true) (raw : StateProof.Extend.MeasuresTyped secondCaseStateSetting st v) :
    StateProof.Extend.MeasuresTyped secondCaseStateSetting st.readMeasures v :=
  StateProof.measuresTypedForward laws secondCaseMeasureSources wf raw

#print axioms DescribeProof.acceptedTransfersFormed
#print axioms StateProof.measuresTypedForward
#print axioms StateProof.measuresCoverOfRaw

end MeasureArrival
