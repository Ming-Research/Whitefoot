import Fixtures.Lowering
import Whitefoot.SecondCaseWalk
import Whitefoot.SiteStates

/-! A local invariant first measures the value of an earlier binding [STATE-2, STATE-3].
The control changes only what the invariant reads. -/

namespace FirstPlainMeasure
open Kernel

private abbrev S := State secondCaseStateSetting

private def program (measure : Bool) : Option Source := do
  let lhs := if measure then "values.len" else "count"
  let lines := secondCaseLines.take 2 ++ [
    "fn main() -> status: ExitStatus pure {",
    "  let values = array_filled::<u64, 4>(value: 7_u64);",
    "  let count = 4_u64;",
    "  invariant four: " ++ lhs ++ " == 4_u64;",
    "  return exit_status(code: 0_u8);",
    "}"]
  let .derived tree _ := judgeRecord .source (linesBytes lines) | none
  return readSource tree

private def atPoint (spec : FactsSpec secondCaseStateSetting) (k : FactsCarry) (pos : SPos) :
    Option (ActId × S × SValuation) := do
  guard k.problems.isEmpty
  let [s] := k.prev.strands | none
  let [f] := s.frames | none
  guard (f.point == ({ fn := "main", pos } : SourcePt))
  let w ← k.wits.lookup f.act
  guard (w.last == f.point)
  let a := arrivalRead secondCaseStateSetting spec.hist spec.referent (some k.records) s.id f k.prev
  let st ← stateAt spec.sym spec.derives (SPt.of f.point)
  return (f.act, st, witnessValuation spec.src a f.act f.point w)

private def holdsArray (k : FactsCarry) (act : ActId) (st : S) (v : SValuation) (name : String) : Bool :=
  let expected := Held.owned (OwnFixture.storage 4 4 0 (List.replicate 4 (some (u64V 7))))
  let actual := k.prev.store.get? (Place.binding act (binderName "values" [0]))
  let value := contentIn (evalAll secondCaseStateSetting v st) name
  sameHeld actual (some expected) && sameHeld value actual &&
    match value, st.tyOf name with
    | some (.owned c), some ty => secondCaseTyped c ty
    | _, _ => false

private def probe (measure : Bool) : Option Bool := do
  let src ← program measure
  let code : SourceCodeK := { source := src, params := secondCaseParams }
  let params := { secondCaseStateParams src with localInvariant := localRead secondCaseParams src }
  let sym := srcCode secondCaseParams params src
  let spec := { SecondCaseWalk.spec sym with src }
  let start := factsStart spec (Machine.start code)
  let (act, entry, _) ← atPoint spec start [0]
  let first := factsStep spec start (← pick code {} start.prev)
  let (a, st, v) ← atPoint spec first [1]
  let root ← st.names.lookup "values"
  let ver ← st.rootVer root
  let someNode ← st.node? ver
  let .ver (.value name) := someNode.kind | none
  let pair := (name, "len")
  guard (a == act && st.isVal name && st.canon name == name && holdsArray first a st v name)
  guard (!(plainMeasures entry.facts).contains pair && !(plainMeasures st.facts).contains pair)
  let last := factsStep spec first (← pick code {} first.prev)
  let (b, done, w) ← atPoint spec last [3]
  guard (b == act && holdsArray last b done w name)
  let [edge] := sym.arrive { fn := "main", pos := [1] } { fn := "main", pos := [3] } | none
  let [site] := edge.reads | none
  let input := (← stateAt sym spec.derives site.input.1).applyAll site.input.2
  guard (!(plainMeasures input.facts).contains pair && holdsArray last b input w name)
  let (_, rule) ← sym.table.find? fun (_, rule) => match rule with
    | .invariant .. => true
    | _ => false
  let raw ← transferRule secondCaseStateSetting spec.derives (stateAt sym spec.derives) rule
  let [fact] := raw.facts.filter (·.source == .invariant) | none
  guard (fact.plain && holdsArray last b raw w name)
  let found := (plainMeasures [fact]).contains pair
  guard ((plainMeasures done.facts).contains pair == found)
  return found

#guard probe false == some false
#guard probe true == some true

end FirstPlainMeasure
