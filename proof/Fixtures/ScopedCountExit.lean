import Fixtures.SelectedReferences
import Whitefoot.StateJudgments

/-! # Derive the original prefix owed by a later range endpoint [REL-4, REL-6] -/

namespace ScopedCountExit

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

private def sourceText := program
  ("fn check_count(r: &[u64]) -> made: u64 pure contract {\n" ++
   "  ensures forall ordered(i in 0_u64..1_u64, j in i..r^.len): i <= j;\n" ++
   "} {\n  return 4_u64;\n}\n\n")
  ["  let a = array_filled::<u64, 3>(value: 1_u64);",
   "  let got = check_count(r: &a[0_u64..2_u64]);", "  let again = got;"]

private structure Result where
  ordinaryPrefix : Bool
  pairedPrefixMapped : Bool
  scopedPrefix : Bool
  upperBound : Bool
  clause : Bool
  exitAccepted : Bool
  deriving Repr

private def originalExit : Except String Result := do
  let some tree := treeOf sourceText | throw "source did not parse"
  let σ := tracedOf (typeDeclsOf tree)
  let src := readSource tree
  let sp := tracedParams tree
  let sym : SrcCode σ := Kernel.srcCode DeclaredPlaces.params sp src
  let derive : State σ → Obligation → Bool := ObligationProblem.derives
  let some sig := (src.fn? "check_count").bind sp.entry | throw "no entry signature"
  let [x] := sym.exits.filter (·.point.fn == "check_count") | throw "expected one exit"
  let some st := stateAt sym derive x.point | throw "no state at the exit"
  unless st.readsVal x.value do throw "unread return value"
  let view := exitState sig st (st.canon x.value)
  let owed := owedAtExit sig.contract x.info false (fun _ => none)
  let [pre, upper, goal] := owed
    | throw "expected two endpoint obligations and one clause"
  let .scopedDefined .postcondition 0 [b] (.deref (.name "r")) := pre
    | throw "missing scoped dereference"
  let .scopedDefined .postcondition 0 [b'] (.measure (.deref (.name "r")) "len") := upper
    | throw "missing scoped upper bound"
  let .holds .postcondition 0 (.range _) _ := goal | throw "missing range goal"
  unless b.var == "i" && b'.var == "i" do throw "wrong preceding binder"
  let t := Term.deref (.name "r")
  let paired := Stated.range { name := "", binders := [b], guards := [], concl := [.paired t t] }
  let us := paired.readUses
  let some occurrence := (ExitOccurrence.ofList owed).head? | throw "missing prefix occurrence"
  let s := view pre
  let (_, m) := s.valuesFor (us.map (·.root)) (ObligationProblem.entryVersion s) (some us)
  unless (m.length "r").isSome && (m.deref "r").isSome do throw "no range mapping"
  unless ObligationProblem.rangeReferent s t do throw "unresolved range prefix"
  let missing := { s with names := [] }
  if ObligationProblem.rangeReferent missing t || occurrence.countDomain sig derive missing then
    throw "missing range mapping justified the prefix"
  let checked := fun (os : List Obligation) =>
    (ExitOccurrence.ofList os).head?.any (ExitOccurrence.derived sig derive view)
  let otherClause := Obligation.scopedDefined .postcondition 1 [b] (.measure t "len")
  let otherScope := Obligation.scopedDefined .postcondition 0 [{ b with var := "k" }] (.measure t "len")
  let otherVersion := Obligation.scopedDefined .postcondition 0 [b]
    (.measure (.deref (.entry (.name "r"))) "len")
  let element := Obligation.scopedDefined .postcondition 0 [b] (.index t (.lit 64 false 0))
  if checked [pre] || checked [pre, otherClause] || checked [pre, otherScope] ||
      checked [pre, otherVersion] || checked [pre, element] then
    throw "unrelated occurrence justified the range prefix"
  let scopedPair := fun (prior : Binder) =>
    [Obligation.scopedDefined .postcondition 0 [prior] t,
     Obligation.scopedDefined .postcondition 0 [prior] (.measure t "len")]
  if checked (scopedPair { b with var := "r" }) ||
      checked (scopedPair { b with hi := .name "unbound" }) then
    throw "a shadowed parameter or undefined earlier endpoint justified the prefix"
  if occurrence.derived { sig with ranges := [] } derive view then
    throw "a formal without a range declaration justified the prefix"
  return {
    ordinaryPrefix := derive s (.defined .postcondition 0 t)
    pairedPrefixMapped := (paired.checkedValues σ m []).isSome
    scopedPrefix := occurrence.derived sig derive view
    upperBound := derive (view upper) upper
    clause := derive (view goal) goal
    exitAccepted := !(exitRejections sp src sym derive).any (·.point.fn == "check_count") }

#eval expectRun "original scoped range prefix at exit" (fun (r : Result) =>
  r.ordinaryPrefix && !r.pairedPrefixMapped && r.scopedPrefix && r.upperBound &&
    r.clause && r.exitAccepted) originalExit

end ScopedCountExit
