import Fixtures.EdgesTaken
import Fixtures.StoreWays
import Fixtures.SelectedReferences
import Fixtures.StateJudgments

/-!
# Where the acts of an edge are led below a parameter's referent

`ledAlike` (`Whitefoot/RowActsStatements.lean`) says that the version of a parameter's
referent leads the acts still to come where the store leads them. It is decided here
before each act at the indicated statements, including after a nested call and
after an atomic statement. The acts of `StoreWays.lean`, which are of no
program, fail it.
-/

namespace LedAlike

open Kernel Fixture DeclaredPlaces EdgesTaken

/-! ## Edges below a parameter -/

section Edges

variable {σ : StateSetting} [DecidableEq σ.Ty]

/-- How many of the acts go below a parameter's referent to a place the store has, by at
least one step, which the parameter's capture leads to. -/
def below (st : State σ) (v : SValuation) (a : ArrivalAt σ) (acts : List (Act σ)) : Nat :=
  (acts.filter fun act => match act.place? with
    | some ⟨.root r, path⟩ => !path.isEmpty && (formalPlace σ st v a r path).any a.store.placeExists
    | _ => false).length

/-- For the step a strand makes from the machine of `k` along an edge: before each act
of the edge, how many acts to come go below a referent there, and whether all are led
alike. -/
def along {C : Type} [Code C SourcePt] (code : C) (prm : RowParams) (sp : SourceStateParams σ) (F : FactsSpec σ)
    (s : StrandId) (k : FactsCarry) (later : List FactsCarry) : Option (List (Nat × Bool)) := do
  let (_, f, a, v) ← readyAt F s k
  let m1 ← stepBy code {} k.prev s
  let g ← (← m1.strand? s).goesOn
  let next ← later.findSome? fun k' => (readyAt F s k').bind fun (st, h, _, w) =>
    if h.act == f.act && (st.mode matches .run) then some w else none
  let fn ← F.src.fn? f.point.fn
  let e ← (symEdgesOf prm sp F.src fn f.point).find? fun e => e.dst == g.point && e.call.isNone && e.exit.isNone
  let st0 ← stateAt F.sym F.derives (SPt.of f.point)
  (List.range (e.acts.length + 1)).mapM fun n => do
    let (b, w) ← StatementInstances.takeActs next st0 (e.acts.take n) a v
    let st := st0.applyAll (e.acts.take n)
    guard (StatementInstances.coversB st b w)
    return (below st w b (e.acts.drop n), ledAlike σ st w b (e.acts.drop n))

end Edges

/-- What the edges from the statement `pos` of the function `fn` come to in a run of
the program. -/
def edgesOf (text fn : String) (pos : SPos) (prm : RowParams := DeclaredPlaces.params) : List (Option (List (Nat × Bool))) :=
  (treeOf text).toList.flatMap fun tree =>
    let F : FactsSpec (sourceStateSettingOf (typeDeclsOf tree)) :=
      { src := readSource tree, sym := symOf tree none prm, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
    let code : SourceCode := { source := readSource tree, params := prm }
    let run := RowActsInstances.Destructuring.carried code F
    (List.range run.length).filterMap fun i =>
      match run.drop i with
      | k :: rest =>
        if (readyAt F [] k).any (fun (_, f, _, _) => f.point.fn == fn && f.point.pos == pos && f.point.phase == 0) then
          some (along code prm (declaredParams tree none) F [] k rest)
        else none
      | [] => none

/-- Whether an edge has an act below a referent, and all of its acts are led alike. -/
def ledBelow (edges : List (Option (List (Nat × Bool)))) : Bool :=
  !edges.isEmpty && edges.all fun e => e.any fun ns => ns.any (·.1 > 0) && ns.all (·.2)

private def runs := ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let w = array_filled::<u64, 3>(value: 2_u64);"]

/-- `&part^[i]` in a function that reads nothing. -/
def required : String := program ("fn toward(part: &[u64], i: u64) -> made: u64 pure contract {\n" ++
    "  requires i < part^.len;\n} {\n  let s = &part^[i];\n  return 3_u64;\n}\n\n")
  (runs ++ ["  let e = toward(part: &v[0_u64..3_u64], i: 2_u64);", "  let g = e;"])

/-- `r^[i]` read after a write through `x`. -/
def written : String := program ("fn across(x: &[u64], r: &[u64], i: u64) -> made: u64 reads(r), writes(x) contract {\n" ++
    "  requires i < r^.len;\n  requires i < x^.len;\n} {\n  set x^[i] = 9_u64;\n  let e = r^[i];\n  return e;\n}\n\n")
  (runs ++ ["  let e = across(x: &v[0_u64..3_u64], r: &w[1_u64..3_u64], i: 1_u64);", "  let g = e;"])

#eval show IO Unit from do
  let bad := problems "required" required ++ problems "written" written ++
    ([(required, "toward", [0]), (written, "across", [1])] : List (String × String × SPos)).filterMap fun (text, fn, pos) =>
      let edges := edgesOf text fn pos
      if ledBelow edges then none else some s!"{fn} at {pos}: {repr edges}"
  unless bad.isEmpty do throw (IO.userError ("below a parameter's referent:\n" ++ "\n".intercalate bad))

/-! ## Where the bound comes from -/

private def fixedArray := program ("fn fixed(r: &Array<u64, 3>) -> made: u64 pure {\n" ++
    "  let s = &r^[2_u64];\n  return 3_u64;\n}\n\n")
  (runs ++ ["  let e = fixed(r: &v);"])

private def otherLength := program ("fn both(x: &[u64], r: &[u64], i: u64) -> made: u64 writes(x) contract {\n" ++
    "  requires i < x^.len;\n  requires x^.len <= r^.len;\n} {\n  set x^[i] = 9_u64;\n" ++
    "  let s = &r^[i];\n  return 3_u64;\n}\n\n")
  (runs ++ ["  let e = both(x: &v[0_u64..2_u64], r: &w[0_u64..3_u64], i: 1_u64);"])

private def otherIndex := program ("fn indexed(x: &Array<u64, 3>, r: &[u64]) -> made: u64 reads(x) contract {\n" ++
    "  requires x^[0_u64] < r^.len;\n} {\n  let i = x^[0_u64];\n  let s = &r^[i];\n  return 3_u64;\n}\n\n")
  (runs ++ ["  let e = indexed(x: &v, r: &w[0_u64..3_u64]);"])

private def dead := program ("fn dead(r: &[u64], k: u64) -> made: u64 pure contract {\n" ++
    "  requires k <= 0_u64;\n} {\n  if k >= 1_u64 {\n    let s = &r^[7_u64];\n  }\n  return 3_u64;\n}\n\n")
  (runs ++ ["  let e = dead(r: &v[0_u64..2_u64], k: 0_u64);"])

-- The guard runs. The arm containing the subscript never runs.
#eval show IO Unit from do
  let guardEdges := edgesOf dead "dead" [0]
  unless (problems "dead" dead).isEmpty && !guardEdges.isEmpty &&
      guardEdges.all (fun e => e.any (fun ns => !ns.isEmpty && ns.all (fun n => n.1 == 0 && n.2))) &&
      (edgesOf dead "dead" [0, 0]).isEmpty do throw (IO.userError "the unreachable subscript")

/-! ## What the path goes through -/

private def nested := program ("fn grid(r: &Array<Array<u64, 3>, 2>) -> made: u64 pure {\n" ++
    "  let s = &r^[1_u64][2_u64];\n  return 3_u64;\n}\n\n")
  (runs ++ ["  let a = array_filled::<Array<u64, 3>, 2>(value: v);", "  let e = grid(r: &a);"])

private def payload := program (choiceDecl ++ "fn bind(r: &Choice) -> made: u64 reads(r) {\n" ++
    "  match r^ {\n    Missing() => {\n    }\n    Taken(amount: a, spare: b) => {\n      let z = a;\n    }\n" ++
    "  }\n  return 3_u64;\n}\n\n")
  ["  let v = choose(count: 1_u64);", "  let e = bind(r: &v);"]

private def beside := program ("fn beside(r: &[u64], x: &u64, i: u64) -> made: u64 reads(r), reads(x) contract {\n" ++
    "  requires i < r^.len;\n} {\n  let a = x^;\n  let b = r^[i];\n  return b;\n}\n\n")
  (runs ++ ["  let e = beside(r: &v[0_u64..3_u64], x: &v[1_u64], i: 1_u64);"])

private def called := program ("fn inner(p: &[u64], i: u64) -> made: u64 reads(p) contract {\n" ++
    "  requires i < p^.len;\n} {\n  let e = p^[i];\n  return e;\n}\n\n" ++
    "fn outer(q: &[u64], i: u64) -> made: u64 reads(q) contract {\n  requires i < q^.len;\n} {\n" ++
    "  let e = inner(p: q, i: i);\n  let s = &q^[i];\n  return e;\n}\n\n")
  (runs ++ ["  let e = outer(q: &v[0_u64..3_u64], i: 1_u64);"])

private def waited := SelectedReferences.waiting ("fn later(r: &Array<u64, 3>) -> made: u64 pure waits {\n" ++
    "  let cell = shared_new::<u64>(value: 3_u64);\n  atomic value = &cell {\n    set value^ = 5_u64;\n  }\n" ++
    "  let s = &r^[2_u64];\n  return 3_u64;\n}\n\n") (runs ++ ["  let e = later(r: &v);"])

-- The atomic fixture provides object creation and release. Its operation table
-- and place steps alone do not include array_filled or array subscripts.
private def waitedParams : RowParams :=
  { LeavingAtomic.withVariants [("later", binderName "cell" [0])] with
    operation := DeclaredPlaces.params.operation
    subscript := DeclaredPlaces.params.subscript }

private def checkEdge (text fn : String) (pos : SPos) (prm : RowParams := DeclaredPlaces.params) : List String :=
  let edges := edgesOf text fn pos prm
  problems fn text none prm ++ (if ledBelow edges then [] else [s!"{fn} at {pos}: {repr edges}"])

#eval show IO Unit from do
  let bad := checkEdge fixedArray "fixed" [0] ++ checkEdge otherLength "both" [1] ++
    checkEdge otherIndex "indexed" [0] ++ checkEdge otherIndex "indexed" [1] ++ checkEdge nested "grid" [0] ++
    checkEdge payload "bind" [0] ++ checkEdge beside "beside" [1] ++ checkEdge called "inner" [0] ++
    checkEdge called "outer" [1] ++ checkEdge waited "later" [2] waitedParams
  unless bad.isEmpty do throw (IO.userError ("paths below a parameter:\n" ++ "\n".intercalate bad))

-- Compare the state judgments separately from the paths a run visits.
#eval show IO Unit from do
  let programs : List StateJudgmentsProbe.Judged := [
    { what := "fixed", text := fixedArray }, { what := "other length", text := otherLength },
    { what := "other index", text := otherIndex }, { what := "dead", text := dead },
    { what := "nested", text := nested }, { what := "payload", text := payload },
    { what := "beside", text := beside }, { what := "called", text := called },
    { what := "waited", text := waited, handles := [("later", binderName "cell" [0])] }]
  let bad := programs.flatMap StateJudgmentsProbe.Judged.problems
  unless bad.isEmpty do throw (IO.userError ("judging paths:\n" ++ "\n".intercalate bad))

-- Locate the separate subscript refusal when the caller passes a fresh slice.
#eval show IO Unit from do
  for actual in ["q", "&q^[0_u64..q^.len]", "&q^[0_u64..2_u64]"] do
    let text := called.replace "inner(p: q," ("inner(p: " ++ actual ++ ",")
    let some tree := treeOf text | throw (IO.userError text)
    let c := symOf tree none (StateJudgmentsProbe.paramsFor [])
    for (p, start, acts) in c.transfers srcDerives do
      if p.fn == "outer" && p.pos == [1] then
        let some st := start | throw (IO.userError "no state after the call")
        for (act, n) in acts.zipIdx do
          let some place := act.place? | continue
          if place.path.subscripts.isEmpty then continue
          let before := acts.take n
          let check := fun view => (judgeSubscripts srcDerives view before place).isEmpty
          let without := fun source => check { st with facts := st.facts.filter (·.source != source) }
          let unread := (st.facts.filter fun f => !st.readsValues f.stated).map (·.id)
          IO.println (s!"{actual}: formed {st.WellFormed}, unread {unread}, derived {check st}, " ++
            s!"without formation {without .formation}, without call {without .call}")

/-! ## The acts of `StoreWays.lean` -/

open StoreWays in
/-- Whether `&r^[0]` is led alike after the write through `x`, in a store whose
activation has begun, so that its places exist. -/
def handwritten (zs : List Int) : Option Bool :=
  let begun := { StoreWays.entered with store := { StoreWays.entered.store with acts := [RelProbe.act0] } }
  let before := replaced zs ++ [.lit "i" (RelProbe.u 0) RelProbe.u64]
  (StatementInstances.takeActs (values zs) start before begun (values zs)).map fun (b, w) =>
    ledAlike StoreWays.σ (start.applyAll before) w b [.form "b" "r^" [.index "i"] (RelProbe.T.ref RelProbe.u64) none]

-- The array that takes the place of the first has one element or none.
#guard handwritten [5] == some true
#guard handwritten [] == some false

end LedAlike
