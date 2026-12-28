import Fixtures.EdgesTaken
import Fixtures.StoreWays
import Fixtures.SelectedReferences
import Fixtures.StateJudgments

/-!
# Where the acts of an edge are led below a parameter's referent

`ledAlike` (`Whitefoot/RowActsStatements/Evaluation.lean`) says that the version of a parameter's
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

/-! ## Two independent requirements at a read

These are states constructed to distinguish hypotheses, with no claim
that the symbolic code of an accepted program reaches either bad state.
The run captures one pair. Its entry snapshot and the store both have
the pair. The contract observes only the length. -/

namespace LedAlike.Projected

open Kernel RelProbe StateProbe

def formal : FormalReads :=
  { StateCounter.ExitParameterContent.range with
    requirements := [
      { scope := [], root := "p", selection := some false, term := .measure (.deref (.name "p")) "len" }] }

def projected : St :=
  { nodes := [{ name := "i", kind := .val (.lit (u 0)), ty := u64 },
              { name := "now", kind := .ver .base, ty := T.projection .pair },
              { name := "entry s", kind := .ver .base, ty := T.projection .pair },
              { name := "entry p", kind := .ver (.value "cap"), ty := T.ref (.projection .pair) },
              { name := "cap", kind := .val .own, ty := T.ref (.projection .pair) }],
    roots := [("s", "now")], known := [("s", formal)] }

def slot : Place := (pl "xs").below [Layout.slots, 0]
def capture : Held := .range (pl "xs").run [slot]
def filled : Owned := .agg false 0 (.full (pairV 1 2 3) .nil)
def vacant : Owned := .agg false 0 (.vacant .nil)

def atRead : ArrivalAt stSetting :=
  let a := arrive [("p", capture), ("xs", .owned (.fullArray [pairV 1 2 3]))] [] [("s", "xs")]
  let live := { a.store with acts := [act0] }
  { a with store := live, entry := live, history := ([rootOf "p"] : List Root) }

def valuation (w : Owned) : SValuation :=
  witness atRead [("entry s", filled), ("now", w)] [("cap", capture)]

def agrees (w : Owned) (s : Store) : Bool :=
  formalAgreement projected formal (evalAll stSetting (valuation w) projected)
    atRead.entry s "s" "now" (pl "xs")

def leads (w : Owned) (s : Store) (tail : SPath) : Bool :=
  ledAlike stSetting projected (valuation w) { atRead with store := s }
    [.form "ref" "s" (.index "i" :: tail) (T.ref (if tail.isEmpty then .pair else u64)) none]

-- ReadBase only types children that are present.
example : ReferentHeld stSetting projected (valuation vacant) atRead "s" := by
  refine ⟨rfl, "now", T.projection .pair, vacant, rfl, rfl, rfl, ?_⟩
  change ReadBase stSetting (T.projection .pair) (some vacant) true
  refine ⟨T.pair, vacant, rfl, rfl, ?_⟩
  intro i x atSlot
  cases i <;> cases atSlot

#guard vacant.partCount == filled.partCount && agrees vacant atRead.store
#guard leads vacant atRead.store [] && !leads vacant atRead.store [.field "lo"]
#guard atRead.store.placeExists slot && agrees filled atRead.store && leads filled atRead.store [.field "lo"]

-- Removing only the activation leaves the pair readable but removes
-- the place from the result of the existence filter.
def withoutActivation : Store := { atRead.store with acts := [] }

example : ReferentThere stSetting withoutActivation (T.projection .pair) capture := by
  refine ⟨filled, rfl, by simp, ?_, T.pair, rfl, ?_⟩
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    rfl
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨pairV 1 2 3, rfl, rfl⟩

#guard ownedAt withoutActivation slot == some (pairV 1 2 3)
#guard agrees filled withoutActivation && !withoutActivation.placeExists slot
#guard !leads filled withoutActivation [] && !leads filled withoutActivation [.field "lo"]

def remaining (tail : SPath) : List (Act stSetting) :=
  [.form "ref" "s" (.index "i" :: tail) (T.ref (if tail.isEmpty then .pair else u64)) none]

example : ¬ ProjectedElementsHeld stSetting projected (valuation vacant) atRead (remaining [.field "lo"]) := by
  intro holds
  have present := holds (.form "ref" "s" [.index "i", .field "lo"] (T.ref u64) none)
    (by simp [remaining]) "s" "i" [.field "lo"] rfl (by simp) formal rfl rfl rfl
    (pl "xs").run [slot] [] rfl 0 slot rfl (by decide) rfl "now" vacant rfl rfl
  cases present

example : ProjectedElementsHeld stSetting projected (valuation vacant) atRead (remaining []) := by
  intro act mem r i rest place more
  obtain rfl := List.mem_singleton.mp mem
  cases place
  exact absurd rfl more

example : ProjectedElementsHeld stSetting projected (valuation filled) atRead (remaining [.field "lo"]) := by
  intro act mem r i rest place _ _ _ _ _ _ _ _ _ z p offset _ _ ver w root value
  obtain rfl := List.mem_singleton.mp mem
  cases place
  change some (0 : Int) = some z at offset
  cases offset
  change some "now" = some ver at root
  cases root
  change some filled = some w at value
  cases value
  rfl

example : ¬ (∀ r, (withoutActivation.root? r).isSome = true → withoutActivation.rootExists r = true) := by
  intro live
  have exists_ := live (rootOf "xs") rfl
  cases exists_

/-! ## The type of an offset

The filter of a node keeps an integer in the range of the node's type
without comparing its width and sign. An evaluated offset has both. -/

def offsetState : St :=
  { projected with nodes := { name := "i", kind := .val .own, ty := u64 } :: projected.nodes.tail }

def offsetValuation (w : Owned) : SValuation :=
  witness atRead [("entry s", filled), ("now", filled)] [("cap", capture), ("i", .owned w)]

example : OffsetsTyped stSetting offsetState (offsetValuation (u 0)) (remaining []) := by
  intro act mem r path place _ i inside z _ h t content type
  obtain rfl := List.mem_singleton.mp mem
  cases place
  obtain rfl : i = "i" := by simpa [SPath.subscripts] using inside
  change some (Held.owned (u 0)) = some h at content
  cases content
  change some u64 = some t at type
  cases type
  rfl

example : ¬ OffsetsTyped stSetting offsetState (offsetValuation (.int 128 true 0)) (remaining []) := by
  intro typed
  have bad := typed (.form "ref" "s" [.index "i"] (T.ref .pair) none) (by simp [remaining]) "s" [.index "i"]
    rfl rfl "i" (by simp [SPath.subscripts]) 0 rfl (.owned (.int 128 true 0)) u64 rfl rfl
  exact absurd bad (by decide)

end LedAlike.Projected
