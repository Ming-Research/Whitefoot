import Fixtures.EdgesTaken
import Fixtures.StoreWays

/-!
# Where the acts of an edge are led below a parameter's referent

`ledAlike` (`Whitefoot/RowActsStatements/Evaluation.lean`) says that the version of a parameter's
referent leads the acts still to come where the store leads them. It is decided here
before each act of the edges two programs take: one whose row does not read the
referent, a requirement bounding the subscript, and one that writes through one
parameter and then reads through another. The acts of `StoreWays.lean`, which are of no
program, fail it.
-/

namespace LedAlike

open Kernel Fixture DeclaredPlaces EdgesTaken

/-! ## Two programs -/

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
def edgesOf (text fn : String) (pos : SPos) : List (Option (List (Nat × Bool))) :=
  (treeOf text).toList.flatMap fun tree =>
    let F : FactsSpec (sourceStateSettingOf (typeDeclsOf tree)) :=
      { src := readSource tree, sym := symOf tree, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
    let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
    let run := RowActsInstances.Destructuring.carried code F
    (List.range run.length).filterMap fun i =>
      match run.drop i with
      | k :: rest =>
        if (readyAt F [] k).any (fun (_, f, _, _) => f.point.fn == fn && f.point.pos == pos && f.point.phase == 0) then
          some (along code DeclaredPlaces.params (declaredParams tree none) F [] k rest)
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
