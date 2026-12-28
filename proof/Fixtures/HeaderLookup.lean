import Fixtures.SelectedReferences
import Fixtures.StateJudgments

/-! # Resolving complete paths below formal roots on actual loop arrivals -/

namespace HeaderLookupTesting

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

inductive Control where
  | original | offset | selectors
  deriving BEq

inductive Result where
  | invalid | unselected | selected (further projected agrees : Bool)
  deriving Repr, BEq

/-- Compare the entire held reference, even where two projections reach the same address. -/
def inspect {σ : StateSetting} (E I : State σ) (h : HeaderInfo) (v : SValuation)
    (a : ArrivalAt σ) (further : Bool) (control : Control) : List Result :=
  let indices := if control == .offset then fun _ => some (Held.owned (.int 64 false 3))
    else h.indexValues I v
  let w := h.atArrival E I a v indices
  let S := headerSummaries E h
  let memo := evalAll σ w S
  h.summaries.flatMap fun (r, ls) => ls.filterMap fun l => do
    guard (l.plain && (S.formal? l.root).isSome)
    let t := h.target (headerBases E h) r l
    if !t.selected w memo then
      return if (a.place r).any fun p => σ.refValid a.history p.root then .unselected else .invalid
    let g ← (a.place r).bind a.store.get?
    let expected := match control, g with
      | .selectors, .ref p ks => Held.ref p (p :: ks)
      | _, _ => g
    return .selected further t.projection.isSome (decide (t.given σ w memo S.tyOf (h.summaryName r) = some expected))

/-- Pair successive points of the same activation, including edges returning from a call. -/
def along (text : String) (control : Control) : Except String (List Result) := do
  let some tree := treeOf text | .error "no tree"
  let bad := StateJudgmentsProbe.refusalsOf (declaredParams tree none) (readSource tree) (symOf tree) srcDerives
  if bad != {} then .error s!"state judgments: {repr bad}"
  let r ← followRun DeclaredPlaces.params text
  let found ← r.carries.zipIdx.mapM fun ((k, i) : FactsCarry × Nat) =>
      show Except String (List Result) from do
    let some f := atPoint k.prev | return []
    let some (k', g) := (r.carries.drop (i + 1)).findSome? (fun (k' : FactsCarry) =>
      (atPoint k'.prev).bind fun g => if g.act == f.act then some (k', g) else none) | return []
    let found ← (r.sym.arrive f.point g.point).mapM fun (x : Arrive (tracedOf r.d)) =>
        show Except String (List Result) from do
      let some (h, (e, eacts), (p, acts)) := x.passes | return []
      let at_ := s!"{f.point.fn} {f.point.pos} to {g.point.pos}"
      if p != SPt.of f.point then .error s!"{at_}: the header follows {p.pos} {p.tag}"
      let derives : State (tracedOf r.d) → Obligation → Bool := ObligationProblem.derives
      let some est := stateAt r.sym derives e | .error s!"{at_}: no state on entering"
      let st ← r.stateOf f
      let some (b, w) := takeActsWith recorded (r.value k' g) st acts (r.read k f) (r.value k f)
        | .error s!"{at_}: an act is not taken"
      let input := st.applyAll acts
      let covered := coversB input b w
      if !covered then .error s!"{at_}: uncovered input"
      return inspect (est.applyAll eacts) input h w b (p != e) control
    return found.flatten
  return found.flatten

private def indent (xs : List String) := xs.map ("  " ++ ·)
private def twice (i : String) (body : List String) :=
  [s!"for ({i} in 0_u64..2_u64) \{"] ++ indent body ++ ["}"]

private def work (decl ty row : String) (body main : List String) :=
  program (decl ++ s!"fn work(part: &{ty}) -> made: u64 {row} \{\n" ++
    "".intercalate ((indent body).map (· ++ "\n")) ++ "  return 3_u64;\n}\n\n") (indent main)

private def array := "let v = array_filled::<u64, 4>(value: 1_u64);"
private def useArray := [array, "work(part: &v);", "let e = v[0_u64];", "let g = e;"]

private def direct := work "" "Array<u64, 4>" "writes(part)"
  (["let j = 0_u64;", "let x = &part^[j];", "set j = 2_u64;"] ++
    twice "i" ["set x^ = 9_u64;", "set x = &part^[i];"]) useArray

private def exchange := work "" "Array<u64, 4>" "writes(part)"
  (["let x = &part^[0_u64];", "let y = &part^[3_u64];"] ++
    twice "i" ["set x^ = 9_u64;", "let t = x;", "set x = y;", "set y = t;"]) useArray

private def projected := work "" "[u64]" "writes(part) contract {\n  requires 3_u64 <= part^.len;\n}"
  (["let x = &part^[0_u64];"] ++ twice "i" ["set x^ = 9_u64;", "set x = &part^[i];"])
  [array, "work(part: &v[1_u64..4_u64]);", "let e = v[1_u64];", "let g = e;"]

private def nested := work "" "Array<Array<u64, 4>, 2>" "writes(part)"
  (["let x = &part^[0_u64][1_u64];"] ++ twice "i" ["set x^ = 9_u64;", "set x = &part^[i][i];"])
  [array, "let b = array_filled::<Array<u64, 4>, 2>(value: v);", "work(part: &b);",
   "let e = b[0_u64][1_u64];", "let g = e;"]

private def check (label text : String) (count : Nat) (proj : Bool) (control : Control := .original)
    (agrees := true) : IO Unit := do
  match along text control with
  | .error e => throw (IO.userError s!"{label}: {e}")
  | .ok actual =>
    let expected := List.replicate count (Result.selected false proj agrees) ++
      List.replicate (2 * count) (Result.selected true proj agrees)
    if actual != expected then throw (IO.userError s!"{label}: {repr actual}, expected {repr expected}")

#eval check "saved index" direct 1 false
#eval check "exchange" exchange 2 false
#eval check "projection" projected 1 true
#eval check "nested indices" nested 1 false
#eval check "wrong offset" direct 1 false .offset
#eval check "wrong selectors" projected 1 true .selectors

end HeaderLookupTesting
