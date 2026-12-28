import Fixtures.SelectedReferences
import Fixtures.StateJudgments

/-! # Resolving complete paths below formal roots on actual loop arrivals -/

namespace HeaderLookupTesting

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

inductive Control where
  | original | offset | selectors | tag | omit
  deriving BEq

inductive Result where
  | inner (further agrees : Bool)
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
      return if (a.place r).any (fun (p : Place) => σ.refValid a.history p.root) then .unselected else .invalid
    let g ← (a.place r).bind a.store.get?
    let expected := match control, g with
      | .selectors, .ref p ks => Held.ref p (p :: ks)
      | _, _ => g
    return .selected further t.projection.isSome (decide (t.given σ w memo S.tyOf (h.summaryName r) = some expected))

/-- Every selected formal location with a held value contributes a comparison.
The two other classifications cannot witness a successful comparison. -/
theorem checked {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {v : SValuation}
    {a : ArrivalAt σ} {further : Bool}
    (ok : ∀ proj, Result.selected further proj false ∉ inspect E I h v a further .original)
    (r : String) (ls : List HeaderLoc) (hr : (r, ls) ∈ h.summaries) (l : HeaderLoc) (hl : l ∈ ls)
    (plain : l.plain = true) (formal : ((headerSummaries E h).formal? l.root).isSome = true) :
    let w := h.atArrival E I a v (h.indexValues I v)
    let S := headerSummaries E h
    let t := h.target (headerBases E h) r l
    t.selected w (evalAll σ w S) = true → ∀ g, (a.place r).bind a.store.get? = some g →
      t.given σ w (evalAll σ w S) S.tyOf (h.summaryName r) = some g := by
  intro w S t sel g hg
  refine Classical.byContradiction fun bad => ?_
  apply ok t.projection.isSome
  unfold inspect
  refine List.mem_flatMap.2 ⟨(r, ls), hr, List.mem_filterMap.2 ⟨l, hl, ?_⟩⟩
  dsimp only
  change (do
    guard (l.plain && (S.formal? l.root).isSome)
    if !t.selected w (evalAll σ w S) then
      return if (a.place r).any (fun (p : Place) => σ.refValid a.history p.root) then Result.unselected else .invalid
    let actual ← (a.place r).bind a.store.get?
    return Result.selected further t.projection.isSome
      (decide (t.given σ w (evalAll σ w S) S.tyOf (h.summaryName r) = some actual))) = _
  change (S.formal? l.root).isSome = true at formal
  simp [plain, formal, sel, hg, bad, guard]

/-- On the inner loop the reference is not rebound. Replay the outer path
against the new version as well as the actual store. -/
private def innerAt {σ : StateSetting} (E I : State σ) (h : HeaderInfo) (v : SValuation)
    (a : ArrivalAt σ) (further : Bool) : Result := Id.run do
  let fail := Result.inner further false
  let r := binderName "x" [0]
  let [t] := incomingTargets I v r | return fail
  let some (.ref p ks) := (a.place r).bind a.store.get? | return fail
  let S := headerSummaries E h
  let some ver := S.rootVer t.root | return fail
  let some ty := S.tyOf ver | return fail
  let some base := v.place t.root | return fail
  let w := h.atArrival E I a v (h.indexValues I v)
  let memo := evalAll σ w S
  let idx := contentIndex (evalAll σ v I)
  let some data := contentValue memo ver | return fail
  let some (q, _) := walkPath σ idx data ty t.path | return fail
  return .inner further (!h.summaries.any (·.1 == r) && (S.formal? t.root).isSome &&
    E.rootVer t.root != some ver && t.capture == .plain && !t.path.subscripts.isEmpty &&
    selectedPlace σ a.store idx ty (.ref base ks) t.path == some p && base.below q == p)

private def alter (h : HeaderInfo) : Control → HeaderInfo
  | .omit => { h with writes := h.writes.filter fun x => (referentBinding x.1).isNone }
  | .tag => { h with summaries := h.summaries.map fun (r, ls) =>
      (r, ls.map fun l => { l with steps := l.steps.map fun
        | .place (.payload "Taken" f) => .place (.payload "Missing" f)
        | step => step }) }
  | _ => h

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
      if h.summaries.isEmpty then return [innerAt (est.applyAll eacts) input h w b (p != e)]
      return inspect (est.applyAll eacts) input (alter h control) w b (p != e) control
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

private def inner := work "" "Array<u64, 4>" "writes(part)"
  (["let x = &part^[0_u64];"] ++ twice "i"
    (twice "j" ["set part^[3_u64] = j;"] ++ ["set x = &part^[i];"])) useArray

private def replaceWhole := work "" "Array<u64, 4>" "writes(part)"
  (["let x = &part^[0_u64];"] ++ twice "i"
    ["let fresh = array_filled::<u64, 4>(value: i);", "set part^ = fresh;", "set x = &part^[i];"]) useArray

private def sibling := work pairDecl "Pair" "writes(part.right)"
  (["let x = &part^.left;"] ++ twice "i" ["set part^.right = i;", "set x = &part^.left;"])
  ["let v = Pair(left: 1_u64, right: 2_u64);", "work(part: &v);", "let e = v.right;", "let g = e;"]

/-- A different formal supplies the first target so the payload alternative
keeps its complete shape even when the entering variant has no payload. -/
private def variant := program (choiceDecl ++
  "fn work(part: &Choice, other: &u64) -> made: u64 writes(part) {\n" ++
  "".intercalate ((indent (["let x = &other^;"] ++ twice "i"
    ["set part^ = Taken(amount: i, spare: 3_u64);", "match part^ {", "  Missing() => {", "  }",
     "  Taken(amount: a, spare: b) => {", "    set x = &a^;", "  }", "}"])).map (· ++ "\n")) ++
  "  return 3_u64;\n}\n\n")
  (indent ["let v = Missing();", "let q = 2_u64;", "work(part: &v, other: &q);", "let g = q;"])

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
#eval check "wrong offset" direct 1 false .offset false
#eval check "wrong selectors" projected 1 true .selectors false

#eval check "whole" replaceWhole 1 false
#eval check "sibling" sibling 1 false

private def expect (label text : String) (control : Control) (expected : List Result) : IO Unit := do
  match along text control with
  | .error e => throw (IO.userError s!"{label}: {e}")
  | .ok actual => if actual != expected then throw (IO.userError s!"{label}: {repr actual}")

#eval expect "inner" inner .original (.selected false false true ::
  List.flatten (List.replicate 2 [.inner false true, .inner true true, .inner true true, .selected true false true]))

private def variants (control : Control) (ok : Bool) : IO Unit := do
  match along variant control with
  | .error e => throw (IO.userError s!"variant: {e}")
  | .ok actual =>
    if actual.filter (· != .unselected) != [.selected false false true, .selected true false ok, .selected true false ok] ||
        (actual.filter (· == .unselected)).length != 3 then throw (IO.userError s!"variant: {repr actual}")

#eval variants .original true
#eval variants .tag false
#eval variants .omit false

end HeaderLookupTesting
