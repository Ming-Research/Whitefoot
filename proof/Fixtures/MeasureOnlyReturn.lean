import Fixtures.ReferentVersions
import Whitefoot.DescribeProof.ReferentVersions.ReturnedPaths

/-! # A source call that declares a measure beside a changed field (#2263) -/

namespace MeasureOnlyReturn

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences
open Kernel.StateProof.CallWrites

/-- The recursive branch exhibits the same two effects, even on a run
that takes only the branch assigning count. -/
def program : SuppliedCallStates.Prog :=
  let elem := Kernel.Ty.int 64 false
  let win := Kernel.Ty.prelude "Slots" [elem] [.lit 4]
  let stack := SuppliedCallStates.ownTy "Stack"
  let row : List (String × RowRegion) :=
    [("p", { path := [.field "slots"], selection := .measure "len" }),
     ("p", { path := [.field "count"] })]
  { what := "length and changed sibling"
    text := FirstCaseCorners.textOf [
      "struct Stack {", "  slots: Slots<u64, 4>;", "  count: u64;", "}", "",
      "fn change(p: &Stack, n: u64) -> made: u64 writes(p.slots.len), writes(p.count) {",
      "  if n == 1_u64 {",
      "    let x = change(p: p, n: 0_u64);", "    return x;", "  }",
      "  set p^.count = 7_u64;", "  return 7_u64;", "}", "",
      "fn relay(p: &Stack) -> made: u64 writes(p.slots.len), writes(p.count) {",
      "  let y = change(p: p, n: 0_u64);", "  return y;", "}", "",
      "fn main() -> status: std::process::ExitStatus pure {",
      "  let w = slots_new::<u64, 4>();",
      "  let s = Stack(slots: move w, count: 0_u64);",
      "  let z = relay(p: &s);",
      "  if z == 7_u64 {", "    if s.count == 7_u64 {",
      "      return std::process::exit_status(code: 7_u8);", "    }", "  }",
      "  return std::process::exit_status(code: 1_u8);", "}"]
    picks := [("slots_new", [elem], [.lit 4])]
    own := [("Stack", SuppliedCallStates.record [("slots", win), ("count", elem)])]
    tys := [("w", .owned win), ("s", .owned stack), ("p", .ref (.one stack)),
            ("n", .owned elem), ("x", .owned elem), ("y", .owned elem), ("z", .owned elem)]
    parts := [("change", row), ("relay", row)]
    typed := fun prm => { prm with
      measure := fun _ s => if s.tokens.any (·.text == "len") then some (.word [Layout.len]) else none }
    env := SuppliedCallStates.ends 0 7 }

local instance (p : SuppliedCallStates.Prog) : DecidableEq p.setting.Ty :=
  inferInstanceAs (DecidableEq MT)

def inspectReturn (p : SuppliedCallStates.Prog) : Except String Unit := do
  let some l := p.linked | throw "missing link"
  let some decl := l.src.fn? "relay" | throw "missing relay"
  let c := p.sym l
  let ks := p.carried_ l c (p.run l)
  let read := fun (k : FactsCarry) (f : Frame SourcePt) =>
    let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding (some k.records) [] f k.prev
    (a, witnessValuation l.src a f.act f.point ((k.wits.lookup f.act).getD { last := f.point }))
  let history := recordedWith (σ := p.setting) ValidityDigest.step
  for (k, i) in ks.zipIdx do
    let some f := atPoint k.prev | continue
    if f.point.fn != "relay" then continue
    let rest := ks.drop (i + 1)
    let some (later, g, j) := rest.zipIdx.findSome? (fun (next, j) =>
      (atPoint next.prev).bind fun g => if g.act == f.act then some (next, g, j) else none) | continue
    let [edge] := (symEdgesOf l.prm (p.stateParams l) l.src decl f.point).filter
        (fun e => e.dst == g.point) | throw "missing edge"
    let some call := edge.call | continue
    let some st := Kernel.stateAt c p.derives (SPt.of f.point) | throw "missing state"
    let (a, v) := read k f
    let (_, before, b, w) ← ReferentVersions.cuts history "relay" (read later g).2 st a v edge.acts
    let some (last, callee) := (rest.take j).reverse.findSome? (fun t => (atPoint t.prev).map (t.prev, ·))
      | throw "missing call frame"
    let some (.ok store events (.ret _)) := SuppliedCallStates.rowOf l last [] callee
      | throw "missing return"
    let writes := callPlaces p.setting before call.info w b.store
    let some written := (writes.map (·.2)).foldlM (fun s q => s.put q (store.get? q)) b.store
      | throw "cannot apply written parts"
    let returned := { b with store := written, history := ValidityDigest.ofTrace (last.afterRow [] store events).trace }
    let next := callWritten p.setting before call.info
    let supplied := w.supply (newInputs before next (rootContent before returned))
    let some d := before.formal? "p^" | throw "missing formal"
    let some (.ref base _) := b.capture d | throw "missing capture"
    let some old := before.rootVer "p^" | throw "missing old version"
    let some new := next.rootVer "p^" | throw "missing new version"
    let some x := contentValue (evalAll p.setting w before) old | throw "missing old value"
    let some y := contentValue (evalAll p.setting supplied next) new | throw "missing new value"
    unless x.at? [1] != y.at? [1] && x.at? [0, Layout.len] == y.at? [0, Layout.len] do
      throw "expected only the sibling to change"
    let some actual := ownedAt returned.store base | throw "missing returned capture"
    let len := [0, Layout.len]
    unless (x.at? len).isSome && x.at? len == actual.at? len &&
        (actual.at? [1]).isSome && x.at? [1] != actual.at? [1] do
      throw "only length may use equality with the returned capture"
    let mut paths := []
    for e in callWrites p.setting call.info before.canon do
      let [t] := chosenTargets before w e | throw "target not unique"
      let some ps := rowPlaces p.setting before w b.store e.1 t e.2 | throw "missing places"
      for z in ps do
        let some q := pathOf before w t.root e.1 z | throw "missing path"
        unless t.root == "p^" && base.below q == z do throw "wrong root"
        paths := q :: paths
    unless paths.contains [0, Layout.len] && paths.contains [1] do throw s!"paths {repr paths}"
    return ()
  throw "no source call"

#eval SuppliedCallStates.report "measure return" [program]
#eval FirstCaseCorners.expectNone program.what <|
  CallForms.check (program.linked.map (·.code)) program.env 7
    [("std::process::exit_status", [CallForms.codeV 7])]
#eval show IO Unit from do
  if let .error msg := inspectReturn program then throw (IO.userError msg)

open Kernel.DescribeProof.ReferencesSelect Kernel.ReferentVersions

def entries : List RowEntry :=
  [⟨.writes, ⟨"p", [.field 0, .measure Layout.len]⟩⟩, ⟨.writes, ⟨"p", [.field 1]⟩⟩]

/-- The length word is neither the sibling nor a slot of the window.
Consequently neither entry gives the requested typed prefix. -/
theorem no_typed_prefix {σ : StateSetting} (laws : StateLaws σ) {ty win : σ.Ty}
    (field : σ.field ty "slots" = some (0, win)) (elements : (σ.element win).isSome = true)
    (layout : σ.slotsPath win = [Layout.slots]) {d : FormalReads} (plain : d.mode.isSome = false)
    (base : Place) (keys : List Place) (w : Owned) (s : Store) :
    ¬ ∃ q, TypedCut σ entries d ty (.ref base keys) w s q ∧ q <+: [0, Layout.len] := by
  rintro ⟨q, ⟨⟨e, mem, _, _, z, atCut⟩, fits⟩, pre⟩
  obtain ⟨rfl, _⟩ := (show q = e.path.below ∧ z = base.below q from atCut)
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · obtain ⟨_, _, _, fit⟩ := fits plain
    obtain ⟨el, way, _, _⟩ := (show FitsPart σ ty w [0, Layout.len] _ from fit)
    have first : TypeLeads σ (tagsIn w) ty [0] win :=
      .cons [0] [] win win (.field "slots" 0 win field) (.nil _ _)
    obtain ⟨tail, eq, rest⟩ := leads_split laws first way (by exact ⟨[Layout.len], rfl⟩)
    have same : [Layout.len] = tail := (List.cons.inj eq).2
    subst tail
    rcases leads_first rest with ⟨impossible, _⟩ | ⟨t, u, _, eq, step, _⟩
    · cases impossible
    obtain ⟨k, rfl, _⟩ := typeStep_slot laws step elements
    simp [RelSetting.slotPath, layout, Layout.slots, Layout.len] at eq
  · obtain ⟨tail, eq⟩ := pre
    have impossible : (1 : Nat) = 0 := (List.cons.inj eq).1
    cases impossible

-- The comparison uses the returned capture, without assuming that either
-- side is present. A different word must still have the typed prefix.
example {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a b : ArrivalAt σ} {d : FormalReads} {ty : σ.Ty} {h : Held} {w : Owned}
    {row : List RowEntry} {r : String} {p : Path}
    (path : ReturnedPath row st info v a b r d ty h w p)
    (different : w.at? p ≠ (captureContents b.store h).bind (·.at? p)) :
    ∃ q, TypedCut σ row d ty h w b.store q ∧ q <+: p :=
  path.replacement.resolve_left different

end MeasureOnlyReturn
