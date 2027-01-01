import Fixtures.ReferentVersions

/-! # Window operands and a read-only range (#2263) -/

namespace WindowSelections

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

private def program (two : Bool) : SuppliedCallStates.Prog :=
  let elem := Kernel.Ty.int 64 false
  let win := Kernel.Ty.prelude "Slots" [elem] [.lit 4]
  let make : CallForms.Pick := ("slots_new", [elem], [.lit 4])
  let body := if two then [
      "fn combine(p: &Slots<u64, 4>, q: &Slots<u64, 4>) -> made: u64 writes(p), writes(q) contract {",
      "  requires p^.len == 0_u64;", "  requires q^.len == 0_u64;", "} {",
      "  append(destination: p, source: q);"]
    else ["fn combine(p: &Slots<u64, 4>) -> made: u64 writes(p) {",
      "  let saved = p;", "  clear(window: saved);"]
  { what := if two then "append two empty windows" else "clear through a copy"
    text := FirstCaseCorners.textOf (body ++ [
      "  let n = p^.len;", "  return n;", "}", "",
      "fn main() -> status: std::process::ExitStatus pure {",
      "  let a = slots_new::<u64, 4>();"] ++
      (if two then ["  let b = slots_new::<u64, 4>();", "  let x = combine(p: &a, q: &b);"]
       else ["  let x = combine(p: &a);"]) ++ [
      "  if x == 0_u64 {", "    return std::process::exit_status(code: 7_u8);", "  }",
      "  return std::process::exit_status(code: 1_u8);", "}"])
    picks := if two then [("append", [win, win], []), make, make] else [("clear", [win, elem], []), make]
    tys := [("a", .owned win), ("b", .owned win), ("p", .ref (.one win)), ("q", .ref (.one win)),
      ("saved", .ref (.one win)), ("n", .owned elem), ("x", .owned elem)]
    through := [("combine", if two then ["p", "q"] else ["p"])]
    typed := fun prm => { prm with
      measure := fun _ s => if s.tokens.any (·.text == "len") then some (.word [Layout.len]) else none }
    env := SuppliedCallStates.ends 0 7 }

/-- An empty clear still selects the window inside the parameter.
The sibling count remains visible to the caller. -/
private def nested : SuppliedCallStates.Prog :=
  let elem := Kernel.Ty.int 64 false
  let win := Kernel.Ty.prelude "Slots" [elem] [.lit 4]
  let stack := SuppliedCallStates.ownTy "Stack"
  { what := "clear through a saved field reference"
    text := FirstCaseCorners.textOf [
      "struct Stack {", "  slots: Slots<u64, 4>;", "  count: u64;", "}", "",
      "fn combine(p: &Stack) -> made: u64 writes(p.slots) {",
      "  let saved = &p^.slots;", "  clear(window: saved);",
      "  let n = saved^.len;", "  return n;", "}", "",
      "fn main() -> status: std::process::ExitStatus pure {",
      "  let w = slots_new::<u64, 4>();",
      "  let s = Stack(slots: move w, count: 7_u64);",
      "  let x = combine(p: &s);",
      "  if x == 0_u64 {", "    if s.count == 7_u64 {",
      "      return std::process::exit_status(code: 7_u8);", "    }", "  }",
      "  return std::process::exit_status(code: 1_u8);", "}"]
    picks := [("clear", [win, elem], []), ("slots_new", [elem], [.lit 4])]
    own := [("Stack", SuppliedCallStates.record [("slots", win), ("count", elem)])]
    tys := [("w", .owned win), ("s", .owned stack), ("p", .ref (.one stack)),
      ("saved", .ref (.one win)), ("n", .owned elem), ("x", .owned elem)]
    parts := [("combine", [("p", { path := [.field "slots"] })])]
    typed := (program false).typed
    env := SuppliedCallStates.ends 0 7 }

local instance (p : SuppliedCallStates.Prog) : DecidableEq p.setting.Ty :=
  inferInstanceAs (DecidableEq MT)

private def inspect (p : SuppliedCallStates.Prog) (two : Bool)
    (declaration : SPath) (relative : Path) : Except String Unit := do
  let some l := p.linked | throw "missing link"
  let some decl := l.src.fn? "combine" | throw "missing combine"
  let c := p.sym l
  let ks := p.carried_ l c (p.run l)
  let read := fun (k : FactsCarry) (f : Frame SourcePt) =>
    let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding (some k.records) [] f k.prev
    (a, witnessValuation l.src a f.act f.point ((k.wits.lookup f.act).getD { last := f.point }))
  let history := recordedWith (σ := p.setting) ValidityDigest.step
  for (k, i) in ks.zipIdx do
    let some f := atPoint k.prev | continue
    if f.point.fn != "combine" then continue
    let some (later, g) := (ks.drop (i + 1)).findSome? (fun next =>
      (atPoint next.prev).bind fun g => if g.act == f.act then some (next, g) else none) | continue
    let [edge] := (symEdgesOf l.prm (p.stateParams l) l.src decl f.point).filter
        (fun e => e.dst == g.point) | throw "missing edge"
    let some call := edge.call | continue
    let some st := Kernel.stateAt c p.derives (SPt.of f.point) | throw "missing state"
    let (a, v) := read k f
    let (_, before, b, w) ← ReferentVersions.cuts history "combine" (read later g).2 st a v edge.acts
    let some op := p.setting.rowOp call.info.callee | throw "missing operation"
    unless op == (if two then "append" else "clear") do throw "wrong operation"
    let expected := if two then [("destination", "p"), ("source", "q")] else [("window", "p")]
    let targets := (tableCall before call.info op).targets
    unless targets.length == expected.length do throw "wrong number of targets"
    let memo := evalAll p.setting w before
    let mut seen : List Place := []
    for (t, (formal, name)) in targets.zip expected do
      let some ref := call.info.refs.lookup formal | throw "missing argument"
      let some (.ref place _) := contentIn memo (before.canon ref) | throw "missing argument value"
      let some (physical, path) := t.place w memo | throw "missing selection"
      let some d := before.formal? t.src.root | throw "missing caller formal"
      let some (.ref base _) := b.capture d | throw "missing capture"
      unless d.parameter == name && t.src.ref == before.canon ref && path == relative &&
          physical == place && base.below path == physical && !seen.contains physical do
        throw s!"wrong argument or capture for {formal}"
      seen := physical :: seen
      unless (p.setting.rowWrites call.info.callee).any (fun (x, row) =>
        x == formal && row.path.isEmpty && row.suffix.isEmpty &&
          match row.selection with | .window _ => true | _ => false) do throw "no declared window part"
      unless (p.setting.rowWrites "combine").any (fun (x, row) =>
        x == name && row.path == declaration && row.suffix.isEmpty && row.selection == .whole) do
        throw "wrong caller declaration"
      unless (callPlaces p.setting before call.info w b.store).contains (t.src.root, physical.below [Layout.len]) do
        throw "missing length write"
    unless two || (callPlaces p.setting before call.info w b.store).length == 1 do
      throw "clear selected a slot in an empty window"
    return ()
  throw "operation was never reached"

#eval SuppliedCallStates.report "selected windows" [program false, program true]

#eval show IO Unit from do
  for two in [false, true] do
    let p := program two
    FirstCaseCorners.expectNone p.what <| CallForms.check (p.linked.map (·.code)) p.env 7
      [("std::process::exit_status", [CallForms.codeV 7])]
    if let .error why := inspect p two [] [] then throw (IO.userError s!"{p.what}: {why}")

#eval SuppliedCallStates.report "nested window" [nested]

#eval FirstCaseCorners.expectNone nested.what <|
  CallForms.check (nested.linked.map (·.code)) nested.env 7
    [("std::process::exit_status", [CallForms.codeV 7])]

#eval show IO Unit from do
  let field : SPath := [.field "slots"]
  if let .error why := inspect nested false field [0] then throw (IO.userError s!"{nested.what}: {why}")
  -- Keep the selected physical field fixed when varying the declaration,
  -- then keep the declaration fixed when varying the version path.
  let .error sibling := inspect nested false [.field "count"] [0]
    | throw (IO.userError "the sibling declaration was not distinguished")
  unless sibling == "wrong caller declaration" do throw (IO.userError sibling)
  let .error root := inspect nested false field []
    | throw (IO.userError "the enclosing root was not distinguished")
  unless root == "wrong argument or capture for window" do throw (IO.userError root)

/-- The lengths are slots 1 and 2. The constructor reads both, and
the operation table must not treat either one as a window operand. -/
private def segments : SuppliedCallStates.Prog :=
  let word := Kernel.Ty.u64
  { what := "construct segments from an interior range"
    text := FirstCaseCorners.textOf [
      "fn main() -> status: std::process::ExitStatus pure {",
      "  let sizes = box_array_filled::<u64>(count: 3_u64, value: 2_u64);",
      "  let built = box_segments_filled::<u64>(lengths: &sizes.inner[1_u64..3_u64], value: 7_u64);",
      "  return std::process::exit_status(code: 7_u8);", "}"]
    picks := [("box_array_filled", [word], []), ("box_segments_filled", [word], [])]
    tys := [("sizes", .owned (SuppliedCallStates.boxed (.prelude "Array" [word]))),
      ("built", .owned (SuppliedCallStates.boxed (.prelude "Segments" [word])))]
    env := SuppliedCallStates.ends 0 7 }

#eval FirstCaseCorners.expectNone segments.what <|
  CallForms.check (segments.linked.map (·.code)) segments.env 7
    [("std::process::exit_status", [CallForms.codeV 7])]

-- The fragment cannot establish the nested quantified postcondition.
-- Check its complete report separately from execution and range selection.
#eval show IO Unit from do
  let expected := [
    "main at [1], phase 0, call 0: the transfer into it is not formed in the states before it",
    "main at [2], phase 0: the fact [1].0 call postcondition 2 (a call) is not true",
    "main at [2], phase 1: the fact [1].0 call postcondition 2 (a call) is not true"]
  let actual := segments.failures
  unless actual == expected.map (segments.what ++ ": " ++ ·) do
    throw (IO.userError s!"unexpected segment diagnostics: {repr actual}")

private def readRange := ReferentVersions.calling "" "x: &[u64], i: u64"
  "reads(x) contract {\n  requires i < x^.len;\n}"
  ["let n = x^[i];", "return n;"]
  ["  let v = array_filled::<u64, 3>(value: 2_u64);"] "x: &v[1_u64..3_u64], i: 1_u64"

#eval show IO Unit from do
  let symbolic := DeclaredPlaces.unfinished "read-only range" readRange
  unless symbolic.isEmpty do throw (IO.userError (reprStr symbolic))
  let execution := DeclaredPlaces.problems "read-only range" readRange
  unless execution.isEmpty do throw (IO.userError (reprStr execution))
  let .ok run := followRun DeclaredPlaces.params readRange | throw (IO.userError "no range run")
  for k in run.carries do
    let some f := atPoint k.prev | continue
    if f.point.fn != "f" then continue
    let .ok st := run.stateOf f | throw (IO.userError "no range state")
    let some d := st.formal? "x^" | throw (IO.userError "no range parameter")
    let some (.range _ es _) := (run.read k f).capture d | throw (IO.userError "no range capture")
    unless d.writes.isEmpty && es.map (·.path) == [Layout.slotPath 1, Layout.slotPath 2] do
      throw (IO.userError "expected two interior slots and no writes")
    return ()
  throw (IO.userError "no read-only call")

private def inspectLengths (p : SuppliedCallStates.Prog) : Except String Unit := do
  let some l := p.linked | throw "missing link"
  let some decl := l.src.fn? "main" | throw "missing main"
  let c := p.sym l
  let ks := p.carried_ l c (p.run l)
  let read := fun (k : FactsCarry) (f : Frame SourcePt) =>
    let a := arrivalRead p.setting ValidityDigest.ofTrace referentBinding (some k.records) [] f k.prev
    (a, witnessValuation l.src a f.act f.point ((k.wits.lookup f.act).getD { last := f.point }))
  for (k, i) in ks.zipIdx do
    let some f := atPoint k.prev | continue
    if f.point.fn != "main" then continue
    let rest := ks.drop (i + 1)
    let some (later, g, j) := rest.zipIdx.findSome? (fun (next, j) =>
      (atPoint next.prev).bind fun g => if g.act == f.act then some (next, g, j) else none) | continue
    let [edge] := (symEdgesOf l.prm (p.stateParams l) l.src decl f.point).filter
        (fun e => e.dst == g.point) | throw "missing main edge"
    let some call := edge.call | continue
    let some linked := l.src.linked.lookup call.info.callee | continue
    let some op := linked.operation | continue
    if op != "box_segments_filled" then continue
    let some (param, .rangeRef, .run false ty) := linked.params.head? | throw "wrong range mode"
    unless param == "lengths" && ty == Kernel.Ty.u64 &&
        linked.effects == [(false, "lengths", { path := [] })] do
      throw "expected a read of the lengths alone"
    let some st := Kernel.stateAt c p.derives (SPt.of f.point) | throw "missing main state"
    let (a, v) := read k f
    let (_, before, b, w) ← ReferentVersions.cuts (recordedWith (σ := p.setting) ValidityDigest.step)
      "main" (read later g).2 st a v edge.acts
    let memo := evalAll p.setting w before
    let some ref := call.info.refs.lookup "lengths" | throw "missing reference argument"
    let [t] := (tableCall before call.info op).targets | throw "missing range target"
    let some (.range _ es _) := contentIn memo (before.canon ref) | throw "missing evaluated range"
    let some base := w.place t.src.root | throw "missing array owner"
    let cells := [1, 2].map fun i => base.below ([0] ++ Layout.slotPath i)
    unless es == cells && t.src.ref == before.canon ref && t.target.selected w memo &&
        (t.place w memo).isNone && (callPlaces p.setting before call.info w b.store).isEmpty do
      throw "wrong slots, window operand or writes"
    let some (last, callee) := (rest.take j).reverse.findSome? (fun h => (atPoint h.prev).map (h.prev, ·))
      | throw "missing constructor frame"
    let some (.ok store _ (.ret [built])) := SuppliedCallStates.rowOf l last [] callee
      | throw "missing constructor result"
    let expected := rebox (.fullArray (List.replicate 3 (u64V 2)))
    unless b.store.get? base == some (.owned expected) &&
        built == rebox (L3.segmentsMake [2, 2] (.int 64 false 7)) &&
        store.get? base == b.store.get? base do throw "wrong segments or modified lengths"
    return ()
  throw "missing segment construction"

#eval show IO Unit from do
  if let .error why := inspectLengths segments then throw (IO.userError why)

end WindowSelections
