import Fixtures.SuppliedCallStates
import Fixtures.LoopStretches

/-! # The former comparison on the first iteration of a source loop (#2265)

Use the linked operations for both the empty window and its first append.
Only the third content, which the former universal quantifier allowed,
is artificial. It has the window's descriptor and no slot sequence. -/

namespace Churn

open Kernel Fixture StatementInstances ArrivalMoments LoopStretches

private def program : SuppliedCallStates.Prog :=
  let elem := Kernel.Ty.int 64 false
  let win := Kernel.Ty.prelude "Slots" [elem] [.lit 4]
  { what := "churn"
    text := FirstCaseCorners.textOf [
      "fn churn(window: &Slots<u64, 4>) -> result: unit writes(window.last), writes(window.len), writes(window.next) {",
      "  for (k in 0_u64..2_u64) {",
      "    if window^.len == 0_u64 {",
      "      place_back(window: window, value: 1_u64);",
      "    } else {",
      "      let old = take_back(window: window);",
      "    }",
      "  }",
      "  return unit;",
      "}",
      "",
      "fn main() -> status: std::process::ExitStatus pure {",
      "  let r = slots_new::<u64, 4>();",
      "  churn(window: &r);",
      "  return std::process::exit_status(code: 0_u8);",
      "}"]
    picks := [("place_back", [win, elem], []), ("take_back", [win, elem], []), ("slots_new", [elem], [.lit 4])]
    tys := [("r", .owned win), ("window", .ref (.one win)), ("old", .owned elem), ("k", .owned elem)]
    parts := [("churn", [("window", { path := [], selection := .window "last" }),
                         ("window", { path := [], selection := .measure "len" }),
                         ("window", { path := [], selection := .window "next" })])]
    typed := fun prm => { prm with
      measure := fun _ s => if s.tokens.any (·.text == "len") then some (.word [Layout.len]) else none }
    env := SuppliedCallStates.ends 0 0 }

private def compareVisits (p : SuppliedCallStates.Prog) : Except String Unit := do
  let some l := p.linked | throw "missing link"
  let c := p.sym l
  let some (q, _, h, entering, input) := (headerInputs c (stateAt c p.derives)).find? (fun row => row.1.fn == "churn")
    | throw "missing loop input"
  let visits := (p.carried_ l c (p.run l)).filterMap fun k => do
    let f ← atPoint k.prev
    guard (headerBefore c c.table.length (SPt.of f.point) == some q)
    return arrivalRead p.setting ValidityDigest.ofTrace referentBinding (some k.records) [] f k.prev
  let a :: b :: _ := visits | throw s!"only {visits.length} visits"
  let loopInfo : Loop p.setting := ⟨q, h, entering⟩
  let some (r, ver) := entering.roots.find? (fun rv => (entering.formal? rv.1).isSome) | throw "missing formal"
  let some d := entering.formal? r | throw "missing observations"
  let some ref := a.capture d | throw "missing capture"
  let some ty := entering.tyOf ver | throw "missing type"
  let some before := captureContents a.store ref | throw "missing empty window"
  let some after := captureContents b.store ref | throw "missing appended window"
  let .agg hp tag fields := before | throw "missing descriptor"
  let slotless := Owned.agg hp tag (Parts.ofList (fields.toList.take 3))
  let pats := (h.writes.filter (·.1 == r)).map (·.2)
  let seen := observedEach entering d (a.inputs d) a.entry ty
  let agrees := fun o =>
    let over := headerOverlay p.setting (entering.projectionOf r).isSome slotless o ty pats
    decide (seen (some over) = seen (some o))
  unless agrees before && !agrees after do
    throw s!"slotless agreement {agrees before}, {agrees after}, replaces {h.replacesBinding r}"
  unless h.countsIn entering input && nextB loopInfo a b && unwrittenB loopInfo a b do
    throw s!"count {h.countsIn entering input}, next {nextB loopInfo a b}, kept {unwrittenB loopInfo a b}"

#eval show IO Unit from do
  if let .error why := compareVisits program then throw (IO.userError why)

end Churn
