import Fixtures.DeclaredPlaces
import Fixtures.FirstCaseStates
import Whitefoot.StateAcceptance

/-! Probe: what the checks of `StateAcceptance.lean` report of started calls (#1837). -/

namespace StartedCallsProbe

open Kernel Fixture

private def at_ (p : SPt) : String := s!"{p.fn} {p.pos}.{p.phase}"

private def report {σ : StateSetting} (prm : Params) (sp : SourceStateParams σ) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : String :=
  let states := statesOf c derives
  let calls := c.order.filterMap fun q =>
    match SymCode.into c q with
    | .continuation p before info _ =>
      some s!"{info.callee} at {at_ p}, owes {(info.owed []).length}, rejected {(callRejection derives (stateAt c derives p) before info).isSome}"
    | _ => none
  s!"flow {(incompleteFlow prm src c states).map fun p => at_ (SPt.of p)}; missing {(missingCalls prm sp src c).map fun (p, g) => (at_ p, g)}; " ++
  s!"unformed {(unformedCalls c states).map fun (p, g) => (at_ p, g)}; rejections {(callRejections c derives).map (·.site)}; calls {calls}"

private def division (code : SourceCodeK) : String :=
  match FirstCaseStates.divisionVerdict (codeSym code) with
  | none => "none"
  | some .accept => "accepted"
  | some (.reject r ..) => "rejected by " ++ r

private def first (code : SourceCodeK) : String :=
  report code.params (stateParamsOf code.params code.source) code.source (codeSym code) firstCaseDerives ++
    s!"; views {(sourceRejections code.params code.source firstCaseTyping).length}; division {division code}"

private def decls := "fn gate(x: u8) -> out: u8 pure waits contract {\n  ensures out <= x;\n  ensures out >= 5_u8;\n} {\n" ++
  "  if x < 5_u8 {\n    loop {\n      continue;\n    }\n  }\n  return x;\n}\n\n" ++
  "fn need(v: u8) -> r: u8 pure waits contract {\n  requires v >= 5_u8;\n} {\n  return v;\n}\n\n"

private def program (body : List String) : String :=
  decls ++ "fn start(a: u8) -> total: u8 pure waits {\n" ++ "".intercalate (body.map (· ++ "\n")) ++ "  return a;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure waits {\n  let total = start(a: 7_u8);\n" ++
  "  return std::process::exit_status(code: total);\n}\n"

private def written (text : String) : String :=
  match DeclaredPlaces.treeOf text with
  | none => "no tree"
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    report params (sourceParams src (fnInfos tree src d) d) src (DeclaredPlaces.symOf tree) srcDerives

private def cases : List (String × String) := [
  ("ordinary call unmet", written (program ["  let q = need(v: a);"])),
  ("bound unmet", written (program ["  let q = spawn need(v: a);", "  let t = q;"])),
  ("bound met", written (program ["  let b = 6_u8;", "  let q = spawn need(v: b);", "  let t = q;"])),
  ("met only at the join", written (program ["  let p = spawn gate(x: a);", "  let q = spawn need(v: a);", "  let s = p;", "  let t = q;"])),
  ("joined first", written (program ["  let p = spawn gate(x: a);", "  let s = p;", "  let q = spawn need(v: a);", "  let t = q;"])),
  ("statement unmet", written (program ["  spawn need(v: a);"])),
  ("statement met", written (program ["  let b = 6_u8;", "  spawn need(v: b);"])),
  ("first case", first firstCaseCode), ("guarded", first guardedDivisionCode), ("unguarded", first unguardedDivisionCode)]

#eval show IO Unit from throw (IO.userError ("\n".intercalate (cases.map fun (w, r) => s!"[{w}] {r}")))

end StartedCallsProbe
