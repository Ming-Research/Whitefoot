import Fixtures.Chapter6Testing

/-! Verdicts for written generic arguments on an already selected callable.
The records below give the written arguments and their sites to the same
chapter 6 and module judgments used by the other conformance probes. -/

namespace Kernel.Modules.Fixtures.ExtraGenericArguments

open Kernel.Modules
open Kernel.Modules.Fixtures.Chapter6Testing

private def u8Args : List TyW := [tyP "u8"]

private def fnParam (name : String) : Generic :=
  { name, kind := "fn", fnSig := some unitSig }

private def calleeSite := cat 800 801
private def rawSite := cat 810 830
private def entrySite := cat 312 335

private def ordinaryCall (args : List TyW) : Program :=
  let c := { callW (here "f") (cat 800 814) [] args with calleeSite := some calleeSite }
  constructed [unitGeneric "f" [] 100, mainWith [stmt (.call c) (cat 800 815)]]

private def emptyGroupCall : Program :=
  let c := { callW (here "f") (cat 800 814) [] [tyN "EmptyBinding"] with calleeSite := some calleeSite }
  constructed [.decl (ifaceView "Empty" [] (cat 10 19)),
    .decl (bindingView "EmptyBinding" "Empty" [] [] (cat 30 59)),
    unitGeneric "f" [] 100, mainWith [stmt (.call c) (cat 800 815)]]

private def rawCall (target : Path) (args : List TyW) : StmtW :=
  callStmt "take" [.fnArg target args.length :: args.flatten] 800

private def rawIn (target : Path) (args : List TyW) (generics : List Generic) : ItemView :=
  .decl { unitDecl "caller" generics 780 [rawCall target args] with rawArgSites := [(0, rawSite)] }

private def takeDecl := unitGeneric "take" [fnParam "callback"] 100

private def rawArgument (target : String) (args : List TyW) : Program :=
  constructed [takeDecl, unitGeneric "f" [] 140, rawIn (here target) args [fnParam "p"], mainWith []]

private def completeInstance (target : String) (args : List TyW) : Program :=
  constructed [takeDecl, unitGeneric "helper" [{ name := "T" }] 140,
    rawIn (here target) args [{ name := "T" }], mainWith [callStmt "caller" u8Args 800]]

private def iface : ItemView :=
  .decl (ifaceView "I" [{ name := "m", sig := unitSig, site := cat 20 30 }] (cat 10 19))

private def binding (target : Path) (args : List TyW) : ItemView :=
  .decl (bindingView "B" "I" [] [{ member := "m", fn := target, targs := args, site := entrySite }]
    (cat 300 311))

private def bindingEntry (target : String) (args : List TyW) : Program :=
  constructed [iface, unitGeneric "f" [] 140, unitGeneric "caller" [fnParam "p"] 180,
    unitGeneric "takes_value" [] 220 [] [{ name := "x", ty := tyP "u8" }],
    binding (here target) args, mainWith []]

private def boundMember := (⟨.here, ["A", "m"]⟩ : Path)

private def forwardedMember (asEntry : Bool) (args : List TyW) : Program :=
  let first := .decl (bindingView "A" "I" [] [{ member := "m", fn := here "f", site := cat 66 72 }]
    (cat 50 65))
  let use := if asEntry then binding boundMember args else rawIn boundMember args []
  let main := if asEntry then mainWith [callStmt "take" [tyN "B"] 800]
    else mainWith [callStmt "caller" [] 800]
  constructed [iface, unitGeneric "f" [] 140, takeDecl, first, use, main]

private def forwardedCalls (asEntry : Bool) : List Callee :=
  let p := (forwardedMember asEntry []).typed fixtureParams l3Fixture
  let owner := if asEntry then "main" else "caller"
  let calls := ((p.view constructedFile).decls.find? (·.name == owner)).map DeclView.calls
  (calls.getD []).filterMap fun c =>
    match c.callee with
    | .func q _ _ => if q == here "take" then some c.callee else none
    | _ => none

private def forwardedTarget : Callee := .func (here "take") [] [.ref (.decl Kernel.bundleModule "f") [] []]

private def qualifiedInterface : Program :=
  let i := .decl (ifaceView "I" [{ name := "m", sig := unitSig, site := cat 20 30 }]
    (cat 10 19) [{ name := "T" }])
  let app : Generic := { name := "I", kind := "interface", group := some (here "I"), binders := ["T"] }
  let c := { callW (here "I") (cat 110 121) (member := some "m") with bare := [tyN "T"] }
  constructed [i, unitGeneric "caller" [app] 100 [stmt (.call c) (cat 110 122)], mainWith []]

private inductive Expected where
  | accept
  | reject (stage : Stage) (rule : String) (condition : Nat) (site : Site) (fields : List String)

private def extra (rule : String) (condition : Nat) (site : Site) (target : String) : Expected :=
  .reject .semantic rule condition site [target, "u8"]

private def examples : List (String × Program × Expected) :=
  [("f()", ordinaryCall [], .accept),
   ("f::<u8>()", ordinaryCall u8Args, extra "FN-2" 4 calleeSite "f"),
   ("f::<EmptyBinding>()", emptyGroupCall, .reject .semantic "FN-2" 4 calleeSite ["f", "EmptyBinding"]),
   ("fn p", rawArgument "p" [], .accept),
   ("fn p::<u8>", rawArgument "p" u8Args, extra "FN-3" 9 rawSite "p"),
   ("fn f", rawArgument "f" [], .accept),
   ("fn f::<u8>", rawArgument "f" u8Args, extra "FN-3" 9 rawSite "f"),
   ("m = f;", bindingEntry "f" [], .accept),
   ("m = f::<u8>;", bindingEntry "f" u8Args, extra "FN-3" 9 entrySite "f"),
   ("fn A::m", forwardedMember false [], .accept),
   ("fn A::m::<u8>", forwardedMember false u8Args, extra "FN-3" 9 rawSite "A::m"),
   ("m = A::m;", forwardedMember true [], .accept),
   ("m = A::m::<u8>;", forwardedMember true u8Args, extra "FN-3" 9 entrySite "A::m"),
   ("fn helper::<T>", completeInstance "helper" [tyN "T"], .accept),
   ("fn helper", completeInstance "helper" [], .reject .semantic "FN-3" 6 rawSite ["helper"]),
   ("I<T>::m()", qualifiedInterface, .accept),
   ("fn missing::<u8>", rawArgument "missing" u8Args, .reject .resolution "FN-3" 1 rawSite ["missing"]),
   ("m = p::<u8>;", bindingEntry "p" u8Args, .reject .resolution "FN-3" 1 entrySite ["p"]),
   ("m = takes_value;", bindingEntry "takes_value" [], .reject .semantic "FN-4" 1 entrySite ["m"])]

private def agrees (expected : Expected) (verdict : Verdict) (reports : List Kernel.Staged) : Bool :=
  match expected, verdict with
  | .accept, .accept => true
  | .reject stage rule condition site fields, .reject r =>
    reports.contains (stage, r) && r.rule == rule && r.site == site &&
      r.payload.head? == some s!"condition {condition}" && fields.all r.payload.contains
  | _, _ => false

private def observe : String × Program × Expected → Bool × String
  | (label, p, expected) =>
    let verdict := runProbe p
    let reports := Kernel.moduleStaged fixtureParams l3Fixture p Kernel.bundleModule
    let stage : Option Stage := match verdict with
      | .reject r => (reports.find? (fun report => report.2 == r)).map Prod.fst
      | _ => none
    (agrees expected verdict reports, s!"{label}: {repr stage}, {repr verdict}")

private def verify : IO Unit := do
  let actuals := [("raw forwarding", forwardedCalls false), ("binding forwarding", forwardedCalls true)]
  let selections := actuals.map fun (label, calls) =>
    (calls == [forwardedTarget], s!"{label}: {repr calls}")
  let results := examples.map observe ++ selections
  unless results.all Prod.fst do
    throw (IO.userError (String.intercalate "\n" (results.map Prod.snd)))

#eval verify

end Kernel.Modules.Fixtures.ExtraGenericArguments
