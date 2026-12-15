import Whitefoot
import Fixtures.Chapter6

/-!
# A probe of #1050's research, removed after its run

Each `#guard` states the answer read from the model at `dc5159eea`. A
failing guard is a wrong reading. A `#guard_msgs` shows the actual verdict
when it differs.
-/

namespace Kernel.Modules.Fixtures

open Kernel.L3

private def pUnitSig : FnSigW := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }

private def pUnitFn (name : String) (a : Nat) (generics : List Generic := []) : DeclView :=
  fnView name { generics, results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.ret [.atom (lit "unit" "" (cat (a + 1) (a + 2)))]) (cat (a + 1) (a + 3))] (cat a (a + 4))

private def pCall (callee : String) (targs : List TyW) (a : Nat) : StmtW :=
  stmt (.call (callW (here callee) (cat a (a + 5)) [] targs)) (cat a (a + 6))

private def pMain (stmts : List StmtW) : DeclView :=
  mainView (stmts ++ [exitWith "0" (cat 300 330)]) (cat 290 299)

private def pVerdict : Verdict → String
  | .accept => "accept"
  | .reject r => r.rule
  | .input w => "input: " ++ w

private def pInsts (p : Program) (name : String) : List Inst :=
  let tp := p.typed fixtureParams l3Fixture
  (callsOf fixtureParams tp ⟨.decl bundleModule name, [], []⟩).filterMap fun
    | .inst j _ => some j
    | _ => none

private def pVisits (p : Program) (name : String) : Bool :=
  let tp := p.typed fixtureParams l3Fixture
  (closure fixtureParams tp (.decl bundleModule "main")).any (·.1.fn == .decl bundleModule name)

/-! ## P1: a function actual's own function argument -/

private def pNested (nested : Bool) : Program :=
  let applyFn (name : String) (n : Nat) : DeclView :=
    fnView name { generics := [{ name := "work", kind := "fn", fnSig := some pUnitSig }],
                  results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
      [stmt (.ret [.call (callW (here "work") (cat n (n + 3)))]) (cat n (n + 4))] (cat n (n + 5))
  let arg : TyW := (if nested then [.fnArg (here "inner") 1] else []) ++ [.fnArg (here "leaf") 0]
  constructed [.decl (pUnitFn "leaf" 10), .decl (applyFn "inner" 25), .decl (applyFn "outer" 35),
    .decl (pMain [pCall "outer" [arg] 60])]

/-- info: "accept" -/
#guard_msgs in #eval pVerdict (runProbe (pNested false))
/-- info: "accept" -/
#guard_msgs in #eval pVerdict (runProbe (pNested true))
#guard pVisits (pNested false) "leaf"
#guard pVisits (pNested true) "inner"
#guard !pVisits (pNested true) "leaf"

/-! ## P2: two bindings that differ only in their entry -/

private def pTaggedMain : DeclView :=
  pMain [pCall "f" [tyN "Tag" [tyN "B1"]] 60, pCall "f" [tyN "Tag" [tyN "B2"]] 70]

private def pTagDecls : List ItemView :=
  let i := ifaceView "I" [{ name := "run", sig := pUnitSig, site := cat 2 5 }] (cat 1 6)
  let tagHeader : Sig := { generics := [{ name := "I", kind := "interface", group := some (here "I") }] }
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 7 12, header := tagHeader }
  let bind (n h : String) (a : Nat) :=
    bindingView n "I" [] [{ member := "run", fn := here h, site := cat (a + 2) (a + 6) }] (cat a (a + 8))
  [.decl i, .decl tag, .decl (pUnitFn "h1" 13), .decl (pUnitFn "h2" 18), .decl (bind "B1" "h1" 30),
    .decl (bind "B2" "h2" 40)]

private def pTagged : Program :=
  constructed (pTagDecls ++ [.decl (pUnitFn "f" 50 [{ name := "T" }]), .decl pTaggedMain])

/-- info: "accept" -/
#guard_msgs in #eval pVerdict (runProbe pTagged)
#guard
  match (pInsts pTagged "main").filter (·.fn == .decl bundleModule "f") with
  | [a, b] => a == b
  | _ => false
#guard
  let sc := NameScope.of fixtureParams l3Fixture pTagged bundleModule constructedFile pTaggedMain
  let one := (elabTy sc (some 0) (cat 60 65) (tyN "Tag" [tyN "B1"])).toOption
  one.isSome && one == (elabTy sc (some 0) (cat 60 65) (tyN "Tag" [tyN "B2"])).toOption

/-! ## P3: a binding entry's function, by lookup and by resolveFn -/

private def pShadowedBinding : DeclView :=
  { bindingView "B" "I" [] [{ member := "run", fn := here "h", site := cat 32 36 }] (cat 30 38) with
    header := { generics := [{ name := "h", kind := "fn", fnSig := some pUnitSig }] } }

#guard
  let i := ifaceView "I" [{ name := "run", sig := pUnitSig, site := cat 2 5 }] (cat 1 6)
  let p := constructed [.decl i, .decl (pUnitFn "h" 13), .decl pShadowedBinding]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile pShadowedBinding
  (match lookup sc (fnArgUse (here "h") none (cat 32 36)) with
   | .error _ => true
   | .ok _ => false) &&
  resolveFn fixtureParams p bundleModule constructedFile (here "h") == some (.decl bundleModule "h")

/-! ## P4: a type parameter beside a binding of one spelling -/

private def pOverlapF : DeclView :=
  fnView "f" { generics := [{ name := "B" }], results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [pCall "g" [tyN "B"] 60, stmt (.ret [.atom (lit "unit" "" (cat 70 74))]) (cat 70 75)] (cat 50 55)

#guard
  let i := ifaceView "I" [] (cat 1 6) [{ name := "T" }]
  let b := bindingView "B" "I" [tyP "u8"] [] (cat 10 20)
  let p := constructed [.decl i, .decl b, .decl (pUnitFn "g" 22 [{ name := "U" }]), .decl pOverlapF]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile pOverlapF
  (match groupTarget sc (some 0) (cat 60 65) (here "B") with
   | some (.binding _ _) => true
   | _ => false) &&
  (elabTy sc (some 0) (cat 60 65) (tyN "B")).toOption == some (Ty.param 0)

/-! ## P5: a form whose Placement cell is none, as a call's type argument -/

private def pRunArg (arg : TyW) : Program :=
  let s : DeclView := { kind := .struct, name := "S", site := cat 1 6, header := { generics := [{ name := "T" }] } }
  constructed [.decl s, .decl (pUnitFn "f" 10 [{ name := "T" }]), .decl (pMain [pCall "f" [arg] 60])]

/-- info: "accept" -/
#guard_msgs in #eval pVerdict (runProbe (pRunArg (tyN "S" [tyP "u8"])))
/-- info: "accept" -/
#guard_msgs in #eval pVerdict (runProbe (pRunArg (tyN "Run" [tyP "u8"])))
/-- info: "accept" -/
#guard_msgs in #eval pVerdict (runProbe (pRunArg (tyN "S" [tyN "Run" [tyP "u8"]])))
#guard ((moduleStaged fixtureParams l3Fixture (pRunArg (tyN "S" [tyN "Run" [tyP "u8"]])) bundleModule).filter
  (·.2.rule == "TYPE-8")).isEmpty

/-! ## P6: an interface whose header holds a group -/

private def pGroupHeaderMain : DeclView := pMain [pCall "take" [tyN "B"] 60]

private def pGroupHeader : Program :=
  let j := ifaceView "J" [] (cat 1 4)
  let i := ifaceView "I" [] (cat 5 9) [{ name := "J", kind := "interface", group := some (here "J") }]
  let c := bindingView "C" "J" [] [] (cat 10 14)
  let b := bindingView "B" "I" [tyN "C"] [] (cat 15 20)
  let take := pUnitFn "take" 22 [{ name := "I", kind := "interface", group := some (here "I") }]
  constructed [.decl j, .decl i, .decl c, .decl b, .decl take, .decl pGroupHeaderMain]

/-- info: "accept" -/
#guard_msgs in #eval pVerdict (runProbe pGroupHeader)
#guard
  let sc := NameScope.of fixtureParams l3Fixture pGroupHeader bundleModule constructedFile pGroupHeaderMain
  let (xs, errors) := expandArgs sc (some 0) (cat 60 65) [tyN "B"]
  xs.isNone && errors.isEmpty

/-! ## P7: a misapplied nominal in a binding's application -/

private def pMisfitBinding : DeclView := bindingView "B" "I" [tyN "Tag" [tyP "u8", tyP "u8"]] [] (cat 15 30)

private def pMisfitMain : DeclView := pMain [pCall "f" [tyN "B"] 60]

#guard
  let i := ifaceView "I" [] (cat 1 6) [{ name := "T" }]
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 7 12, header := { generics := [{ name := "U" }] } }
  let p := constructed [.decl i, .decl tag, .decl pMisfitBinding, .decl (pUnitFn "f" 40 [{ name := "T" }]),
    .decl pMisfitMain]
  let scOf (d : DeclView) := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  (argumentFaults (scOf pMisfitBinding)).any (·.2.rule == "FN-2") &&
  (argumentFaults (scOf pMisfitMain)).isEmpty &&
  (expandArgs (scOf pMisfitMain) (some 0) (cat 60 65) [tyN "B"]).1.isSome

/-! ## P8: a binding named in its own entry's arguments -/

private def pEntryCycle : Program :=
  let i := ifaceView "I" [{ name := "run", sig := pUnitSig, site := cat 2 5 }] (cat 1 6) [{ name := "T" }]
  let pick := pUnitFn "pick" 10 [{ name := "T" }, { name := "g", kind := "fn", fnSig := some pUnitSig }]
  let b := bindingView "B" "I" [tyP "u8"]
    [{ member := "run", fn := here "pick", site := cat 22 30, targs := [tyN "B"] }] (cat 20 32)
  constructed [.decl i, .decl pick, .decl b, .decl (pMain [])]

#guard (bindingCycleFaults fixtureParams l3Fixture pEntryCycle bundleModule).isEmpty
/-- info: "accept" -/
#guard_msgs in #eval pVerdict (runProbe pEntryCycle)

/-! ## P9: a value of `Tag<B2>` passed where `Tag<B1>` is declared -/

private def pTagMismatch (arg : String) : Program :=
  let takeTag := fnView "take_tag"
    { params := [{ name := "x", ty := tyN "Tag" [tyN "B1"] }], results := [{ name := "r", ty := tyP "unit" }],
      row := [.lit "pure"] }
    [stmt (.ret [.atom (lit "unit" "" (cat 51 55))]) (cat 51 56)] (cat 50 51)
  let build := stmt (.letE "t" (.call { callee := here "Tag", bare := [tyN arg], site := cat 60 66 })) (cat 58 67)
  let pass := stmt (.call (callW (here "take_tag") (cat 68 78) [("x", mv "t" (cat 70 71))])) (cat 68 79)
  constructed (pTagDecls ++ [.decl takeTag, .decl (pMain [build, pass])])

/-- info: "accept" -/
#guard_msgs in #eval pVerdict (runProbe (pTagMismatch "B1"))
/-- info: "accept" -/
#guard_msgs in #eval pVerdict (runProbe (pTagMismatch "B2"))

end Kernel.Modules.Fixtures
