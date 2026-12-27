import Fixtures.Chapter6Testing
import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments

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
private def qualifierSite := cat 813 821
private def outerSite := cat 810 845
private def nestedSite := cat 823 842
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

private def pickDecl : ItemView :=
  unitGeneric "pick" [{ name := "T" }, { name := "N", kind := "const", ty := tyP "u64" }] 140

private def oneConst : TyW := [.const { left := .num 1 }]

/-- `fn pick::<…>` written as a raw argument of a nongeneric caller. -/
private def orderedRaw (args : List TyW) : Program :=
  constructed [takeDecl, pickDecl, rawIn (here "pick") args [], mainWith []]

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

private def forwardedMember (asEntry : Bool) (args : List TyW) (mismatch : Bool := false) : Program :=
  let source := .decl (ifaceView "Source"
    [{ name := "first", sig := unitSig, site := cat 36 40 },
     { name := "m", sig := unitSig, site := cat 41 46 }] (cat 31 35))
  let first := .decl (bindingView "A" "Source" []
    [{ member := "first", fn := here "f", site := cat 66 72 },
     { member := "m", fn := here "helper", targs := u8Args, site := cat 74 96 }] (cat 50 65))
  let sig := if mismatch then { unitSig with params := [{ name := "x", ty := tyP "u8" }] } else unitSig
  let receiver := .decl (ifaceView "I" [{ name := "m", sig := if asEntry then sig else unitSig,
                                          site := cat 20 30 }] (cat 10 19))
  let take := if asEntry then takeDecl
    else unitGeneric "take" [{ fnParam "callback" with fnSig := some sig }] 100
  let use := if asEntry then binding boundMember args else rawIn boundMember args []
  let main := if asEntry then mainWith [callStmt "take" [tyN "B"] 800]
    else mainWith [callStmt "caller" [] 800]
  constructed [receiver, source, unitGeneric "f" [] 140, unitGeneric "helper" [{ name := "T" }] 180,
    take, first, use, main]

private def typedCalls (p : Program) (owner target : String) : List Callee :=
  let p := p.typed fixtureParams l3Fixture
  let calls := ((p.view constructedFile).decls.find? (·.name == owner)).map (fun d => (d.typingIn Kernel.bundleModule).calls)
  (calls.getD []).filterMap fun c =>
    match c.callee with
    | .func q _ _ => if q == here target then some c.callee else none
    | _ => none

private def helperRef : DeclRef := .decl Kernel.bundleModule "helper"

private def forwardedTarget : Callee := .func (here "take") [] [.ref helperRef [[.head "u8" 0]] []]

private def forwardedEdges (p : Program) (owner : String) : List (List Kernel.L3.Argument) :=
  match (p.view constructedFile).decls.find? (·.name == owner) with
  | none => []
  | some d =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile d
    ((Kernel.L3.WrittenGraph.edgesOf sc).filter (·.dst == helperRef)).map (·.args)

private def forwardingCycle : Program :=
  let entry : BindEntry := { member := "m", fn := ⟨.here, ["B", "m"]⟩, site := cat 66 72 }
  let first := .decl (bindingView "A" "I" [] [entry] (cat 50 65))
  constructed [iface, first, binding boundMember [], mainWith []]

private def qualifiedFormal (args : List TyW) (precedingFormal : Bool := false) : Program :=
  let work := .decl (ifaceView "Work" [{ name := "run", sig := unitSig, site := cat 20 30 }] (cat 10 19))
  let app : Generic := { name := "Work", kind := "interface", group := some (here "Work") }
  let generics := if precedingFormal then [fnParam "p", app] else [app]
  let preceding : List TyW := if precedingFormal then [[.fnArg (here "p") 0]] else []
  let call := callStmt "recurse" (preceding ++ [.fnArg ⟨.here, ["Work", "run"]⟩ args.length :: args.flatten]) 800
  constructed [work, .decl { unitDecl "recurse" generics 780 [call] with rawArgSites := [(preceding.length, rawSite)] },
    mainWith []]

private def qualifiedInterface : Program :=
  let i := .decl (ifaceView "I" [{ name := "m", sig := unitSig, site := cat 20 30 }]
    (cat 10 19) [{ name := "T" }])
  let app : Generic := { name := "I", kind := "interface", group := some (here "I"), binders := ["T"] }
  let c := { callW (here "I") (cat 110 121) (member := some "m") with bare := [tyN "T"] }
  constructed [i, unitGeneric "caller" [app] 100 [stmt (.call c) (cat 110 122)], mainWith []]

private def valueSig : FnSigW :=
  { unitSig with params := [{ name := "x", ty := tyP "u8" }] }

private def memberReceiver (mismatch : Bool) : Program :=
  let receiver := .decl (ifaceView "Receiver"
    [{ name := "receive", sig := if mismatch then valueSig else unitSig, site := cat 204 220 }] (cat 200 203))
  let intro : Generic := { name := "Receiver", kind := "interface", group := some (here "Receiver") }
  let a := .decl (bindingView "A" "I" [] [{ member := "m", fn := here "f", site := cat 66 72 }] (cat 50 65))
  constructed [iface, receiver, a, unitGeneric "f" [] 140, unitGeneric "take" [intro] 100,
    rawIn boundMember [] [], mainWith []]

private def formalReceiver (mismatch : Bool) : Program :=
  let work := .decl (ifaceView "Work" [{ name := "run", sig := unitSig, site := cat 20 30 }] (cat 10 19))
  let app : Generic := { name := "Work", kind := "interface", group := some (here "Work") }
  let take := unitGeneric "take" [{ fnParam "callback" with fnSig := some (if mismatch then valueSig else unitSig) }] 100
  constructed [work, take, rawIn ⟨.here, ["Work", "run"]⟩ [] [app], mainWith []]

private def qualifiedApplication (written : TyW) (suffix : List TyW)
    (binders : List String := ["T", "U"]) : Program :=
  let work := .decl (ifaceView "Work" [{ name := "run", sig := unitSig, site := cat 20 30 }]
    (cat 10 19) [{ name := "X" }])
  let apps : List Generic := binders.map fun b =>
    { name := "Work", kind := "interface", group := some (here "Work"), binders := [b] }
  let w : TyW := .fnArg ⟨.here, ["Work", "run"]⟩ suffix.length 1 :: written ++ suffix.flatten
  let caller := { unitDecl "caller" apps 780 [callStmt "take" [w] 800] with
    rawArgSites := [(0, rawSite)]
    rawQualifierSites := [(0, qualifierSite)] }
  constructed [work, takeDecl, .decl caller, mainWith []]

private def nestedActual (mismatch : Bool) : Program :=
  let work := .decl (ifaceView "Work" [{ name := "run", sig := unitSig, site := cat 20 30 }]
    (cat 10 19) [{ name := "X" }])
  let intro : Generic :=
    { name := "Work", kind := "interface", group := some (here "Work"), binders := ["T"] }
  let wrapper := unitGeneric "wrapper" [{ fnParam "callback" with fnSig := some (if mismatch then valueSig else unitSig) }] 140
  let w : TyW := [.fnArg (here "wrapper") 1, .fnArg ⟨.here, ["Work", "run"]⟩ 0 1] ++ tyN "T"
  let caller := { unitDecl "caller" [intro] 780 [callStmt "take" [w] 800]
    with rawArgSites := [(0, outerSite), (1, nestedSite)] }
  constructed [work, takeDecl, wrapper, .decl caller, mainWith []]

private def parameterizedReceiver (receiver : String) : Program :=
  let sig := { unitSig with params := [{ name := "x", ty := tyN "X" }] }
  let work := .decl (ifaceView "Work" [{ name := "run", sig, site := cat 20 30 }]
    (cat 10 19) [{ name := "X" }])
  let intro (b : String) : Generic := { name := "Work", kind := "interface", group := some (here "Work"), binders := [b] }
  let w : TyW := .fnArg ⟨.here, ["Work", "run"]⟩ 0 1 :: tyN "T"
  let caller := { unitDecl "caller" [intro "T", intro "U"] 780 [callStmt "take" [tyN receiver, w] 800]
    with rawArgSites := [(0, rawSite)] }
  constructed [work, unitGeneric "take" [intro "V"] 100, .decl caller, mainWith []]

private def invalidBinding (name : String) : Program :=
  let a := .decl (bindingView "A" "I" [] [{ member := "bogus", fn := here "f", site := cat 66 72 },
    { member := "m", fn := here "f", site := cat 74 96 }] (cat 50 65))
  constructed [iface, a, takeDecl, unitGeneric "f" [] 140, rawIn ⟨.here, ["A", name]⟩ u8Args [], mainWith []]

private def missingBindingArgument : Program :=
  let i := .decl (ifaceView "I" [{ name := "m", sig := unitSig, site := cat 20 30 }]
    (cat 10 19) [{ name := "T" }])
  let a := .decl (bindingView "A" "I" [] [{ member := "m", fn := here "f", site := cat 66 72 }] (cat 50 65))
  constructed [i, a, takeDecl, unitGeneric "f" [] 140, rawIn boundMember u8Args [], mainWith []]

private def sourceRecordAdmits (p : Program) (owner : String) : Bool :=
  let record := p.view constructedFile
  (record.decls.find? (·.name == owner)).any fun d =>
    Kernel.L3.SourceRecord.shape d && Kernel.L3.SourceRecord.paths constructedFile record d

private def callsRequested (p : Program) (owner target : String) : List Kernel.L3.Argument :=
  match (p.view constructedFile).decls.find? (·.name == owner) with
  | none => []
  | some d =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile d
    d.writtenCalls.flatMap fun (i, c) =>
      if c.callee == here target then Kernel.L3.Discovery.targets Kernel.L3.FullArguments.read sc i c else []

private inductive Expected where
  | accept
  | reject (stage : Stage) (rule : String) (condition : Nat) (site : Site) (fields : List String)

private def extra (rule : String) (condition : Nat) (site : Site) (target : String) : Expected :=
  .reject .semantic rule condition site [target, "u8"]

private def examples : List (String × Program × Expected) :=
  [("f()", ordinaryCall [], .accept),
   ("f::<u8>()", ordinaryCall u8Args, extra "FN-2" 4 calleeSite "f"),
   ("f::<u8, u16>()", ordinaryCall [tyP "u8", tyP "u16"],
    .reject .semantic "FN-2" 4 calleeSite ["f", "u8", "u16"]),
   ("f::<EmptyBinding>()", emptyGroupCall, .reject .semantic "FN-2" 4 calleeSite ["f", "EmptyBinding"]),
   ("fn p", rawArgument "p" [], .accept),
   ("fn p::<u8>", rawArgument "p" u8Args, extra "FN-3" 9 rawSite "p"),
   ("fn f", rawArgument "f" [], .accept),
   ("fn f::<u8>", rawArgument "f" u8Args, extra "FN-3" 9 rawSite "f"),
   ("m = f;", bindingEntry "f" [], .accept),
   ("m = f::<u8>;", bindingEntry "f" u8Args, extra "FN-3" 9 entrySite "f"),
   ("fn A::m", forwardedMember false [], .accept),
   ("fn A::m::<u16>", forwardedMember false [tyP "u16"], .reject .semantic "FN-3" 9 rawSite ["A::m", "u16"]),
   ("m = A::m;", forwardedMember true [], .accept),
   ("m = A::m::<u16>;", forwardedMember true [tyP "u16"], .reject .semantic "FN-3" 9 entrySite ["A::m", "u16"]),
   ("mismatching raw receiver", forwardedMember false [] true,
    .reject .semantic "FN-4" 1 rawSite ["A::m", "parameter 0"]),
   ("mismatching binding receiver", forwardedMember true [] true,
    .reject .semantic "FN-4" 1 entrySite ["m", "parameter 0"]),
   ("matching interface receiver", memberReceiver false, .accept),
   ("mismatching interface receiver", memberReceiver true,
    .reject .semantic "FN-4" 1 rawSite ["A::m", "parameter 0"]),
   ("matching qualified formal", formalReceiver false, .accept),
   ("mismatching qualified formal", formalReceiver true,
    .reject .semantic "FN-4" 1 rawSite ["Work::run", "parameter 0"]),
   ("fn Work<T>::run", qualifiedApplication (tyN "T") [], .accept),
   ("fn Work<U>::run", qualifiedApplication (tyN "U") [], .accept),
   ("fn Work<T>::run::<u8>", qualifiedApplication (tyN "T") u8Args,
    .reject .semantic "FN-3" 9 rawSite ["Work<T>::run", "u8"]),
   ("fn Work<u8>::run", qualifiedApplication (tyP "u8") [] ["T"],
    .reject .semantic "FN-3" 3 qualifierSite ["Work<u8>", "the application names no introduction in scope"]),
   ("matching nested formal", nestedActual false, .accept),
   ("mismatching nested formal", nestedActual true,
    .reject .semantic "FN-4" 1 nestedSite ["Work<T>::run", "parameter 0"]),
   ("matching instantiated member signatures", parameterizedReceiver "T", .accept),
   ("mismatching instantiated member signatures", parameterizedReceiver "U",
    .reject .semantic "FN-4" 1 rawSite ["Work<T>::run", "parameter 0"]),
   ("binding member cycle", forwardingCycle, .reject .semantic "FN-3" 7 (cat 50 65) ["B", "A"]),
   ("fn Work::run", qualifiedFormal [], .accept),
   ("fn p, fn Work::run", qualifiedFormal [] true, .accept),
   ("fn Work::run::<u64>", qualifiedFormal [tyP "u64"], .reject .semantic "FN-3" 9 rawSite ["Work::run", "u64"]),
   ("fn helper::<T>", completeInstance "helper" [tyN "T"], .accept),
   ("fn helper", completeInstance "helper" [], .reject .semantic "FN-3" 6 rawSite ["helper", "0 of 1 arguments"]),
   ("fn pick::<u8, 1>", orderedRaw [tyP "u8", oneConst], .accept),
   ("I<T>::m()", qualifiedInterface, .accept),
   ("fn missing::<u8>", rawArgument "missing" u8Args,
    .reject .resolution "FN-3" 1 rawSite ["missing", "function argument", "function", "function parameter"]),
   ("m = p::<u8>;", bindingEntry "p" u8Args,
    .reject .resolution "FN-3" 1 entrySite ["p", "function argument", "function", "function parameter"]),
   ("m = takes_value;", bindingEntry "takes_value" [], .reject .semantic "FN-4" 1 entrySite ["m", "parameter 0"])]

private def agrees (expected : Expected) (verdict : Verdict) (reports : List Kernel.Staged) : Bool :=
  match expected, verdict with
  | .accept, .accept => true
  | .reject stage rule condition site fields, .reject r =>
    reports.contains (stage, r) && r.rule == rule && r.site == site &&
      r.payload == s!"condition {condition}" :: fields
  | _, _ => false

private def observe : String × Program × Expected → Bool × String
  | (label, p, expected) =>
    let verdict := runProbe p
    let reports := moduleReports fixtureParams l3Fixture p Kernel.bundleModule
    let stage : Option Stage := match verdict with
      | .reject r => (reports.find? (fun report => report.2 == r)).map Prod.fst
      | _ => none
    (agrees expected verdict reports, s!"{label}: {repr stage}, {repr verdict}")

private def verify : IO Unit := do
  let forwarding : Bool → String → String → Bool × String := fun asEntry owner label =>
    let p := forwardedMember asEntry []
    let calls := typedCalls p owner "take"
    let edges := forwardedEdges p owner
    (calls == [forwardedTarget] && decide (edges = [[.int 8 false]]), s!"{label}: calls {repr calls}, edges {repr edges}")
  let formal := typedCalls (qualifiedFormal []) "recurse" "recurse"
  let second := typedCalls (qualifiedFormal [] true) "recurse" "recurse"
  let takeRef : DeclRef := .decl Kernel.bundleModule "take"
  let requested := (callsRequested (forwardedMember false []) "caller" "take",
    callsRequested (forwardedMember true []) "main" "take", callsRequested (formalReceiver false) "caller" "take")
  let memberRequest : List Kernel.L3.Argument → Bool
    | [.function take [.function helper [.int 8 false]]] => take == takeRef && helper == helperRef
    | _ => false
  let formalRequest := match requested.2.2 with
    | [.function take [.fnParam 0]] => take == takeRef
    | _ => false
  let qualifiedSelection := ["T", "U"].zipIdx |>.all fun (binder, j) =>
    let p := qualifiedApplication (tyN binder) []
    typedCalls p "caller" "take" == [.func (here "take") [] [.formal j]] &&
      match callsRequested p "caller" "take" with
      | [.function take [.fnParam k]] => take == takeRef && k == j
      | _ => false
  let badTables := ["bogus", "m"].map fun name => moduleReports fixtureParams l3Fixture (invalidBinding name) Kernel.bundleModule
  let tableFault := (.semantic, Kernel.condRej "FN-3" 4 (cat 66 72) ["bogus", "unknown"])
  let tableFaultsOnly := badTables.all fun reports => reports.contains tableFault &&
    !reports.any fun (_, r) => r.rule == "FN-3" && r.payload.head? == some "condition 9"
  let malformed := moduleReports fixtureParams l3Fixture missingBindingArgument Kernel.bundleModule
  let badApplication := malformed.contains (.semantic, Kernel.condRej "FN-3" 3 (cat 50 65) ["I", "[type]", "[]"]) &&
    !malformed.any fun (_, r) => r.rule == "FN-3" && r.payload.head? == some "condition 9"
  let sourceRecords := [sourceRecordAdmits (qualifiedApplication (tyN "T") []) "caller",
    sourceRecordAdmits (forwardedMember false []) "caller",
    sourceRecordAdmits (forwardedMember true []) "B"]
  let results := examples.map observe ++
    [forwarding false "caller" "raw forwarding", forwarding true "main" "binding forwarding",
     (formal == [.func (here "recurse") [] [.formal 0]], s!"qualified formal: {repr formal}"),
     (second == [.func (here "recurse") [] [.formal 0, .formal 1]], s!"second qualified formal: {repr second}"),
     (memberRequest requested.1 && memberRequest requested.2.1 && formalRequest, s!"instance requests: {repr requested}"),
     (qualifiedSelection, "the written interface application selects its own formal"),
     (tableFaultsOnly, s!"invalid binding tables: {repr badTables}"),
     (badApplication, s!"invalid binding application: {repr malformed}"),
     (sourceRecords.all id, s!"source records for member uses: {sourceRecords}")]
  unless results.all Prod.fst do
    throw (IO.userError (String.intercalate "\n" (results.map Prod.snd)))

#eval verify

private def callerReports (p : Program) : List Kernel.Staged :=
  match (p.view constructedFile).decls.find? (·.name == "caller") with
  | none => []
  | some d =>
    Kernel.L3.argumentFaults (Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile d)

-- Written in the wrong order, the raw argument denotes no instance of
-- pick. FN-3 condition 6 judges it at the argument, with the expected and
-- written kinds in order; FN-2 condition 1 judges a call or a type.
#guard
  let p := orderedRaw [oneConst, tyP "u8"]
  let bad := (Stage.semantic, Kernel.condRej "FN-3" 6 rawSite ["pick", "[type, const]", "[const, type]"])
  let staged := moduleReports fixtureParams l3Fixture p Kernel.bundleModule
  (callerReports p).contains bad && staged.contains bad &&
    !staged.any fun (_, r) => r.rule == "FN-2" && r.site == rawSite

-- In order, neither rule reports at the argument.
#guard
  let p := orderedRaw [tyP "u8", oneConst]
  let staged := moduleReports fixtureParams l3Fixture p Kernel.bundleModule
  (callerReports p).isEmpty && !staged.any fun (_, r) => r.site == rawSite

end Kernel.Modules.Fixtures.ExtraGenericArguments
