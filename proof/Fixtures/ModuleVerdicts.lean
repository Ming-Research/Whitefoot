import Fixtures.Probes

/-!
# Module judgments against the whole program's reports (#1063)

Chapter 6 judges a module on its own records and the interfaces it reaches
[MOD-8]. `ModuleReportSources` carries only a passing verdict to the whole
program, so no theorem says that a module the whole program accepts passes,
or that a rejected module gets the whole program's reports. These controls
compare the two on every module of every record probe, and of each
single-record probe rewritten across a module boundary in four ways:

- its nominals, interfaces and consts, or every declaration but `main`, move
  to another module's interface, with the functions' bodies in that module's
  implementation record;
- the other module is one of the program's own or a standard library module
  that the source bundle selects.

The rewritten program keeps the conformance case's verdict, so the case's
rule in the manifest is a reference beside the whole program's reports.
-/

namespace Kernel.Modules.Fixtures.ModuleVerdicts

open Kernel.Modules
open Kernel.Modules.Reader (stdDir)

private def judged (p : Program) (m : ModId) : List Kernel.Staged :=
  tagged (Kernel.chapter6Judgments fixtureParams l3Fixture) p m

/-- The reports that read every record of the program. -/
private def whole (p : Program) (m : ModId) : List Kernel.Staged :=
  (Kernel.type6Inventory fixtureParams l3Fixture p m).map (Stage.inventory, ·) ++
    (Kernel.moduleChecks fixtureParams l3Fixture p m (Kernel.Inventory.ofProgram fixtureParams l3Fixture p)
      p.nominals p.unitOrdinal).staged

private def line (rs : List Kernel.Staged) : String :=
  ", ".intercalate (rs.map fun (_, r) => s!"{r.rule} {r.site.file.2}:{r.site.start} {r.payload.take 3}")

/-- Each module of the unit whose judgments differ from the whole program's. -/
private def differing (label : String) (p : Program) : List String :=
  if p.unitModules.isEmpty then [s!"{label}: no unit"]
  else p.unitModules.filterMap fun m =>
    let a := judged p m
    let b := whole p m
    if a == b then none else some s!"{label} at {m.text}: [{line a}] but the whole program [{line b}]"

private def expectNone (bad : List String) : IO Unit :=
  unless bad.isEmpty do throw (IO.userError (s!"{bad.length} differ:\n" ++ "\n".intercalate bad))

/-! ## The probes as transcribed -/

private def transcribed : List Probe :=
  recordProbes ++ chapter6Probes ++ const2Programs ++ type9Programs ++ op16Programs

#eval expectNone (transcribed.flatMap fun pr => (pr.program.map (differing pr.id)).getD [])

/-! ## The probes across a module boundary -/

private inductive Moved where
  | types
  | allButMain

private def Moved.moves (w : Moved) (d : DeclView) : Bool :=
  match w with
  | .types => d.kind == .struct || d.kind == .enum || d.kind == .interface || d.kind == .constDecl
  | .allButMain => d.name != "main"

/-- A declaration written in record `f`, its parts at their own offsets. -/
private def inRecord (f : FileId) (d : DeclView) : DeclView :=
  { d with
    site := { d.site with file := f }
    fields := d.fields.map fun x => { x with site := { x.site with file := f } }
    members := d.members.map fun x => { x with site := { x.site with file := f } }
    entries := d.entries.map fun x => { x with site := { x.site with file := f } } }

private def published (f : FileId) (d : DeclView) : DeclView :=
  let d := inRecord f d
  let fields := d.fields.map fun x => { x with isPublic := !x.payload }
  if d.kind == .func then { d with isPublic := true, doc := true, body := false, stmts := [] }
  else { d with isPublic := true, fields }

/-- The interface and the implementation items of the module that takes the
moved declarations, and the items left to the case's record. A library
module writes its own package's `pkg` where the case writes `std`. -/
private def parts (w : Moved) (iface impl : FileId) (library : Bool) (target : String → Path)
    (items : List ItemView) : List ItemView × List ItemView × List ItemView :=
  let own (a : AliasView) : AliasView :=
    if library && a.path.root == .std then { a with path := { a.path with root := .pkg } } else a
  let aliases := items.filterMap fun | .aliasItem a => some (.aliasItem (own a)) | _ => none
  let moved := items.filterMap fun | .decl d => if w.moves d then some d else none | _ => none
  let names := moved.map fun d =>
    ItemView.aliasItem { name := d.name, upper := isTypeId d.name, path := target d.name, site := d.site }
  let kept := items.filter fun | .decl d => !w.moves d | _ => true
  let heads := kept.takeWhile fun | .decl _ => false | _ => true
  (aliases ++ moved.map (.decl <| published iface ·),
   aliases ++ (moved.filter (·.kind == .func)).map (.decl <| inRecord impl ·),
   heads ++ names ++ kept.drop heads.length)

private def impl : FileId := (["data"], "moved.wf")

/-- The case with `pkg::data` declaring what moved. -/
private def acrossModules (w : Moved) (file : FileId) (r : RecordView) : Program :=
  let (i, b, rest) := parts w dataIface impl false (fun n => pkgP ["data", n]) r.items
  moduleProgram [[], ["data"]] [file, rootIface, graphFile, dataIface, impl]
    { rows := [row ["data"] [stdP ["process"]], row [] [pkgP ["data"], stdP ["process"]]] }
    [(dataIface, { items := i }), (impl, { items := b }), (file, { r with items := rest }), (rootIface, {})]

private def library : ModId := ⟨stdDir, ["moved"]⟩
private def libraryImpl : FileId := (library.dir, "moved.wf")

/-- The case as a source bundle over a standard library whose module
`std::moved` declares what moved. The bundle's record is empty when
`selects` is false, so that nothing selects the library module. -/
private def acrossLibrary (w : Moved) (file : FileId) (r : RecordView) (selects : Bool := true) : Program :=
  let (i, b, rest) := parts w library.interfaceFile libraryImpl true (fun n => stdP ["moved", n]) r.items
  { host := { dirs := library.dir :: stdHost.dirs, files := library.interfaceFile :: libraryImpl :: stdHost.files }
    stdRoot := stdDir
    graphs := [(stdDir, { stdGraph with rows := stdGraph.rows ++ [row ["moved"] [pkgP ["process"]]] })]
    records := [(file, if selects then { r with items := rest } else {}), (library.interfaceFile, { items := i }),
                (libraryImpl, { items := b }), (processFile, processInterface)]
    main := .bundle [file] }

/-- The bundle cases, each with its record. -/
private def cases : List (Probe × FileId × RecordView) :=
  transcribed.filterMap fun pr => pr.program.bind fun p =>
    match p.main with
    | .bundle [f] => some (pr, f, p.view f)
    | _ => none

private def rewritten : List (Probe × String × Program) :=
  cases.flatMap fun (pr, f, r) =>
    [(pr, "module types", acrossModules .types f r), (pr, "module all", acrossModules .allButMain f r),
     (pr, "library types", acrossLibrary .types f r), (pr, "library all", acrossLibrary .allButMain f r)]

#eval expectNone (rewritten.flatMap fun (pr, how, p) => differing s!"{pr.id}, {how}" p)

/-- Whether chapter 6's module judgments give the case's verdict as it is
transcribed. The rest are rejected by chapter 5's PROG-5 or at an instance. -/
private def ownVerdict (pr : Probe) (rs : List Kernel.Staged) (rule : Option String) : Bool :=
  match pr.kind with
  | .accept => rs.isEmpty
  | .reject => rs.any fun (_, r) => some r.rule == rule

private def elsewhere (pr : Probe) : Bool :=
  !(pr.program.any fun p => ownVerdict pr (p.unitModules.flatMap (judged p)) pr.rule)

#guard ((cases.map (·.1)).filter elsewhere).map (·.id) ==
  ["stor8-neg-no-heap-names-box", "stor8-neg-no-heap-calls-allocating-row", "const1-neg-eval-overflow"]

-- What takes `Unit` here is computed only by the checks below. Every file that
-- imports this one would compute a plain value again as it loads.
/-- The rewritten programs that lose the case's verdict. A local name beside
a const of its module fails TYPE-6; beside an alias of the moved const it
fails MOD-4, whose judgment is chapter 5's. -/
private def changed (_ : Unit) : List String :=
  (rewritten.filter fun (pr, _) => !elsewhere pr).filterMap fun (pr, how, p) =>
    let aliased := pr.id == "type6-neg-local-beside-const"
    let rs := p.unitModules.flatMap fun m =>
      if aliased then (mod4 fixtureParams p m).map (Stage.inventory, ·) else judged p m
    if ownVerdict pr rs (if aliased then some "MOD-4" else pr.rule) then none
    else some s!"{pr.id}, {how}: {pr.rule} became [{line rs}]"

#eval expectNone (changed ())

-- The library module's reports do not depend on the bundle that asks: they
-- stay when nothing selects it.
#eval expectNone (cases.flatMap fun (pr, f, r) => [Moved.types, .allButMain].filterMap fun w =>
  let a := judged (acrossLibrary w f r) library
  let b := judged (acrossLibrary w f r (selects := false)) library
  if a == b then none else some s!"{pr.id}: selected [{line a}], not selected [{line b}]")
#guard cases.all fun (_, f, r) => [Moved.types, .allButMain].all fun w =>
  !(acrossLibrary w f r (selects := false)).unitModules.contains library
-- The comparison above includes modules with reports and modules without.
#guard (cases.filter fun (_, f, r) => !(judged (acrossLibrary .allButMain f r) library).isEmpty).length ≥ 20
#guard (cases.filter fun (_, f, r) => (judged (acrossLibrary .allButMain f r) library).isEmpty).length ≥ 10

/-! ## Facts that cross two interfaces

`leaf` declares `Raw`, `data` declares `Held { raw: Raw }` and the root
module uses `Held`. Only `Raw` differs, and the root module may not name
its module. -/

private def leafM : ModId := ⟨[], ["leaf"]⟩
private def leafI : FileId := leafM.interfaceFile

private def structAt (f : FileId) (name : String) (fields : List (String × TyW)) (a : Nat)
    (modifier : Modifier := .none) (gs : List Generic := []) : DeclView :=
  { kind := .struct, name, isPublic := isInterface f, modifier, header := { generics := gs },
    site := ⟨f, a, a + 9⟩,
    fields := (Modules.indexed fields).map fun (i, n, ty) =>
      { name := n, ty, site := ⟨f, a + 10 + 20 * i, a + 25 + 20 * i⟩ } }

private def named (q : Path) (args : List TyW := []) : TyW := .name q args.length :: args.flatten

/-- `leaf`'s and `data`'s interface items and the root module's items; the
private struct in each implementation record is named as the root's. -/
private def chain (leafItems dataItems rootItems : List ItemView) : Program :=
  let leafImpl : FileId := (leafM.dir, "a.wf")
  let mine (f : FileId) : RecordView := { items := [.decl (structAt f "Mine" [("v", tyN "Box" [tyP "u8"])] 0 .nodrop)] }
  moduleProgram [[], ["leaf"], ["data"]] [rootMain, rootIface, graphFile, leafI, leafImpl, dataIface, dataSign]
    { rows := [row ["leaf"] [], row ["data"] [pkgP ["leaf"]], row [] [pkgP ["data"]]] }
    [(leafI, { items := leafItems }), (leafImpl, mine leafImpl), (dataIface, { items := dataItems }),
     (dataSign, mine dataSign), (rootMain, { items := rootItems }), (rootIface, {})]

private def held : ItemView := .decl (structAt dataIface "Held" [("raw", named (pkgP ["leaf", "Raw"]))] 0)
private def raw (field : TyW) (modifier : Modifier := .none) : ItemView :=
  .decl (structAt leafI "Raw" [("v", field)] 0 modifier)

private def at_ (rs : List Kernel.Staged) : List (String × Site) := rs.map fun (_, r) => (r.rule, r.site)

/-- `fn same(left: Held, right: Held) -> result: Bool pure { return left == right; }`
beside `struct Mine { v: u8; }`, compared the same way. -/
private def comparesHeld (field : TyW) (modifier : Modifier := .none) : Program :=
  chain [raw field modifier] [held]
    [.decl (structAt rootMain "Mine" [("v", tyP "u8")] 0),
     comparing rootMain "same" (named (pkgP ["data", "Held"])) "==" (mainAt 122 135) (mainAt 48 112),
     comparing rootMain "mine" (tyN "Mine") "==" (mainAt 222 235) (mainAt 148 212)]

-- OP-16's equality type fails at a float or a `nocopy` part two interfaces
-- away, and at none of the private structs that share the name `Mine`.
#guard judged (comparesHeld (tyP "u32")) rootMod == []
#guard at_ (judged (comparesHeld (tyP "f64")) rootMod) == [("OP-7", mainAt 122 135)]
#guard at_ (judged (comparesHeld (tyP "u32") .nocopy) rootMod) == [("OP-7", mainAt 122 135)]
#eval expectNone ([comparesHeld (tyP "u32"), comparesHeld (tyP "f64"), comparesHeld (tyP "u32") .nocopy].flatMap
  (differing "comparesHeld"))

/-- `struct Holder { inner: Held; }`. -/
private def holdsHeld (field : TyW) : Program :=
  chain [raw field] [held] [.decl (structAt rootMain "Holder" [("inner", named (pkgP ["data", "Held"]))] 0)]

-- TYPE-9 finds the paged part two interfaces away.
#guard judged (holdsHeld (tyP "u64")) rootMod == []
#guard (judged (holdsHeld (tyN "Paged" [tyP "u64"])) rootMod).map (·.2.rule) == ["TYPE-9"]
#eval expectNone ([holdsHeld (tyP "u64"), holdsHeld (tyN "Paged" [tyP "u64"])].flatMap (differing "holdsHeld"))

/-- `struct S { w: Mid<S>; }` over `Mid<T> { inner: Wrap<T>; }` and
`Wrap<T> { value: field; }`. -/
private def cycleThrough (field : TyW) : Program :=
  let t : List Generic := [{ name := "T" }]
  chain [.decl (structAt leafI "Wrap" [("value", field)] 0 (gs := t))]
    [.decl (structAt dataIface "Mid" [("inner", named (pkgP ["leaf", "Wrap"]) [tyN "T"])] 0 (gs := t))]
    [.decl (structAt rootMain "S" [("w", named (pkgP ["data", "Mid"]) [tyN "S"])] 0)]

-- The cycle S, Mid<S>, Wrap<S>, Option<S>, S closes only through the root
-- module's instance. The root module reports it, at the first of its fields
-- in the bound unit's order [TYPE-2], which `leaf` declares.
#guard at_ (judged (cycleThrough (tyN "Option" [tyN "T"])) rootMod) == [("TYPE-2", ⟨leafI, 10, 25⟩)]
#guard [leafM, dataMod].all fun m => (judged (cycleThrough (tyN "Option" [tyN "T"])) m).isEmpty
-- `Box` holds its content behind a pair, so this chain is no cycle.
#guard judged (cycleThrough (tyN "Box" [tyN "T"])) rootMod == []
#eval expectNone ([cycleThrough (tyN "Option" [tyN "T"]), cycleThrough (tyN "Box" [tyN "T"])].flatMap
  (differing "cycleThrough"))

/-! ## The same chain in the library and in a bound package -/

private def baseM : ModId := ⟨stdDir, ["base"]⟩
private def xI : FileId := BundleSelection.x.interfaceFile

/-- The bundle compares `std::x::Held`, whose part `std::base` declares. -/
private def libraryChain (modifier : Modifier) : Program :=
  let p := BundleSelection.bundle
    [comparing stdBundleFile "same" (named (stdP ["x", "Held"])) "==" ⟨stdBundleFile, 122, 135⟩ ⟨stdBundleFile, 48, 112⟩]
  { p with records := [(stdBundleFile, p.view stdBundleFile),
      (xI, { items := [.decl (structAt xI "Held" [("raw", named (pkgP ["base", "Raw"]))] 0)] }),
      (baseM.interfaceFile, { items := [.decl (structAt baseM.interfaceFile "Raw" [("v", tyP "u32")] 0 modifier)] })] }

#guard (libraryChain .none).unitModules == BundleSelection.expected
#guard judged (libraryChain .none) rootMod == []
#guard at_ (judged (libraryChain .nocopy) rootMod) == [("OP-7", ⟨stdBundleFile, 122, 135⟩)]
#eval expectNone ([.none, .nocopy].flatMap fun k => differing "libraryChain" (libraryChain k))

/-- `package other = "library";` whose `x` holds a part of its `base`. -/
private def packageChain (modifier : Modifier) : Program :=
  let base : ModId := ⟨["library"], ["base"]⟩
  let x : ModId := ⟨["library"], ["x"]⟩
  { host := { dirs := [[], ["library"], base.dir, x.dir],
              files := [graphFile, rootIface, rootMain, (["library"], "modules.wfg"), base.interfaceFile, x.interfaceFile] }
    stdRoot := stdDir
    graphs := [([], { bindings := [{ name := "other", location := "library", site := default }],
                      rows := [row [] [⟨.ident "other", ["x"]⟩]] }),
               (["library"], { rows := [row ["base"] [], row ["x"] [pkgP ["base"]]] })]
    records := [(rootIface, {}),
      (rootMain, { items := [comparing rootMain "same" (named ⟨.ident "other", ["x", "Held"]⟩) "==" (mainAt 122 135) (mainAt 48 112)] }),
      (x.interfaceFile, { items := [.decl (structAt x.interfaceFile "Held" [("raw", named (pkgP ["base", "Raw"]))] 0)] }),
      (base.interfaceFile, { items := [.decl (structAt base.interfaceFile "Raw" [("v", tyP "u32")] 0 modifier)] })]
    main := .graph [] }

#guard (packageChain .none).unitModules.length == 3
#guard judged (packageChain .none) rootMod == []
#guard at_ (judged (packageChain .nocopy) rootMod) == [("OP-7", mainAt 122 135)]
#eval expectNone ([.none, .nocopy].flatMap fun k => differing "packageChain" (packageChain k))

end Kernel.Modules.Fixtures.ModuleVerdicts
