import Fixtures.Chapter6Testing
import Fixtures.TypeInterface

/-! # Selected declarations after #1269 -/

namespace Kernel.Modules.Fixtures.ScopeSelection

open Kernel
open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

private def clean (p : Program) : Bool :=
  let t := p.typed fixtureParams l3Fixture
  match boundUnit t with
  | .ok u => (u.modules.flatMap (tagged (chapter5Judgments fixtureParams ++
      chapter6Judgments fixtureParams l3Fixture) t)).isEmpty
  | _ => false

private def scope (p : Program) (d : DeclView) : NameScope :=
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def values (p : Program) (d : DeclView) : List Ty :=
  valueTypes (typeDecl (scope p d) (Inventory.ofProgram fixtureParams l3Fixture p)).2

-- Declaration membership is proved separately by its index in moduleDecls.
-- This avoids requiring decidable equality of whole declaration records.
private def admitted (p : Program) : Bool :=
  clean p && MemberScope.sourceRecords p && decide (bundleModule ∈ p.unitModules)

private theorem selector : ∃ sel, SelectsByContent sel := by
  classical
  let pick (P : Rejection → Prop) : Option Rejection :=
    if h : ∃ r, P r then some (Classical.choose h) else none
  refine ⟨fun xs => pick (fun r => ∃ s, (s, r) ∈ xs), ?_, ?_, ?_⟩
  · intro xs ys perm
    apply congrArg pick
    funext r
    exact propext (exists_congr fun _ => perm.mem_iff)
  · intro xs r eq
    dsimp only [pick] at eq
    split at eq <;> try contradiction
    rename_i h
    cases eq
    exact Classical.choose_spec h
  · intro xs
    dsimp only [pick]
    split
    · rename_i h
      obtain ⟨r, s, mem⟩ := h
      constructor
      · intro eq; cases eq
      · intro eq; rw [eq] at mem; contradiction
    · rename_i h
      constructor
      · intro _
        cases xs with
        | nil => rfl
        | cons pair _ => exact False.elim (h ⟨pair.2, pair.1, List.mem_cons_self⟩)
      · intro _; rfl

private theorem passed {p : Program} (h : clean p = true) :
    ∃ sel u, L3.RawModulesPass fixtureParams l3Fixture sel p u := by
  obtain ⟨sel, valid⟩ := selector
  simp only [clean] at h
  split at h <;> try contradiction
  rename_i u bound
  refine ⟨sel, u, valid, bound, ?_⟩
  have empty := List.isEmpty_iff.mp h
  have noReport := (valid.2.2 []).mpr rfl
  simp only [unitVerdicts, empty, List.filter_nil, List.nil_append, noReport]
  apply List.findSome?_eq_none_iff.mpr
  intro m hm
  rw [List.flatMap_eq_nil_iff.mp empty m hm]
  exact noReport

open Kernel.Modules.Reader (stdDir)

private def snap : ModId := ⟨stdDir, ["snapshot"]⟩
private def snapFile : FileId := (stdDir ++ ["snapshot"], "module.wfm")
private def callMain : DeclView :=
  mainView [stmt (.letE "x" (.call (callW (stdP ["snapshot", "make"]) (cat 800 820)))) (cat 795 821),
    exitWith "0" (cat 900 930)] (cat 780 790)
private def invalid (inv : Inventory) (id : DeclId) (ts : List Ty) : Bool :=
  match inv.find? id with
  | none => true
  | some decl => decide (ts.length ≠ decl.tparams.length)

private def missing (p : Program) (d : DeclView) : Bool :=
  admitted p && (values p d).any fun
    | .named id ts _ => invalid (Inventory.ofProgram fixtureParams l3Fixture p) id ts
    | _ => false

example (p : Program) (d : DeclView) (hd : (constructedFile, d) ∈ moduleDecls p bundleModule)
    (empty : p.untyped.records = p.records) (h : missing p d = true) : ¬ ScopeTypeSources := by
  simp only [missing, admitted, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ok, syntaxOk⟩, hm⟩, mem⟩ := h
  obtain ⟨sel, u, pass⟩ := passed ok
  obtain ⟨t, ht, absent⟩ := List.any_eq_true.mp mem
  intro scopes
  have result := scopes fixtureParams l3Fixture sel p u ⟨pass, MemberScope.formatOf empty syntaxOk⟩ fixture_rows bundleModule hm constructedFile d hd
  have applied := (result.1 t ((L3.valueType_iff _ _).mpr ht)).1
  cases t <;> try contradiction
  rename_i id ts cs
  change invalid (Inventory.ofProgram fixtureParams l3Fixture p) id ts = true at absent
  obtain ⟨_, found, arity, _⟩ := (L3.applied_named.mp applied).1
  simp [invalid, found, arity] at absent

-- MOD-5 resolves the prefix of the callable. The bundle's longest
-- registered prefix can instead be a child named after the callable.
private def child (name : String) : ModId := ⟨stdDir, ["snapshot", name]⟩
private def token (f : FileId) : ItemView :=
  .decl { kind := .struct, name := "Token", isPublic := true, site := ⟨f, 0, 10⟩ }
private def bundle (n : String) (r : RecordView) (extra : List (FileId × RecordView)) : Program :=
  { stdRowsBundle (stdRows ++ [(["snapshot", n], [])]) with
    records := [(constructedFile, r), (processFile, processInterface)] ++ extra
    main := .bundle [constructedFile] }

private def direct : Program :=
  bundle "make"
    { items := caseAliases (cat 0 1) (cat 1 2) ++ [.decl callMain]
      uses := [useAt constructedFile (.path .callable (stdP ["snapshot", "make"])) 800 820] }
    [(snapFile, { items := [token snapFile,
      .decl { kind := .func, name := "make", doc := true, isPublic := true, site := ⟨snapFile, 12, 40⟩,
              header := { results := [{ name := "result", ty := tyN "Token" }], row := [.lit "pure"] } }] })]

example : direct.untyped.records = direct.records := rfl
example : (constructedFile, callMain) ∈ moduleDecls direct bundleModule :=
  List.mem_iff_getElem?.mpr ⟨0, rfl⟩
#guard MemberScope.sourceRecords direct
#guard !direct.unitModules.contains snap && direct.unitModules.contains (child "make")
#guard clean direct
#guard (values direct callMain).contains (.named (.program snap "Token") [] [])
#guard missing direct callMain

-- The alias names the parent. A qualified interface path through that
-- alias can name a public interface in a child not listed by the parent.
private def memberPath : Path := ⟨.ident "s", ["child", "I"]⟩
private def memberCall := callW memberPath (cat 110 115) (member := some "get")
private def memberReader := unitDecl "take"
  [{ name := "I", kind := "interface", group := some memberPath }]
  100 [stmt (.letE "x" (.call memberCall)) (cat 102 116)]
private def member : Program :=
  let f := (child "child").interfaceFile
  let i := ifaceView "I"
    [{ name := "get", site := ⟨f, 12, 19⟩,
       sig := { results := [{ name := "r", ty := tyN "Token" }], row := [.lit "pure"] } }] ⟨f, 5, 9⟩
  bundle "child"
    { items := caseAliases (cat 0 1) (cat 1 2) ++
        [.aliasItem { name := "s", upper := false, path := stdP ["snapshot"], site := cat 3 10 },
         .decl memberReader, mainWith []]
      uses := [sigUse constructedFile memberPath 100 101, useAt constructedFile (.path .typeName memberPath) 110 115] }
    [(f, { items := [token f, .decl { i with isPublic := true, doc := true }] })]

example : member.untyped.records = member.records := rfl
example : (constructedFile, memberReader) ∈ moduleDecls member bundleModule :=
  List.mem_iff_getElem?.mpr ⟨0, rfl⟩
#guard MemberScope.sourceRecords member
#guard member.unitModules.contains snap && !member.unitModules.contains (child "child")
#guard clean member
#guard (values member memberReader).contains (.named (.program (child "child") "Token") [] [])
#guard missing member memberReader

-- A distinct domain can have the same spelling in a hand-built view.
-- Both records are selected. Which file supplies the function result?
private def other : FileId := ([], "other.wf")
private def callsLocal : DeclView :=
  unitDecl "take" [] 100 [stmt (.letE "x" (.call (callW (here "supply") (cat 110 115)))) (cat 102 116)]
private def supply : DeclView :=
  fnView "supply" mainSig [exitWith "0" ⟨other, 50, 80⟩] ⟨other, 10, 30⟩
private def twoFiles (earlier : String) : Program :=
  let first : RecordView := { items := [
    .aliasItem { name := "ExitStatus", upper := true, path := stdP ["snapshot", "Parcel"], site := cat 1 4 },
    .decl { kind := .struct, name := earlier, site := cat 5 10 }, .decl callsLocal] }
  let second : RecordView :=
    { items := caseAliases ⟨other, 0, 2⟩ ⟨other, 2, 4⟩ ++ [.decl supply, mainWith []] }
  let extra : RecordView := { items := [.decl {
    kind := .struct, name := "Parcel", isPublic := true, site := ⟨snapFile, 0, 8⟩,
    header := { generics := [{ name := "T" }] } }] }
  { bundleProgram constructedFile first [(other, second), (snapFile, extra)] with
    main := .bundle [constructedFile, other] }

example : (twoFiles "supply").untyped.records = (twoFiles "supply").records := rfl
example : (constructedFile, callsLocal) ∈ moduleDecls (twoFiles "supply") bundleModule :=
  List.mem_iff_getElem?.mpr ⟨1, rfl⟩
#guard MemberScope.sourceRecords (twoFiles "supply")
#guard clean (twoFiles "supply")
#guard missing (twoFiles "supply") callsLocal
#guard admitted (twoFiles "Other")
#guard (values (twoFiles "Other") callsLocal).contains (.named (.host "std::process::ExitStatus") [] [])
#guard !missing (twoFiles "Other") callsLocal
#guard (values (twoFiles "supply") callsLocal).contains (.named (.program snap "Parcel") [] [])
#guard ((Inventory.ofProgram fixtureParams l3Fixture (twoFiles "supply")).find? (.program snap "Parcel")).any
  fun d => d.tparams.length == 1

-- A hand-built bundle can carry a binding for the library directory
-- in graphAt []. Alias resolution reads this binding. Only a std root
-- selects a library module for the bundle.
private def reader : DeclView :=
  unitDecl "take" [] 100 [stmt (.letE "x" (.atom (rd "item" (cat 110 114)))) (cat 102 115)]

private def library : ModId := ⟨["lib"], ["snapshot"]⟩
private def imported (root : Root) : Program :=
  let f := library.interfaceFile
  let item := constIn f true "item" (tyN "Token") [.construct (here "Token") [] none []] 20
  let dirs := stdRows.map (fun r => ["lib"] ++ r.1)
  let first : RecordView := { items := caseAliases (cat 0 1) (cat 1 2) ++
    [.aliasItem { name := "item", upper := false, path := ⟨root, ["snapshot", "item"]⟩, site := cat 3 5 },
     .decl reader, mainWith []] }
  { host := { dirs := ["lib"] :: ["lib", "collections"] :: dirs,
              files := (["lib"], "modules.wfg") :: dirs.map (fun dir => (dir, "module.wfm")) },
    stdRoot := ["lib"],
    graphs := [([], { bindings := [{ name := "dep", location := "lib", site := default }] }), (["lib"], stdGraph)],
    records := [(constructedFile, first), ((["lib", "process"], "module.wfm"), processInterface),
      (f, { items := [token f, item] })], main := .bundle [constructedFile] }

private def indirect := imported (.ident "dep")
example : indirect.untyped.records = indirect.records := rfl
example : (constructedFile, reader) ∈ moduleDecls indirect bundleModule :=
  List.mem_iff_getElem?.mpr ⟨0, rfl⟩
#guard MemberScope.sourceRecords indirect
#guard !indirect.unitModules.contains library
#guard clean indirect
#guard (values indirect reader).contains (.named (.program library "Token") [] [])
#guard missing indirect reader
#guard admitted (imported .std) && (imported .std).unitModules.contains library
#guard (values (imported .std) reader).contains (.named (.program library "Token") [] [])
#guard !missing (imported .std) reader

-- The same child path as the member case, this time supplying a const
-- to an application in the bundle. Its name is written in the child.
private def width : Generic := { name := "n", kind := "const", ty := tyP "u64" }
private def groupDecl := ifaceView "I" [] (cat 10 20) [width]
private def firstBinding (term : CTerm) : DeclView :=
  { bindingView "A" "J" [cTerm term] [] ⟨(child "child").interfaceFile, 40, 45⟩ with
    doc := true, isPublic := true }
private def pathA : Path := ⟨.ident "s", ["child", "A"]⟩
private def argA : TyW := [.name pathA 0]
private def second := bindingView "B" "I" [argA] [] (cat 60 70)
private def bound (term : CTerm) : Program :=
  let f := (child "child").interfaceFile
  let j := ifaceView "J" [] ⟨f, 5, 9⟩ [width]
  bundle "child"
    { items := caseAliases (cat 0 1) (cat 1 2) ++
        [.aliasItem { name := "s", upper := false, path := stdP ["snapshot"], site := cat 3 8 },
         .decl groupDecl, .decl second, mainWith []]
      uses := [useAt constructedFile (.path .typeName pathA) 62 69] }
    [(f, { items := [.decl { j with isPublic := true, doc := true }, .decl (firstBinding term)] })]

private def fromChild := bound (.name "absent")
example : fromChild.untyped.records = fromChild.records := rfl
example : (constructedFile, second) ∈ moduleDecls fromChild bundleModule :=
  List.mem_iff_getElem?.mpr ⟨1, rfl⟩
#guard MemberScope.sourceRecords fromChild
#guard !fromChild.unitModules.contains (child "child")
#guard clean fromChild
#guard admitted fromChild
#guard admitted (bound (.num 7))
#guard (second.constSlots (scope fromChild second)).any fun a =>
  a.receiver == some Ty.u64 && (elabConst a.source a.point a.sites.argument a.value).toOption.isNone
#guard (second.constSlots (scope (bound (.num 7)) second)).any fun a =>
  a.receiver == some Ty.u64 && (elabConst a.source a.point a.sites.argument a.value).toOption == some (.lit 7)

private def supplied : ConstSlot :=
  { root := 0, head := 0, position := 0, token := 1
    sites := second.sitesAt 0 1 second.site
    source := NameScope.of fixtureParams l3Fixture fromChild (child "child") (child "child").interfaceFile
      (firstBinding (.name "absent"))
    origin := (0, 1), point := none, value := { left := .name "absent" }, receiver := some Ty.u64 }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem bindingWritten : L3.WrittenConst (scope fromChild second) supplied Ty.u64 := by
  let sc := scope fromChild second
  refine ⟨rfl, none, second.site, .typeName, here "I", [argA], ?_, ?_, rfl, ?_⟩
  · exact ⟨tyN "I" [argA], [], argA, [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩
  · exact .binding sc none second.site 0 1 pathA (.decl (child "child") "A")
      (firstBinding (.name "absent")) supplied.source (here "J") [cTerm (.name "absent")] [] 0 1
      rfl rfl rfl (.direct supplied.source none (firstBinding (.name "absent")).site 0 1 [] rfl rfl rfl)
  · have resolved : Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName (here "I") =
        some (.decl (.decl bundleModule "I") groupDecl) := rfl
    change L3.ReceivesConst sc .typeName (here "I") 0 Ty.u64
    unfold L3.ReceivesConst
    rw [resolved]
    exact ⟨scope fromChild groupDecl, "n", rfl, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
example (ok : admitted fromChild = true) : ¬ ScopeTypeSources := by
  simp only [admitted, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨clear, shape⟩, hm⟩ := ok
  obtain ⟨sel, u, pass⟩ := passed clear
  have hd : (constructedFile, second) ∈ moduleDecls fromChild bundleModule :=
    List.mem_iff_getElem?.mpr ⟨1, rfl⟩
  intro scopes
  have result := scopes fixtureParams l3Fixture sel fromChild u
    ⟨pass, MemberScope.formatOf rfl shape⟩ fixture_rows bundleModule hm constructedFile second hd
  obtain ⟨a, ha, _⟩ := result.2.2 supplied Ty.u64 bindingWritten
  have fail : (elabConst supplied.source supplied.point supplied.sites.argument supplied.value).toOption = none := rfl
  rw [ha] at fail
  cases fail

end Kernel.Modules.Fixtures.ScopeSelection
