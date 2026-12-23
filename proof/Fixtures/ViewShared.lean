import Fixtures.Views
import Whitefoot.TypeProof.ModuleResolution

namespace Kernel.Modules.Fixtures.Views

open Kernel.L3
open Chapter6Testing

/-! ## An implementation record read by two modules

The build includes library/x/g.wf in a bundle. Its main calls std::x::g
in the library, whose implementation reads that very same file. Hidden
is private to each module [MOD-3, MOD-10]. -/
namespace Shared

private def lib : ModId := ⟨["library"], ["x"]⟩
private def file : FileId := (lib.dir, "g.wf")
private def loc (a b : Nat) : Site := ⟨file, a, b⟩
private def target := stdP ["x", "g"]
private def key := root (.decl lib "g")
private def sig : Sig := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
private def caller := fnView "main" sig
  [stmt (.call (callW target (cat 12 23))) (cat 12 24), returnUnit (cat 26 37)] (cat 0 10)
private def alloc := callW (here "slots_new") (loc 50 75) [] [tyN "Hidden", cTerm (.num 4)]
private def body := fnView "g" sig
  [stmt (.call alloc) (loc 50 76), returnUnit (loc 77 89)] (loc 32 43)
private def callerRecord : RecordView :=
  { items := [.decl caller], uses := [useAt constructedFile (.path .callable target) 12 23] }
private def localStruct : ItemView :=
  .decl {
    kind := .struct, name := "Hidden", site := loc 0 12
    fields := [{ name := "x", ty := tyP "u8", site := loc 14 19 }] }
private def iface : RecordView :=
  { items := [.decl {
      kind := .func, name := "g", header := sig, isPublic := true, doc := true
      site := ⟨lib.interfaceFile, 0, 26⟩ }] }
private def sharedInput (main api : RecordView) (items : List ItemView) : Program :=
  { host := {
      dirs := [lib.pkg, lib.dir]
      files := [(lib.pkg, "modules.wfg"), lib.interfaceFile, file] }
    main := .bundle [constructedFile, file]
    stdRoot := lib.pkg
    graphs := [(lib.pkg, { rows := [row lib.path []] })]
    records := [(constructedFile, main), (file, { items }), (lib.interfaceFile, api)] }
private def sharedProgram := sharedInput callerRecord iface
private def source := sharedProgram [localStruct, .decl body]
private def unit : BoundUnit :=
  { walk := { order := [[]] }, modules := [bundleModule, lib], own := [bundleModule],
    records := [(bundleModule, [constructedFile, file]), (lib, [lib.interfaceFile, file])] }
private def typed := source.typed fixtureParams l3Fixture
private def reports (p : Program) := tagged
  (chapter5Judgments fixtureParams ++ chapter6Judgments fixtureParams l3Fixture)
  (p.typed fixtureParams l3Fixture)

#guard unitModulesOf (boundUnit typed) == unit.modules
#guard clean l3Fixture source unit
#guard externalResults fixtureParams l3Fixture source

private theorem files (main api : RecordView) (items : List ItemView) (n : ModId) :
    SourceRecord.interfaceRecorded (sharedInput main api items) n = true := by
  by_cases same : n.interfaceFile = lib.interfaceFile
  · have dir : n.dir = lib.dir := congrArg Prod.fst same
    have external : (sharedInput main api items).isBundleModule n = false := by
      cases h : (sharedInput main api items).isBundleModule n with
      | false => rfl
      | true =>
        change (n == bundleModule) = true at h
        have eq : n = bundleModule := eq_of_beq h
        subst n
        contradiction
    unfold SourceRecord.interfaceRecorded
    apply Bool.or_eq_true_iff.mpr
    right
    rw [Program.recordsOf, external, dir, same]
    rfl
  · have empty : ((sharedInput main api items).view n.interfaceFile).decls = [] := by
      have ne : n.interfaceFile ≠ constructedFile := fun h =>
        (by decide : "module.wfm" ≠ "constructed.wf") (congrArg Prod.snd h)
      have nf : n.interfaceFile ≠ file := fun h =>
        (by decide : "module.wfm" ≠ "g.wf") (congrArg Prod.snd h)
      simp only [Program.view, sharedInput, List.lookup_cons, beq_eq_false_iff_ne.mpr ne,
        beq_eq_false_iff_ne.mpr nf, beq_eq_false_iff_ne.mpr same] <;> rfl
    simp [SourceRecord.interfaceRecorded, empty]

private theorem graphPaths : ((sharedInput {} {} []).graphs.all fun g =>
    (registeredIn g.2).all fun path => path.all fun s => !isTypeId s) = true := by decide +kernel

private def checkedRecords (p : Program) : Bool :=
  p.records.all recordFormed

private theorem format (items : List ItemView)
    (raw : ({ items } : RecordView).untyped = { items })
    (checked : checkedRecords (sharedProgram items) = true) :
    SourceFormat (sharedProgram items) := by
  apply SourceRecord.program_format (files callerRecord iface items)
    (SourceRecord.module_paths graphPaths)
  intro f r mem
  refine recordFormat_of ?_ (List.all_eq_true.mp checked _ mem)
  change (f, r) ∈ [(constructedFile, callerRecord), (file, { items }), (lib.interfaceFile, iface)] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rfl
  · exact raw
  · rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
example : clean l3Fixture source unit = true ↔
    ∃ sel, ModulesPass fixtureParams l3Fixture sel source unit :=
  clean_iff (format [localStruct, .decl body] rfl (by decide +kernel)) (by cbv)

set_option maxHeartbeats 1500000 in
example : Entry fixtureParams l3Fixture source entry := by
  refine ⟨{ name := "main", path := ⟨.pkg, ["main"]⟩, site := default },
    ⟨List.mem_cons_self, rfl, ?_⟩, rfl, ?_⟩
  · exact ⟨constructedFile, caller, rfl, rfl⟩
  · intro m hm
    have modules : source.unitModules = [bundleModule, lib] := by cbv
    rw [modules] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> cbv

set_option maxHeartbeats 1500000 in
example : Reachable fixtureParams l3Fixture source entry key := by
  refine .next _ key _ ⟨cat 12 23, (Discovery.mem_edges FullArguments.reads).mp ?_⟩ (.refl _)
  have edge : Discovery.edges FullArguments.read fixtureParams l3Fixture source (root entry) =
      [(cat 12 23, key)] := by cbv
  rw [edge]
  exact List.mem_cons_self

private def result (m : ModId) := Ty.prelude "Slots" [.named (.program m "Hidden") [] [] []] [.lit 4]

set_option maxHeartbeats 1500000 in
example : TypeRoot fixtureParams l3Fixture source key (result lib) := by
  let sc := NameScope.of fixtureParams l3Fixture source lib file body
  have found : definitionOf source key.fn = some (lib, file, body) := by cbv
  refine ⟨sc, result lib, ⟨lib, file, body, found, rfl⟩, ?_, rfl⟩
  right
  refine ⟨0, stmt (.call alloc) (loc 50 76), ?_, .inr ⟨alloc, List.mem_cons_self,
    [.owned (result lib)], ?_, List.mem_cons_self⟩⟩ <;> cbv

#guard (typesOf typed ⟨.decl bundleModule "g", [], []⟩).contains ((result bundleModule).toTyRef 0)
#guard !(typesOf typed ⟨.decl bundleModule "g", [], []⟩).contains ((result lib).toTyRef 0)
#guard (typesOf typed (encoding.pack key)).contains ((result lib).toTyRef 0)
#guard !(typesOf typed (encoding.pack key)).contains ((result bundleModule).toTyRef 0)

/-! ### A local nominal in the arguments of a call [FN-2, MOD-17]

Resolving the path again in the caller's module recovers the name of
helper even when the template carries the other module's Hidden. Check
the argument as well as the declaration and the site. -/

private def helper := fnView "helper" { sig with generics := [{ name := "T" }] }
  [returnUnit (loc 116 128)] (loc 91 114)
private def invoke := callW (here "helper") (loc 50 68) [] [tyN "Hidden"]
private def calling := fnView "g" sig
  [stmt (.call invoke) (loc 50 69), returnUnit (loc 71 83)] (loc 32 43)
private def callItems := [localStruct, .decl calling, .decl helper]
private def callProgram := sharedProgram callItems
private def actual (m : ModId) : TyRef := (Ty.named (.program m "Hidden") [] [] []).toTyRef 0
private def expectedCall (m : ModId) : Site × Inst :=
  (loc 50 68, ⟨.decl m "helper", [actual m], []⟩)

private def inModule (p : Program) (m : ModId) (d : DeclView) :=
  typedDecl fixtureParams l3Fixture (Inventory.ofProgram fixtureParams l3Fixture p) p m file d

#guard clean l3Fixture callProgram unit
#guard externalResults fixtureParams l3Fixture callProgram

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
example : clean l3Fixture callProgram unit = true ↔
    ∃ sel, ModulesPass fixtureParams l3Fixture sel callProgram unit :=
  clean_iff (format callItems rfl (by decide +kernel)) (by
    cbv
    all_goals simp only [resolveFnsAt] <;> cbv)

#guard unit.modules.all fun m =>
  let d := inModule callProgram m calling
  d.calls == [{ callee := .func (here "helper") [actual m] [], site := loc 50 68 }] &&
    d.written.contains (actual m, loc 50 68)
#guard unit.modules.all fun m =>
  written l3Fixture callProgram (root (.decl m "g")) == [expectedCall m]
#guard unit.modules.all fun m =>
  match definitionOf (callProgram.typed fixtureParams l3Fixture) (.decl m "g") with
  | some (_, _, d) => (d.typingIn m).written == (inModule callProgram m calling).written
  | none => false
#guard recorded l3Fixture callProgram (root (.decl bundleModule "g")) == [expectedCall bundleModule]
#guard recorded l3Fixture callProgram key == [expectedCall lib]

/-! ### A local construction and private field access [MOD-5]

Keep this separate from the call witness. A wrong owner here can cause
the module judgment itself to fail, before an entry is selected. -/

private def access := fnView "g" sig
  [letCall "v" (callW (here "Hidden") (loc 56 71) [("x", lit "1" "u8" (loc 66 70))]) (loc 48 72),
   stmt (.letE "a" (.atom (rd "v" (loc 82 85) [.field "x"]))) (loc 74 86),
   returnUnit (loc 88 100)] (loc 32 43)
private def fieldItems := [localStruct, .decl access]
private def fieldProgram := sharedProgram fieldItems
private def fieldTyped := fieldProgram.typed fixtureParams l3Fixture
private def owners (m : ModId) :=
  [useAt file (.construct (.decl m "Hidden") ["x"]) 56 71,
   useAt file (.field (.decl m "Hidden") "x") 82 85]

#guard clean l3Fixture fieldProgram unit
#guard externalResults fixtureParams l3Fixture fieldProgram

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
example : clean l3Fixture fieldProgram unit = true ↔
    ∃ sel, ModulesPass fixtureParams l3Fixture sel fieldProgram unit :=
  clean_iff (format fieldItems rfl (by decide +kernel)) (by cbv)

#guard boundUnit fieldTyped == .ok unit
#guard unit.modules.all fun m =>
  (inModule fieldProgram m access).uses == owners m &&
    ((owners m).filterMap (mod5Use fieldTyped m file)).isEmpty
#guard (reports fieldProgram bundleModule).isEmpty
#guard reports fieldProgram lib == (mod5 fieldTyped lib).map (fun r => (.resolution, r))

-- A row that lists the owner still gives no access to its private field.
-- Pin the precise diagnostic of mod5-neg-private-field-selection.
#guard mod5 (privateFieldSelection.typed fixtureParams l3Fixture) rootMod ==
  [rej "MOD-5" (mainAt 220 230) ["right", "a private field of Pair"]]
#guard (fieldTyped.view file).usesIn bundleModule == owners bundleModule
#guard (fieldTyped.view file).usesIn lib == owners lib
#guard (mod5 fieldTyped lib).isEmpty

#guard [source, callProgram, fieldProgram].all fun p =>
  (p.typed fixtureParams l3Fixture).untyped.records == p.records

/-! ### What a module can see [MOD-8, MOD-10]

Change only one reader's results. A synthetic direct call has a standard
library prefix and a site absent from the body. Its reader alone must see
the prefix, the access and the written heap type. -/

private def extra (m : ModId) : Program :=
  let result : DeclTyping := {
    calls := [{ callee := .func target [] [], site := loc 102 112 }]
    written := [([.head "Box" 1, .head "u64" 0], loc 113 123)]
    uses := owners m }
  sharedProgram [.decl { calling with typing := [(m, result)] }]

#guard
  let a := extra bundleModule
  let b := extra lib
  let empty := sharedProgram [.decl calling]
  ScopeView.of namedScope a lib == ScopeView.of namedScope empty lib &&
    ScopeView.of namedScope b bundleModule == ScopeView.of namedScope empty bundleModule &&
    ScopeView.of namedScope b lib != ScopeView.of namedScope empty lib &&
    (stdPart a).records == (stdPart empty).records && (stdPart b).records != (stdPart empty).records

#guard
  let a := extra bundleModule
  let b := extra lib
  ((a.view file).references bundleModule).contains target &&
    !((b.view file).references bundleModule).contains target &&
    bundleSeeds a [file] == [lib.path] && (bundleSeeds b [file]).isEmpty &&
    (mod10StdPrefix a lib).isEmpty && (mod10StdPrefix b lib).map (·.site) == [loc 102 112] &&
    ((a.view file).usesIn lib).isEmpty && (b.view file).usesIn lib == owners lib

-- Interface lookup uses the declaring module, and keeps absence distinct
-- from an empty interface.
#guard
  let interfaces := fun rs =>
    (ScopeView.of (fun _ _ => [lib]) { source with records := rs } bundleModule).interfaces
  let own := (extra bundleModule).view file
  let other := (extra lib).view file
  interfaces [(lib.interfaceFile, own)] == [(lib, some { items := [.decl calling] })] &&
    interfaces [(lib.interfaceFile, other)] == [(lib, some other)] &&
    interfaces [] != interfaces [(lib.interfaceFile, {})]

private def withHeap (m : ModId) : Program :=
  let p := extra m
  { p with records := p.records.map fun (f, r) =>
      (f, if f == file then { r with items := .heap (loc 0 16) :: r.items } else r) }

#guard (prog5 fixtureParams (withHeap bundleModule) bundleModule).map (·.site) == [loc 113 123]
#guard (prog5 fixtureParams (withHeap lib) bundleModule).isEmpty

/-! ### A prelude function passed across a module boundary

FN-3 reads PRE-1's header for the function supplied. Without its type
argument the call is refused, and with it both modules read the same
complete list. -/
namespace PreludeActual

private def sendWith (arg : TyW) := fnView "main" sig
  [stmt (.call (callW target (cat 12 23) [] [arg])) (cat 12 24),
   returnUnit (cat 26 37)] (cat 0 10)
private def takesFn (formal : FnSigW) : Sig :=
  { sig with generics := [{ name := "work", kind := "fn", fnSig := some formal }] }
private def publish (header : Sig) : RecordView :=
  { items := [.decl { kind := .func, name := "g", header, isPublic := true, doc := true
                      site := ⟨lib.interfaceFile, 0, 26⟩ }] }

-- PRE-1 gives frozen_new one type parameter. The formal is its instance at u8.
private def freezeSig : FnSigW :=
  { params := [{ name := "value", ty := tyP "u8" }]
    results := [{ name := "result", ty := tyN "Frozen" [tyP "u8"] }]
    row := [.lit "pure"] }
private def freezeHeader := takesFn freezeSig
private def freezeBody := fnView "g" freezeHeader [returnUnit (loc 77 89)] (loc 32 43)
private def freezeProgram (arg : TyW) :=
  sharedInput { callerRecord with items := [.decl (sendWith arg)] }
    (publish freezeHeader) [.decl freezeBody]
private def bare : TyW := [.fnArg (here "frozen_new") 0]
private def byteArg : TyW := [.fnArg (here "frozen_new") 1, .prim "u8"]
private def freeze := freezeProgram byteArg
private def freezeG : L3.Instance :=
  ⟨.decl lib "g", [.function (.prel "frozen_new") [.int 8 false]]⟩

private theorem freezeFormat : SourceFormat freeze := by
  unfold freeze freezeProgram
  apply SourceRecord.program_format
    (files { callerRecord with items := [.decl (sendWith byteArg)] } (publish freezeHeader)
      [.decl freezeBody]) (SourceRecord.module_paths graphPaths)
  intro f r mem
  have checked : checkedRecords freeze = true := by decide +kernel
  refine recordFormat_of ?_ (List.all_eq_true.mp checked _ mem)
  change (f, r) ∈ [(constructedFile, { callerRecord with items := [.decl (sendWith byteArg)] }),
    (file, { items := [.decl freezeBody] }), (lib.interfaceFile, publish freezeHeader)] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
example : clean l3Fixture freeze unit = true ↔
    ∃ sel, ModulesPass fixtureParams l3Fixture sel freeze unit :=
  clean_iff freezeFormat (by
    cbv
    all_goals simp only [resolveFnsAt] <;> cbv)

#guard clean l3Fixture freeze unit
#guard externalResults fixtureParams l3Fixture freeze
#guard [(bundleModule, constructedFile, sendWith byteArg), (lib, file, freezeBody)].all fun (m, f, d) =>
  functionHeader (NameScope.of fixtureParams l3Fixture freeze m f d) (.prel "frozen_new") == some [.ty]
#guard fullList (NameScope.of fixtureParams l3Fixture freeze bundleModule constructedFile
  (sendWith byteArg)) [] freezeG.args
#guard fullList (NameScope.of fixtureParams l3Fixture freeze lib file freezeBody) [] freezeG.args
#guard written l3Fixture freeze (root entry) == [(cat 12 23, encoding.pack freezeG)]
#guard recorded l3Fixture freeze (root entry) == [(cat 12 23, encoding.pack freezeG)]
#guard !clean l3Fixture (freezeProgram bare) unit
#guard (moduleStaged fixtureParams l3Fixture (freezeProgram bare) bundleModule).any fun (_, r) =>
  r.rule == "FN-3" && r.payload.head? == some "condition 6" && r.site == cat 12 23

end PreludeActual

end Shared

end Kernel.Modules.Fixtures.Views
