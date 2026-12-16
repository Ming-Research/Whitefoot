import Fixtures.Chapter6Testing
import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments
import Whitefoot.TypeProof.SourceFormat
import Whitefoot.TypeProof.Typing

/-! # The input and the instance records of a source bundle (L3)

The entry returns unit [PROG-3]. With no dependencies, every call and
nominal request in its closure must come from this one source record.
-/

namespace Kernel.Modules.Fixtures.Views

open Kernel.L3
open Chapter6Testing

private def program (items : List ItemView) : Program :=
  { host := {}, stdRoot := ["std"], graphs := [], main := .bundle [constructedFile],
    records := [(constructedFile, { items })] }

private def bound : BoundUnit :=
  { walk := { order := [[]] }, modules := [bundleModule], own := [bundleModule],
    records := [(bundleModule, [constructedFile])] }

private def entry : DeclRef := .decl bundleModule "main"

-- Select from the predicate of possible reports. A permutation gives
-- the very same predicate, including when there are no reports.
private theorem selector : ∃ sel, SelectsByContent sel := by
  classical
  let pick := fun P : Rejection → Prop =>
    if h : ∃ r, P r then some (Classical.choose h) else none
  let reports := fun (xs : List (Stage × Rejection)) r => ∃ s, (s, r) ∈ xs
  refine ⟨fun xs => pick (reports xs), ?_, ?_, ?_⟩
  · intro xs ys perm
    apply congrArg pick
    funext r
    exact propext (exists_congr fun _ => perm.mem_iff)
  · intro xs r h
    change pick (reports xs) = some r at h
    unfold pick at h
    split at h
    · rename_i found
      cases h
      exact Classical.choose_spec found
    · contradiction
  · intro xs
    change pick (reports xs) = none ↔ xs = []
    cases xs with
    | nil => simp [pick, reports]
    | cons x xs =>
      have present : ∃ r, reports (x :: xs) r := ⟨x.2, x.1, List.mem_cons_self⟩
      simp [pick, present]

private def formed (items : List ItemView) : Bool :=
  let r : RecordView := { items }
  r.decls.all fun d => SourceRecord.paths constructedFile r d && SourceRecord.shape d

private def errors (l3 : L3Params) (p : Program) :=
  tagged (chapter5Judgments fixtureParams ++ chapter6Judgments fixtureParams l3)
    (p.typed fixtureParams l3) bundleModule

private theorem passes {items : List ItemView} {l3 : L3Params}
    (raw : ({ items } : RecordView).untyped = { items })
    (shape : formed items = true)
    (binds : boundUnit ((program items).typed fixtureParams l3) = .ok bound)
    (clean : (errors l3 (program items)).isEmpty = true) :
    ∃ sel, ModulesPass fixtureParams l3 sel (program items) bound := by
  obtain ⟨sel, hs⟩ := selector
  refine ⟨sel, ⟨hs, binds, ?_⟩, ?_⟩
  · have nil := (hs.2.2 []).mpr rfl
    have ok := List.isEmpty_iff.mp clean
    unfold errors at ok
    simp [unitVerdicts, bound, ok, nil]
  · apply SourceRecord.program_format
    · intro n
      have empty : ((program items).view n.interfaceFile).decls = [] := by
        have ne : n.interfaceFile ≠ constructedFile := fun h =>
          (by decide : "module.wfm" ≠ "constructed.wf") (congrArg Prod.snd h)
        simp only [Program.view, program, List.lookup_cons, beq_eq_false_iff_ne.mpr ne] <;> rfl
      simp [SourceRecord.interfaceRecorded, empty]
    · intro f r mem
      change (f, r) ∈ [(constructedFile, ({ items } : RecordView))] at mem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      unfold formed at shape
      exact ⟨raw, fun d hd => Bool.and_eq_true_iff.mp (List.all_eq_true.mp shape d hd)⟩

/-! ## An operation supplying a program type that has no request

The two u8 operands select u8 [OP-17]. Change just the supplied result
of imin to the declared struct Hidden, absent from every application.
-/

private def hidden : Ty := .named (.program bundleModule "Hidden") [] []

private def altered : L3Params :=
  { l3Fixture with opResult := fun n args ts =>
      if n == "imin" then some hidden else l3Fixture.opResult n args ts }

private def minCall := callW (here "imin") (cat 30 55)
  [("", lit "1" "u8" (cat 37 41)), ("", lit "2" "u8" (cat 43 47))]

private def scalarMain : DeclView :=
  let base := unitFnAt "main" 100
  { base with site := cat 20 25, stmts := stmt (.call minCall) (cat 30 56) :: base.stmts }

private def scalarItems := [structOf "Hidden" [("x", tyP "u8")] 5, .decl scalarMain]

private def scalar := program scalarItems

#guard (errors l3Fixture scalar).isEmpty
#guard (errors altered scalar).isEmpty
#guard !(typesOf (scalar.typed fixtureParams l3Fixture) ⟨entry, [], []⟩).contains (hidden.toTyRef 0)
#guard (typesOf (scalar.typed fixtureParams altered) ⟨entry, [], []⟩).contains (hidden.toTyRef 0)

private theorem scalarPass : ∃ sel, ModulesPass fixtureParams altered sel scalar bound := by
  apply passes (items := scalarItems) rfl (by decide +kernel) rfl
  decide +kernel

private theorem scalarEntry : Entry fixtureParams altered scalar entry := by
  refine ⟨{ name := "main", path := ⟨.pkg, ["main"]⟩, site := default },
    ⟨List.mem_cons_self, rfl, ?_⟩, rfl, ?_⟩
  · exact ⟨constructedFile, scalarMain, rfl, rfl⟩
  · intro m hm
    change m ∈ [bundleModule] at hm
    rw [List.mem_singleton.mp hm]
    rfl

private def isHidden : Ty → Bool
  | .named id [] [] => decide (id = .program bundleModule "Hidden")
  | _ => false

private theorem hidden_mem {ts : List Ty} (found : ts.any isHidden = true) : hidden ∈ ts := by
  obtain ⟨t, ht, eq⟩ := List.any_eq_true.mp found
  unfold isHidden at eq
  split at eq
  · rw [of_decide_eq_true eq] at ht
    exact ht
  · cases eq

private theorem scalarRoot : TypeRoot fixtureParams altered scalar (root entry) hidden := by
  let sc := NameScope.of fixtureParams altered scalar bundleModule constructedFile scalarMain
  refine ⟨sc, hidden, ⟨bundleModule, constructedFile, scalarMain, rfl, rfl⟩, ?_, rfl⟩
  apply (valueType_iff _ _).mpr
  apply hidden_mem
  unfold sc
  decide +kernel

-- The executable readers characterize Requests and DirectRequest.
-- With no direct demand there is no parent for a field demand.
private theorem noDemand {d : NominalDemand} :
    ¬ Requested fixtureParams altered scalar (root entry) d := by
  have empty : Discovery.direct FullArguments.read fixtureParams altered scalar (root entry) = [] := by
    apply List.isEmpty_iff.mp
    decide +kernel
  have none : ∀ x, ¬ DirectRequest fixtureParams altered scalar (root entry) x := by
    intro x hx
    have mem := (Discovery.mem_direct FullArguments.reads).mpr hx
    rw [empty] at mem
    contradiction
  intro req
  induction req with
  | argument sc d hb hd hs => exact none d (.inl ⟨sc, hb, hd, hs⟩)
  | inferred s a d hi hd hs => exact none d (.inr (.inl ⟨a, hs.symm ▸ hi, hd⟩))
  | written sc s a b d hf hu hsub hd hs =>
    exact none d (.inr (.inr ⟨sc, a, b, hf, hs.symm ▸ hu, hsub, hd⟩))
  | nested _ _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem noKey {a : Argument} : ¬ Needed fixtureParams altered scalar entry a := by
  rintro ⟨i, d, reach, req, _⟩
  cases reach with
  | refl => exact noDemand req
  | next =>
    rename_i step _
    obtain ⟨site, edge⟩ := step
    have mem := (Discovery.mem_edges FullArguments.reads).mpr edge
    have empty : Discovery.edges FullArguments.read fixtureParams altered scalar (root entry) = [] := by
      apply List.isEmpty_iff.mp
      decide +kernel
    rw [empty] at mem
    contradiction

private theorem noView (enc : Encoding) : ¬ ViewOf enc fixtureParams altered scalar := by
  intro view
  have roots := (view entry scalarEntry (root entry) (.refl _)).2.2.2.2.1
  obtain ⟨_, key, _⟩ := roots hidden scalarRoot hidden List.mem_cons_self
  exact noKey key

-- No encoder can supply a missing request. Module acceptance alone
-- therefore cannot guarantee a view for an arbitrary result supplier.
example : (∃ sel, ModulesPass fixtureParams altered sel scalar bound) ∧
    ∀ enc, ¬ ViewOf enc fixtureParams altered scalar :=
  ⟨scalarPass, noView⟩

/-! ## Calls of one instance, and a result at the same capacity

The request reader expands the written call and substitutes in the
argument tree. The record reader substitutes in the prefix stream. -/

private def written (l3 : L3Params) (p : Program) (i : L3.Instance) : List (Site × Inst) :=
  (Discovery.edges FullArguments.read fixtureParams l3 p i).map fun x => (x.1, encoding.pack x.2)

private def recorded (l3 : L3Params) (p : Program) (i : L3.Instance) : List (Site × Inst) :=
  (callsOf fixtureParams (p.typed fixtureParams l3) (encoding.pack i)).filterMap fun
    | .inst j s => some (s, j)
    | .op .. => none

private theorem requests {l3 : L3Params} {p : Program} {i : L3.Instance} {s : Site} {key : Inst}
    (found : (written l3 p i).any (fun x => decide (x = (s, key))) = true) :
    ∃ j, Requests fixtureParams l3 p i j s ∧ key = encoding.pack j := by
  obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp found
  have mem : (s, key) ∈ written l3 p i := of_decide_eq_true eq ▸ hx
  obtain ⟨⟨t, j⟩, hj, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨j, (Discovery.mem_edges FullArguments.reads).mp hj, rfl⟩

private def f5 : L3.Instance := ⟨.decl bundleModule "f", [.constant (.lit 5)]⟩
private def g6 : Inst := ⟨.decl bundleModule "g", [[.const 6]], []⟩
private def nestedKey : Inst :=
  ⟨.decl bundleModule "outer", [], [⟨.decl bundleModule "inner", [], [g6]⟩]⟩

private def arithmeticItems : List ItemView :=
  let cb : Generic := { name := "work", kind := "fn", fnSig := some unitSig }
  let inc := cOp (.name "n") "+" (.num 1)
  [structOf "Hidden" [("x", tyP "u8")] 5,
   unitGeneric "g" [nU64] 30,
   unitGeneric "inner" [cb] 60,
   unitGeneric "outer" [cb] 90,
   unitGeneric "f" [nU64] 120
     [callStmt "g" [inc] 122,
      callStmt "outer" [[.fnArg (here "inner") 1, .fnArg (here "g") 1] ++ inc] 128,
      callStmt "slots_new" [tyN "Hidden", inc] 134],
   unitGeneric "main" [] 150
     [callStmt "f" [cTerm (.num 5)] 152, callStmt "g" [cTerm (.num 6)] 158,
      callStmt "slots_new" [tyN "Hidden", cTerm (.num 4)] 164]]

private def arithmetic := program arithmeticItems

-- Expansion is defined by well-founded recursion. Use its equations
-- when evaluating a verdict that visits a source call.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
example : ∃ sel, ModulesPass fixtureParams l3Fixture sel arithmetic bound := by
  apply passes (items := arithmeticItems) rfl (by decide +kernel) rfl
  cbv

set_option maxHeartbeats 1200000 in
example : ∃ j, Requests fixtureParams l3Fixture arithmetic f5 j (cat 122 127) ∧
    g6 = encoding.pack j := requests (by cbv)

set_option maxHeartbeats 1200000 in
example : ∃ j, Requests fixtureParams l3Fixture arithmetic f5 j (cat 128 133) ∧
    nestedKey = encoding.pack j := requests (by cbv)

-- In main the only written Hidden is the actual of slots_new. The
-- prelude result carries it below Slots, with a full demand at that site.
example : ∃ a, Needed fixtureParams l3Fixture arithmetic entry a ∧ typePart a = some hidden := by
  have found : (Discovery.direct FullArguments.read fixtureParams l3Fixture arithmetic (root entry)).any
      (fun d => decide (d.request = cat 164 169 ∧ d.scope.m = bundleModule ∧
        d.scope.d.name = "Hidden") && d.args.isEmpty) = true := by decide +kernel
  obtain ⟨d, hd, ok⟩ := List.any_eq_true.mp found
  have req := requested_iff.mpr (.inl ((Discovery.mem_direct FullArguments.reads).mp hd))
  refine ⟨d.term, ⟨root entry, d, .refl _, req, rfl⟩, ?_⟩
  obtain ⟨same, empty⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, m, n⟩ := of_decide_eq_true same
  unfold NominalDemand.term
  rw [m, n, List.isEmpty_iff.mp empty]
  rfl

-- The same call site must retain its target, including a callback's own
-- function actual. The operation slots_new supplies a type but no instance.
#guard written l3Fixture arithmetic (root entry) ==
  [(cat 152 157, encoding.pack f5), (cat 158 163, g6)]
#guard recorded l3Fixture arithmetic (root entry) == written l3Fixture arithmetic (root entry)
#guard (recorded l3Fixture arithmetic f5).contains (cat 122 127, g6)
#guard (recorded l3Fixture arithmetic f5).contains (cat 128 133, nestedKey)
#guard (typesOf (arithmetic.typed fixtureParams l3Fixture) (encoding.pack (root entry))).contains
  ((Ty.prelude "Slots" [hidden] [.lit 4]).toTyRef 0)
#guard (typesOf (arithmetic.typed fixtureParams l3Fixture) (encoding.pack f5)).contains
  ((Ty.prelude "Slots" [hidden] [.lit 6]).toTyRef 0)

-- Prefix arithmetic composes at any depth. The earlier type slot,
-- the sibling argument and the parameter in an inserted stream survive.
#guard substTy [[.param 1], [.const 5]]
  [.head "Outer" 3, .param 0, .head "const *" 2, .head "const +" 2, .param 1,
   .const 1, .const 2, .const 9] == [.head "Outer" 3, .param 1, .const 12, .const 9]
#guard substTy [[.const 7]] [.head "Pair" 2, .param 0, .const 3] ==
  [.head "Pair" 2, .const 7, .const 3]
#guard substTy [[.head "const +" 2, .const 1, .const 2]] [.param 0, .param 1] ==
  [.head "const +" 2, .const 1, .const 2, .param 1]
#guard [("const /", 7, 0), ("const %", 7, 0), ("const -", 1, 2),
        ("const +", 2 ^ 64 - 1, 1), ("const *", 2 ^ 64, 0), ("const +.wrap", 5, 1)].all
  (fun (op, a, b) => substTy [[.const a]] [.head op 2, .param 0, .const b, .const 8] ==
    [.head op 2, .const a, .const b, .const 8])

/-! ## Successful lookup with overlapping operation metadata

TYPE-6 reserves operation names at source declarations. A prelude
function has no such declaration in the module's inventory. -/

#guard (type6Inventory fixtureParams l3Fixture (program [unitGeneric "imin" [] 10]) bundleModule).any
  (fun r => r.rule == "TYPE-6" && r.payload.head? == some "condition 1")

private def swapItems : List ItemView :=
  [unitGeneric "g" [] 60, .decl (fnView "main"
    { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.letE "a" (.atom (lit "1" "u8" (cat 13 14)))) (cat 12 15),
     stmt (.letE "b" (.atom (lit "2" "u8" (cat 17 18)))) (cat 16 19),
     stmt (.call (callW (here "swap") (cat 20 28)
       [("first", .borrow (place "a" (cat 22 23))), ("second", .borrow (place "b" (cat 25 26)))]))
       (cat 20 29),
     callStmt "g" [] 30, returnUnit (cat 37 41)] (cat 10 11))]

private def swapProgram := program swapItems
private def byName := { l3Fixture with opNames := "swap" :: l3Fixture.opNames }
-- The kind classifies prelude operations. Neither a direct exchange nor
-- an ordinary source function changes into one by spelling alone.
private def byKind : L3Params :=
  { l3Fixture with
    opKind := fun s =>
      if s == "swap" || s == "g" then some .other else l3Fixture.opKind s }

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
example : ∃ sel, ModulesPass fixtureParams byName sel swapProgram bound := by
  apply passes (items := swapItems) rfl (by decide +kernel) rfl
  cbv

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
example : ∃ sel, ModulesPass fixtureParams byKind sel swapProgram bound := by
  apply passes (items := swapItems) rfl (by decide +kernel) rfl
  cbv

private def swapEdge : Site × Inst := (cat 20 28, ⟨.prel "swap", [], []⟩)
private def sourceEdge : Site × Inst := (cat 30 35, ⟨.decl bundleModule "g", [], []⟩)
private def edges := [swapEdge, sourceEdge]

#guard written byName swapProgram (root entry) == edges
#guard written byKind swapProgram (root entry) == edges
#guard recorded l3Fixture swapProgram (root entry) == edges
#guard recorded byName swapProgram (root entry) == edges
#guard (recorded byKind swapProgram (root entry)).contains swapEdge
#guard (recorded byKind swapProgram (root entry)).contains sourceEdge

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
private def sharedProgram (items : List ItemView) : Program :=
  { host := {
      dirs := [lib.pkg, lib.dir]
      files := [(lib.pkg, "modules.wfg"), lib.interfaceFile, file] }
    main := .bundle [constructedFile, file]
    stdRoot := lib.pkg
    graphs := [(lib.pkg, { rows := [row lib.path []] })]
    records := [(constructedFile, callerRecord), (file, { items }), (lib.interfaceFile, iface)] }
private def source := sharedProgram [localStruct, .decl body]
private def unit : BoundUnit :=
  { walk := { order := [[]] }, modules := [bundleModule, lib], own := [bundleModule],
    records := [(bundleModule, [constructedFile, file]), (lib, [lib.interfaceFile, file])] }
private def typed := source.typed fixtureParams l3Fixture
private def reports (p : Program) := tagged
  (chapter5Judgments fixtureParams ++ chapter6Judgments fixtureParams l3Fixture)
  (p.typed fixtureParams l3Fixture)

#guard unitModulesOf (boundUnit typed) == unit.modules
#guard (reports source bundleModule).isEmpty
#guard (reports source lib).isEmpty

private theorem files (items : List ItemView) (n : ModId) :
    SourceRecord.interfaceRecorded (sharedProgram items) n = true := by
  by_cases same : n.interfaceFile = lib.interfaceFile
  · have dir : n.dir = lib.dir := congrArg Prod.fst same
    have external : (sharedProgram items).isBundleModule n = false := by
      cases h : (sharedProgram items).isBundleModule n with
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
  · have empty : ((sharedProgram items).view n.interfaceFile).decls = [] := by
      have ne : n.interfaceFile ≠ constructedFile := fun h =>
        (by decide : "module.wfm" ≠ "constructed.wf") (congrArg Prod.snd h)
      have nf : n.interfaceFile ≠ file := fun h =>
        (by decide : "module.wfm" ≠ "g.wf") (congrArg Prod.snd h)
      simp only [Program.view, sharedProgram, List.lookup_cons, beq_eq_false_iff_ne.mpr ne,
        beq_eq_false_iff_ne.mpr nf, beq_eq_false_iff_ne.mpr same] <;> rfl
    simp [SourceRecord.interfaceRecorded, empty]

private def checkedRecords (p : Program) : Bool :=
  p.records.all fun x => x.2.decls.all fun d =>
    SourceRecord.paths x.1 x.2 d && SourceRecord.shape d

private theorem format (items : List ItemView)
    (raw : ({ items } : RecordView).untyped = { items })
    (checked : checkedRecords (sharedProgram items) = true) :
    SourceFormat (sharedProgram items) := by
  apply SourceRecord.program_format (files items)
  intro f r mem
  constructor
  · change (f, r) ∈ [(constructedFile, callerRecord), (file, { items }), (lib.interfaceFile, iface)] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact raw
    · rfl
  · intro d hd
    unfold checkedRecords at checked
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checked _ mem) d hd)

private theorem sharedPass (p : Program) (input : SourceFormat p)
    (binds : boundUnit (p.typed fixtureParams l3Fixture) = .ok unit)
    (own : (reports p bundleModule).isEmpty = true)
    (std : (reports p lib).isEmpty = true) :
    ∃ sel, ModulesPass fixtureParams l3Fixture sel p unit := by
  obtain ⟨sel, hs⟩ := selector
  refine ⟨sel, ⟨hs, binds, ?_⟩, input⟩
  have a := List.isEmpty_iff.mp own
  have b := List.isEmpty_iff.mp std
  unfold reports at a b
  simp [unitVerdicts, unit, a, b, (hs.2.2 []).mpr rfl]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
example : ∃ sel, ModulesPass fixtureParams l3Fixture sel source unit := by
  apply sharedPass source (format [localStruct, .decl body] rfl (by decide +kernel)) <;> cbv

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

private def result (m : ModId) := Ty.prelude "Slots" [.named (.program m "Hidden") [] []] [.lit 4]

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
private def actual (m : ModId) : TyRef := (Ty.named (.program m "Hidden") [] []).toTyRef 0
private def expectedCall (m : ModId) : Site × Inst :=
  (loc 50 68, ⟨.decl m "helper", [actual m], []⟩)

private def inModule (p : Program) (m : ModId) (d : DeclView) :=
  typedDecl fixtureParams l3Fixture (Inventory.ofProgram fixtureParams l3Fixture p) p m file d

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
example : ∃ sel, ModulesPass fixtureParams l3Fixture sel callProgram unit := by
  apply sharedPass callProgram (format callItems rfl (by decide +kernel)) <;> cbv

#guard unit.modules.all fun m =>
  let d := (inModule callProgram m calling).1
  d.calls == [{ callee := .func (here "helper") [actual m] [], site := loc 50 68 }] &&
    d.written.contains (actual m, loc 50 68)
#guard unit.modules.all fun m =>
  written l3Fixture callProgram (root (.decl m "g")) == [expectedCall m]
#guard unit.modules.all fun m =>
  match definitionOf (callProgram.typed fixtureParams l3Fixture) (.decl m "g") with
  | some (_, _, d) => d.written == (inModule callProgram m calling).1.written
  | none => false
#guard recorded l3Fixture callProgram (root (.decl bundleModule "g")) == [expectedCall bundleModule]
#eval show IO Unit from do
  let calls := recorded l3Fixture callProgram key
  unless calls == [expectedCall lib] do
    throw (IO.userError s!"MOD-17 library calls {repr calls}, expected {repr [expectedCall lib]}")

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

example : SourceFormat fieldProgram := format fieldItems rfl (by decide +kernel)
#guard boundUnit fieldTyped == .ok unit
#guard unit.modules.all fun m =>
  (inModule fieldProgram m access).2 == owners m &&
    ((owners m).filterMap (mod5Use fieldTyped m file)).isEmpty
#guard (reports fieldProgram bundleModule).isEmpty
#guard reports fieldProgram lib == (mod5 fieldTyped lib).map (fun r => (.resolution, r))

-- A row that lists the owner still gives no access to its private field.
-- Pin the precise diagnostic of mod5-neg-private-field-selection.
#guard mod5 (privateFieldSelection.typed fixtureParams l3Fixture) rootMod ==
  [rej "MOD-5" (mainAt 220 230) ["right", "a private field of Pair"]]
#guard (fieldTyped.view file).uses == owners bundleModule
#eval show IO Unit from do
  let uses := (fieldTyped.view file).uses
  let errors := mod5 fieldTyped lib
  unless uses == owners lib && errors.isEmpty do
    throw (IO.userError s!"MOD-5 library uses {repr uses}, reports {repr errors}")

end Shared

end Kernel.Modules.Fixtures.Views
