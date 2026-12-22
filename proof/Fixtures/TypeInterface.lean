import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.ArgumentWitnesses
import Whitefoot.TypeProof.BindingCycles
import Whitefoot.TypeProof.Capabilities
import Whitefoot.TypeProof.Constants
import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments
import Whitefoot.TypeProof.InstanceFiniteness
import Whitefoot.TypeProof.Layout
import Whitefoot.TypeProof.ModuleFields
import Whitefoot.TypeProof.Placement
import Whitefoot.TypeProof.ScopeTypes
import Whitefoot.TypeProof.SourceFormat
import Fixtures.Chapter6Testing
import Fixtures.ConstSources

/-! Construction examples for the shared chapter 6 statements. -/

namespace Kernel.Modules.Fixtures

open Kernel.L3

namespace FixtureRows

variable {inv : Inventory}

private theorem single {ctx : List Bound} {nc : Nat} {s : String} {t : Ty} {cs : List CArg}
    (shape : (inv.find? (.prelude s)).map (fun d => (d.tparams.length, d.cparams)) =
      some (1, cs.length)) (ht : ArgumentType inv ctx nc t) (hc : ∀ a ∈ cs, ConstScoped nc a) :
    ArgumentType inv ctx nc (.named (.prelude s) [t] cs fas) := by
  obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp shape
  obtain ⟨one, n⟩ := Prod.mk.inj e
  exact ArgumentType.named ⟨d, hd, one.symm, .inl n.symm⟩ (by simpa using ht) hc

private theorem runtimeSlots {ctx : List Bound} {nc : Nat} {t : Ty}
    (program : ProgramInventory inv) (ht : ArgumentType inv ctx nc t) :
    ArgumentType inv ctx nc (.named (.prelude "Slots") [t] [] []) := by
  have shape : (inv.find? (.prelude "Slots")).map (fun d => d.tparams.length) = some 1 := by
    obtain ⟨_, eq⟩ := program
    unfold Inventory.find?
    rw [eq]
    rfl
  obtain ⟨d, hd, one⟩ := Option.map_eq_some_iff.mp shape
  exact ArgumentType.named ⟨d, hd, one.symm, .inr ⟨rfl, Rows.slotsRuntime, Rows.slotsConst,
    rfl, rfl, rfl, List.mem_cons_self⟩⟩ (by simpa using ht) (by simp)

private theorem lookupSig {n : String} {sig : Sig} {xs : List (String × Sig)}
    (h : xs.lookup n = some sig) : (n, sig) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases he : n = k
    · subst k
      simp [List.lookup] at h
      cases h
      exact List.mem_cons_self
    · have ne : (n == k) = false := by simp [he]
      rw [List.lookup_cons, ne] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem signatureU64 (sc : NameScope) (ref : Bool) :
    SignatureType inv sc ref [.prim "u64"] :=
  ⟨Ty.u64, rfl, rfl, True.intro, ArgumentType.u64⟩

-- The table is finite. Reduce the written types in the actual signature's
-- scope, leaving the inventory of the calling program arbitrary.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem signatures (program : ProgramInventory inv) (n : String) (sig : Sig)
    (get : l3Fixture.prelSig n = some sig) : SignatureTypes inv fixtureParams l3Fixture n sig := by
  have mem := lookupSig (xs := prelSigs) (n := n) get
  have box {ctx nc} {t : Ty} (ht : ArgumentType inv ctx nc t) :
      ArgumentType inv ctx nc (.named (.prelude "Box") [t] [] []) := by
    refine single ?_ ht (by simp)
    obtain ⟨_, eq⟩ := program
    unfold Inventory.find?
    rw [eq]
    rfl
  simp only [prelSigs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with e | e | e | e | e | e <;> cases e
  all_goals
    refine ⟨?_, by simp <;> exact signatureU64 _ _⟩
    intro x hx
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact ⟨.param 0, rfl, rfl, True.intro, ArgumentType.param (Nat.zero_lt_succ 0)⟩
    · exact ⟨.named (.prelude "Box") [.param 0] [] [], rfl, rfl, True.intro,
        box (ArgumentType.param (Nat.zero_lt_succ 0))⟩
  · subst x
    refine ⟨.named (.prelude "Slots") [.param 0] [.param 0] [], rfl, rfl, True.intro,
      single ?_ (ArgumentType.param (Nat.zero_lt_succ 0)) ?_⟩
    · obtain ⟨_, eq⟩ := program
      unfold Inventory.find?
      rw [eq]
      rfl
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact Nat.zero_lt_succ 0
  · rcases hx with rfl | rfl
    · exact ⟨.param 0, rfl, rfl, True.intro, ArgumentType.param (Nat.zero_lt_succ 0)⟩
    · refine ⟨.named (.prelude "Frozen") [.param 0] [] [], rfl, rfl, True.intro,
        single ?_ (ArgumentType.param (Nat.zero_lt_succ 0)) (by simp)⟩
      obtain ⟨_, eq⟩ := program
      unfold Inventory.find?
      rw [eq]
      rfl
  · rcases hx with rfl | rfl
    · exact signatureU64 _ _
    · exact ⟨.named (.prelude "Box") [.named (.prelude "Slots") [.param 0] [] []] [] [], rfl, rfl, True.intro,
        box (runtimeSlots program (ArgumentType.param (Nat.zero_lt_succ 0)))⟩
  · rcases hx with rfl | rfl
    · exact signatureU64 _ _
    · refine ⟨.named (.prelude "Box") [.named (.prelude "Paged") [.param 0] [] []] [] [], rfl, rfl, True.intro,
        box (single ?_ (ArgumentType.param (Nat.zero_lt_succ 0)) (by simp))⟩
      obtain ⟨_, eq⟩ := program
      unfold Inventory.find?
      rw [eq]
      rfl
  · subst x
    refine ⟨.named (.prelude "Ring") [.param 0] [.param 0] [], rfl, rfl, True.intro,
      single ?_ (ArgumentType.param (Nat.zero_lt_succ 0)) ?_⟩
    · obtain ⟨_, eq⟩ := program
      unfold Inventory.find?
      rw [eq]
      rfl
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact Nat.zero_lt_succ 0

end FixtureRows

example : ConstEvalTyped := Kernel.constEvalTyped

example : ExpandedArguments → LookupUnique → LookupByRoleOnly → ModuleVerdictSources →
    InterfaceConstantsTyped := Kernel.interfaceConstantsTyped_of

example : SummaryFixedPoint → CopyDecides := Kernel.copyDecides_of
example : SummaryFixedPoint → DropDecides := Kernel.dropDecides_of
example : SummaryFixedPoint → EqTypeDecides := Kernel.eqTypeDecides_of
example : SummaryFixedPoint → ConstAdmittedDecides := Kernel.constAdmittedDecides_of
example : SummaryFixedPoint → BoundGrantsCapability := Kernel.boundGrantsCapability_of
example : InstantiationPreservesWellFormed := Kernel.instantiationPreservesWellFormed

example : SummaryFixedPoint → PlacementDecides := placementDecides_of

example : LayoutDecides := Kernel.layoutDecides
example : PartTypesFinite → LayoutAcyclicWellFormed := Kernel.layoutAcyclicWellFormed_of
example : CeilingWellFormed := Kernel.ceilingWellFormed
example : AllocSizeTotal := Kernel.allocSizeTotal

example : ExpandedArguments → LookupUnique → LookupByRoleOnly → LookupExtendsResolve →
    PlacementDecides → ConstArgumentSources → InventorySources → ModuleReportSources →
    ModuleVerdictSources → ScopeTypeSources := scopeTypeSources_of

namespace MemberScope

open Chapter6Testing

-- Inspect supporting files too. An absent record has no declarations.
private def sourceRecords (p : Program) : Bool :=
  p.records.all fun (f, r) => r.aliases.all SourceRecord.aliasClass && r.decls.all fun d =>
    SourceRecord.paths f r d && SourceRecord.shape d && SourceRecord.kindShape d

-- FN-3. A type binder in an interface application supplies the parameter
-- of its member result. Replacing it with a const binder is a kind error.
private def iface := ifaceView "I"
  [{ name := "get", site := cat 12 19,
     sig := { results := [{ name := "r", ty := tyN "T" }], row := [.lit "pure"] } }]
  (cat 5 9) [{ name := "T" }]

private def getMember := callW (here "I") (cat 110 115) (member := some "get")

private def groupParam (binder : String) : Generic :=
  { name := "I", kind := "interface", group := some (here "I"), binders := [binder] }

private def consumer (binder : String) : DeclView :=
  unitDecl "take" [groupParam binder] 100 [stmt (.letE "x" (.call getMember)) (cat 102 116)]

private def program (binder : String) := withMain [.decl iface, .decl (consumer binder)]

private def reports (p : Program) : Option (List Staged) :=
  let t := p.typed fixtureParams l3Fixture
  match boundUnit t with
  | .ok u => some (u.modules.flatMap (tagged (chapter5Judgments fixtureParams ++
      chapter6Judgments fixtureParams l3Fixture) t))
  | _ => none

private def scope (d : DeclView) := NameScope.of fixtureParams l3Fixture (program "U") bundleModule constructedFile d

example : (program "U").untyped.records = (program "U").records := rfl
#guard sourceRecords (program "U")

-- The only interface in these two records belongs to std::process.
private theorem recorded (n : ModId) : SourceRecord.interfaceRecorded (program "U") n = true := by
  by_cases file : n.interfaceFile = processFile
  · have dir : n.dir = processFile.1 := congrArg Prod.fst file
    have separate : (program "U").isBundleModule n = false := by
      change (n == rootMod) = false
      have ne : n ≠ rootMod := fun eq =>
        (by decide : rootMod.interfaceFile ≠ processFile) (eq ▸ file)
      simp [ne]
    have present : ((program "U").recordsOf n).contains n.interfaceFile = true := by
      simp only [Program.recordsOf, separate, Bool.false_eq_true, ↓reduceIte, dir, file]
      rfl
    rw [SourceRecord.interfaceRecorded, Bool.or_eq_true]
    exact Or.inr present
  · have other : n.interfaceFile ≠ constructedFile := fun eq =>
      (by decide : "module.wfm" ≠ "constructed.wf") (congrArg Prod.snd eq)
    have records : ∃ r, (program "U").records =
        [(constructedFile, r), (processFile, processInterface)] := ⟨_, rfl⟩
    obtain ⟨r, h⟩ := records
    have missing : (program "U").view n.interfaceFile = {} := by
      simp [Program.view, h, List.lookup_cons, beq_eq_false_iff_ne.mpr other,
        beq_eq_false_iff_ne.mpr file]
    have empty : ((program "U").view n.interfaceFile).decls.isEmpty = true := by
      rw [missing]
      rfl
    simp [SourceRecord.interfaceRecorded, empty]

-- The guard covers the consumer's file and the process interface.
example (checked : sourceRecords (program "U") = true) : SourceFormat (program "U") := by
  apply SourceRecord.program_format recorded (SourceRecord.module_paths (by decide))
  intro f r hr
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked (f, r) hr)
  have each (d) (hd : d ∈ r.decls) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp both.2 d hd)
  refine ⟨?_, fun d hd => Bool.and_eq_true_iff.mp (each d hd).1, fun d hd => (each d hd).2,
    fun a ha => List.all_eq_true.mp both.1 a ha⟩
  rcases List.mem_cons.mp hr with eq | tail
  · cases eq
    rfl
  · cases List.mem_singleton.mp tail
    rfl

#guard !SourceRecord.shape { iface with header := { generics := [{ name := "T", kind := "type" }] } }

#guard
  let p := program "U"
  let d := consumer "U"
  let sc := scope d
  let cx := (typeDecl sc (Inventory.ofProgram fixtureParams l3Fixture p)).2
  reports p == some [] && decide (bundleModule ∈ p.unitModules) && (boundsOf sc d).length == 1 &&
    match (Kernel.resolveCallee cx (some 0) getMember |>.run {}).1 with
    | some (.member (.decl m "I") _ "get") =>
      m == bundleModule && (cx.locals.lookup ("x", some 0, .block [])).bind (·.mt.ownedTy?) == some (.param 0)
    | _ => false

-- FN-3 line 1145 locates the wrong binder kind at the interface application.
#guard reports (program "n") ==
  some [(.semantic, condRej "FN-3" 3 (cat 100 101) ["I", "[n]", "1 header parameters"])]

example : (constructedFile, consumer "U") ∈ moduleDecls (program "U") bundleModule :=
  List.mem_iff_getElem?.mpr ⟨1, rfl⟩

-- The consumer's membership alone suffices to locate the interface.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
example {u : BoundUnit} (v : L3.Selection.InUnit u (scope (consumer "U"))) :
    L3.Selection.InUnit u (scope iface) :=
  v.member (g := groupParam "U") (r := .decl bundleModule "I") List.mem_cons_self rfl

end MemberScope

theorem fixture_rows : RowsInDomain fixtureParams l3Fixture := by
  intro inv program
  refine ⟨?_, FixtureRows.signatures program⟩
  intro ctx nc op ts us t result args
  simp only [l3Fixture] at result
  split at result
  · cases result
    exact ArgumentType.bool program
  · split at result
    · obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.mp result
      exact args t (by simp)
    · cases us with
      | nil => cases result
      | cons x xs =>
        cases result
        exact args _ (List.mem_append_right _ List.mem_cons_self)

namespace FixtureRows

private def constSig (ty : TyW) : Sig :=
  { generics := [{ name := "n", kind := "const", ty }],
    results := [{ name := "r", ty := tyP "u64" }] }

private def runSig (args : List TyW) : Sig :=
  { params := [{ name := "xs", kind := "&", ty := tyN "Run" args }] }

private abbrev validSig (sig : Sig) :=
  SignatureTypes (Inventory.of []) fixtureParams l3Fixture "place_back" sig

-- Keep the result fixed. Only the const receiver's written type changes.
#guard constParamTy (preludeScope fixtureParams l3Fixture "place_back" (constSig (tyP "u64"))) "n" ==
  some Ty.u64

example : validSig (constSig (tyP "u64")) := by
  constructor
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact signatureU64 _ _
  · intro g hg _
    obtain rfl := List.mem_singleton.mp hg
    exact signatureU64 _ _

set_option maxRecDepth 4096 in
example : ¬ validSig (constSig (tyN "Unknown")) := by
  intro h
  obtain ⟨t, ok, _⟩ := h.2 { name := "n", kind := "const", ty := tyN "Unknown" } List.mem_cons_self rfl
  have impossible := congrArg Except.toOption ok
  change (none : Option Ty) = some t at impossible
  cases impossible

private theorem missingOption : ¬ Applied (Inventory.of []) (.named (.prelude "Option") [] [] []) := by
  intro ht
  obtain ⟨d, hd, arity, _⟩ := (applied_named.mp ht).1
  have wrong := congrArg (Option.map fun d : Decl => d.tparams.length) hd
  change some 1 = some d.tparams.length at wrong
  rw [← arity] at wrong
  cases wrong

set_option maxRecDepth 4096 in
example : ¬ validSig (constSig (tyN "Option")) := by
  intro h
  obtain ⟨t, ok, _, _, ht⟩ := h.2 { name := "n", kind := "const", ty := tyN "Option" } List.mem_cons_self rfl
  change (Except.ok (.named (.prelude "Option") [] [] []) : Except (Option Rejection) Ty) = .ok t at ok
  cases ok
  exact missingOption ht.1

-- All four malformed spellings project to the same Ty as Run<unit>.
private abbrev runScope (args : List TyW) :=
  preludeScope fixtureParams l3Fixture "place_back" (runSig args)

private theorem invalidRun (args : List TyW)
    (read : elabTy (runScope args) none default (tyN "Run" args) = .ok (.run true .unit))
    (missing : elabTy (runScope args) none default
      (referentBody (runScope args) none default (tyN "Run" args)) ≠ .ok .unit) :
    ¬ validSig (runSig args) := by
  intro h
  obtain ⟨t, ok, _, form, _⟩ := h.1 { name := "xs", kind := "&", ty := tyN "Run" args } List.mem_cons_self
  have eq := Except.ok.inj (read.symm.trans ok)
  subst t
  exact missing form.2

example : ¬ validSig (runSig []) := invalidRun _ rfl (by intro h; cases h)
example : ¬ validSig (runSig [[.const { left := .num 1 }]]) := invalidRun _ rfl (by intro h; cases h)
example : ¬ validSig (runSig [[.fnArg (here "f") 0]]) := invalidRun _ rfl (by intro h; cases h)
example : ¬ validSig (runSig [tyP "unit", tyP "u64"]) := invalidRun _ rfl (by intro h; cases h)

example : validSig (runSig [tyP "unit"]) := by
  constructor
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨.run true .unit, rfl, rfl, ⟨rfl, rfl⟩, ArgumentType.run.mpr ArgumentType.unit⟩
  · simp [runSig]

-- A run cannot itself be the ordinary element of another run.
set_option maxRecDepth 4096 in
example : ¬ validSig (runSig [tyN "Run" [tyP "unit"]]) := by
  intro h
  obtain ⟨t, ok, ordinary, _⟩ := h.1
    { name := "xs", kind := "&", ty := tyN "Run" [tyN "Run" [tyP "unit"]] } List.mem_cons_self
  change (Except.ok (.run true (.run true .unit)) : Except (Option Rejection) Ty) = .ok t at ok
  cases ok
  cases ordinary

-- A failing lookup must rule out the interface even when paramMT would
-- recover with unit. Exercise the same obligation for reference results.
private def withResult (kind : String) (ty : TyW) : L3Params :=
  { l3Fixture with prelSig := fun _ => some { results := [{ name := "r", kind, ty }] } }

private theorem resultInDomain {kind : String} {ty : TyW}
    (h : RowsInDomain fixtureParams (withResult kind ty)) :
    let sig : Sig := { results := [{ name := "r", kind, ty }] }
    let sc := preludeScope fixtureParams (withResult kind ty) "place_back" sig
    ∃ t, elabTy sc none default ty = .ok t ∧ Applied (Inventory.of []) t := by
  let x : Param := { name := "r", kind, ty }
  obtain ⟨t, ok, _, _, ht⟩ := ((h (Inventory.of []) ⟨[], rfl⟩).2 "place_back"
    { results := [x] } rfl).1 x List.mem_cons_self
  exact ⟨t, ok, ht.1⟩

set_option maxRecDepth 4096 in
private theorem unknownResult (kind : String) :
    ¬ RowsInDomain fixtureParams (withResult kind (tyN "Unknown")) := by
  intro h
  obtain ⟨t, ok, _⟩ := resultInDomain h
  have impossible := congrArg Except.toOption ok
  change (none : Option Ty) = some t at impossible
  cases impossible

example : ¬ RowsInDomain fixtureParams (withResult "" (tyN "Unknown")) := unknownResult ""
example : ¬ RowsInDomain fixtureParams (withResult "&" (tyN "Unknown")) := unknownResult "&"

-- A successful lookup alone still admits Option with its argument missing.
set_option maxRecDepth 4096 in
example : ¬ RowsInDomain fixtureParams (withResult "" (tyN "Option")) := by
  intro h
  obtain ⟨t, ok, ht⟩ := resultInDomain h
  change (Except.ok (.named (.prelude "Option") [] [] []) : Except (Option Rejection) Ty) = .ok t at ok
  cases ok
  exact missingOption ht

example : ¬ RowsInDomain fixtureParams { l3Fixture with opResult := fun _ _ _ => some (.param 5) } := by
  intro h
  have ht := (h (Inventory.of []) ⟨[], rfl⟩).1 [] 0 "+" [] [Ty.u64, Ty.u64] (.param 5) rfl
    (by simpa using (ArgumentType.u64 (inv := Inventory.of []) (ctx := []) (nc := 0)))
  exact Nat.not_lt_zero 5 (ht.2.1 5 List.mem_cons_self)

end FixtureRows

-- FN-3 expands Key<K> to the type and the hash function, before the
-- following const and type. Each index counts only earlier peers.
private def groupKinds : List Kind :=
  let p := groupCall [tyN "SeedKey"]
  match (p.view constructedFile).decls.find? (·.name == "find") with
  | none => []
  | some d =>
    let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
    (expandParams sc (d.header.generics ++
      [{ name := "n", kind := "const", ty := tyP "u64" }, { name := "U" }])).map kindOf

#guard positions groupKinds == [⟨0, .ty, 0⟩, ⟨1, .fn, 0⟩, ⟨2, .const, 0⟩, ⟨3, .ty, 1⟩]
#guard ordinal? groupKinds .ty 1 == some 3
#guard ordinal? groupKinds .fn 1 == none

-- FN-6 uses the full position even when each kind has just one parameter.
#guard admitted [.ty, .const] [.ty, .const] 1 (.constant (.param 0))
#guard !admitted [.ty, .const] [.const, .ty] 0 (.constant (.param 0))
#guard !admitted groupKinds [.const, .ty, .fn, .ty] 2 (.formal .fn 0)
#guard admitted groupKinds groupKinds 1 (.formal .fn 0)
#guard !admitted groupKinds [.ty, .ty, .const, .ty] 1 (.formal .fn 0)
#guard !admitted groupKinds groupKinds 0 (.formal .fn 0)
#guard admitted groupKinds groupKinds 0 (.nominal (.prelude "Array") [.unit, .constant (.lit 2)])
#guard !admitted groupKinds groupKinds 0 (.nominal (.prelude "Array") [.unit, .constant (.param 0)])
#guard !admitted groupKinds groupKinds 1 (.function (.prel "f") [.function (.prel "g") [.formal .ty 0]])

-- FN-6 discharges all five intermediate statements. Only the proof
-- about owned parts also needs expansion and lookup by role.
example : LookupExtendsResolve → AcceptedGraphAcyclic → WrittenEdges → InstancesFinite :=
  Kernel.instancesFinite_of

example : LookupExtendsResolve → AcceptedGraphAcyclic → WrittenEdges →
    ExpandedArguments → LookupByRoleOnly → PartTypesFinite :=
  Kernel.partTypesFinite_of

-- Field types follow from expansion and lookup before the module verdict
-- proof builds the inventory's well-formedness from those same fields.
example : ExpandedArguments → LookupByRoleOnly → ModuleFieldSources :=
  Kernel.moduleFieldSources_of

-- Both cycle proofs use the graph rows of the formed unit.
example (acyclic : AcceptedGraphAcyclic) (p : Program) (u : BoundUnit)
    (ok : boundUnit p = .ok u) (m : ModId) (mem : m ∈ u.modules)
    (row : p.isBundleModule m = false) : ¬ Reaches (DependsOn p) m m :=
  acyclic p u ok m mem row

-- Both list results use only the cycle and report premises.
example : BindingCycleChecks → ApplicationReportChecks → ArgumentExpansionExists :=
  argumentExpansionExists_of

example : BindingCycleChecks → ApplicationReportChecks → ParameterHeadExpansions :=
  parameterHeadExpansions_of

example : ExpandedArguments → ModuleVerdictSources → RawExchangeSources := rawExchangeSources_of

#print axioms Kernel.bindingCycleChecks_of
#print axioms Kernel.argumentExpansionExists_of
#print axioms Kernel.parameterHeadExpansions_of
#print axioms Kernel.rawExchangeSources_of
#print axioms Kernel.scopeTypeSources_of
#print axioms Kernel.argumentKindsAndScope_of
#print axioms Kernel.expandedArguments_of_graph

-- The expanded arguments wait only for the module graph's acyclicity and
-- the construction headers the draft does not yet give (#1415).
example : Modules.AcceptedGraphAcyclic → ConstructionHeaders → ExpandedArguments :=
  expandedArguments_of_graph

example (once : InventoryConditionsGiveOnce) (reports : ApplicationReportChecks)
    (kinds : ArgumentKindsAndScope)
    (roles : LookupByRoleOnly)
    (resolve : LookupExtendsResolve) (acyclic : AcceptedGraphAcyclic) (edges : WrittenEdges) :
    ModuleFieldSources ∧ PartTypesFinite := by
  have cycles : BindingCycleChecks := bindingCycleChecks_of resolve once acyclic
  have lists : ArgumentExpansionExists := argumentExpansionExists_of cycles reports
  have ea := expandedArguments_of cycles reports lists kinds argumentNumbering parameterOrigins
    argumentSubstitution instantiationArity argumentEncoding
  exact ⟨moduleFieldSources_of ea roles, partTypesFinite_of resolve acyclic edges ea roles⟩

example (src : NameScope) (checks : ApplicationChecks src)
    (passed : ArgumentsPass src.pr src.l3 src.p) (source : SourceFormat src.p)
    (mem : (src.f, src.d) ∈ moduleDecls src.p src.m)
    (s : Site) (a : Argument) (use : L3.Use src s a) (t : Ty) (part : typePart a = some t) :
    WrittenExpansions src ∧ ArgumentType (Inventory.ofProgram src.pr src.l3 src.p)
      (boundsOf src src.d) ((L3.header src).count .const) t :=
  ⟨(checks.complete passed source.shape).1,
   (checks.kinds passed).uses.projectedType s a use
     (source.useBindings (sc := src) (source.genericParams (sc := src) mem) s a)
     a (.self _) t part⟩

example (src : NameScope) (checks : ApplicationChecks src)
    (formed : L3.Formed src.pr src.l3 src.p)
    (mem : (src.f, src.d) ∈ moduleDecls src.p src.m)
    (s : Site) (a : Argument) (use : ArgumentUse src s a) :
    WrittenExpansions src ∧ Projectable src a :=
  ⟨(checks.complete formed.arguments formed.source.shape).1,
   (checks.kinds formed.arguments).uses.projection s a use
     (formed.source.useBindings (sc := src) (formed.source.genericParams (sc := src) mem) s a)⟩

-- OP-13 fixes the lengths. The word in part one is the total element count.
private def totalWord (n : Nat) : Owned :=
  .agg false 0 (.full (.int 64 false 0) (.full (.int 64 false n) .nil))

#guard (List.range 4).map (checkedExtent (fun _ => some [2, 0, 3]) (totalWord 5)) ==
  [some (0, 2), some (2, 2), some (2, 5), none]
#guard checkedExtent (fun _ => some [1, 1, 3]) (totalWord 5) 1 == some (1, 2)
#guard checkedExtent (fun _ => some []) (totalWord 0) 0 == none
#guard checkedExtent (fun _ => some [0]) (totalWord 0) 0 == some (0, 0)
#guard checkedExtent (fun _ => some [2, 0, 3]) (totalWord 4) 0 == none
#guard checkedExtent (fun _ => some [2, 0, 3]) (totalWord 6) 0 == none
#guard checkedExtent (fun _ => none) (totalWord 0) 0 == none
#guard checkedExtent (fun _ => some [0]) .unit 0 == none

-- TYPE-1 and TYPE-12 determine both flags, even when the other cells
-- come from a record that marks every primitive as a handle.
private def projectedFlags (t : Ty) : Bool × Bool :=
  let inv := Inventory.of []
  let base := actualCells inv (fun _ => some [])
  let conflict := { base with primitive := fun _ => true, handle := fun _ => true }
  let tc := rowCells inv (pageFor inv) (fun _ => some []) conflict
  (tc.primitive t, tc.handle t)

#guard projectedFlags Ty.u64 == (true, false)
#guard projectedFlags (Ty.prelude "Shared" [Ty.u64]) == (false, true)
#guard projectedFlags Ty.bool == (false, false)

-- The owned-part projection includes map entries and array element types.
-- A readonly measure and a borrowed entries view add no owned child.
private def cells := actualCells (Inventory.of []) (fun _ => none)

#guard ownedPartTypes cells (Ty.prelude "ConcurrentHashMap" [Ty.u64]) == [Ty.option Ty.u64]
#guard ownedPartTypes cells (Ty.prelude "Array" [Ty.u8] [.lit 0]) == [Ty.u8]
#guard ownedPartTypes cells (Ty.prelude "Box" [Ty.u8]) == [Ty.u8]
#guard ownedPartTypes cells (Ty.prelude "Entries" [Ty.u8]) == []
#guard !(cells.subscript (Ty.prelude "Entries" [Ty.u8])).injective

namespace ReleaseProjection

local instance : DecidableEq Ty := fun a b =>
  if h : a.beq b = true then isTrue (Capabilities.eq_ty a b h)
  else isFalse (by rintro rfl; exact h (RootCycles.ty_beq_self a))

private def boxedByte : Ty := Ty.prelude "Box" [Ty.u8]

private def boxedOption : Ty := Ty.option boxedByte

private def sized (shape : String) (elem : Ty) (n : Nat) : Ty :=
  Ty.prelude shape [elem] [.lit n]

private def readFile : Ty := .named (.host "std::fs::ReadFile") [] [] []

private def buffer (n : Nat) : Ty :=
  .named (.program bundleModule "ReleaseBuffer") [] [.lit n] []

private def bufferWithLivePart : Ty :=
  .named (.program bundleModule "ReleasePair") [] [] []

private def inventory : Inventory :=
  Inventory.of [
    ("ReleaseBuffer", { cparams := 1, fields := [
      { name := "items", ty := Ty.prelude "Array" [boxedOption] [.op "-" (.param 0) (.lit 1)] }
    ] }),
    ("ReleasePair", { fields := [
      { name := "buffer", ty := buffer 1 }, { name := "live", ty := boxedOption }
    ] })]

private def projected := actualCells inventory (fun _ => none)

private def runtimeArray : Ty := Ty.prelude "Array" [boxedByte]

private def releaseTypes : List Ty :=
  [Ty.u8, boxedByte, boxedOption, readFile, buffer 1, buffer 2, bufferWithLivePart, runtimeArray,
    sized "Array" boxedOption 0, sized "Array" boxedOption 1,
    Ty.prelude "Box" [sized "Array" boxedByte 0],
    sized "Array" Ty.u8 1, sized "Array" readFile 0] ++
  ["Array", "Slots", "Ring"].flatMap fun shape =>
    [sized shape boxedByte 0, sized shape boxedByte 1]

private def doesWork (t : Ty) : Bool := releaseDoesWork projected releaseTypes t

-- STOR-3's finite type walk has every root and its owned-part types.
#guard releaseTypes.all (fun t => (ownedPartTypes projected t).all releaseTypes.contains)
#guard projected.fields (buffer 1) == [sized "Array" boxedOption 0]
#guard projected.fields (buffer 2) == [sized "Array" boxedOption 1]

-- TYPE-12 counts only element releases possible at the type's capacity.
#guard !doesWork (sized "Array" boxedByte 0)
#guard !doesWork (sized "Slots" boxedByte 0)
#guard !doesWork (sized "Ring" boxedByte 0)
#guard ["Array", "Slots", "Ring"].all (fun s => doesWork (sized s boxedByte 1))
#guard !doesWork (buffer 1)
#guard doesWork (buffer 2)
#guard doesWork bufferWithLivePart
#guard doesWork runtimeArray
#guard doesWork (Ty.prelude "Box" [sized "Array" boxedByte 0])
#guard !doesWork (sized "Array" Ty.u8 1)

-- Drop still reads the element type even when no release can reach it.
#guard ownedPartTypes projected (sized "Array" readFile 0) == [readFile]
#guard !projected.drop (sized "Array" readFile 0)
#guard projected.drop (sized "Array" boxedByte 0)
#guard !doesWork (sized "Array" readFile 0)

end ReleaseProjection

-- A shared handle's state type is its type argument; a frozen handle, a box
-- and a primitive have none.
#guard cells.state (Ty.prelude "Shared" [Ty.u64]) == some Ty.u64
#guard cells.state (Ty.prelude "SharedRead" [Ty.u8]) == some Ty.u8
#guard cells.state (Ty.prelude "Frozen" [Ty.u64]) == none
#guard cells.state (Ty.prelude "Box" [Ty.u64]) == none
#guard cells.state Ty.u64 == none

-- Check the definition itself, even when the inventory lists its signature.
private def localErrors (second : String) : List String :=
  let sig : Sig := { params := [{ name := "x", ty := tyP "u8" }, { name := second, ty := tyP "u64" }] }
  let d := fnView "run" sig [] (cat 5 20)
  let pub := { d with body := false, header := { sig with params := sig.params.take 1 } }
  (recordLocalFaults fixtureParams l3Fixture [pub] d).map (·.rule)

#guard localErrors "x" == ["TYPE-6"]
#guard (localErrors "y").isEmpty
#guard !emptyEntryHeader (mainView [] (cat 2 4) { generics := [{ name := "T" }] })
#guard emptyEntryHeader (mainView [] (cat 2 4))

-- Omitting the function or exchanging the arguments preserves the Ty projection.
private def wrapArgument (xs : List Argument) : Bool :=
  let d : DeclView := {
    kind := .struct, name := "Wrap", site := cat 2 10,
    header := { generics := [{ name := "T" }, { name := "act", kind := "fn", fnSig := some {} }] } }
  let p := constructed [.decl d]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  fullArgument sc (Kernel.L3.header sc)
    (.nominal (.prelude "Option") [.nominal (.program bundleModule "Wrap") xs])

#guard wrapArgument [.unit, .fnParam 0]
#guard !wrapArgument [.unit]
#guard !wrapArgument [.fnParam 0, .unit]
#guard !wrapArgument [.unit, .fnParam 1]

namespace NestedActual

private def wrapper : DeclView := {
  kind := .struct, name := "Wrap", site := cat 2 10,
  header := { generics := [{ name := "act", kind := "fn", fnSig := some {} }] } }

private def caller := fnView "f"
  { generics := ["a", "b"].map fun n => { name := n, kind := "fn", fnSig := some {} } }
  [] (cat 11 20)

private def scope := NameScope.of fixtureParams l3Fixture
  (bundleProgram constructedFile { items := [.decl wrapper, .decl caller] }) bundleModule constructedFile caller

private def written (name : String) := tyN "Wrap" [[.fnArg (here name) 0]]
private def wrapId := DeclId.ofRef scope.p.stdRoot (.decl bundleModule "Wrap")

-- Both applications project to the same type. The written argument
-- still selects the second function parameter inside the nominal.
#guard ["a", "b"].all fun n =>
  (elabTy scope none caller.site (written n)).toOption == some (.named wrapId [] [] [])

set_option maxRecDepth 4096 in
example (read : FullReader) (h : ReadsArguments read) :
    read scope none caller.site [written "b"] = some [.nominal wrapId [.fnParam 1]] :=
  (h.exactly _ _ _ _ _).mpr
    (.nominal _ _ _ (here "Wrap") 1 [.fnArg (here "b") 0] [[.fnArg (here "b") 0]]
      wrapId [] [] [.fnParam 1] rfl rfl rfl (.formal _ _ _ (here "b") 0 [] [] 1 rfl rfl))

private def selects (read : FullReader) (name : String) (index : Nat) : Bool :=
  match read scope none caller.site [written name] with
  | some [.nominal d [.fnParam j]] => d == wrapId && j == index
  | _ => false

#guard selects FullArguments.read "a" 0 && selects FullArguments.read "b" 1
#guard (FullArguments.run scope none caller.site [written "b"]).2.known.isEmpty

#guard
  let pick := fnView "pick" { generics := [{ name := "p", kind := "fn", fnSig := some {} }] } [] (cat 21 25)
  let sc := NameScope.of fixtureParams l3Fixture (constructed [.decl wrapper, .decl caller, .decl pick])
    bundleModule constructedFile caller
  let arg := tyN "Wrap" [[.fnArg (here "pick") 1, .fnArg (here "b") 0]]
  match FullArguments.read sc none caller.site [arg] with
  | some [.nominal d [.function r [.fnParam 1]]] => d == wrapId && r == .decl bundleModule "pick"
  | _ => false

#guard
  let read := FullArguments.read scope none caller.site
  (read [[.fnArg (here "b") 1, .prim "u8"]]).isNone &&
    (read [[.fnArg (here "b") 0, .prim "u8"]]).isNone &&
    (read [[.name (here "Wrap") 1]]).isNone &&
    (read [tyN "Wrap" [[.fnArg (here "missing") 0]]]).isNone

end NestedActual

-- Earlier parameters shift each of the three independent indices.
#guard
  let i := ifaceView "I" [i32Member "first" (cat 5 8), i32Member "last" (cat 9 12)] (cat 2 4)
    [{ name := "X" }, { name := "k", kind := "const", ty := tyP "u64" }]
  let f := fnView "f" { generics := [{ name := "U" }, { name := "V" },
    { name := "m", kind := "const", ty := tyP "u64" }, { name := "g", kind := "fn", fnSig := some {} },
    { name := "I", kind := "interface", group := some (here "I"), binders := ["T", "n"] }] } [] (cat 13 30)
  let sc := NameScope.of fixtureParams l3Fixture (constructed [.decl i, .decl f]) bundleModule constructedFile f
  let read := FullArguments.read sc none f.site
  let n : TyW := [.const { left := .name "n" }]
  match read [tyN "I" [tyN "T", n], tyP "u8"] with
  | some [.typeParam 2, .constant (.param 1), .fnParam 1, .fnParam 2, .int 8 false] =>
    (read [tyN "I" [tyN "U", n]]).isNone
  | _ => false

-- Both sides of a function formal's signature contribute edges.
-- Strip only the reference wrapper, retaining the nominal and its arguments.
private def signatureWords : List TyW :=
  let elem := tyN "Option" [tyP "u8"]
  let sig : FnSigW := {
    params := [{ name := "a", kind := "&", ty := tyN "Run" [elem] }],
    results := [{ name := "r", ty := tyN "Box" [tyP "u8"] }] }
  let d := fnView "apply" { generics := [{ name := "pick", kind := "fn", fnSig := some sig }] } [] (cat 2 9)
  let sc := NameScope.of fixtureParams l3Fixture (constructed [.decl d]) bundleModule constructedFile d
  (formalTypes d).flatMap (referentItems sc none d.site)

#guard signatureWords == [tyN "Option" [tyP "u8"], tyN "Box" [tyP "u8"]]

-- The function mentions only Buffer<n>. The subtraction is in its field.
private def bufferScope : NameScope :=
  let c : ConstW := { left := .name "n", op := some ("-", "", .num 1) }
  let d : DeclView := {
    kind := .struct, name := "Buffer", site := cat 2 10,
    header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
    fields := [{ name := "data", site := cat 12 25, ty := tyN "Array" [tyP "u8", [.const c]] }] }
  let p := constructed [.decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def bufferFaults (n : Nat) : List (String × Site) :=
  (constQuestions bufferScope [.lit n]).map fun r => (r.rule, r.site)

#guard bufferFaults 0 == [("CONST-1", cat 12 25)]
#guard (bufferFaults 1).isEmpty

-- Only a direct exchange gets its type from its operands (OP-10).
private def helperScope : NameScope :=
  let d := fnView "helper" { generics := [{ name := "T" }] } [] (cat 2 10)
  let main := mainView [] (cat 11 40)
  NameScope.of fixtureParams l3Fixture (constructed [.decl d, .decl main]) bundleModule constructedFile main

#guard fullArgument helperScope [] (.function (.prel "swap") [.unit])
#guard !fullArgument helperScope [] (.function (.prel "swap") [])
#guard fullCall helperScope (.function (.prel "swap") [])
#guard !fullCall helperScope (.function (.prel "swap") [.unit])
#guard !fullCall helperScope (.function (.decl bundleModule "helper") [])
#guard fullCall helperScope (.function (.decl bundleModule "helper") [.unit])

-- A missing prelude signature cannot establish an empty function header.
#guard !fullArgument helperScope [] (.function (.prel "place_back") [])

-- The direct exchange reads the written list even if it cannot expand,
-- independently of the generic list in the supplied prelude signature.
example {sc : NameScope} (reports : ApplicationReports sc) (i : Nat) (c : Modules.CallW)
    (n : String) (exchange : sc.l3.exchange n = true)
    (mem : (i, c) ∈ sc.d.writtenCalls)
    (resolved : (Id.run ((_root_.Kernel.resolveCallee (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p))
        (some i) c).run {})).1 = some (.prelude n))
    (written : c.targs ≠ []) :
    ∃ bad, (Stage.semantic, bad) ∈ argumentFaults sc ∧ bad.rule = "OP-10" ∧ bad.site = c.site := by
  exact ⟨_, (reports.direct i c mem).1 n resolved exchange written, rfl, rfl⟩

#guard ["Array", "Slots", "Ring"].all fun name =>
  let id := DeclId.prelude name
  let elem := Argument.int 8 false
  fitsNominal helperScope id [elem] && fitsNominal helperScope id [elem, .constant (.lit 4)] &&
    !fitsNominal helperScope id [.constant (.lit 4), elem] &&
    !fitsNominal helperScope id [.constant (.lit 4)]

-- A partial raw function is FN-3 condition 6 at the argument.
private def helperErrors (xs : List TyW) : List (String × Site × Option String) :=
  (rawArgFaults helperScope (some 0) (cat 22 31) (here "helper") xs.length 0 xs.flatten).map
    fun x => (x.2.rule, x.2.site, x.2.payload.head?)

#guard helperErrors [] == [("FN-3", cat 22 31, some "condition 6")]
#guard (helperErrors [tyP "u8"]).isEmpty

-- The entry selects outer. Only the two fn tokens are raw arguments.
private def entryArgumentSites : List (Site × String) :=
  let e : BindEntry := {
    member := "run", fn := here "outer", site := cat 12 60,
    targs := [[.fnArg (here "wrapper") 1, .fnArg (here "helper") 0]] }
  let d := bindingView "Chosen" "I" [] [e] (cat 2 10)
  let located := { d with rawArgSites := [(0, cat 22 55), (1, cat 39 48)] }
  (rawTokens located).map fun (_, s, q, _, _) => (s, q.text)

#guard entryArgumentSites == [(cat 22 55, "wrapper"), (cat 39 48, "helper")]

-- The local entry table is empty in both cases. Only B : I<B> cycles.
private def bindingErrors (arg : TyW) : List (String × Site × Option String) :=
  let iface := ifaceView "I" [] (cat 2 10) [{ name := "T" }]
  let b := bindingView "B" "I" [arg] [] (cat 11 23)
  let p := constructed [.decl iface, .decl b]
  (bindingCycleFaults fixtureParams l3Fixture p bundleModule).map
    fun x => (x.2.rule, x.2.site, x.2.payload.head?)

#guard bindingErrors (tyN "B") == [("FN-3", cat 11 23, some "condition 7")]
#guard (bindingErrors (tyP "u8")).isEmpty

-- A caller can bind make<m>() without spelling either nominal.
private def inferredBuffer (n : Nat) : List Ty :=
  let result := Ty.option (.named (.program bundleModule "Buffer") [] [.param 0] [])
  rootNominals (AtInstance ⟨.decl bundleModule "f", [.constant (.lit n)]⟩ result)

#guard inferredBuffer 0 == [.named (.program bundleModule "Buffer") [] [.lit 0] []]
#guard inferredBuffer 1 == [.named (.program bundleModule "Buffer") [] [.lit 1] []]

-- Requests at two different sites, even in two different functions,
-- cannot justify checking the same key twice.
private def bufferVisit (k n : Nat) (s : Site) : Nat × NominalDemand :=
  (k, ⟨bufferScope, [.constant (.lit n)], s⟩)

example : ¬ (visitKeys [bufferVisit 0 1 (cat 20 30), bufferVisit 1 1 (cat 40 50)]).Nodup := by
  intro h
  exact (List.nodup_cons.mp h).1 (List.mem_cons_self ..)

#guard (visitKeys [bufferVisit 0 0 (cat 20 30), bufferVisit 0 1 (cat 40 50)]).filterMap typePart ==
  inferredBuffer 0 ++ inferredBuffer 1

#guard (nominalFaults (Inventory.ofProgram fixtureParams l3Fixture bufferScope.p)
  (bufferVisit 1 0 (cat 40 50)).2).map (·.rule) == ["CONST-1"]
#guard (nominalFaults (Inventory.ofProgram fixtureParams l3Fixture bufferScope.p)
  (bufferVisit 1 1 (cat 40 50)).2).isEmpty

-- CONST-2 permits copying the whole item. Only its declaration spells S.
private def itemReader : NameScope :=
  let s : DeclView := {
    kind := .struct, name := "S", site := cat 2 10,
    fields := [{ name := "x", ty := tyP "u8", site := cat 11 15 }] }
  let item := constItem "item" (tyN "S")
    [.construct (here "S") [] none ["x"], .num 1 "u8"] (cat 16 29)
  let d := mainView [stmt (.letE "x" (.atom (rd "item" (cat 38 42)))) (cat 30 43),
    exitWith "0" (cat 45 60)] (cat 30 65)
  let p := constructed [.decl s, .decl item, .decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

#guard !(itemReader.d.writtenTypes.any fun x => x.2.1 == tyN "S")
#guard (constantSources itemReader).map (fun (s, sc) => (s, sc.d.constTy)) ==
  [(cat 38 42, tyN "S")]

-- MOD-8 permits checking the caller before sign_of has a body.
private def pendingSign : Program :=
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := signItems })]

#guard (definitionOf pendingSign (.decl dataMod "sign_of")).isNone
#guard (boundaryScope fixtureParams l3Fixture pendingSign (.decl dataMod "sign_of")).map
  (fun sc => (sc.f, sc.d.header.results.map (·.ty))) == some (dataIface, [tyN "Sign"])
#guard
  let p := pendingSign.typed fixtureParams l3Fixture
  let r := DeclRef.decl dataMod "sign_of"
  (definitionOf p r).isNone &&
    (boundaryScope fixtureParams l3Fixture p r).any (fun sc =>
      sc.f == dataIface && sc.d.header.results.map (·.ty) == [tyN "Sign"]) &&
    (chapter6InstanceCheck fixtureParams l3Fixture p ⟨r, [], []⟩).isEmpty

-- The pending result requests Sign at the function declaration even
-- when discovery reads the graph without its entries.
private def requestsSign (p : Program) : Bool :=
  let ops := entryRequestOps FullArguments.read
  let ds := ops.direct fixtureParams l3Fixture p (root (.decl dataMod "sign_of"))
  !ds.isEmpty && ds.all fun d =>
    d.scope.m == dataMod && d.scope.f == dataIface && d.scope.d.name == "Sign" &&
    d.args.isEmpty && d.request == (⟨dataIface, 50, 139⟩ : Site) &&
    (namedEntries d.scope.p).length == (namedEntries p).length

#guard requestsSign pendingSign
#guard requestsSign (withEntries pendingSign [])

-- The importing record has a different S. The type comes from data,
-- while the request site is the read of the alias in main.
private def importedItem : Program :=
  let item := constItem "item" (tyN "S") [.construct (here "S") [] none []] ⟨dataIface, 20, 42⟩
  let data : DeclView := {
    kind := .struct, name := "S", isPublic := true, site := ⟨dataIface, 0, 19⟩ }
  let localS : DeclView := { kind := .struct, name := "S", site := mainAt 21 31 }
  let body := [stmt (.letE "x" (.atom (rd "copy_of_item" (mainAt 60 72)))) (mainAt 52 73)]
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [.decl data, .decl { item with isPublic := true }] }),
     (rootMain, { items := [pathAlias "copy_of_item" false ["data", "item"] rootMain 0 20,
       .decl localS, .decl (mainView body (mainAt 32 50) {})] })]

#guard
  let ds := (entryRequestOps FullArguments.read).direct fixtureParams l3Fixture importedItem
    (root (.decl rootMod "main"))
  !ds.isEmpty && ds.all fun d => d.scope.m == dataMod && d.scope.f == dataIface &&
    d.scope.d.name == "S" && d.request == mainAt 60 72 && d.args.isEmpty

-- The parent's field spells Child<T>. Only the next step can see
-- Grandchild, and neither field's site replaces the original use.
#guard
  let parent : DeclView := {
    kind := .struct, name := "Parent", generic := true, site := cat 2 10,
    header := { generics := [{ name := "T" }] },
    fields := [{ name := "child", ty := tyN "Child" [tyN "T"], site := cat 12 22 }] }
  let child := { parent with
    name := "Child", site := cat 23 31,
    fields := [{ name := "g", ty := tyN "Grandchild", site := cat 32 43 }] }
  let p := constructed [.decl parent, .decl child,
    .decl { kind := .struct, name := "Grandchild", site := cat 44 55 }]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile parent
  let ops := entryRequestOps FullArguments.read
  let ds := ops.fields ⟨sc, [.int 8 false], cat 60 72⟩
  !ds.isEmpty && ds.all fun d =>
    d.request == cat 60 72 && typePart d.term ==
      some (.named (.program bundleModule "Child") [.int 8 false] [] []) &&
    (ops.fields d).any (fun g => g.scope.d.name == "Grandchild" && g.request == cat 60 72)

-- A formal call retains the callback nested in the nominal argument.
-- The construction is a use, with no function edge.
#guard
  let body := [stmt (.call (callW (here "act") (cat 22 26))) (cat 22 27),
    stmt (.call (callW (here "S") (cat 30 32))) (cat 30 33)]
  let f := fnView "apply" { generics := [{ name := "act", kind := "fn", fnSig := some {} }] }
    body (cat 2 20)
  let p := constructed [.decl f, .decl { kind := .struct, name := "S", site := cat 40 50 }]
  let r := DeclRef.decl bundleModule "pick"
  let inner := Argument.function (.decl bundleModule "inner") []
  let arg := Argument.nominal (.program bundleModule "S") [inner]
  let i : Kernel.L3.Instance := ⟨.decl bundleModule "apply", [.function r [arg]]⟩
  let ops := entryRequestOps FullArguments.read
  let edges := ops.calls fixtureParams l3Fixture p i
  !edges.isEmpty && (edges.all fun x => x.1 == cat 22 26 && x.2.fn == r &&
    match x.2.args with
    | [.nominal _ [.function (.decl _ "inner") []]] => true
    | _ => false) &&
    (ops.direct fixtureParams l3Fixture p i).any fun d =>
      d.scope.d.name == "S" && d.request == cat 30 32 && d.args.isEmpty

-- Substitution at the signature keeps a function inside the result key.
#guard match substitute [.function (.decl dataMod "sign_of") []]
    (.nominal (.program dataMod "Wrap") [.fnParam 0]) with
  | some (.nominal _ [.function r []]) => r == .decl dataMod "sign_of"
  | _ => false

-- Feed chosen schedules through the entry consumer. An empty report
-- alone cannot distinguish skipping a successful visit from repeating it.
/-- `b`, `fn make() -> result: u8 pure { return 0_u8; }`, and `main`, whose
body binds `make()`, the call at 80..90, and returns it as its exit status. -/
private def withMake (b : DeclView) : Program :=
  constructed [.decl b,
    .decl (fnDef "make" constructedFile 30 60 [retAtom (lit "0" "u8" (cat 40 44)) (cat 33 45)]),
    .decl (mainDef constructedFile 70 110
      [letCall "code" (callW (here "make") (cat 80 90)) (cat 72 91),
       exitWithBinder "code" (cat 92 108) (cat 104 108)])]

private def bufferProgram : Program := withMake bufferScope.d

/-- The program the entry runs read: its views with the calls and types
typing gives, as `EntryCoverage` runs them. -/
private def bufferTyped : Program := bufferProgram.typed fixtureParams l3Fixture

private def bufferChecks (ns : List Nat) :=
  let sc := NameScope.of fixtureParams l3Fixture bufferProgram bundleModule constructedFile bufferScope.d
  let visits : List NominalDemand := ns.map fun n => ⟨sc, [.constant (.lit n)], cat 40 50⟩
  entryChecks (fun _ _ _ _ _ => (#[[], visits], true)) fixtureParams l3Fixture bufferProgram

private def checkedBuffers (ns : List Nat) : List Ty :=
  let run := runEntry fixtureParams probeFuel (bufferChecks ns) bufferTyped (.decl bundleModule "main")
  (visitKeys (inspectedNominals run)).filterMap typePart

private def bufferReports (ns : List Nat) : List Rejection :=
  match boundUnit bufferTyped, namedEntries bufferTyped with
  | .ok u, [e] =>
    (entryConditions fixtureParams probeFuel (bufferChecks ns) fixtureSupplied bufferTyped u e).map Prod.snd
  | _, _ => [rej "missing entry" default []]

#guard checkedBuffers [] == [] && (bufferReports []).isEmpty
#guard checkedBuffers [1] == inferredBuffer 1 && (bufferReports [1]).isEmpty
#guard checkedBuffers [1, 1] == inferredBuffer 1 ++ inferredBuffer 1 && (bufferReports [1, 1]).isEmpty
#guard checkedBuffers [0, 1] == inferredBuffer 0 ++ inferredBuffer 1
#guard (bufferReports [0, 1]).map (fun r => (r.rule, r.site)) == [("CONST-1", cat 12 25)]
#guard (bufferReports [0]).map (fun r => r.payload.reverse.take 4) ==
  [[reprStr (cat 80 90), (DeclRef.decl bundleModule "main").text,
    reprStr (cat 40 50), (DeclRef.decl bundleModule "make").text]]

-- MOD-9. Keep the selected entry and add another entry with no_heap.
-- The schedule tries to choose between two request sites by entry count.
private def chosenEntry := entryOf "main" ["main"] false

private def oneEntry (n : Nat) : Program :=
  let t := tyN "Buffer" [[.const { left := .num n }]]
  let request (x : String) (s : Site) :=
    stmt (.letE x (.call (callW (here "slots_new") s [] [t, [.const { left := .num 1 }]]))) s
  let body := [request "a" (cat 40 50), request "b" (cat 60 70), stdExitWith "0" (cat 71 79)]
  moduleProgram [[]] [constructedFile, rootIface, graphFile] (mainGraph "main" false)
    [(rootIface, rootInterface rootIface),
     (constructedFile, { items := [exitAlias constructedFile 0 1, .decl bufferScope.d,
       .decl (mainView body (cat 30 80))] })]

private def twoEntries (n : Nat) :=
  withEntries (oneEntry n) [entryOf "other" ["main"] true, chosenEntry]

private def bufferRequests (p : Program) : Bool :=
  let ds := (entryRequestOps FullArguments.read).direct fixtureParams l3Fixture p
    (root (.decl rootMod "main"))
  let hits := ds.filter (·.scope.d.name == "Buffer")
  hits.any (·.request == cat 40 50) && hits.any (·.request == cat 60 70) &&
    hits.all fun d =>
      (d.request == cat 40 50 || d.request == cat 60 70) &&
      typePart d.term == some (.named (.program rootMod "Buffer") [] [.lit 1] []) &&
      (namedEntries d.scope.p).length == (namedEntries p).length

#guard [oneEntry 1, twoEntries 1].all fun p =>
  bufferRequests p && bufferRequests (withEntries p [])

private def chooseRequest (n : Nat) : NominalVisits := fun pr l3 _ p _ =>
  let sc := NameScope.of pr l3 p rootMod constructedFile bufferScope.d
  let site := if (namedEntries p).length > 1 then cat 60 70 else cat 40 50
  (#[[⟨sc, [.constant (.lit n)], site⟩]], true)

private def entryProbe (program : Nat → Program) (n : Nat) : Option (Site × List Rejection) :=
  let p := program n
  let typed := p.typed fixtureParams l3Fixture
  let checks := entryChecks (chooseRequest n) fixtureParams l3Fixture p
  let run := runEntry fixtureParams probeFuel checks typed (entryFunction typed.ownRoot chosenEntry)
  match boundUnit typed, inspectedNominals run with
  | .ok u, [(0, d)] =>
    if namedEntries d.scope.p != namedEntries p then none
    else some (d.request, (entryConditions fixtureParams probeFuel checks fixtureSupplied typed u chosenEntry).map Prod.snd)
  | _, _ => none

#guard (namedEntries (oneEntry 1)).length == 1 && (namedEntries (twoEntries 1)).length == 2
#guard entryProbe oneEntry 1 == some (cat 40 50, [])
#guard entryProbe twoEntries 1 == entryProbe oneEntry 1
#guard match entryProbe oneEntry 0 with
  | some (s, [r]) => r.rule == "CONST-1" && r.site == cat 12 25 && r.payload.getLast? == some (reprStr s)
  | _ => false
#guard (entryProbe twoEntries 0).map Prod.snd == (entryProbe oneEntry 0).map Prod.snd

-- FN-2 and TYPE-9. Holder<T> stores T directly. Only after substitution
-- does Paged take either the field itself or the content of its Box.
private def fieldProbe (boxed : Bool) :
    Option (List Ty × List Rejection × List Rejection × List (Stage × Rejection)) :=
  let d : DeclView := {
    kind := .struct, name := "Holder", generic := true, site := cat 2 12,
    header := { generics := [{ name := "T" }] },
    fields := [{ name := "value", ty := tyN "T", site := cat 20 21 }] }
  let pages := tyN "Paged" [tyP "u64"]
  let t := tyN "Holder" [if boxed then tyN "Box" [pages] else pages]
  let call := callW (here "slots_new") (cat 40 80) [] [t, [.const { left := .num 1 }]]
  let body := [stmt (.letE "xs" (.call call)) (cat 35 81), exitWith "0" (cat 82 99)]
  let p := constructed [.decl d, .decl (mainView body (cat 23 34))]
  let typed := p.typed fixtureParams l3Fixture
  let visit : NominalVisits := fun pr l3 _ src _ =>
    let sc := NameScope.of pr l3 src bundleModule constructedFile d
    let a := Argument.nominal (.prelude "Paged") [.int 64 false]
    let arg := if boxed then Argument.nominal (.prelude "Box") [a] else a
    (#[[⟨sc, [arg], cat 40 80⟩]], true)
  let checks := entryChecks visit fixtureParams l3Fixture p
  match boundUnit typed, namedEntries typed with
  | .ok u, [e] =>
    let fn := entryFunction typed.ownRoot e
    let run := runEntry fixtureParams probeFuel checks typed fn
    match definitionOf p fn, run.checked.head? with
    | some (m, f, body), some (reports, [(task, faults)]) =>
      let sc := NameScope.of fixtureParams l3Fixture p m f body
      -- The root has an empty key. Its function checks still see the binding.
      let expected := questionsAt sc (Inventory.ofProgram fixtureParams l3Fixture p) (root fn)
      if reports != expected || task.request != cat 40 80 then none
      else some ((visitKeys (inspectedNominals run)).filterMap typePart, reports, faults,
        entryConditions fixtureParams probeFuel checks fixtureSupplied typed u e)
    | _, _ => none
  | _, _ => none

#guard
  let paged := Ty.prelude "Paged" [Ty.u64]
  let fault : Rejection := {
    rule := "TYPE-9", site := cat 20 21,
    payload := ["targ", reprStr (Kernel.Payload.placement paged .field [.cellContent]),
      bundleModule.text, "Holder", (DeclRef.decl bundleModule "main").text, reprStr (cat 40 80)],
    repair := some (reprStr Kernel.Repair.given) }
  let binding := { fault with site := cat 23 34, payload := fault.payload.take 2 }
  fieldProbe false == some ([Ty.named (.program bundleModule "Holder") [paged] [] []],
    [binding], [fault], [(.semantic, binding), (.semantic, fault)])

#guard fieldProbe true == some
  ([Ty.named (.program bundleModule "Holder") [Ty.prelude "Box" [Ty.prelude "Paged" [Ty.u64]]] [] []], [], [], [])

-- Check the template questions and the consumer of the encoded instance.
private def checksConsts (sc : NameScope) (ns : List Nat) (expected : List Rejection) : Bool :=
  let ρ := ns.map CArg.lit
  let fns : List Inst := (fnBinders sc).map fun _ =>
    { fn := .decl sc.m "supply", tys := ρ.getLast?.toList.map (CArg.toTyRef 0) }
  let inst : Inst := { fn := .decl sc.m sc.d.name, tys := ρ.map (CArg.toTyRef 0), fns }
  let actual := chapter6InstanceCheck fixtureParams l3Fixture (sc.p.typed fixtureParams l3Fixture) inst
  actual == expected && constQuestions sc ρ == expected

private def arraySignature (result : Bool) : FnSigW :=
  let c : ConstW := { left := .name "n", op := some ("-", "", .num 1) }
  let xs : Param := { name := "xs", ty := tyN "Array" [tyP "u8", [.const c]] }
  if result then { results := [xs] } else { params := [xs] }

private def supplyArray (result : Bool) : ItemView :=
  let sig := arraySignature result
  .decl (fnView "supply" {
    generics := [{ name := "n", kind := "const", ty := tyP "u64" }],
    params := sig.params, results := sig.results } [] (cat 60 70))

-- In apply the only subtraction occurs in the function parameter's signature.
private def formalScope (result : Bool) : NameScope :=
  let d := fnView "apply" { generics := [
    { name := "n", kind := "const", ty := tyP "u64" },
    { name := "pick", kind := "fn", fnSig := some (arraySignature result) }] } [] (cat 2 9)
  let p := constructed [.decl d, supplyArray result]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

#guard checksConsts (formalScope false) [0] [condRej "CONST-1" 4 (cat 2 9) ["n - 1", "-1", "u64"]]
#guard checksConsts (formalScope false) [1] []
#guard checksConsts (formalScope true) [0] [condRej "CONST-1" 4 (cat 2 9) ["n - 1", "-1", "u64"]]
#guard checksConsts (formalScope true) [1] []
-- Underflow alone would also be caught with an unknown receiver.
#guard
  let sc := formalScope false
  (sc.d.constArgs sc).map (fun (c, ty, pt, site) => (c.spelling, ty, pt, site)) ==
    [("n - 1", some Ty.u64, none, cat 2 9)]

-- The member spells n in its own interface. Its value is the second
-- const argument of apply, where the binder is named m.
private def memberScope : NameScope :=
  let iface := ifaceView "Pick" [{ name := "pick", site := cat 10 20, sig := arraySignature false }]
    (cat 2 9) [{ name := "n", kind := "const", ty := tyP "u64" }]
  let d := fnView "apply" { generics := [
    { name := "z", kind := "const", ty := tyP "u64" },
    { name := "Pick", kind := "interface", group := some (here "Pick"), binders := ["m"] }] }
    [] (cat 24 30)
  let p := constructed [.decl iface, .decl d, supplyArray false]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

#guard checksConsts memberScope [1, 0] [condRej "CONST-1" 4 (cat 10 20) ["n - 1", "-1", "u64"]]
#guard checksConsts memberScope [0, 1] []

-- FN-3 projects only m into Pick. The unavailable z cannot suppress
-- the member's check, and a missing m cannot take z's value.
private def checkMember (n : Nat) (expected : List Rejection) : Bool :=
  let sc := memberScope
  let ρ := [CArg.named "unavailable", .lit n]
  let inst : Inst := {
    fn := .decl sc.m sc.d.name, tys := ρ.map (CArg.toTyRef 0),
    fns := [{ fn := .decl sc.m "supply", tys := [[.const n]] }] }
  constQuestions sc ρ == expected &&
    chapter6InstanceCheck fixtureParams l3Fixture (sc.p.typed fixtureParams l3Fixture) inst == expected

#guard checkMember 0 [condRej "CONST-1" 4 (cat 10 20) ["n - 1", "-1", "u64"]]
#guard checkMember 1 []
#guard (constQuestions memberScope [.lit 0]).isEmpty

-- take has no const parameter. The inner helper supplies the range of k.
private def nestedScope (width : String) : NameScope :=
  let c : ConstW := { left := .name "n", op := some ("+", "", .num 1) }
  let helper := fnView "helper" { generics := [
    { name := "k", kind := "const", ty := tyP width }] } [] (cat 2 9)
  let takeFn := fnView "take" { generics := [
    { name := "work", kind := "fn", fnSig := some {} }] } [] (cat 10 18)
  let call := callW (here "take") (cat 32 56) [] [[.fnArg (here "helper") 1, .const c]]
  let d := fnView "f" { generics := [{ name := "n", kind := "const", ty := tyP "u8" }] }
    [stmt (.call call) (cat 31 57)] (cat 20 30)
  let p := constructed [.decl helper, .decl takeFn, .decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

#guard checksConsts (nestedScope "u8") [255] [condRej "CONST-1" 4 (cat 32 56) ["n + 1", "256", "u8"]]
#guard checksConsts (nestedScope "u8") [254] []
-- Changing only the receiver makes the name ill-typed before substitution.
#guard
  let sc := nestedScope "u16"
  (sc.d.constArgs sc).flatMap (fun (c, t, pt, s) => const1Faults sc c t pt s) ==
    [(.semantic, condRej "CONST-1" 3 (cat 32 56) ["n", "u8", "u16"])]

-- An unused binding checks its own application and its selected function
-- at different sites. The same literal fits only the first receiver.
#guard
  let arg : TyW := [.const { left := .num 256 }]
  let iface := ifaceView "I" [{ name := "run", site := cat 10 12, sig := {} }]
    (cat 2 9) [{ name := "n", kind := "const", ty := tyP "u16" }]
  let helper := fnView "helper" { generics := [
    { name := "k", kind := "const", ty := tyP "u8" }] } [] (cat 15 20)
  let b := bindingView "Chosen" "I" [arg]
    [{ member := "run", fn := here "helper", site := cat 32 48, targs := [arg] }] (cat 21 30)
  let p := constructed [.decl iface, .decl helper, .decl b]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile b
  (b.constArgs sc).map (fun (_, t, _, s) => (t, s)) ==
    [(some (.int 16 false), cat 21 30), (some (.int 8 false), cat 32 48)] &&
  (b.constArgs sc).flatMap (fun (c, t, pt, s) => const1Faults sc c t pt s) ==
    [(.semantic, condRej "CONST-1" 4 (cat 32 48) ["256", "256", "u8"])]

-- Both forms put the arguments directly after the nominal's name.
#guard
  let args : List TyW := [[.const { left := .num 255 }]]
  let tag : DeclView := {
    kind := .struct, name := "Tag", site := cat 2 9,
    header := { generics := [{ name := "k", kind := "const", ty := tyP "u8" }] } }
  let call : CallW := { callee := here "Tag", site := cat 24 32, bare := args }
  let d := fnView "f" {} [
    stmt (.call call) (cat 23 33),
    stmt (.letDestr (here "Tag") args [] false (place "x" (cat 46 47)) true) (cat 35 48)] (cat 12 20)
  let sc := NameScope.of fixtureParams l3Fixture (constructed [.decl tag, .decl d]) bundleModule constructedFile d
  (d.constArgs sc).map (fun (_, t, pt, s) => (t, pt, s)) ==
    [(some (.int 8 false), some 0, cat 24 32), (some (.int 8 false), some 1, cat 35 48)]

-- The declared type stays in range. Only the constructor in the
-- initializer changes, and CONST-1 applies even without an entry.
private def initializerFaults (n : Nat) : List Staged :=
  let tag : DeclView := {
    kind := .struct, name := "Tag", site := cat 2 9,
    header := { generics := [{ name := "k", kind := "const", ty := tyP "u8" }] } }
  let item := constItem "item" (tyN "Tag" [[.const { left := .num 255 }]])
    [.construct (here "Tag") [[.const { left := .num n }]] none []] (cat 12 40)
  let p := constructed [.decl tag, .decl item]
  (moduleStaged fixtureParams l3Fixture p bundleModule).filter (fun x => x.2.rule == "CONST-1")

#guard initializerFaults 256 == [(.semantic, condRej "CONST-1" 4 (cat 12 40) ["256", "256", "u8"])]
#guard initializerFaults 255 == []

-- A binding's own receiver accepts 256. Only the final receiver is u8.
private def constDiagnostics (p : Program) : List Staged :=
  (moduleStaged fixtureParams l3Fixture p bundleModule).filter (fun x => x.2.rule == "CONST-1")

private def wideInterface : DeclView :=
  ifaceView "I" [] (cat 2 9) [{ name := "n", kind := "const", ty := tyP "u16" }]

private def narrowHeader : Sig :=
  { generics := [{ name := "k", kind := "const", ty := tyP "u8" }] }

private def expandedDiagnostics (n : Nat) : List Staged :=
  let b := bindingView "Wide" "I" [[.const { left := .num n }]] [] (cat 10 19)
  let f := fnView "f" narrowHeader [] (cat 20 29)
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 30 39, header := narrowHeader }
  let call := callW (here "f") (cat 60 80) [] [tyN "Wide"]
  let d := fnView "g" { params := [{ name := "x", ty := tyN "Tag" [tyN "Wide"] }] }
    [stmt (.call call) (cat 59 81)] (cat 40 58)
  let g := { d with argumentSites := [((0, 1), { argument := cat 50 54 }), ((1, 1), { argument := cat 66 70 })] }
  constDiagnostics (constructed [.decl wideInterface, .decl b, .decl f, .decl tag, .decl g])

#guard expandedDiagnostics 256 == [(.semantic, condRej "CONST-1" 4 (cat 50 54) ["256", "256", "u8"]),
  (.semantic, condRej "CONST-1" 4 (cat 66 70) ["256", "256", "u8"])]
#guard expandedDiagnostics 255 == []

-- Forwarding names a binder, so the name's type must match even when
-- the particular value would fit. The argument has a nonzero offset.
private def forwardedDiagnostics (width : String) : List Staged :=
  let f := fnView "f" { generics := [{ name := "T" },
    { name := "k", kind := "const", ty := tyP width }] } [] (cat 10 19)
  let args := [tyP "u8", tyN "I" [[.const { left := .name "m" }]]]
  let d := fnView "g" { generics := [
    { name := "I", kind := "interface", group := some (here "I"), binders := ["m"] }] }
    [stmt (.call (callW (here "f") (cat 40 60) [] args)) (cat 39 61)] (cat 20 38)
  let g := { d with argumentSites := [((0, 3), { argument := cat 52 53 })] }
  constDiagnostics (constructed [.decl wideInterface, .decl f, .decl g])

#guard forwardedDiagnostics "u8" == [(.semantic, condRej "CONST-1" 3 (cat 52 53) ["m", "u16", "u8"])]
#guard forwardedDiagnostics "u16" == []

-- TYPE-5 judges the constructor even if the declared type is well formed.
private def tagShape (hdr : Sig) (args : List TyW) (expected actual : List Kind) (bad : Bool) : Bool :=
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 2 9, header := hdr }
  let ty := if hdr.generics.isEmpty then tyN "Tag" else tyN "Tag" [tyP "u8"]
  let item := constItem "item" ty [.construct (here "Tag") args none []] (cat 12 40)
  let d := { item with argumentSites := [((1, 0), { argument := cat 25 35 })] }
  let p := constructed [.decl tag, .decl d]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  let staged := moduleStaged fixtureParams l3Fixture p bundleModule
  let faults := (argumentFaults sc).filter fun x => x.2.rule == "TYPE-5" && staged.contains x
  nominalHeader sc (.program bundleModule "Tag") == some expected &&
    match expandArgs sc none (cat 25 35) args with
    | (some xs, []) =>
      xs.map XArg.kindOf == actual &&
        match faults with
        | [] => !bad
        | [(.semantic, r)] => bad && r.site == cat 25 35 && r.payload.head? == some "condition 6"
        | _ => false
    | _ => false

#guard tagShape {} [[.const { left := .num 1 }]] [] [.const] true
#guard tagShape {} [] [] [] false
#guard tagShape { generics := [{ name := "T" }] } [[.const { left := .num 1 }]] [.ty] [.const] true
#guard tagShape { generics := [{ name := "T" }] } [tyP "u8"] [.ty] [.ty] false

-- Missing names on either side are resolution errors at the name, even
-- in a signature without a body and in a constructor without a receiver.
private def missingConsts : List Staged :=
  let expr : ConstW := { left := .name "absent", op := some ("+", "", .name "missing") }
  let xs : Param := { name := "xs", ty := tyN "Array" [tyP "u8", [.const expr]] }
  let d := fnView "apply" { generics := [
    { name := "pick", kind := "fn", fnSig := some { params := [xs] } }] } [] (cat 2 40)
  let sites : ArgumentSites := { argument := cat 19 35, left := some (cat 19 25), right := some (cat 28 35) }
  let f := { d with argumentSites := [((0, 2), sites)] }
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 41 50 }
  let item := constItem "item" (tyN "Tag")
    [.construct (here "Tag") [[.const { left := .name "unknown" }]] none []] (cat 52 80)
  let g := { item with argumentSites := [((1, 1), { argument := cat 67 74 })] }
  constDiagnostics (constructed [.decl f, .decl tag, .decl g])

#guard missingConsts == ([("absent", cat 19 25), ("missing", cat 28 35), ("unknown", cat 67 74)].filterMap
  fun (name, site) => (missRejection (constNameUse name none site) (.absent [])).map fun r => (.resolution, r))

-- Only a resolution report for the same const payload is superseded.
-- Change the stage, rule or payload independently at the coarse span.
#guard
  let xs : Param := { name := "xs", ty := tyN "Array" [tyP "u8", [.const { left := .name "absent" }]] }
  let d := { fnView "apply" { params := [xs] } [] (cat 2 40) with
    argumentSites := [((0, 2), { argument := cat 19 25 })] }
  let p := constructed [.decl d]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  let inv := Inventory.ofProgram sc.pr sc.l3 p
  match missRejection (constNameUse "absent" none d.site) (.absent []) with
  | none => false
  | some coarse =>
    let precise : Staged := (.resolution, { coarse with site := cat 19 25 })
    let keep : List Staged := [(.semantic, coarse), (.resolution, { coarse with rule := "TYPE-5" }),
      (.resolution, { coarse with payload := ["different"] })]
    let filtered := argumentReports sc inv ((.resolution, coarse) :: keep)
    constResolution sc == [precise] && filtered == keep ++ argumentReports sc inv [] &&
      !filtered.contains (.resolution, coarse) && (argumentFaults sc).contains precise &&
      (moduleStaged sc.pr sc.l3 p sc.m).contains precise

-- Two identical constructor arguments in one initializer have two sites.
#guard
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 2 9, header := narrowHeader }
  let ctor := CVTok.construct (here "Tag") [[.const { left := .num 256 }]] none []
  let item := constItem "items" (tyN "Array" [tyN "Tag" [[.const { left := .num 255 }]],
    [.const { left := .num 2 }]]) [.list 2, ctor, ctor] (cat 12 80)
  let d := { item with argumentSites := [((1, 1), { argument := cat 51 54 }), ((2, 1), { argument := cat 64 67 })] }
  constDiagnostics (constructed [.decl tag, .decl d]) ==
    [(.semantic, condRej "CONST-1" 4 (cat 51 54) ["256", "256", "u8"]),
     (.semantic, condRej "CONST-1" 4 (cat 64 67) ["256", "256", "u8"])]

-- The template's instantiating argument and the two requests remain distinct.
private def checkReportSite (instanceSite : Option Site) (expected : Site) : Bool :=
  let b := { bufferScope.d with argumentSites := [((0, 2),
    { argument := cat 17 22, instanceSite })] }
  let p := withMake b
  let typed := p.typed fixtureParams l3Fixture
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile b
  let visits : List NominalDemand := [⟨sc, [.constant (.lit 0)], cat 40 50⟩]
  let checks := entryChecks (fun _ _ _ _ _ => (#[[], visits], true)) fixtureParams l3Fixture p
  match boundUnit typed, namedEntries typed with
  | .ok u, [e] =>
    (entryConditions fixtureParams probeFuel checks fixtureSupplied typed u e).map Prod.snd ==
      [condRej "CONST-1" 4 expected ["n - 1", "-1", "u64", bundleModule.text, "Buffer",
        (DeclRef.decl bundleModule "make").text, reprStr (cat 40 50),
        (DeclRef.decl bundleModule "main").text, reprStr (cat 80 90)]]
  | _, _ => false

#guard checkReportSite (some (cat 16 23)) (cat 16 23)
#guard checkReportSite none (cat 17 22)

-- The formation premise and the module must see the same shape errors.
-- Only the module checks the range of a well-positioned const.
private def shapeReports (p : Program) (d : DeclView) (shape : List Staged)
    (ranges : List Staged := []) : Bool :=
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  let reports := (moduleStaged fixtureParams l3Fixture p bundleModule).filter fun x =>
    ["FN-2", "FN-3", "TYPE-5", "CONST-1"].contains x.2.rule
  argumentFaults sc == shape && reports == shape ++ ranges

private def wrongKinds (rule : String) (condition : Nat) (s : Site) (name : String)
    (expected actual : List String) : List Staged :=
  [(.semantic, condRej rule condition s [name, s!"{expected}", s!"{actual}"])]

namespace ArgumentOrigins

-- Only an introduced empty group supplies zero arguments. Without
-- the introduction the call reports FN-3 before a list can be read.
#guard [true, false].all fun introduced => [false, true].all fun located =>
  let i := ifaceView "I" [] (cat 2 9)
  let take := unitFnAt "take" 10 [{ name := "T" }]
  let g : Generic := { name := "I", kind := "interface", group := some (here "I") }
  let args := [tyN "I", tyP "u8"]
  let caller := fnView "caller" { generics := if introduced then [g] else [] }
    [unitCallAt "take" args 30] (cat 20 28)
  let d := { caller with argumentSites := if located then [((0, 1), { argument := cat 31 32 })] else [] }
  let p := constructed [.decl i, .decl take, .decl d]
  let src := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  let read := FullArguments.read src (some 0) (cat 30 35) args
  let bad := fun site => (Stage.semantic, condRej "FN-3" 3 site
    ["I", "the application names no introduction in scope"])
  let site := (d.sitesAt 0 1 (cat 30 35)).argument
  let expected := if located then cat 31 32 else cat 30 35
  site == expected &&
  if introduced then
    (applicationFaults src d).isEmpty && match read with
      | some [.int 8 false] => true
      | _ => false
  else
    let reports := moduleStaged fixtureParams l3Fixture p bundleModule
    read.isNone && applicationFaults src d == [bad expected] &&
      (argumentFaults src).contains (bad expected) && reports.contains (bad expected) &&
      reports.contains (bad (cat 30 35)) == !located

-- Two uses have identical payloads. Each must retain its own site.
#guard
  let i := ifaceView "I" [] (cat 2 9)
  let take := unitFnAt "take" 10 [{ name := "T" }]
  let caller := fnView "caller" {} [unitCallAt "take" [tyN "I", tyN "I"] 30] (cat 20 28)
  let d := { caller with argumentSites :=
    [((0, 1), { argument := cat 31 32 }), ((0, 2), { argument := cat 33 34 })] }
  let p := constructed [.decl i, .decl take, .decl d]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  let faults := [cat 31 32, cat 33 34].map fun s =>
    (Stage.semantic, condRej "FN-3" 3 s ["I", "the application names no introduction in scope"])
  applicationFaults sc d == faults && faults.all (argumentFaults sc).contains

example {sc : NameScope} (checks : ApplicationChecks sc) (args : ArgumentsPass sc.pr sc.l3 sc.p)
    (interfaces : InterfacesRecorded sc.p)
    (s : Site) (a : Argument) (used : L3.Use sc s a) (id : DeclId) (xs : List Argument)
    (sub : Subterm a (.nominal id xs)) : fitsNominal sc id xs = true :=
  (checks.kinds args).uses.nominalKinds interfaces s a used id xs sub

-- FN-2 condition 1 belongs to the member that writes Tag without T.
-- The introducing function has a MemberUse but writes no type itself.
private def tag : DeclView :=
  { kind := .struct, name := "Tag", site := cat 2 9, header := { generics := [{ name := "T" }] } }

private def member : MemberView :=
  { name := "pick", site := cat 15 24, sig := { params := [{ name := "x", ty := tyN "Tag" }] } }

private def iface := ifaceView "Pick" [member] (cat 10 14)
private def group : Generic := { name := "Pick", kind := "interface", group := some (here "Pick") }
private def introFn := fnView "apply" { generics := [group] } [] (cat 25 31)
private def program := constructed [.decl tag, .decl iface, .decl introFn]
private def sc (d : DeclView) :=
  NameScope.of fixtureParams l3Fixture program bundleModule constructedFile d
private def tagId := DeclId.program bundleModule "Tag"

namespace RunPositions

private def children (first : Bool) (w : TyW) :=
  if first then [tyN "A", w] else [w, tyN "A"]

private def context (first : Bool) (w : TyW) : NameScope :=
  let i := ifaceView "I" [] (cat 10 13)
  let a := bindingView "A" "I" [] [] (cat 14 19)
  let xs : Param := { name := "xs", kind := "&", ty := tyN "Run" (children first w) }
  let d := { fnView "f" { params := [xs] } [] (cat 20 50) with
    argumentSites := [((0, 0), { argument := cat 26 45 }), ((0, 1), { argument := cat 30 33 }),
      ((0, 2), { argument := cat 35 38 })] }
  let p := constructed [.decl tag, .decl i, .decl a, .decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def headerCount : Staged :=
  (.semantic, condRej "FN-2" 1 (cat 20 50)
    [tagId.text, "1 type and 0 const parameters", "0 type and 0 const arguments"])

-- The header's projected counts cannot witness the token's ordered kinds.
example (o : ArgumentPosition) : ¬ NominalReport [headerCount] o tagId [.ty] [] := by
  intro h
  have same := congrArg (fun r : Staged => r.2.payload) (List.mem_singleton.mp h.reported)
  change (nominalRejection (cat 30 33) tagId [.ty] []).2.payload = headerCount.2.payload at same
  exact (by decide : (nominalRejection (cat 30 33) tagId [.ty] []).2.payload ≠ headerCount.2.payload) same

-- A consumes one token and contributes no expanded position. The other
-- child is output zero in both orders, at token two or one respectively.
private def check (first : Bool) (w : TyW) (nominal : Bool) : Bool :=
  let sc := context first w
  let ws := children first w
  let site := if first then cat 35 38 else cat 30 33
  let faults := if nominal then [nominalRejection site tagId [.ty] []] else []
  let inv := Inventory.ofProgram sc.pr sc.l3 sc.p
  -- The elaborated type still has a count judgment. Only the ordered
  -- check at the written token contributes an FN-2 to the module.
  let counts := match elabTy sc none sc.d.site (tyN "Run" ws) with
    | .ok t => (instantiationFaults inv [] sc.d.site t).map (Stage.semantic, ·) ==
        (if nominal then [headerCount] else [])
    | .error _ => false
  let output := match FullArguments.read sc none sc.d.site ws with
    | some [.int 8 false] => !nominal
    | some [.nominal id []] => nominal && id == tagId
    | _ => false
  output && counts && sc.p.unitModules.contains bundleModule &&
    (type6Inventory sc.pr sc.l3 sc.p sc.m).isEmpty &&
    sc.d.constRoots[0]? == some (none, tyN "Run" ws, sc.d.site) &&
    (sc.d.sitesAt 0 (if first then 2 else 1) sc.d.site).argument == site &&
    applicationFaults sc sc.d == faults &&
    ((typeDecl sc inv).1.filter (fun x => x.2.rule == "FN-2")).isEmpty &&
    (argumentFaults sc).filter (fun x => x.2.rule == "FN-2") == faults &&
    (moduleStaged sc.pr sc.l3 sc.p sc.m).filter (fun x => x.2.rule == "FN-2") == faults

#guard [true, false].all fun first => check first (tyP "u8") false
#guard check true (tyN "Tag") true
#guard check false (tyN "Tag") true

-- With u8 in either order, the empty binding's position keeps the kinds
-- and scope of the arguments (#1415).
#guard [true, false].all fun first => ConstSources.kindReady (context first (tyP "u8"))

example (first : Bool) (ok : ConstSources.kindReady (context first (tyP "u8")) = true) :
    KindChecks (context first (tyP "u8")) :=
  ConstSources.kindChecks_ready ok

-- Skipping A moves the token cursor by one and the expanded index by
-- zero. Recover the occurrence even when there is no nominal subterm.
set_option maxRecDepth 4096 in
example (first : Bool) :
    let sc := context first (tyP "u8")
    let ws := children first (tyP "u8")
    Picks sc none sc.d.site 1 ws 0 (if first then 2 else 1) (tyP "u8") 0 ∧
    ¬ Picks sc none sc.d.site 1 ws 0 (if first then 1 else 2) (tyN "A") 0 := by
  intro sc ws
  have atom : Expands sc none sc.d.site [tyP "u8"] [.int 8 false] :=
    .atom _ _ _ _ (.int 8 false) _ (by intro _ _ _ h; cases h) rfl (by intro _ _ _ h; cases h) rfl
  have picked : Picks sc none sc.d.site 1 ws 0 (if first then 2 else 1) (tyP "u8") 0 := by
    cases first with
    | false => exact .first _ _ _ _ _ atom (by decide)
    | true =>
      have skip : Expands (context true (tyP "u8")) none (cat 20 50) [tyN "A"] [] :=
        FullArguments.reads.1 _ _ _ _ _ rfl
      exact .later 1 _ _ [] 0 _ _ _ skip (.first _ _ _ _ _ atom (by decide))
  refine ⟨picked, fun other => ?_⟩
  cases (picked.unique other).2.1

-- A primitive has no nominal subterm to select.
example {src : NameScope} {s id args sel} :
    ¬ SelectedUse src s (.int 8 false) id args sel := by
  intro h
  have sub := h.use.2
  cases sub

private def chosen (first : Bool) : Selection :=
  ⟨⟨context first (tyN "Tag"), none, cat 20 50, 0, 1⟩,
    children first (tyN "Tag"), 0, [], .nominal tagId [], none⟩

-- Moving the empty binding changes the source token, leaving the
-- expanded ordinal, child path and mismatch payload unchanged.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem tagOrigin (first : Bool) :
    let sel := chosen first
    let o := sel.start
    let tok := if first then 2 else 1
    let other := if first then cat 30 33 else cat 35 38
    Expands o.sc o.pt o.parent sel.items [.nominal tagId []] ∧
    sel.report tagId [.ty] [] ∧
    (∀ out, SuppliesNominal out o o.parent sel.items 0 [] → out = o.atToken tok) ∧
    ¬ NominalReport [nominalRejection other tagId [.ty] []] (o.atToken tok) tagId [.ty] [] := by
  intro sel o tok other
  have read (s : Site) : Expands o.sc none s [tyN "Tag"] [.nominal tagId []] := by
    cases first <;> exact .nominal _ _ _ (here "Tag") 0 [] [] tagId [] [] [] rfl rfl rfl (.nil ..)
  have skip : Expands o.sc none o.parent [tyN "A"] [] := by
    cases first <;> exact FullArguments.reads.1 _ _ _ _ _ rfl
  have pick : Picks o.sc o.pt o.parent o.tok sel.items 0 tok (tyN "Tag") 0 := by
    cases first with
    | false => exact .first _ _ _ _ _ (read _) (by decide)
    | true => exact .later 1 _ _ [] 0 _ _ _ skip (.first _ _ _ _ _ (read _) (by decide))
  have plain : groupTarget o.sc o.pt o.parent (here "Tag") = none := by cases first <;> rfl
  have token : NominalToken (o.atToken tok) (here "Tag") [] tagId [] := by
    let pre := [WTok.name (here "Run") 2] ++ (if first then tyN "A" else [])
    let tail := if first then [] else tyN "A"
    refine ⟨pre, tail, tail, ?_, ?_, .inl ?_, plain, rfl, read _⟩
    · cases first <;> rfl
    · cases first <;> rfl
    · cases first <;> decide
  have report : NominalReport (argumentFaults o.sc) (o.atToken tok) tagId [.ty] [] := by
    refine NominalReport.of_fault (by cases first <;> rfl) token ?_
    cases first <;> simp only [typeApplicationFault, expandArgs, expandArgsAt, List.mapM_nil] <;> rfl
  refine ⟨?_, ⟨o.atToken tok, [], .self _, rfl, .written _ _ _ _ _ (here "Tag") 0 [] pick plain rfl,
    report⟩, fun _ h => h.written_eq pick plain, ?_⟩
  · cases first with
    | false => exact .append _ _ _ _ _ _ _ (read _) skip
    | true => exact .append _ _ _ _ _ _ _ skip (read _)
  · intro misplaced
    have same := congrArg (fun r : Staged => r.2.site) (List.mem_singleton.mp misplaced.reported)
    change (o.atToken tok).site = (if first then cat 30 33 else cat 35 38) at same
    have precise : (o.atToken tok).site = (if first then cat 35 38 else cat 30 33) := by
      cases first <;> rfl
    rw [precise] at same
    cases first <;> exact absurd same (by decide)

-- Both written children stay in the referent list. In either order the
-- bare Tag is expanded position zero of root 0, at its own token.
#guard [true, false].all fun first => [tyP "u8", tyN "Tag"].all fun w =>
  referentItems (context first w) none (cat 20 50) (tyN "Run" (children first w)) == children first w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem tagSelected (first : Bool) :
    SelectedUse (context first (tyN "Tag")) (cat 20 50) (.nominal tagId []) tagId [] (chosen first) := by
  have read (b : Bool) :
      Expands (context b (tyN "Tag")) none (cat 20 50) [tyN "Tag"] [.nominal tagId []] := by
    cases b <;> exact .nominal _ _ _ (here "Tag") 0 [] [] tagId [] [] [] rfl rfl rfl (.nil ..)
  have skip (b : Bool) : Expands (context b (tyN "Tag")) none (cat 20 50) [tyN "A"] [] := by
    cases b <;> exact FullArguments.reads.1 _ _ _ _ _ rfl
  have whole : Expands (context first (tyN "Tag")) none (cat 20 50) (children first (tyN "Tag"))
      [.nominal tagId []] := by
    cases first with
    | false => exact .append _ _ _ _ _ _ _ (read false) (skip false)
    | true => exact .append _ _ _ _ _ _ _ (skip true) (read true)
  have items : referentItems (context first (tyN "Tag")) none (cat 20 50)
      (tyN "Run" (children first (tyN "Tag"))) = children first (tyN "Tag") := by
    cases first <;> rfl
  have written : (none, tyN "Run" (children first (tyN "Tag")), cat 20 50) ∈
      expansionItems (context first (tyN "Tag")).d := by
    cases first <;> first | exact List.mem_cons_self .. | decide
  have slice : (context first (tyN "Tag")).d.constRoots[0]? =
      some (none, [] ++ tyN "Run" (children first (tyN "Tag")) ++ [], cat 20 50) := by
    cases first <;> rfl
  have root : 0 < (context first (tyN "Tag")).d.constHeader.length := by
    cases first <;> decide
  have sel := SelectedUse.written (sc := context first (tyN "Tag")) (s := cat 20 50)
    (a := .nominal tagId []) (id := tagId) (xs := [])
    ⟨context first (tyN "Tag"), none, cat 20 50, 0, 0⟩ (tyN "Run" (children first (tyN "Tag")))
    [.nominal tagId []] 0 [] rfl rfl (.inl written) ⟨[], [], rfl, slice⟩
    (.inr (.inl ⟨Modules.DeclView.isTypeRoot_of_header root, .inr rfl⟩))
    (by rw [items]; exact whole) rfl (.self _)
  have same : (⟨bodyStart ⟨context first (tyN "Tag"), none, cat 20 50, 0, 0⟩
        (tyN "Run" (children first (tyN "Tag"))),
      referentItems (context first (tyN "Tag")) none (cat 20 50) (tyN "Run" (children first (tyN "Tag"))),
      0, [], .nominal tagId [], none⟩ : Selection) = chosen first := by
    cases first <;> rfl
  rw [← same]
  exact sel

-- The selection reaches the report at Tag's own token. The other
-- token's report and the header count were excluded above.
example (first : Bool) :
    SelectedUse (context first (tyN "Tag")) (cat 20 50) (.nominal tagId []) tagId [] (chosen first) ∧
    (chosen first).report tagId [.ty] [] :=
  ⟨tagSelected first, (tagOrigin first).2.1⟩

end RunPositions

-- The interface declares run, but B has not supplied its entry.
private def pendingMember (nested : Bool) (name : String) (qualifier : List TyW) :
    NameScope × DeclView × BindEntry :=
  let i := ifaceView "I" [{ name := "run", sig := unitSigW, site := cat 12 15 }] (cat 10 17)
  let b := bindingView "B" "I" [] [] (cat 18 24)
  let relay := unitFnAt "relay" 25 [{ name := "g", kind := "fn", fnSig := some unitSigW }]
  let q : Path := ⟨.here, ["B", name]⟩
  let e : BindEntry := if nested then
      { member := "run", fn := here "relay", site := cat 42 70,
        targs := [.fnArg q 0 qualifier.length :: qualifier.flatten] }
    else
      { member := "run", fn := q, site := cat 42 70, qualifier,
        qualifierSite := if qualifier.isEmpty then none else some (cat 50 56) }
  let d := { bindingView "C" "I" [] [e] (cat 32 76) with
    rawArgSites := if nested then [(0, cat 50 61)] else []
    rawQualifierSites := if nested && !qualifier.isEmpty then [(0, cat 50 56)] else []
    argumentSites := if qualifier.isEmpty then [] else
      [((1, if nested then 2 else 1), { argument := cat 52 55 })] }
  let p := constructed [.decl tag, .decl i, .decl b, .decl relay, .decl d]
  (NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d, b, e)

-- The invalid qualifier B<Tag> and the independent error inside Tag
-- have different spans. Test the child even when the parent is missing.
private def qualifierChild (nested : Bool) : Bool :=
  let (src, b, e) := pendingMember nested "run" [tyN "Tag"]
  let bad := nominalRejection (cat 52 55) tagId [.ty] []
  (bindingInterface src (.decl bundleModule "B") b).isNone &&
    (FullArguments.read src none e.site [entryItem e]).isNone &&
    applicationFaults src src.d == [bad] && (argumentFaults src).contains bad &&
    (moduleStaged src.pr src.l3 src.p src.m).contains bad

#guard qualifierChild false
#guard qualifierChild true

private def memberReports (nested : Bool) (name : String) (qualifier : List TyW)
    (deps : List DeclRef) (expected : List Staged) : Bool :=
  let (src, b, e) := pendingMember nested name qualifier
  let reports := moduleStaged src.pr src.l3 src.p src.m
  let site := if nested then cat 50 61 else e.site
  (bindingInterface src (.decl bundleModule "B") b).isNone &&
    (FullArguments.read src none e.site [entryItem e]).isNone &&
    ((resolveFns src none e.site [entryItem e]).run' []).isNone &&
    bindingDeps src src.d == deps &&
    (argumentFaults src).filter (fun x => x.2.rule == "FN-3") == expected &&
    reports.filter (fun x => x.2.rule == "FN-3" && [site, cat 50 56].contains x.2.site) == expected

-- Only a declared member selected without arguments on B gives an edge.
-- It cannot yet supply a function, and gives no missing-member report.
private def awaitingTable (nested : Bool) : Bool :=
  memberReports nested "run" [] [.decl bundleModule "B"] []

private def absentMember (nested : Bool) : Bool :=
  memberReports nested "missing" [] [] [(.semantic, condRej "FN-3" 6
    (if nested then cat 50 61 else cat 42 70) ["B::missing", "no such member"])]

private def illegalQualifier (nested : Bool) (w : TyW) (text : String) : Bool :=
  memberReports nested "run" [w] [] [(.semantic, condRej "FN-3" 3 (cat 50 56)
    [text, "a binding name takes no arguments"])]

#guard awaitingTable false
#guard awaitingTable true
#guard absentMember false
#guard absentMember true
#guard illegalQualifier false (tyP "u8") "B<u8>"
#guard illegalQualifier true (tyP "u8") "B<u8>"
#guard illegalQualifier false (tyN "Tag") "B<Tag>"
#guard illegalQualifier true (tyN "Tag") "B<Tag>"

set_option maxRecDepth 4096 in
example : MemberUse (sc introFn) introFn.site (.nominal tagId []) := by
  refine ⟨rfl, 0, group, rfl, .decl bundleModule "Pick", sc iface, rfl,
    member, List.mem_cons_self .., tyN "Tag", .nominal tagId [], List.mem_cons_self ..,
    ⟨[.nominal tagId []], ?_, List.mem_cons_self ..⟩, rfl⟩
  exact .nominal _ _ _ (here "Tag") 0 [] [] tagId [] [] [] rfl rfl rfl (.nil ..)

#guard program.unitModules.contains bundleModule &&
  (type6Inventory fixtureParams l3Fixture program bundleModule).isEmpty &&
  nominalHeader (sc introFn) tagId == some [.ty] && !fitsNominal (sc introFn) tagId [] &&
  (rawItems introFn).isEmpty && introFn.entries.isEmpty && (argumentFaults (sc introFn)).isEmpty &&
  shapeReports program iface (wrongKinds "FN-2" 1 member.site tagId.text ["type"] [])

private def memberPos : ArgumentPosition := ⟨sc iface, none, member.site, 0, 0⟩
private def memberTag := Argument.nominal tagId []
private def memberSelection (via : Option (Nat × Nat × Nat × List Argument)) : Selection :=
  ⟨memberPos, [tyN "Tag"], 0, [], memberTag, via⟩

-- The introduction changes the receiver, but both judgments must still
-- point to the same parameter of the same signature.
set_option maxRecDepth 4096 in
example :
    SelectedUse (sc iface) member.site memberTag tagId [] (memberSelection none) ∧
    SelectedUse (sc introFn) introFn.site memberTag tagId []
      (memberSelection (some (0, 0, 0, forwards (sc introFn) 0 group))) ∧
    (memberSelection none).report tagId [.ty] [] ∧
    (memberSelection (some (0, 0, 0, forwards (sc introFn) 0 group))).report tagId [.ty] [] ∧
    (∀ out, SuppliesNominal out memberPos member.site [tyN "Tag"] 0 [] → out = memberPos) := by
  have read : Expands (sc iface) none member.site [tyN "Tag"] [memberTag] :=
    .nominal _ _ _ (here "Tag") 0 [] [] tagId [] [] [] rfl rfl rfl (.nil ..)
  have pick : Picks (sc iface) none member.site 0 [tyN "Tag"] 0 0 (tyN "Tag") 0 :=
    .first _ _ _ _ _ read (by decide)
  have supply : SuppliesNominal memberPos memberPos member.site [tyN "Tag"] 0 [] :=
    .written _ _ _ _ _ (here "Tag") 0 [] pick rfl rfl
  have report : NominalReport (argumentFaults (sc iface)) memberPos tagId [.ty] [] := by
    refine NominalReport.of_fault (o := memberPos) (q := here "Tag") (items := []) rfl
      ⟨[], [], [], rfl, rfl, .inr ⟨DeclView.isTypeRoot_of_header (by decide), .inr rfl⟩, rfl, rfl, read⟩ ?_
    simp only [typeApplicationFault, expandArgs, expandArgsAt, List.mapM_nil] <;> rfl
  refine ⟨?_, ?_, ⟨memberPos, [], .self _, rfl, supply, report⟩,
    ⟨memberPos, [], .self _, rfl, supply, report⟩, fun _ h => h.written_eq pick rfl⟩
  · exact .written memberPos (tyN "Tag") [memberTag] 0 [] rfl rfl (.inl (List.mem_cons_self ..))
      ⟨[], [], rfl, rfl⟩ (.inr (.inl ⟨DeclView.isTypeRoot_of_header (by decide), .inr rfl⟩)) read rfl (.self _)
  · exact .member 0 group (.decl bundleModule "Pick") (sc iface) 0 0 member (tyN "Tag")
      [memberTag] 0 memberTag [] rfl rfl rfl rfl rfl read rfl rfl (.self _)

-- The introduced member writes B. Its second expanded position is the
-- first entry, whose function argument at index zero is the bare Tag.
namespace EntryOrigin

private def entry : BindEntry :=
  { member := "run", fn := here "helper", targs := [tyN "Tag"], site := cat 60 76 }
private def bound := { bindingView "B" "I" [tyP "u8"] [entry] (cat 47 80) with
  argumentSites := [((1, 1), { argument := cat 71 74 })] }
private def target := ifaceView "I" [{ name := "run", sig := unitSigW, site := cat 40 46 }]
  (cat 32 39) [{ name := "X" }]
private def viaB := { member with sig := { params := [{ name := "x", ty := tyN "B" }] } }
private def origin := ifaceView "Pick" [viaB] iface.site
private def source (d : DeclView) :=
  let p := constructed [.decl tag, .decl origin, .decl introFn, .decl target, .decl bound,
    .decl (unitFnAt "helper" 82 [{ name := "A" }])]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
private def fn := Argument.function (.decl bundleModule "helper") [memberTag]
private def start : ArgumentPosition := ⟨source origin, none, member.site, 0, 0⟩
private def finish : ArgumentPosition := ⟨source bound, none, entry.site, 1, 1⟩
private def selected : Selection :=
  ⟨start, [tyN "B"], 1, [0], fn, some (0, 0, 0, forwards (source introFn) 0 group)⟩

#guard entryRoot bound 0 == 1 && finish.site == cat 71 74 &&
  (argumentFaults (source bound)).contains (nominalRejection finish.site tagId [.ty] [])

set_option maxRecDepth 4096 in
example : SelectedUse (source introFn) introFn.site fn tagId [] selected ∧
    selected.report tagId [.ty] [] := by
  have tagRead (s : Site) : Expands (source bound) none s [tyN "Tag"] [memberTag] :=
    .nominal _ _ _ (here "Tag") 0 [] [] tagId [] [] [] rfl rfl rfl (.nil ..)
  have fnRead (s : Site) : Expands (source bound) none s [entryItem entry] [fn] :=
    .function _ _ _ (here "helper") 1 (tyN "Tag") [tyN "Tag"] _ (.decl bundleModule "helper")
      [memberTag] rfl rfl rfl rfl (tagRead s)
  have param : Expands (source bound) none bound.site [tyP "u8"] [.int 8 false] :=
    .atom _ _ _ _ (.int 8 false) _ (by intro _ _ _ h; cases h) rfl (by intro _ _ _ h; cases h) rfl
  have ifaceTarget : BindingTarget (source bound) (here "I") (source target) :=
    ⟨.decl bundleModule "I", target, rfl, rfl⟩
  have hop : BindingHop start (here "B") (.decl bundleModule "B") bound (source bound) :=
    ⟨rfl, rfl, by intro h; cases h⟩
  have read : Expands (source origin) none member.site [tyN "B"] [.int 8 false, fn] :=
    .binding _ _ _ (here "B") (.decl bundleModule "B") bound (source bound)
      (here "I") [tyP "u8"] (source target) [.int 8 false] [fn]
      hop.target hop.scope rfl ifaceTarget param rfl rfl (fnRead bound.site)
  have child : ChildPath fn [0] memberTag :=
    .function _ [memberTag] 0 memberTag [] _ rfl (.self _)
  refine ⟨.member 0 group (.decl bundleModule "Pick") (source origin) 0 0 viaB (tyN "B")
    [.int 8 false, fn] 1 fn [0] rfl rfl rfl rfl rfl read rfl rfl child,
    finish, [], child, rfl, ?_, ?_⟩
  · refine SuppliesNominal.entry start member.site [tyN "B"] 1 0 (here "B") 0
      (.decl bundleModule "B") bound (source bound) (here "I") [tyP "u8"] (source target)
      [.int 8 false] entry [0] (.first _ _ _ _ _ read (by decide)) hop rfl ifaceTarget param rfl ?_
    exact .child _ _ _ _ 0 (.fnArg (here "helper") 1) (tyN "Tag") [tyN "Tag"] 0 []
      (.first _ _ _ _ _ (fnRead entry.site) (by decide)) rfl (.inr ⟨here "helper", 1, 0, rfl, rfl⟩)
      (.written _ _ _ _ 1 (here "Tag") 0 [] (.first _ _ _ _ _ (tagRead entry.site) (by decide)) rfl rfl)
  · refine NominalReport.of_fault (o := finish) (q := here "Tag") (items := []) rfl
      ⟨[.fnArg (here "helper") 1], [], [], rfl, rfl, .inl (by decide),
        rfl, rfl, tagRead finish.site⟩ ?_
    simp only [typeApplicationFault, expandArgs, expandArgsAt, List.mapM_nil] <;> rfl

-- C forwards B's run. The selected helper's argument is written at
-- B's entry, even though C's entry has no child tokens of its own.
private def relay : BindEntry :=
  { member := "run", fn := ⟨.here, ["B", "run"]⟩, site := cat 98 105 }
private def outer := bindingView "C" "I" [tyP "u8"] [relay] (cat 90 108)
-- The relay uses only local declarations. Keep its unit independent of
-- the standard process aliases that `constructed` adds for main.
private def relayProgram := bundleProgram constructedFile { items :=
  [.decl tag, .decl target, .decl bound, .decl (unitFnAt "helper" 82 [{ name := "A" }]), .decl outer] }
private def chain (d : DeclView) :=
  NameScope.of fixtureParams l3Fixture relayProgram bundleModule constructedFile d
private def forwarded : ArgumentPosition := ⟨chain outer, none, relay.site, 1, 0⟩
private def choice : Selection := ⟨forwarded, [entryItem relay], 0, [0], fn, none⟩

#guard (chain outer).p.unitModules.contains bundleModule
#guard (type6Inventory fixtureParams l3Fixture (chain outer).p bundleModule).isEmpty
#guard nominalHeader (chain outer) tagId == some [.ty] && !fitsNominal (chain outer) tagId []
#guard (argumentFaults (chain bound)).contains (nominalRejection (cat 71 74) tagId [.ty] [])

private def supplied : ArgumentPosition := ⟨chain bound, none, entry.site, 1, 1⟩

set_option maxRecDepth 4096 in
private theorem relayInUnit : bundleModule ∈ relayProgram.unitModules := List.mem_cons_self ..

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
example : SelectedUse (chain outer) relay.site fn tagId [] choice ∧
    choice.report tagId [.ty] [] ∧
    (∀ out, SuppliesNominal out forwarded relay.site [entryItem relay] 0 [0] → out = supplied) ∧
    BindingStep fixtureParams l3Fixture (chain outer).p
      (.decl bundleModule "C") (.decl bundleModule "B") := by
  have tagRead (s : Site) : Expands (chain bound) none s [tyN "Tag"] [memberTag] :=
    .nominal _ _ _ (here "Tag") 0 [] [] tagId [] [] [] rfl rfl rfl (.nil ..)
  have fnRead (s : Site) : Expands (chain bound) none s [entryItem entry] [fn] :=
    .function _ _ _ (here "helper") 1 (tyN "Tag") [tyN "Tag"] _ (.decl bundleModule "helper")
      [memberTag] rfl rfl rfl rfl (tagRead s)
  have groupRead : Expands (chain outer) none relay.site [tyN "B"] [.int 8 false, fn] := by
    refine .binding _ _ _ (here "B") (.decl bundleModule "B") bound (chain bound)
      (here "I") [tyP "u8"] (chain target) [.int 8 false] [fn] rfl rfl rfl
      ⟨.decl bundleModule "I", target, rfl, rfl⟩ ?_ rfl rfl (fnRead bound.site)
    exact .atom _ _ _ _ (.int 8 false) _ (by intro _ _ _ h; cases h) rfl
      (by intro _ _ _ h; cases h) rfl
  have read : Expands (chain outer) none relay.site [entryItem relay] [fn] :=
    .boundMember _ _ _ relay.fn (.decl bundleModule "B") bound 0 (chain bound)
      [.int 8 false, fn] fn rfl rfl groupRead rfl rfl
  have hop : MemberHop forwarded relay.fn (.decl bundleModule "B") bound 0 (chain bound) entry := by
    refine ⟨rfl, rfl, rfl, ⟨[.int 8 false, fn], fn, groupRead, rfl, rfl, fnRead entry.site⟩, ?_⟩
    intro _ _
    exact ⟨bundleModule, relayInUnit, constructedFile, outer,
      List.mem_iff_getElem?.mpr ⟨4, rfl⟩, rfl, rfl,
      .inr (.inl ⟨relay, List.mem_cons_self .., rfl, bound, 0, DeclaredMember.of_target rfl⟩)⟩
  have child : ChildPath fn [0] memberTag :=
    .function _ [memberTag] 0 memberTag [] _ rfl (.self _)
  refine ⟨.written forwarded (entryItem relay) [fn] 0 [0] rfl rfl
    (.inr ⟨rfl, relay, List.mem_cons_self .., rfl, rfl⟩) ⟨[], [], rfl, rfl⟩
    (.inr (.inr ⟨0, relay, rfl, rfl, rfl⟩)) read rfl child,
    ⟨supplied, [], child, rfl, ?_, ?_⟩, ?_, hop.step rfl (.inr ⟨rfl, 0, relay, rfl, rfl⟩)⟩
  · refine SuppliesNominal.member forwarded relay.site [entryItem relay] 0 0 relay.fn
      (.decl bundleModule "B") bound 0 (chain bound) entry [0]
      (.first _ _ _ _ _ read (by decide)) hop ?_
    exact .child _ _ _ _ 0 (.fnArg (here "helper") 1) (tyN "Tag") [tyN "Tag"] 0 []
      (.first _ _ _ _ _ (fnRead entry.site) (by decide)) rfl (.inr ⟨here "helper", 1, 0, rfl, rfl⟩)
      (.written _ _ _ _ 1 (here "Tag") 0 [] (.first _ _ _ _ _ (tagRead entry.site) (by decide)) rfl rfl)
  · refine NominalReport.of_fault (o := supplied) (q := here "Tag") (items := []) rfl
      ⟨[.fnArg (here "helper") 1], [], [], rfl, rfl, .inl (by decide),
        rfl, rfl, tagRead supplied.site⟩ ?_
    simp only [typeApplicationFault, expandArgs, expandArgsAt, List.mapM_nil] <;> rfl
  · intro out h
    have pick : Picks (chain outer) none relay.site 0 [entryItem relay] 0 0 [.fnArg relay.fn 0] 0 :=
      .first _ _ _ _ _ read (by decide)
    have sourcePick : Picks (chain bound) none entry.site 0 [entryItem entry] 0 0
        (.fnArg (here "helper") 1 :: tyN "Tag") 0 :=
      .first _ _ _ _ _ (fnRead entry.site) (by decide)
    have selectedEntry := h.in_member pick hop
    have inside := selectedEntry.in_function (items := [tyN "Tag"]) sourcePick (by decide) rfl
    exact inside.written_eq (q := here "Tag")
      (.first _ _ _ _ _ (tagRead entry.site) (by decide)) rfl

-- Repeated results occupy separate entry positions. Selecting the
-- second member skips the application prefix and the first member.
#guard
  let second := { entry with member := "again", site := cat 77 93 }
  let both := { bound with
    entries := [entry, second]
    argumentSites := [((1, 1), { argument := cat 71 74 }), ((2, 1), { argument := cat 87 90 })] }
  let i := { target with members := target.members ++
    [{ name := "again", sig := unitSigW, site := cat 46 47 }] }
  let p := constructed [.decl tag, .decl i, .decl both, .decl (unitFnAt "helper" 94 [{ name := "A" }])]
  let src := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile both
  let path : Path := ⟨.here, ["B", "again"]⟩
  let reports := applicationFaults src both
  (match fnArgTarget src path none second.site with
   | .ok (.member _ _ 1) => true
   | _ => false) &&
    (match FullArguments.read src none both.site [tyN "B"] with
     | some [.int 8 false, .function r [.nominal t []], .function r' [.nominal t' []]] =>
       r == .decl bundleModule "helper" && r == r' && t == tagId && t == t'
     | _ => false) &&
    entryRoot both 0 == 1 && entryRoot both 1 == 2 &&
    reports == [nominalRejection (cat 71 74) tagId [.ty] [], nominalRejection (cat 87 90) tagId [.ty] []] &&
    reports.all (argumentFaults src).contains

end EntryOrigin

-- The construction has no arguments for Tag<T>. Only opacity varies.
private def constructTag (hidden : Bool) : NameScope :=
  let d := fnView "f" {} [unitCallAt "Tag" [] 30] (cat 20 28)
  let p := constructed [.decl { tag with isOpaque := hidden }, .decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def candidate (sc : NameScope) (rule : String) (k : Nat) : Bool :=
  (argumentFaults sc).any fun (stage, r) =>
    stage == .semantic && r.rule == rule && r.site == cat 30 35 &&
      r.payload.head? == some s!"condition {k}"

#guard [true, false].all fun hidden =>
  let sc := constructTag hidden
  sc.p.unitModules.contains bundleModule && (type6Inventory sc.pr sc.l3 sc.p sc.m).isEmpty &&
    nominalHeader sc tagId == some [.ty] && !fitsNominal sc tagId [] &&
    candidate sc "TYPE-2" 1 == hidden && candidate sc "TYPE-5" 6

-- A direct exchange's written arguments are refused by OP-10 even
-- when the supplied prelude signature has no written parameters.
private def exchangeCall (exchange : Bool) : NameScope :=
  let d := fnView "f" {} [unitCallAt "swap" [tyP "u8"] 30] (cat 20 28)
  let l3 := { l3Fixture with exchange := fun _ => exchange, prelSig := fun _ => some {} }
  NameScope.of fixtureParams l3 (constructed [.decl d]) bundleModule constructedFile d

#guard [true, false].all fun exchange =>
  let sc := exchangeCall exchange
  sc.p.unitModules.contains bundleModule && (type6Inventory sc.pr sc.l3 sc.p sc.m).isEmpty &&
    candidate sc "FN-2" 4 == !exchange &&
    ((argumentFaults sc).any fun (stage, r) =>
      stage == .semantic && r.rule == "OP-10" && r.site == cat 30 35) == exchange

-- Both parameters fall back to the member span. The error may differ
-- in actual kinds, in target alone, or in neither.
private def pairScope (second : TyW) : NameScope :=
  let m := { member with sig := { params := [{ name := "x", ty := tyN "Tag" },
    { name := "y", ty := second }] } }
  let d := ifaceView "Pick" [m] iface.site
  let p := constructed [.decl tag, .decl { tag with name := "Other", site := cat 32 38 },
    .decl d, .decl introFn]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def twoArgs := tyN "Tag" [tyP "u8", tyP "u8"]
private def otherId := DeclId.program bundleModule "Other"
private def tagFault := wrongKinds "FN-2" 1 member.site tagId.text ["type"] []
private def extraFault := wrongKinds "FN-2" 1 member.site tagId.text ["type"] ["type", "type"]
private def otherFault := wrongKinds "FN-2" 1 member.site otherId.text ["type"] []

#guard argumentFaults (pairScope twoArgs) == tagFault ++ extraFault
#guard argumentFaults (pairScope (tyN "Other")) == tagFault ++ otherFault
#guard argumentFaults (pairScope (tyN "Tag")) == tagFault ++ tagFault

-- The outer Tag promises a second argument. Its complete child still
-- has a judgment at its own token, without expanding the parent.
private def shortMember : NameScope :=
  let d := (pairScope [.name (here "Tag") 2, .name (here "Tag") 0]).d
  let d := { d with argumentSites := [((1, 1), { argument := cat 19 22 })] }
  let p := constructed [.decl tag, .decl d, .decl introFn]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

#guard !SourceRecord.shape shortMember.d && applicationFaults shortMember shortMember.d ==
  tagFault ++ wrongKinds "FN-2" 1 (cat 19 22) tagId.text ["type"] []

example : Cites extraFault member.site "FN-2" 1 ∧ Cites tagFault member.site "FN-2" 1 ∧
    Cites otherFault member.site "FN-2" 1 :=
  ⟨⟨_, List.mem_cons_self ..⟩, ⟨_, List.mem_cons_self ..⟩, ⟨_, List.mem_cons_self ..⟩⟩

private def paramPos (w : TyW) (i : Nat) : ArgumentPosition :=
  ⟨pairScope w, none, member.site, i, 0⟩

private def twoTypes : List Argument := [.int 8 false, .int 8 false]

set_option maxRecDepth 4096 in
example : NominalReport (tagFault ++ extraFault) (paramPos twoArgs 0) tagId [.ty] [] ∧
    NominalReport (tagFault ++ extraFault) (paramPos twoArgs 1) tagId [.ty] twoTypes := by
  constructor
  · refine ⟨rfl, ⟨here "Tag", [], ⟨[], [], [], rfl, rfl, .inr ⟨by decide, .inr rfl⟩,
      rfl, rfl, ?_⟩, ?_⟩, List.mem_cons_self ..⟩
    · exact .nominal _ _ _ (here "Tag") 0 [] [] tagId [] [] [] rfl rfl rfl (.nil ..)
    · simp only [typeApplicationFault, expandArgs, expandArgsAt, List.mapM_nil] <;> rfl
  · let u := tyP "u8"
    refine ⟨rfl, ⟨here "Tag", [u, u], ⟨[], u ++ u, [], rfl, rfl, .inr ⟨by decide, .inr rfl⟩,
      rfl, rfl, ?_⟩, ?_⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    have one : Expands (pairScope twoArgs) none member.site [tyP "u8"] [.int 8 false] :=
      .atom _ _ _ _ (.int 8 false) _ (by intro _ _ _ h; cases h) rfl (by intro _ _ _ h; cases h) rfl
    exact .nominal _ _ _ (here "Tag") 2 (u ++ u) [u, u] tagId [Ty.u8, Ty.u8] [] twoTypes
      rfl rfl rfl (.append _ _ _ _ _ _ _ one one)
    simp only [typeApplicationFault, expandArgs, expandArgsAt, List.mapM_cons, List.mapM_nil,
      u, tyP, expandItemAt] <;> rfl

-- List membership must keep both the target and the actual kinds.
example : ¬ NominalReport extraFault (paramPos twoArgs 0) tagId [.ty] [] :=
  fun h => (by decide : (nominalRejection member.site tagId [.ty] []).2.payload ≠
    (nominalRejection member.site tagId [.ty] twoTypes).2.payload)
    (congrArg (fun r : Staged => r.2.payload) (List.mem_singleton.mp h.reported))
example : ¬ NominalReport tagFault (paramPos twoArgs 1) tagId [.ty] twoTypes :=
  fun h => (by decide : (nominalRejection member.site tagId [.ty] twoTypes).2.payload ≠
    (nominalRejection member.site tagId [.ty] []).2.payload)
    (congrArg (fun r : Staged => r.2.payload) (List.mem_singleton.mp h.reported))
example : ¬ NominalReport otherFault (paramPos (tyN "Other") 0) tagId [.ty] [] :=
  fun h => (by decide : (nominalRejection member.site tagId [.ty] []).2.payload ≠
    (nominalRejection member.site otherId [.ty] []).2.payload)
    (congrArg (fun r : Staged => r.2.payload) (List.mem_singleton.mp h.reported))
example : ¬ NominalReport tagFault (paramPos (tyN "Other") 1) otherId [.ty] [] :=
  fun h => (by decide : (nominalRejection member.site otherId [.ty] []).2.payload ≠
    (nominalRejection member.site tagId [.ty] []).2.payload)
    (congrArg (fun r : Staged => r.2.payload) (List.mem_singleton.mp h.reported))

set_option maxRecDepth 4096 in
example : NominalReport (tagFault ++ otherFault) (paramPos (tyN "Other") 1) otherId [.ty] [] := by
  refine ⟨rfl, ⟨here "Other", [], ⟨[], [], [], rfl, rfl, .inr ⟨by decide, .inr rfl⟩,
    rfl, rfl, ?_⟩, ?_⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
  exact .nominal _ _ _ (here "Other") 0 [] [] otherId [] [] [] rfl rfl rfl (.nil ..)
  simp only [typeApplicationFault, expandArgs, expandArgsAt, List.mapM_nil] <;> rfl

-- The same copy suffices for membership, but both roots must produce it.
set_option maxRecDepth 4096 in
example : ∀ i ∈ [0, 1], NominalReport tagFault (paramPos (tyN "Tag") i) tagId [.ty] [] := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  all_goals
    refine ⟨rfl, ⟨here "Tag", [], ⟨[], [], [], rfl, rfl, .inr ⟨by decide, .inr rfl⟩,
      rfl, rfl, ?_⟩, ?_⟩, List.mem_cons_self ..⟩
    exact .nominal _ _ _ (here "Tag") 0 [] [] tagId [] [] [] rfl rfl rfl (.nil ..)
    simp only [typeApplicationFault, expandArgs, expandArgsAt, List.mapM_nil] <;> rfl

-- Raw records admit a lexical declaration of the binding's spelling
-- (TYPE-6). Only the binding contributes edges to its FN-3 cycle.
private def sameName (first : Bool) : Program :=
  let f := fnView "B" {} [] (cat 10 14)
  let b := bindingView "B" "I" [tyN "B"] [] (cat 15 24)
  let i := ifaceView "I" [] (cat 2 9) [{ name := "T" }]
  constructed [.decl i, .decl (if first then f else b), .decl (if first then b else f)]

#guard [true, false].all fun first =>
  let p := sameName first
  let b := bindingView "B" "I" [tyN "B"] [] (cat 15 24)
  let scope := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile b
  p.unitModules.contains bundleModule &&
    (type6Inventory fixtureParams l3Fixture p bundleModule).isEmpty &&
    bindingDeps scope b == [.decl bundleModule "B"]

#guard bindingCycleFaults fixtureParams l3Fixture (sameName false) bundleModule ==
  [(.semantic, condRej "FN-3" 7 (cat 15 24) ["B"])]
#guard bindingCycleFaults fixtureParams l3Fixture (sameName true) bundleModule ==
  [(.semantic, condRej "FN-3" 7 (cat 15 24) ["B"])]

-- Both paths from D reach A. Seeing A twice does not close a cycle.
#guard
  let i := ifaceView "I" [] (cat 2 9)
  let a := bindingView "A" "I" [] [] (cat 10 19)
  let b := bindingView "B" "I" [tyN "A"] [] (cat 20 29)
  let c := bindingView "C" "I" [tyN "A"] [] (cat 30 39)
  let d := bindingView "D" "I" [tyN "B", tyN "C"] [] (cat 40 55)
  let p := constructed [.decl i, .decl a, .decl b, .decl c, .decl d]
  let deps (x : DeclView) :=
    bindingDeps (NameScope.of fixtureParams l3Fixture p bundleModule constructedFile x) x
  deps d == [.decl bundleModule "B", .decl bundleModule "C"] &&
    deps b == [.decl bundleModule "A"] && deps c == deps b &&
    (bindingCycleFaults fixtureParams l3Fixture p bundleModule).isEmpty

-- Both arms reach D in the same round. The first arm supplies the
-- route for A and D, while report order follows declaration order.
#guard ["B", "C"].all fun first =>
  let second := if first == "B" then "C" else "B"
  let i := ifaceView "I" [] (cat 2 9)
  let a := bindingView "A" "I" [tyN first, tyN second] [] (cat 10 19)
  let b := bindingView "B" "I" [tyN "D"] [] (cat 20 29)
  let c := bindingView "C" "I" [tyN "D"] [] (cat 30 39)
  let d := bindingView "D" "I" [tyN "A"] [] (cat 40 49)
  let p := constructed [.decl i, .decl a, .decl b, .decl c, .decl d]
  bindingCycleFaults fixtureParams l3Fixture p bundleModule ==
    [(.semantic, condRej "FN-3" 7 (cat 10 19) [first, "D", "A"]),
     (.semantic, condRej "FN-3" 7 (cat 20 29) ["D", "A", "B"]),
     (.semantic, condRej "FN-3" 7 (cat 30 39) ["D", "A", "C"]),
     (.semantic, condRej "FN-3" 7 (cat 40 49) ["A", first, "D"])]

-- A const parameter's declared type and each argument in it have
-- separate TYPE-8 positions. Even when the inner Run cannot expand,
-- both occurrences are present in the written declaration.
private def constantHeader (ty : TyW) : NameScope :=
  let d := unitFnAt "f" 20 [{ name := "n", kind := "const", ty }]
  let p := bundleProgram constructedFile { items := [.decl d] }
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def runTy := tyN "Run" [tyN "Run" [tyP "u8"]]
private def runScope := constantHeader runTy

#guard SourceRecord.shape runScope.d && runScope.p.unitModules == [bundleModule] &&
  (FullArguments.read runScope none runScope.d.site
    (referentItems runScope none runScope.d.site runTy)).isNone
#guard
  let bad := (Stage.semantic, plainRej "TYPE-8" runScope.d.site ["Run<u8>", "type argument"])
  (argumentFaults runScope).contains bad &&
    (moduleStaged fixtureParams l3Fixture runScope.p bundleModule).contains bad
#guard
  let src := constantHeader (tyN "Run" [tyP "u8"])
  argumentFaults src == [(.semantic, plainRej "TYPE-8" src.d.site ["Run<u8>", "const parameter"])]
#guard
  let ordinary := constantHeader (tyP "u64")
  SourceRecord.shape ordinary.d && (argumentFaults ordinary).isEmpty &&
    (FullArguments.read ordinary none ordinary.d.site [tyP "u64"]).isSome

private def type8ReportsAt (src : NameScope) (expected : List Staged) : Bool :=
  let only8 (reports : List Staged) := reports.filter (·.2.rule == "TYPE-8")
  only8 (argumentFaults src) == expected &&
    only8 (moduleStaged fixtureParams l3Fixture src.p bundleModule) == expected

private def nestedReports (outer inner : Site) : List Staged :=
  [(.semantic, plainRej "TYPE-8" outer ["Run<Run<u8>>", "const parameter"]),
   (.semantic, plainRej "TYPE-8" inner ["Run<u8>", "type argument"])]

#guard type8ReportsAt runScope (nestedReports runScope.d.site runScope.d.site)

-- The legal reference, written call and preceding const parameter
-- occupy roots 0, 1 and 2. T occupies no root.
private def located (ty : TyW) : NameScope :=
  let helper := unitFnAt "helper" 2 [{ name := "A" }]
  let d := fnView "f" {
    generics := [{ name := "T" }, { name := "m", kind := "const", ty := tyP "u64" },
      { name := "n", kind := "const", ty, site := some (cat 31 53) }]
    params := [{ name := "x", kind := "&", ty := tyN "Run" [tyP "u8"] }] }
    [unitCallAt "helper" [tyP "u8"] 80] (cat 20 95)
  let d := { d with argumentSites := [((3, 0), { argument := cat 40 52 }),
    ((3, 1), { argument := cat 44 51 })] }
  let p := constructed [.decl helper, .decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

#guard (located runTy).d.constRoots[3]? == some (none, runTy, cat 20 95)
#guard type8ReportsAt (located (tyP "u64")) []
#guard type8ReportsAt (located runTy) (nestedReports (cat 40 52) (cat 44 51))

-- A complete child still needs a judgment when Pair lacks its second
-- argument or when the outer parameter's projection forgets the child.
private def constChild (head : String) (k : Nat) (child : TyW) : NameScope :=
  let pair := { tag with name := "Pair", header := { generics := [{ name := "A" }, { name := "B" }] } }
  let ty := WTok.name (here head) k :: child
  let d := { unitFnAt "f" 20 [{ name := "T" }, { name := "n", kind := "const", ty }] with
    argumentSites := [((1, 1), { argument := cat 44 51 })] }
  NameScope.of fixtureParams l3Fixture (constructed [.decl pair, .decl d]) bundleModule constructedFile d

private def runChild (s : Site) : Staged :=
  (.semantic, plainRej "TYPE-8" s ["Run<u8>", "type argument"])

#guard type8ReportsAt (constChild "Pair" 2 (tyN "Run" [tyP "u8"])) [runChild (cat 44 51)]
#guard type8ReportsAt (constChild "T" 1 (tyN "Run" [tyP "u8"])) [runChild (cat 44 51)]
#guard type8ReportsAt (constChild "Pair" 2 (tyP "u8")) []
#guard type8ReportsAt (constChild "T" 1 (tyP "u8")) []

-- The raw function's span is the fallback for its child. Its sibling
-- starts at token four of the const parameter type.
private def rawConst (child sibling : TyW) (precise : Bool := false) : NameScope :=
  let helper := unitFnAt "helper" 2 [{ name := "A" }]
  let box := { tag with header := { generics :=
    [{ name := "h", kind := "fn", fnSig := some unitSigW }, { name := "T" }] } }
  let ty := tyN "Tag" [.fnArg (here "helper") 1 :: child, sibling]
  let d := { unitFnAt "f" 20 [{ name := "n", kind := "const", ty }] with
    site := cat 20 90
    rawArgSites := [(0, cat 42 62)]
    argumentSites := (if precise then [((1, 2), { argument := cat 51 58 })] else []) ++
      [((1, 4), { argument := cat 64 71 })] }
  let p := constructed [.decl helper, .decl box, .decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

#guard type8ReportsAt (rawConst (tyP "u8") (tyP "u8")) []
#guard type8ReportsAt (rawConst (tyN "Run" [tyP "u8"]) (tyP "u8") true) [runChild (cat 51 58)]
#guard
  let run := tyN "Run" [tyP "u8"]
  type8ReportsAt (rawConst run run true) [runChild (cat 51 58), runChild (cat 64 71)]
#guard
  let run := tyN "Run" [tyP "u8"]
  type8ReportsAt (rawConst run run)
    [(.semantic, plainRej "TYPE-8" (cat 42 62) ["Run<u8>", "type argument"]),
     (.semantic, plainRej "TYPE-8" (cat 64 71) ["Run<u8>", "type argument"])]

-- A parameter and a body call surround two const roots in rawTokens.
-- The inner callback takes ordinal 2. Its sibling reverts to ordinal 1
-- and is reported with that callback before the nested one.
#guard
  let run := tyN "Run" [tyP "u8"]
  let raw := WTok.fnArg (here "helper") 1 :: run
  let nested := WTok.fnArg (here "outer") 2 :: (raw ++ run)
  let d := fnView "f" {
    params := [{ name := "x", ty := tyN "Tag" [raw] }]
    generics := [{ name := "n", kind := "const", ty := tyN "Tag" [nested] },
      { name := "m", kind := "const", ty := tyN "Tag" [raw] }] }
    [unitCallAt "take" [raw] 90] (cat 10 100)
  let d := { d with rawArgSites := [(0, cat 15 22), (1, cat 30 60), (2, cat 35 46),
    (3, cat 70 80), (4, cat 91 94)] }
  let p := constructed [.decl tag, .decl d]
  type8ReportsAt (NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d)
    ([cat 15 22, cat 30 60, cat 35 46, cat 70 80, cat 91 94].map runChild)

end ArgumentOrigins

-- A zero-member binding has no entry that could detect a wrong kind.
private def bindingShape (params : List Generic) (arg : TyW) (shape : List Staged) : Bool :=
  let i := ifaceView "I" [] (cat 2 9) params
  let b := bindingView "B" "I" [arg] [] (cat 10 24)
  let d := { b with argumentSites := [((0, 0), { argument := cat 16 20 })] }
  shapeReports (constructed [.decl i, .decl d]) d shape

#guard bindingShape [{ name := "T" }] [.const { left := .num 1 }]
  (wrongKinds "FN-3" 3 (cat 16 20) "I" ["type"] ["const"])
#guard bindingShape [{ name := "T" }] (tyP "u8") []
#guard bindingShape narrowHeader.generics (tyP "u8")
  (wrongKinds "FN-3" 3 (cat 16 20) "I" ["const"] ["type"])

-- One written name supplies two positions. Count and order both use
-- the expanded list, even when the consumer is itself a binding.
private def groupedBindingShape (reverseOrder : Bool) (shape : List Staged) : Bool :=
  let ps : List Generic := { name := "T" } :: narrowHeader.generics
  let i := ifaceView "I" [] (cat 2 9) ps
  let b := bindingView "B" "I" [tyP "u8", [.const { left := .num 1 }]] [] (cat 10 24)
  let j := ifaceView "J" [] (cat 25 32) (if reverseOrder then ps.reverse else ps)
  let c := bindingView "C" "J" [tyN "B"] [] (cat 33 47)
  shapeReports (constructed [.decl i, .decl b, .decl j, .decl c]) c shape

#guard groupedBindingShape false []
#guard groupedBindingShape true
  (wrongKinds "FN-3" 3 (cat 33 47) "J" ["const", "type"] ["type", "const"])

-- The chosen member is a function instantiation at the entry. Its
-- arguments are separate from the arguments of the interface.
private def entryShape (arg : TyW) (shape : List Staged) : Bool :=
  let i := ifaceView "I" [{ name := "run", site := cat 10 12, sig := {} }] (cat 2 9)
  let f := fnView "pick" { generics := [{ name := "T" }] } [] (cat 15 20)
  let b := bindingView "B" "I" []
    [{ member := "run", fn := here "pick", site := cat 32 48, targs := [arg] }] (cat 21 30)
  shapeReports (constructed [.decl i, .decl f, .decl b]) b shape

#guard entryShape [.const { left := .num 1 }]
  (wrongKinds "FN-2" 1 (cat 32 48) "pick" ["type"] ["const"])
#guard entryShape (tyP "u8") []

-- The declaration always supplies a valid type. Only the constructor's
-- inner application changes. The optional wrapper pushes it down a level.
private def innerShape (hdr : Sig) (good args : List TyW) (shape : List Staged)
    (deep : Bool := false) (ranges : List Staged := []) : Bool :=
  let outer : DeclView := {
    kind := .struct, name := "Outer", site := cat 2 9, header := { generics := [{ name := "T" }] } }
  let inner : DeclView := { kind := .struct, name := "Inner", site := cat 10 19, header := hdr }
  let wrap (xs : List TyW) := if deep then tyN "Outer" [tyN "Inner" xs] else tyN "Inner" xs
  let item := constItem "item" (tyN "Outer" [wrap good])
    [.construct (here "Outer") [wrap args] none []] (cat 20 90)
  let j := if deep then 2 else 1
  let d := { item with argumentSites := [((1, 0), { argument := cat 40 80 }),
    ((1, j), { argument := cat 54 70 }), ((1, j + 1), { argument := cat 60 63 })] }
  shapeReports (constructed [.decl outer, .decl inner, .decl d]) d shape ranges

private def innerMismatch (expected actual : List String) : List Staged :=
  wrongKinds "FN-2" 1 (cat 54 70) (DeclId.program bundleModule "Inner").text expected actual

#guard innerShape { generics := [{ name := "U" }] } [tyP "u8"] [[.const { left := .num 1 }]]
  (innerMismatch ["type"] ["const"])
#guard innerShape { generics := [{ name := "U" }] } [tyP "u8"] [tyP "u8"] []
#guard innerShape narrowHeader [[.const { left := .num 1 }]] []
  (innerMismatch ["const"] []) true
#guard innerShape { generics := { name := "U" } :: narrowHeader.generics }
  [tyP "u8", [.const { left := .num 1 }]] [[.const { left := .num 1 }], tyP "u8"]
  (innerMismatch ["type", "const"] ["const", "type"]) true
#guard innerShape narrowHeader [[.const { left := .num 255 }]] [[.const { left := .num 256 }]]
  [] true [(.semantic, condRej "CONST-1" 4 (cat 60 63) ["256", "256", "u8"])]
#guard innerShape narrowHeader [[.const { left := .num 255 }]] [[.const { left := .num 255 }]] [] true

-- A raw function inside the constructor still has its own FN-3 check.
private def rawInitializer (arg : TyW) (shape : List Staged) : Bool :=
  let f := fnView "pick" { generics := [{ name := "T" }] } [] (cat 2 9)
  let holder : DeclView := {
    kind := .struct, name := "Holder", site := cat 10 19,
    header := { generics := [{ name := "choose", kind := "fn", fnSig := some {} }] } }
  let actual (t : TyW) := WTok.fnArg (here "pick") 1 :: t
  let item := constItem "item" (tyN "Holder" [actual (tyP "u8")])
    [.construct (here "Holder") [actual arg] none []] (cat 20 90)
  let d := { item with
    rawArgSites := [(0, cat 29 42), (1, cat 55 67)]
    argumentSites := [((0, 1), { argument := cat 29 42 }), ((1, 1), { argument := cat 55 67 })] }
  shapeReports (constructed [.decl f, .decl holder, .decl d]) d shape

#guard rawInitializer [.const { left := .num 1 }]
  (wrongKinds "FN-3" 6 (cat 55 67) "pick" ["type"] ["const"])
#guard rawInitializer (tyP "u8") []

-- C writes one token for B. A's type has its own tokens, and both
-- occurrences in a larger type must read the same complete expansion.
private def bindingChain (arg : TyW) : NameScope :=
  let i := ifaceView "I" [] (cat 2 9) [{ name := "T" }]
  let a := bindingView "A" "I" [arg] [] (cat 10 28)
  let b := bindingView "B" "I" [tyN "A"] [] (cat 29 39)
  let c := bindingView "C" "I" [tyN "B"] [] (cat 40 50)
  let p := constructed [.decl i, .decl a, .decl b, .decl c]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile c

private def chainChecks (arg : TyW) (expected : Ty) : Bool :=
  let sc := bindingChain arg
  let (xs, errors) := expandArgs sc none sc.d.site [tyN "B"]
  errors.isEmpty && xs.map XArg.types == some [expected] && shapeReports sc.p sc.d []

#guard chainChecks (tyN "Option" [tyP "u8"]) (Ty.option Ty.u8)
#guard chainChecks (tyP "u8") Ty.u8

-- The two references share all three declarations. Each use contributes
-- its own argument, on the corresponding side of the constant.
#guard
  let sc := bindingChain (tyP "u8")
  let (answer, table) := FullArguments.run sc none sc.d.site [tyN "C", [.const { left := .num 7 }], tyN "C"]
  match answer with
  | .ok [.int 8 false, .constant (.lit 7), .int 8 false] =>
    table.known.length == 3 && table.done.length == 3
  | _ => false

-- A single const still has the wrong kind for the one type position.
#guard
  let sc := bindingChain [.const { left := .num 7 }]
  (FullArguments.read sc none sc.d.site [tyN "C"]).isNone

private def memberExpansion (names : List String) : Option (List Argument) :=
  let i := ifaceView "I" [i32Member "one" (cat 5 8), i32Member "two" (cat 9 12)] (cat 2 4) [{ name := "T" }]
  let a := fnView "a" {} [] (cat 13 15)
  let b := fnView "b" {} [] (cat 16 18)
  let group := bindingView "B" "I" [tyP "u8"]
    (names.map fun n => { member := n, fn := here (if n == "one" then "b" else "a"), site := cat 22 27 })
    (cat 19 30)
  let p := constructed [.decl group, .decl a, .decl b, .decl i]
  FullArguments.read (NameScope.of fixtureParams l3Fixture p bundleModule constructedFile a) none a.site [tyN "B"]

#guard match memberExpansion ["one", "two"] with
  | some [.int 8 false, .function x [], .function y []] =>
    x == .decl bundleModule "b" && y == .decl bundleModule "a"
  | _ => false
#guard [["two", "one"], ["one"], ["one", "one"]].all fun ns => (memberExpansion ns).isNone

-- Resolving B as a group does not resolve B::missing as a callable.
-- Exercise the member both as an entry and inside a function's arguments.
namespace ForwardedEntry

private def selected (name : String) (nested : Bool) : BindEntry :=
  let q : Path := ⟨.here, ["B", name]⟩
  if nested then { member := "run", fn := here "relay", targs := [[.fnArg q 0]], site := cat 50 62 }
  else { member := "run", fn := q, site := cat 50 62 }

private def receiver (e : BindEntry) : NameScope :=
  let i := ifaceView "I" [{ name := "run", sig := unitSigW, site := cat 5 8 }] (cat 2 10)
  let b := bindingView "B" "I" [] [{ member := "run", fn := here "leaf", site := cat 33 40 }] (cat 30 42)
  let c := bindingView "C" "I" [] [e] (cat 44 65)
  let relay := unitFnAt "relay" 20 [{ name := "g", kind := "fn", fnSig := some unitSigW }]
  let p := bundleProgram constructedFile
    { items := [.decl i, .decl (unitFnAt "leaf" 12), .decl relay, .decl b, .decl c] }
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile c

private def ready (sc : NameScope) : Bool :=
  let p := sc.p
  p.unitModules == [bundleModule] &&
    p.records.all (fun row => row.2.decls.all SourceRecord.shape) &&
    (type6Inventory sc.pr sc.l3 p sc.m).isEmpty &&
    (bindingCycleFaults sc.pr sc.l3 p sc.m).isEmpty &&
    (moduleDecls p sc.m).all fun (f, d) =>
      let src := NameScope.of sc.pr sc.l3 p sc.m f d
      d.initializerCalls.isEmpty &&
        d.bindsTo.all (fun (q, _) => match groupTarget src none d.site q with
          | some (.iface r i) => (scopeOf src r i).isSome
          | _ => false) &&
        d.entries.all (fun e => (lookup src (fnArgNameUse e.fn none e.site)).toOption.isSome) &&
        (rawTokens d).all (fun (pt, s, q, _, _, _) =>
          (lookup src (fnArgNameUse q pt s)).toOption.isSome) &&
        (d.name == "C" || (argumentFaults src).isEmpty)

#guard [false, true].all fun nested =>
  let e := selected "run" nested
  let sc := receiver e
  ready sc && (argumentFaults sc).isEmpty &&
    match FullArguments.read sc none e.site [entryItem e] with
    | some [.function r [.function x []]] =>
      nested && r == .decl bundleModule "relay" && x == .decl bundleModule "leaf"
    | some [.function r []] => !nested && r == .decl bundleModule "leaf"
    | _ => false

#guard [false, true].all fun nested =>
  let e := selected "missing" nested
  let sc := receiver e
  ready sc && (FullArguments.read sc none e.site [entryItem e]).isNone &&
    (argumentFaults sc).all fun (_, r) => r.rule == "FN-3" && r.site == e.site

private def reported (nested : Bool) : Bool :=
  let e := selected "missing" nested
  let sc := receiver e
  argumentFaults sc == [(.semantic, condRej "FN-3" 6 e.site ["B::missing", "no such member"])]

#guard reported false
#guard reported true

-- A nested selection has its own occurrence, distinct from the entry.
#guard
  let sc := receiver (selected "missing" true)
  let s := cat 54 61
  let d := { sc.d with rawArgSites := [(0, s)] }
  rawArgsOf { sc with d } d == [(.semantic, condRej "FN-3" 6 s ["B::missing", "no such member"])]

-- A binding cannot take a qualifier list. An interface needs a unique
-- introduction, even when the writer leaves the qualifier list empty.
#guard
  let s := cat 51 55
  let e := { selected "run" false with qualifier := [tyP "u8"], qualifierSite := some s }
  entryArgumentFaults (receiver e) e ==
    [(.semantic, condRej "FN-3" 3 s ["B<u8>", "a binding name takes no arguments"])]
#guard
  let e := { selected "run" false with fn := ⟨.here, ["I", "run"]⟩ }
  entryArgumentFaults (receiver e) e ==
    [(.semantic, condRej "FN-3" 3 e.site ["I", "the application names no introduction in scope"])]

-- A bare IDENT cannot carry a member qualifier in a source record.
private def ordinary (nested qualified : Bool) : BindEntry :=
  let qs := if qualified then [tyP "u8"] else []
  if nested then
    { member := "run", fn := here "relay", site := cat 50 62,
      targs := [.fnArg (here "leaf") 0 qs.length :: qs.flatten] }
  else { member := "run", fn := here "leaf", qualifier := qs, site := cat 50 62 }

#guard [false, true].all fun nested =>
  let e := ordinary nested false
  let sc := receiver e
  ready sc && (argumentFaults sc).isEmpty && (FullArguments.read sc none e.site [entryItem e]).isSome

#guard !SourceRecord.shape (receiver (ordinary false true)).d
#guard !SourceRecord.shape (receiver (ordinary true true)).d
private def importedLeaf : BindEntry :=
  { ordinary false false with fn := ⟨.ident "data", ["leaf"]⟩, targs := [tyP "u8"] }

#guard SourceRecord.shape (receiver importedLeaf).d
#guard !SourceRecord.shape (receiver { importedLeaf with qualifier := importedLeaf.targs }).d

-- Root zero is the reference parameter. Distinguish its two child sites.
private def runReference (args : List TyW) : NameScope :=
  let i := ifaceView "I" [] (cat 2 9) []
  let a := bindingView "A" "I" [] [] (cat 10 19)
  let f := fnView "f" { params := [{ name := "xs", kind := "&", ty := tyN "Run" args }] } [] (cat 20 49)
  let d := { f with argumentSites := [((0, 1), { argument := cat 34 36 }), ((0, 2), { argument := cat 38 40 })] }
  let p := bundleProgram constructedFile { items := [.decl i, .decl a, .decl d] }
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def runChecked (args : List TyW) : Bool :=
  let sc := runReference args
  let s := sc.d.site
  ready sc && (typeApplicationFault sc none s (here "Run") args).isNone &&
    (elabTy sc none s (tyN "Run" args)).toOption == some (.run true Ty.u8) &&
    match FullArguments.read sc none s args with
    | some [.int 8 false] => true
    | _ => false

private def readsElement (args : List TyW) : Bool :=
  let sc := runReference args
  let s := sc.d.site
  match FullArguments.read sc none s (referentItems sc none s (tyN "Run" args)) with
  | some [.int 8 false] => true
  | _ => false

#guard runChecked [tyP "u8"] && readsElement [tyP "u8"]
#guard runChecked [tyN "A", tyP "u8"]
#guard runChecked [tyP "u8", tyN "A"]
#guard readsElement [tyN "A", tyP "u8"]
#guard readsElement [tyP "u8", tyN "A"]

-- The output index is zero in both orders. Only the written token
-- advances past an empty binding.
private def elementAt (args : List TyW) (tok : Nat) (site : Site) : Prop :=
  let sc := runReference args
  let w := tyN "Run" args
  let o := bodyStart ⟨sc, none, sc.d.site, 0, 0⟩ w
  Picks sc none sc.d.site o.tok (referentItems sc none sc.d.site w) 0 tok (tyP "u8") 0 ∧
    (o.atToken tok).site = site

set_option maxRecDepth 4096 in
example : elementAt [tyN "A", tyP "u8"] 2 (cat 38 40) := by
  refine ⟨?_, rfl⟩
  let sc := runReference [tyN "A", tyP "u8"]
  let src := NameScope.of fixtureParams l3Fixture sc.p bundleModule constructedFile
    (bindingView "A" "I" [] [] (cat 10 19))
  let dst := NameScope.of fixtureParams l3Fixture sc.p bundleModule constructedFile
    (ifaceView "I" [] (cat 2 9))
  have empty : Expands sc none sc.d.site [tyN "A"] [] :=
    .binding sc none sc.d.site (here "A") (.decl bundleModule "A") src.d src (here "I") [] dst [] []
      rfl rfl rfl ⟨.decl bundleModule "I", dst.d, rfl, rfl⟩ (.nil ..) rfl rfl (.nil ..)
  exact Picks.later 1 (tyN "A") [tyP "u8"] [] 0 2 (tyP "u8") 0
    empty
    (.first 2 (tyP "u8") [] [.int 8 false] 0
      (FullArguments.reads.1 sc none sc.d.site [tyP "u8"] _ rfl) (by decide))

set_option maxRecDepth 4096 in
example : elementAt [tyP "u8", tyN "A"] 1 (cat 34 36) := by
  refine ⟨?_, rfl⟩
  let sc := runReference [tyP "u8", tyN "A"]
  exact Picks.first 1 (tyP "u8") [tyN "A"] [.int 8 false] 0
    (FullArguments.reads.1 sc none sc.d.site [tyP "u8"] _ rfl) (by decide)

#guard
  let sc := runReference []
  let short : TyW := [.name (here "Run") 2, .prim "u8"]
  let extra : TyW := [.name (here "Run") 1, .prim "u8", .prim "u64"]
  let read := fun w => FullArguments.read sc none sc.d.site (referentItems sc none sc.d.site w)
  (read short).isNone && (read extra).isNone &&
    referentItems sc none sc.d.site [.run, .prim "u8"] == [tyP "u8"] &&
    referentItems sc none sc.d.site (tyN "Option" [tyP "u8"]) == [tyN "Option" [tyP "u8"]]
#guard
  let args := [tyP "u8", tyP "u64"]
  let sc := runReference args
  let bad := (Stage.semantic, condRej "FN-2" 1 sc.d.site ["Run", "[type]", "[type, type]"])
  typeApplicationFault sc none sc.d.site (here "Run") args == some bad &&
    argumentFaults sc == [bad]

end ForwardedEntry

#guard
  let i := ifaceView "I" [] (cat 2 9) [{ name := "T" }]
  let a := bindingView "A" "I" [tyN "B"] [] (cat 10 19)
  let b := bindingView "B" "I" [tyN "A"] [] (cat 20 29)
  let c := bindingView "C" "I" [tyP "u8"] [] (cat 30 39)
  let p := constructed [.decl a, .decl b, .decl c, .decl i]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile a
  let (answer, table) := FullArguments.run sc none a.site [tyN "C", tyN "C"]
  match answer with
  | .ok [.int 8 false, .int 8 false] =>
    table.known.length == 1 && table.done.length == 1 &&
    (FullArguments.read sc none a.site [tyN "A"]).isNone &&
    (FullArguments.read sc none a.site [tyN "C" [tyP "u8"]]).isNone
  | _ => false

#guard
  let sc := bindingChain (tyN "Option" [tyP "u8"])
  let t := Ty.option Ty.u8
  (elabTy sc none sc.d.site (tyN "Result" [tyN "C", tyN "C"])).toOption ==
    some (Ty.prelude "Result" [t, t])

-- A supplies both positions. Its name accepts no arguments of its
-- own, even when dropping one would leave the receiving header matched.
private def bindingUseShape (inBinding : Bool) (args : List TyW) (shape : List Staged) : Bool :=
  let ps : List Generic := { name := "T" } :: narrowHeader.generics
  let i := ifaceView "I" [] (cat 2 9) ps
  let a := bindingView "A" "I" [tyP "u8", [.const { left := .num 1 }]] [] (cat 10 24)
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 25 32, header := { generics := ps } }
  let arg := tyN "A" args
  let use := if inBinding then bindingView "B" "I" [arg] [] (cat 33 62)
    else fnView "f" { params := [{ name := "x", ty := tyN "Tag" [arg] }] } [] (cat 33 62)
  let d := { use with argumentSites := [((0, 1), { argument := cat 48 52 })] }
  shapeReports (constructed [.decl i, .decl a, .decl tag, .decl d]) d shape

private def appliedBinding : List Staged :=
  [(.semantic, condRej "FN-3" 3 (cat 48 52) ["A", "a binding name takes no arguments"])]

#guard bindingUseShape true [[.const { left := .num 2 }]] appliedBinding
#guard bindingUseShape true [] []
#guard bindingUseShape false [tyP "u8"] appliedBinding
#guard bindingUseShape false [] []

-- A semantic error in the application cannot hide an earlier-stage
-- resolution error at the entry. Each missing function is reported once.
private def unresolvedEntry (arg : TyW) (shape : List Staged) : Bool :=
  let i := ifaceView "I" [{ name := "run", site := cat 10 12, sig := {} }]
    (cat 2 9) [{ name := "T" }]
  let b := bindingView "B" "I" [arg]
    [{ member := "run", fn := here "missing", site := cat 32 48 }] (cat 15 30)
  let miss := condRej "FN-3" 1 (cat 32 48) ["missing", "function argument", "function", "function parameter"]
  shapeReports (constructed [.decl i, .decl b]) b ((.resolution, miss) :: shape)

#guard unresolvedEntry [.const { left := .num 1 }]
  (wrongKinds "FN-3" 3 (cat 15 30) "I" ["type"] ["const"])
#guard unresolvedEntry (tyP "u8") []

-- The header fixes the number of positions a binding can contribute.
-- Only B has a complete list that disagrees with its own header.
private def repeatedBindings : NameScope :=
  let i := ifaceView "I" [] (cat 2 9) [{ name := "T" }]
  let a := bindingView "A" "I" [tyP "u8"] [] (cat 10 19)
  let twice (name prev : String) (s : Site) :=
    bindingView name "I" [tyN prev, tyN prev] [] s
  let b := twice "B" "A" (cat 20 29)
  let c := twice "C" "B" (cat 30 39)
  let d := twice "D" "C" (cat 40 49)
  let p := constructed [.decl i, .decl a, .decl b, .decl c, .decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile b

#guard
  let sc := repeatedBindings
  shapeReports sc.p sc.d (wrongKinds "FN-3" 3 (cat 20 29) "I" ["type"] ["type", "type"])
#guard
  let sc := repeatedBindings
  (FullArguments.read sc none sc.d.site [tyN "D"]).isNone
#guard
  let sc := repeatedBindings
  ["B", "C", "D"].all fun n =>
    (elabTy sc none sc.d.site (tyN "Option" [tyN n])).toOption.isNone
-- No use copies a list that disagrees with its header: on the model
-- before the repair, B, C and D gave 2, 4 and 8 positions.
#guard
  let sc := repeatedBindings
  ["B", "C", "D"].all (fun n => (expandArgs sc none sc.d.site [tyN n]).1.isNone) &&
    ((expandArgs sc none sc.d.site [tyN "A"]).1.map List.length) == some 1
#guard
  let sc := repeatedBindings
  (elabTy sc none sc.d.site (tyN "Option" [tyN "A"])).toOption == some (Ty.option Ty.u8)
#guard
  let i := ifaceView "I" [] (cat 2 9) [{ name := "T" }]
  let j := ifaceView "J" [] (cat 10 19) [{ name := "T" }, { name := "U" }]
  let a := bindingView "A" "I" [tyP "u8"] [] (cat 20 29)
  let b := bindingView "B" "J" [tyN "A", tyN "A"] [] (cat 30 39)
  let p := constructed [.decl i, .decl j, .decl a, .decl b]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile b
  shapeReports p b [] && (elabTy sc none b.site (tyN "Result" [tyN "B"])).toOption ==
    some (Ty.prelude "Result" [Ty.u8, Ty.u8])

-- DIAG-4: an unfinished child supplies no evidence of a missing
-- argument at the parent. The use of A has the same site in all three.
private def nestedUse (build : TyW → DeclView) (args : List TyW) (shape : List Staged) : Bool :=
  let hdr : Sig := { generics := [{ name := "T" }] }
  let i := ifaceView "I" [] (cat 2 9) hdr.generics
  let a := bindingView "A" "I" [tyP "u8"] [] (cat 10 19)
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 20 25, header := hdr }
  let outer := { tag with name := "Outer", site := cat 26 30 }
  let f := fnView "f" hdr [] (cat 31 36)
  let item := build (tyN "Tag" [tyN "A" args])
  let root := if item.constTy.isEmpty then 0 else 1
  let d := { item with argumentSites := [((root, 2), { argument := cat 48 52 })] }
  shapeReports (constructed [.decl i, .decl a, .decl tag, .decl outer, .decl f, .decl d]) d shape

private def takingCall (arg : TyW) : DeclView :=
  fnView "caller" {} [stmt (.call (callW (here "f") (cat 41 56) [] [arg])) (cat 40 57)] (cat 37 39)

private def takingBinding (arg : TyW) : DeclView :=
  bindingView "B" "I" [arg] [] (cat 37 57)

private def takingConstructor (arg : TyW) : DeclView :=
  constItem "item" (tyN "Outer" [tyN "Tag" [tyP "u8"]])
    [.construct (here "Outer") [arg] none []] (cat 37 57)

#guard nestedUse takingCall [[.const { left := .num 2 }]] appliedBinding
#guard nestedUse takingCall [] []
#guard nestedUse takingBinding [[.const { left := .num 2 }]] appliedBinding
#guard nestedUse takingBinding [] []
#guard nestedUse takingConstructor [[.const { left := .num 2 }]] appliedBinding
#guard nestedUse takingConstructor [] []

-- The same holds below a raw function argument: `fn f::<Tag<A<2>>>`
-- owes no FN-3 condition 6 for the argument f then seems to lack.
private def rawUse (args : List TyW) (shape : List Staged) : Bool :=
  let hdr : Sig := { generics := [{ name := "T" }] }
  let i := ifaceView "I" [] (cat 2 9) hdr.generics
  let a := bindingView "A" "I" [tyP "u8"] [] (cat 10 19)
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 20 25, header := hdr }
  let h := fnView "h" { generics := [{ name := "p", kind := "fn", fnSig := some {} }] } [] (cat 26 30)
  let f := fnView "f" hdr [] (cat 31 36)
  let arg : TyW := .fnArg (here "f") 1 :: tyN "Tag" [tyN "A" args]
  let call := callW (here "h") (cat 41 56) [] [arg]
  let caller := fnView "caller" {} [stmt (.call call) (cat 40 57)] (cat 37 39)
  let d := { caller with argumentSites := [((0, 3), { argument := cat 48 52 })] }
  shapeReports (constructed [.decl i, .decl a, .decl tag, .decl h, .decl f, .decl d]) d shape

#guard rawUse [[.const { left := .num 2 }]] appliedBinding
#guard rawUse [] []

-- The search gives the shortest path from a successor back to the start,
-- the successor first, and none for a start that reaches a cycle without
-- lying on it; a repeated dependency is one successor.
#guard
  let deps (n : String) :=
    if n == "D" then ["C", "C", "E"] else if n == "C" then ["B", "B"] else if n == "B" then ["D"]
    else if n == "E" then ["D"] else if n == "F" then ["B"] else []
  let cycle (s : String) := bindingCycle deps s 6 ((deps s).eraseDups.map ([·])) (deps s).eraseDups
  cycle "D" == some ["E", "D"] && cycle "B" == some ["D", "C", "B"] && cycle "F" == none

-- A complete empty group still lets the parent judge its arity.
#guard
  let i := ifaceView "I" [] (cat 2 9) []
  let j := ifaceView "J" [] (cat 10 19) [{ name := "T" }]
  let a := bindingView "A" "I" [] [] (cat 20 29)
  let b := bindingView "B" "J" [tyN "A"] [] (cat 30 39)
  shapeReports (constructed [.decl i, .decl j, .decl a, .decl b]) b
    (wrongKinds "FN-3" 3 (cat 30 39) "J" ["type"] [])

-- Neither dropping a function position nor omitting a required member
-- can make a partial binding available to the enclosing type.
private def unpublished (members : List MemberView) (extra : List TyW) (shape : List Staged) : Bool :=
  let i := ifaceView "I" members (cat 2 9) [{ name := "T" }]
  let f := fnView "pick" {} [] (cat 13 19)
  let b := bindingView "B" "I" (tyP "u8" :: extra) [] (cat 20 29)
  let p := constructed [.decl i, .decl f, .decl b]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile b
  shapeReports p b shape && (elabTy sc none b.site (tyN "Option" [tyN "B"])).toOption.isNone

#guard unpublished [] [[.fnArg (here "pick") 0]]
  (wrongKinds "FN-3" 3 (cat 20 29) "I" ["type"] ["type", "fn"])
#guard unpublished [{ name := "run", site := cat 10 12, sig := {} }] []
  [(.semantic, condRej "FN-3" 5 (cat 20 29) ["run"])]

private def bindingTypeField (ty : TyW) : DeclView := {
  kind := .struct, name := "S", site := cat 34 64,
  fields := [{ name := "value", ty, site := cat 45 62 }] }

private def bindingTypeFixture (arg : TyW) (consumer : Option DeclView) : Program :=
  let i := ifaceView "I" [] (cat 2 9) [{ name := "T" }]
  let b := { bindingView "B" "I" [arg] [] (cat 10 32) with
    argumentSites := [((0, 0), { argument := cat 22 32 }), ((0, 1), { argument := cat 24 31 })] }
  constructed ([.decl i, .decl b] ++ consumer.toList.map ItemView.decl)

private def bindingReports (p : Program) : List (Stage × String × Site) :=
  (moduleStaged fixtureParams l3Fixture p bundleModule).map fun (stage, r) => (stage, r.rule, r.site)

-- The two names in `binding B : I<Missing, Missing> {}` have distinct
-- written sites. A field using `Option<B>` contributes no report for either.
#eval show IO Unit from do
  let i := ifaceView "I" [] (cat 2 22) [{ name := "L" }, { name := "R" }]
  let b := { bindingView "B" "I" [tyN "Missing", tyN "Missing"] [] (cat 23 57) with
    argumentSites := [((0, 0), { argument := cat 35 54 }),
      ((0, 1), { argument := cat 37 44 }), ((0, 2), { argument := cat 46 53 })] }
  let s : DeclView := {
    kind := .struct, name := "S", site := cat 58 88,
    fields := [{ name := "value", ty := tyN "Option" [tyN "B"], site := cat 69 86 }] }
  let reports := bindingReports (constructed [.decl i, .decl b, .decl s])
  let expected := [(Stage.resolution, "TYPE-5", cat 37 44), (.resolution, "TYPE-5", cat 46 53)]
  unless reports == expected do
    throw (IO.userError s!"Expected {reprStr expected}\nGot {reprStr reports}")

-- TYPE-5 condition 1 locates the missing type at its written occurrence.
-- Under DIAG-4, `struct S { value: Option<B>; }` adds no rejection for
-- the missing type in `binding B : I<Missing> {}`.
private def missingBindingType (consumer : Option DeclView) : Bool :=
  bindingReports (bindingTypeFixture (tyN "Missing") consumer) ==
    [(.resolution, "TYPE-5", cat 24 31)]

#guard missingBindingType none
#guard missingBindingType (some (bindingTypeField (tyN "Option" [tyN "B"])))

-- A complete binding supplies its type, and checking the field still
-- reports a missing type written there.
#guard
  let ty := tyN "Option" [tyN "B"]
  let s := bindingTypeField ty
  let p := bindingTypeFixture (tyP "u8") (some s)
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile s
  (elabTy sc none s.site ty).toOption == some (Ty.option Ty.u8)

#guard
  let s := bindingTypeField (tyN "Missing")
  let p := bindingTypeFixture (tyP "u8") (some s)
  (bindingReports p).contains (.resolution, "TYPE-5", cat 45 62)

private def bindingRawArgumentReports (callee : String) (arg : TyW) : List (Stage × String × Site) :=
  let pick := fnView "pick" { generics := [{ name := "T" }] } [] (cat 13 20)
  let i := ifaceView "I" [] (cat 2 12) [{ name := "T" }]
  let holder : DeclView := {
    kind := .struct, name := "Holder", site := cat 21 29,
    header := { generics := [{ name := "choose", kind := "fn", fnSig := some {} }] } }
  let actual : TyW := .fnArg (here callee) 1 :: arg
  let b := { bindingView "B" "I" [tyN "Holder" [actual]] [] (cat 31 64) with
    rawArgSites := [(0, cat 42 59)]
    argumentSites := [((0, 3), { argument := cat 51 58 })] }
  bindingReports (constructed [.decl i, .decl pick, .decl holder, .decl b])

-- `I<Holder<fn pick::<Missing>>>` reports the type at its written occurrence.
#guard bindingRawArgumentReports "pick" (tyN "Missing") == [(.resolution, "TYPE-5", cat 51 58)]
#guard bindingRawArgumentReports "absent" (tyP "u8") == [(.resolution, "FN-3", cat 42 59)]
#guard bindingRawArgumentReports "pick" [.const { left := .num 1 }] == [(.semantic, "FN-3", cat 42 59)]

private def entryUse (callee : String) (targs : List TyW) (sites : List (Nat × ArgumentSites)) :
    Program × DeclView :=
  let hdr : Sig := { generics := [{ name := "T" }] }
  let i := ifaceView "I" [{ name := "run", site := cat 3 5, sig := {} }] (cat 2 9)
  let j := ifaceView "J" [] (cat 10 14) hdr.generics
  let a := bindingView "A" "J" [tyP "u8"] [] (cat 15 19)
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 20 25, header := hdr }
  let f := fnView "pick" hdr [] (cat 26 30)
  let b := bindingView "B" "I" []
    [{ member := "run", fn := here callee, site := cat 40 72, targs }] (cat 31 74)
  let d := { b with argumentSites := sites.map fun (j, s) => ((1, j), s) }
  (constructed [.decl i, .decl j, .decl a, .decl tag, .decl f, .decl d], d)

-- DIAG-4 at a binding entry: `run = pick::<Tag<A<2>>>` owes A's FN-3
-- condition 3 alone, and no FN-2 for the argument pick then seems to lack.
private def entryGroupUse (args : List TyW) (shape : List Staged) : Bool :=
  let (p, d) := entryUse "pick" [tyN "Tag" [tyN "A" args]] [(2, { argument := cat 48 52 })]
  shapeReports p d shape

#guard entryGroupUse [[.const { left := .num 2 }]] appliedBinding
#guard entryGroupUse [] []

private def entryReports (callee : String) (targs : List TyW) : List (Stage × String × Site) :=
  let (p, _) := entryUse callee targs [(1, { argument := cat 52 59 }), (2, { argument := cat 61 68 })]
  bindingReports p

-- The binding has no consumer. The report belongs at the type name, and
-- two separate uses of the same spelling each keep their own report.
#guard entryReports "pick" [tyN "Missing"] == [(.resolution, "TYPE-5", cat 52 59)]
#guard entryReports "pick" [tyP "u8"] == []
#guard entryReports "absent" [tyP "u8"] == [(.resolution, "FN-3", cat 40 72)]
#guard entryReports "absent" [tyN "Missing"] ==
  [(.resolution, "TYPE-5", cat 52 59), (.resolution, "FN-3", cat 40 72)]
#guard entryReports "pick" [tyN "Missing", tyN "Missing"] ==
  [(.resolution, "TYPE-5", cat 52 59), (.resolution, "TYPE-5", cat 61 68)]

-- The same use under a construction statement, `Outer<Tag<A<2>>>()`, and
-- in every stage: the program differs from the one with a bare A by A's
-- own report alone, also among the rules shapeReports leaves out.
private def useOfA (build : TyW → DeclView) (args : List TyW) : Program × DeclView :=
  let hdr : Sig := { generics := [{ name := "T" }] }
  let i := ifaceView "I" [] (cat 2 9) hdr.generics
  let a := bindingView "A" "I" [tyP "u8"] [] (cat 10 19)
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 20 25, header := hdr }
  let outer := { tag with name := "Outer", site := cat 26 30 }
  let f := fnView "f" hdr [] (cat 31 36)
  let d := { build (tyN "Tag" [tyN "A" args]) with argumentSites := [((0, 2), { argument := cat 48 52 })] }
  (constructed [.decl i, .decl a, .decl tag, .decl outer, .decl f, .decl d], d)

private def callingF (arg : TyW) : DeclView :=
  fnView "caller" {} [stmt (.call (callW (here "f") (cat 41 56) [] [arg])) (cat 40 57)] (cat 37 39)

private def constructingOuter (arg : TyW) : DeclView :=
  fnView "caller" {} [stmt (.letE "w" (.call { callW (here "Outer") (cat 41 56) with bare := [arg] }))
    (cat 40 57)] (cat 37 39)

private def addedReports (build : TyW → DeclView) : List Staged :=
  let staged (args : List TyW) := moduleStaged fixtureParams l3Fixture (useOfA build args).1 bundleModule
  let good := staged []
  let bad := staged [[.const { left := .num 2 }]]
  if good.all bad.contains then bad.filter (!good.contains ·) else bad

#guard
  let (p, d) := useOfA constructingOuter [[.const { left := .num 2 }]]
  shapeReports p d appliedBinding
#guard
  let (p, d) := useOfA constructingOuter []
  shapeReports p d []
#guard addedReports callingF == appliedBinding
#guard addedReports constructingOuter == appliedBinding

-- Two raw arguments deep, `h::<fn k::<fn f::<Tag<A<2>>>>>`: neither raw
-- argument owes FN-3 condition 6 for A's unfinished list.
private def rawNested (args : List TyW) (shape : List Staged) : Bool :=
  let hdr : Sig := { generics := [{ name := "T" }] }
  let takesFn : Sig := { generics := [{ name := "p", kind := "fn", fnSig := some {} }] }
  let i := ifaceView "I" [] (cat 2 9) hdr.generics
  let a := bindingView "A" "I" [tyP "u8"] [] (cat 10 19)
  let tag : DeclView := { kind := .struct, name := "Tag", site := cat 20 25, header := hdr }
  let h := fnView "h" takesFn [] (cat 26 28)
  let k := fnView "k" takesFn [] (cat 29 30)
  let f := fnView "f" hdr [] (cat 31 36)
  let arg : TyW := .fnArg (here "k") 1 :: .fnArg (here "f") 1 :: tyN "Tag" [tyN "A" args]
  let caller := fnView "caller" {} [stmt (.call (callW (here "h") (cat 41 56) [] [arg])) (cat 40 57)] (cat 37 39)
  let d := { caller with argumentSites := [((0, 4), { argument := cat 48 52 })] }
  shapeReports (constructed [.decl i, .decl a, .decl tag, .decl h, .decl k, .decl f, .decl d]) d shape

#guard rawNested [[.const { left := .num 2 }]] appliedBinding
#guard rawNested [] []

-- A cycle is reported by condition 7 at each binding on it, payload the
-- cycle from the binding's successor back to the binding (FN-3 condition 7,
-- `BindingChecks`). C reads the cycle without lying on it: its list is
-- unfinished, so C owes nothing, and neither A nor B owes condition 3 for the
-- other's missing list.
#guard
  let i := ifaceView "I" [] (cat 2 9) [{ name := "T" }]
  let a := bindingView "A" "I" [tyN "B"] [] (cat 10 19)
  let b := bindingView "B" "I" [tyN "A"] [] (cat 20 29)
  let c := bindingView "C" "I" [tyN "A"] [] (cat 30 39)
  let p := constructed [.decl i, .decl a, .decl b, .decl c]
  let reports := (moduleStaged fixtureParams l3Fixture p bundleModule).filter fun x =>
    ["FN-2", "FN-3", "TYPE-5", "CONST-1"].contains x.2.rule
  [a, b, c].all (fun d => argumentFaults (NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d) == []) &&
    reports == [(.semantic, condRej "FN-3" 7 (cat 10 19) ["B", "A"]), (.semantic, condRej "FN-3" 7 (cat 20 29) ["A", "B"])]

-- A binding with entries supplies a function position, which no
-- interface header holds: C owes condition 3 and publishes nothing.
#guard
  let i := ifaceView "I" [] (cat 2 9) [{ name := "T" }]
  let k := ifaceView "K" [{ name := "run", site := cat 12 14, sig := {} }] (cat 10 19) [{ name := "T" }]
  let g := fnView "pick" {} [] (cat 20 29)
  let a := bindingView "A" "K" [tyP "u8"] [{ member := "run", fn := here "pick", site := cat 32 40 }] (cat 30 41)
  let c := bindingView "C" "I" [tyN "A"] [] (cat 42 50)
  let p := constructed [.decl i, .decl k, .decl g, .decl a, .decl c]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile c
  shapeReports p c (wrongKinds "FN-3" 3 (cat 42 50) "I" ["type"] ["type", "fn"]) &&
    (elabTy sc none c.site (tyN "Option" [tyN "C"])).toOption.isNone

-- A function parameter written with arguments, `g::<fn p::<u8>>`, gives the
-- call no list, and condition 9 rejects the written arguments at the argument.
private def formalWithArgs (extra : List TyW) (shape : List Staged) : Bool :=
  let takesFn : Sig := { generics := [{ name := "p", kind := "fn", fnSig := some {} }] }
  let g := fnView "g" takesFn [] (cat 2 9)
  let arg : TyW := .fnArg (here "p") extra.length :: extra.flatten
  let caller := fnView "caller" takesFn [stmt (.call (callW (here "g") (cat 41 56) [] [arg])) (cat 40 57)] (cat 37 39)
  let d := { caller with rawArgSites := [(0, cat 45 50)] }
  shapeReports (constructed [.decl g, .decl d]) d shape

#guard formalWithArgs [tyP "u8"] [(.semantic, condRej "FN-3" 9 (cat 45 50) ["p", "u8"])]
#guard formalWithArgs [] []

-- An empty group is a complete list of no positions beside a sibling.
#guard
  let i := ifaceView "I" [] (cat 2 9) []
  let a := bindingView "A" "I" [] [] (cat 10 19)
  let f := fnView "f" { params := [{ name := "x", ty := tyN "Option" [tyN "A", tyP "u8"] }] } [] (cat 20 39)
  let p := constructed [.decl i, .decl a, .decl f]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile f
  shapeReports p f [] && (elabTy sc none f.site (tyN "Option" [tyN "A", tyP "u8"])).toOption == some (Ty.option Ty.u8)

namespace GroupArgument

-- The B in Option<B, u8> has two successful lookups in this scope.
-- FN-3 reads the binding first, even before assuming a clean inventory.
private def iface := ifaceView "I" [] (cat 2 9)
private def binding := bindingView "B" "I" [] [] (cat 10 19)
private def caller := fnView "f"
  { generics := [{ name := "B" }], params := [{ name := "x", ty := tyN "Option" [tyN "B", tyP "u8"] }] }
  [] (cat 20 39)
private def sameModule := bundleProgram constructedFile { items := [.decl iface, .decl binding, .decl caller] }
private def scope (d : DeclView) :=
  NameScope.of fixtureParams l3Fixture sameModule bundleModule constructedFile d

set_option maxRecDepth 4096 in
example :
    groupTarget (scope caller) none caller.site (here "B") = some (.binding (.decl bundleModule "B") binding) ∧
    elabTy (scope caller) none caller.site (tyN "B") = .ok (.param 0) :=
  ⟨rfl, rfl⟩

-- The binding still contributes its complete list, here empty.
set_option maxRecDepth 4096 in
private theorem emptyBinding : Expands (scope caller) none caller.site [tyN "B"] [] :=
  .binding _ _ _ (here "B") (.decl bundleModule "B") binding (scope binding)
    (here "I") [] (scope iface) [] [] rfl rfl rfl
    ⟨.decl bundleModule "I", iface, rfl, rfl⟩ (.nil _ _ _) rfl rfl (.nil _ _ _)

-- The empty expansion advances only the token. Output zero is the
-- following item, even if another binding shares its parent site.
set_option maxRecDepth 4096 in
example : Picks (scope caller) none caller.site 1 [tyN "B", tyP "u8"] 0 2 (tyP "u8") 0 := by
  have one : Expands (scope caller) none caller.site [tyP "u8"] [.int 8 false] :=
    .atom _ _ _ _ (.int 8 false) _ (by intro _ _ _ h; cases h) rfl (by intro _ _ _ h; cases h) rfl
  exact .later 1 _ _ [] 0 _ _ _ emptyBinding (.first _ _ _ _ _ one (by decide))

#guard match FullArguments.read (scope caller) none caller.site [tyN "B", tyP "u8"] with
  | some [.int 8 false] => (FullArguments.read (scope caller) none caller.site [tyN "B"]).isSome
  | _ => false

end GroupArgument

-- A binding of an interface another module publishes still publishes its
-- list: the interface's own record gives the scope bindingShapes requires.
private def importedB : DeclView :=
  { bindingView "B" "I" [] [] ⟨rootMain, 10, 30⟩ with bindsTo := some (⟨.ident "data", ["I"]⟩, [tyP "u8"]) }

private def importedInterface : Program :=
  moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface] (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [.decl { ifaceView "I" [] ⟨dataIface, 0, 9⟩ [{ name := "T" }] with isPublic := true }] }),
     (rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++
        [pathAlias "data" false ["data"] rootMain 2 3, .decl importedB,
         .decl (mainView [exitWith "0" ⟨rootMain, 80, 110⟩] ⟨rootMain, 33, 35⟩)] }),
     (rootIface, rootInterface rootIface)]

#guard
  let sc := NameScope.of fixtureParams l3Fixture importedInterface rootMod rootMain importedB
  (expandArgs sc none importedB.site [tyN "B"]).1.map XArg.types == some [Ty.u8] &&
    runProbe importedInterface == .accept

-- Only the record declaring B has the alias for its interface.
#guard
  let file : FileId := ([], "use.wf")
  let caller := fnDef "use" file 0 8 []
  let p := { importedInterface with
    host := { importedInterface.host with files := file :: importedInterface.host.files }
    records := (file, { items := [.decl caller] }) :: importedInterface.records }
  let sc := NameScope.of fixtureParams l3Fixture p rootMod file caller
  match FullArguments.read sc none caller.site [tyN "B"] with
  | some [.int 8 false] => (groupTarget sc none caller.site ⟨.ident "data", ["I"]⟩).isNone
  | _ => false

-- OP-13 fixes the boundaries at construction. This reader would move
-- one on replacement and lose both segments on a take if it saw slots.
private def movingLengths (v : Owned) : Option (List Nat) :=
  if (v.at? [Layout.slots]).isNone then some [1, 1] else
  match v.at? [Layout.slots, 0] with
  | some (.int _ _ 0) => some [1, 1]
  | some _ => some [0, 0, 2]
  | none => none

private def segmentEdit (w : Option Owned) : Bool :=
  let zero := Owned.int 64 false 0
  let two := Owned.int 64 false 2
  let slots := Owned.agg false 0 (.full zero (.full zero .nil))
  let v := Owned.agg false 0 (.full two (.full two (.full zero (.full slots .nil))))
  match v.setAt [Layout.slots, 0] w with
  | none => false
  | some v' =>
    let inv := Inventory.of []
    let tc := actualCells inv movingLengths
    let t := Ty.prelude "Segments" [Ty.u64]
    [tc, rowCells inv (pageFor inv) movingLengths tc].all fun table =>
      table.segmented t && [v, v'].all fun run =>
        (List.range 3).map (table.segmentExtent t run) == [some (0, 1), some (1, 2), none]

#guard segmentEdit (some (.int 64 false 1))
#guard segmentEdit none

/-! ## A source bundle has no entry list to replace

MOD-9's entry list is a graph record's; a source bundle has none, its entry
being its `main` [PROG-3]. Replacing a program's own entries
(`withEntries`) therefore leaves a bundle's bound unit as it is. When the
standard library lies at the empty directory, the bundle has a distinct
synthetic root. -/

/-- `stdRowsBundle`'s program, its standard library at the empty
directory. -/
def rootStdBundle : Program :=
  let rows : List (List String × List (List String)) := [(["a"], []), (["b"], [["a"]])]
  { host := { dirs := [] :: rows.map (·.1), files := ([], "modules.wfg") :: rows.map fun r => (r.1, "module.wfm") },
    stdRoot := [],
    graphs := [([], { rows := rows.map fun r =>
      { path := ⟨.pkg, r.1⟩, deps := r.2.map (fun d => (Path.mk .pkg d, (default : Site))), site := default } })],
    records := (stdRowsBundle rows).records,
    main := .bundle [stdBundleFile] }

#guard unitModulesOf (boundUnit rootStdBundle) == [⟨["<bundle>"], []⟩, ⟨[], ["a"]⟩, ⟨[], ["b"]⟩]
-- An entry list that MOD-9 would refuse in a graph changes nothing.
#guard unitModulesOf (boundUnit (withEntries rootStdBundle [entryOf "main" ["nowhere", "main"] false])) ==
  unitModulesOf (boundUnit rootStdBundle)

end Kernel.Modules.Fixtures
