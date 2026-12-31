module

public import Whitefoot.TypeProof.InstanceChecks
public import Whitefoot.TypeProof.PartsWalk
public import Whitefoot.TypeProof.ConstSources
public import Whitefoot.TypeProof.Roots

/-! # CONST-1 at the instances of an entry

An unavailable input affects only expressions which mention its position.
Failures use the full incoming list. The positive evaluation result uses
the literal arguments supplied along a successful entry.
-/

@[expose] public section


namespace Kernel
namespace L3
open Modules (Params DeclRef Generic Site ConstW CTerm Rejection)

/-! ## Interface introductions -/

theorem constants_forwards (sc : NameScope) (gi : Nat) (g : Generic) (kind : g.kind = "interface") :
    constants (forwards sc gi g) =
      (constBinders [g]).map fun b => CArg.param (constParamIndex sc.d b) := by
  unfold forwards constants
  rw [List.filterMap_append]
  have members : constants ((Modules.indexed (fnBinders sc)).filterMap fun (j, n) =>
      if n.startsWith s!"#{gi}." then some (Argument.fnParam j) else none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    obtain ⟨⟨j, n⟩, _, eq⟩ := List.mem_filterMap.mp hx
    dsimp only at eq
    split at eq <;> cases eq
    rfl
  unfold constants at members
  rw [members, List.append_nil]
  simp only [constBinders, kind, beq_self_eq_true, ↓reduceIte, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  induction g.binders with
  | nil => rfl
  | cons b bs ih =>
    cases test : Modules.isTypeId b <;> simp [test, ih]

theorem constQuestions_mem (sc : NameScope) (ρ : List CArg) (bad : Rejection) :
    bad ∈ constQuestions sc ρ ↔
      ∃ src σ, ConstContext sc ρ src σ ∧ bad ∈ localConstQuestions src σ := by
  rw [constQuestions, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (own | ⟨g, hg, report⟩)
    · exact ⟨sc, ρ, .inl ⟨rfl, rfl⟩, own⟩
    obtain ⟨gi, index⟩ := List.mem_iff_getElem?.mp hg
    by_cases kind : g.kind = "interface"
    · cases h : groupScope sc g with
      | none => simp [kind, h] at report
      | some pair =>
        obtain ⟨r, src⟩ := pair
        refine ⟨src, _, .inr ⟨gi, g, r, index, kind, h, rfl⟩, ?_⟩
        simpa [kind, h, constants_forwards sc gi g kind, Function.comp_def] using report
    · simp [kind] at report
  · rintro ⟨src, σ, ⟨rfl, rfl⟩ | ⟨gi, g, r, index, kind, h, rfl⟩, report⟩
    · exact .inl report
    · refine .inr ⟨g, List.mem_of_getElem? index, ?_⟩
      simpa [kind, h, constants_forwards sc gi g kind, Function.comp_def] using report

/-! ## Symbolic expressions and diagnostic locations -/

private theorem term_symbolic {sc : NameScope} {pt : Point} {s : Site} {t : CTerm} {a : CArg}
    (h : elabCTerm sc pt s t = .ok a) : ctermSymbolic sc pt s t = !a.closed := by
  cases t with
  | num n => cases h; rfl
  | name n =>
    rw [elabCTerm] at h
    rw [ctermSymbolic]
    cases e : lookup sc (constNameUse n pt s) with
    | error miss => rw [e] at h; cases h
    | ok x =>
      rw [e] at h
      cases x with
      | «local» => cases h; rfl
      | target dst cls =>
        cases dst with
        | decl r d =>
          cases h
          cases namedConstInt sc r d with
          | none => rfl
          | some v => dsimp only; split <;> rfl
        | _ => cases h; rfl

/-- An elaborated argument is symbolic exactly when a written term is. -/
theorem elabConst_symbolic {sc : NameScope} {pt : Point} {s : Site} {c : ConstW} {a : CArg}
    (h : elabConst sc pt s c = .ok a) :
    (c.left :: (c.op.map (·.2.2)).toList).any (ctermSymbolic sc pt s) = true ↔ a.closed = false := by
  unfold elabConst at h
  cases left : elabCTerm sc pt s c.left with
  | error => rw [left] at h; cases h
  | ok x =>
    cases op : c.op with
    | none =>
      rw [left, op] at h
      cases h
      simp [term_symbolic left]
    | some pair =>
      obtain ⟨o, mode, t⟩ := pair
      cases right : elabCTerm sc pt s t with
      | error => simp only [left, op, right] at h; cases h
      | ok y =>
        simp only [left, op, right] at h
        cases h
        cases hx : x.closed <;> cases hy : y.closed <;>
          simp [term_symbolic left, term_symbolic right, CArg.closed, hx, hy]

/-- An expression holding a parameter has no input in the empty vector. -/
theorem inputsReady_nil {a : CArg} (h : a.closed = false) : a.inputsReady [] = false := by
  induction a with
  | lit | named => simp [CArg.closed] at h
  | param => simp [CArg.inputsReady]
  | op o x y ihx ihy =>
    cases hx : x.closed
    · simp [CArg.inputsReady, ihx hx]
    · cases hy : y.closed
      · simp [CArg.inputsReady, ihy hy]
      · simp [CArg.closed, hx, hy] at h

/-- A declaration with no generic parameters asks no const question at
the empty vector: a symbolic slot names a parameter, which that vector
does not supply. -/
theorem constQuestions_nil (sc : NameScope) (h : sc.d.header.generics = []) :
    constQuestions sc [] = [] := by
  simp only [constQuestions, h, List.flatMap_nil, List.append_nil, localConstQuestions]
  apply List.filterMap_eq_nil_iff.mpr
  intro slot _
  split
  next sym =>
    cases elaborated : elabConst slot.source slot.point slot.sites.argument slot.value with
    | error => simp [Except.toOption]
    | ok a =>
      have ready := inputsReady_nil ((elabConst_symbolic elaborated).mp sym)
      simp [Except.toOption, ready]
  next => rfl

/-- Changing the site keeps successful elaboration and the complete
evaluation result. Lookup failures may carry different diagnostics. -/
theorem const_instance_site (roles : LookupByRoleOnly) (slot : ConstSlot) (σ : List CArg) :
    let sc := slot.source
    let pt := slot.point
    let s := slot.sites.argument
    let t := slot.sites.instanceSite.getD s
    (elabConst sc pt s slot.value).toOption = (elabConst sc pt t slot.value).toOption ∧
    ∀ a : CArg, evalConstArg slot.receiver (constNameInt sc pt s) (a.subst σ) =
      evalConstArg slot.receiver (constNameInt sc pt t) (a.subst σ) := by
  dsimp only
  refine ⟨PartTypes.const_site roles _ _ _ _ _, fun a => ?_⟩
  have same (s t : Site) : constNameInt slot.source slot.point s = constNameInt slot.source slot.point t := by
    funext n
    unfold constNameInt
    rw [roles slot.source (constNameUse n slot.point s) (constNameUse n slot.point t) rfl rfl rfl rfl]
  rw [same slot.sites.argument (slot.sites.instanceSite.getD slot.sites.argument)]

private theorem fault_iff (slot : ConstSlot) (ty : Ty) (a : CArg) (bad : Rejection)
    (recv : slot.receiver = some ty) :
    let site := slot.sites.argument
    let atInstance := slot.sites.instanceSite.getD site
    ((const4Fault slot.source slot.point site slot.receiver slot.value a).map
      fun r => { r with site := atInstance }) = some bad ↔
    ∃ fault, evalConstArg (some ty) (constNameInt slot.source slot.point site) a = some (.error fault) ∧
      bad = condRej "CONST-1" 4 atInstance (slot.value.spelling :: fault.payload) := by
  dsimp only
  rw [recv, const4Fault]
  cases evalConstArg (some ty) (constNameInt slot.source slot.point slot.sites.argument) a with
  | none => simp
  | some result => cases result <;> simp [condRej, eq_comm]

def Fails (σ : List CArg) (slot : ConstSlot) (ty : Ty) (bad : Rejection) : Prop :=
  let site := slot.sites.argument
  ∃ a fault, elabConst slot.source slot.point site slot.value = .ok a ∧ a.closed = false ∧
    ConstInputs σ a ∧
    evalConstArg (some ty) (constNameInt slot.source slot.point site) (a.subst σ) = some (.error fault) ∧
    bad = condRej "CONST-1" 4 (slot.sites.instanceSite.getD site) (slot.value.spelling :: fault.payload)

-- Look up the declared receiver before specializing coverage to a type.
-- A zero divisor alone says nothing about the existence of a receiver.
theorem written_of_slot {src : NameScope} {errors : List Staged}
    (coverage : ConstCoverage src errors) (facts : ConstApplicationFacts src)
    {slot : ConstSlot} {a : CArg} (mem : slot ∈ src.d.constSlots src)
    (elaborated : elabConst slot.source slot.point slot.sites.argument slot.value = .ok a) :
    ∃ ty, WrittenConst src slot ty := by
  obtain ⟨pt, s, dom, q, items, app⟩ := constApplication_of_mem mem
  obtain ⟨agree, inputs, ⟨xs, expanded⟩, receiver⟩ :=
    facts slot a elaborated (.inl mem) pt s dom q items app
  obtain ⟨ty, receives⟩ := receiver mem
  obtain ⟨_, lookup, trace⟩ := coverage.2.2 _ _ _ _ _ _ _ app
  have recv := (lookup agree slot mem rfl rfl ty).mpr receives
  have typed := (trace inputs xs expanded).2.2 agree slot ty rfl rfl
  exact ⟨ty, typed.1.mp ⟨mem, recv⟩⟩

theorem slot_of_written {src : NameScope} {errors : List Staged}
    (coverage : ConstCoverage src errors) (facts : ConstApplicationFacts src)
    {slot : ConstSlot} {a : CArg} {ty : Ty} (written : WrittenConst src slot ty)
    (elaborated : elabConst slot.source slot.point slot.sites.argument slot.value = .ok a) :
    slot ∈ src.d.constSlots src := by
  obtain ⟨pt, s, dom, q, items, app, _⟩ := written.2
  obtain ⟨agree, inputs, ⟨xs, expanded⟩, _⟩ :=
    facts slot a elaborated (.inr ⟨ty, written⟩) pt s dom q items app
  have trace := (coverage.2.2 _ _ _ _ _ _ _ app).2.2 inputs xs expanded
  exact ((trace.2.2 agree slot ty rfl rfl).1.mpr written).1

theorem local_failure {src : NameScope} {errors : List Staged}
    (coverage : ConstCoverage src errors) (facts : ConstApplicationFacts src)
    (σ : List CArg) (bad : Rejection) :
    bad ∈ localConstQuestions src σ ↔ ∃ slot ty, WrittenConst src slot ty ∧ Fails σ slot ty bad := by
  rw [localConstQuestions, List.mem_filterMap]
  constructor
  · rintro ⟨slot, mem, report⟩
    dsimp only at report
    split at report
    next sym =>
      cases elaborated : elabConst slot.source slot.point slot.sites.argument slot.value with
      | error => simp [elaborated, Except.toOption] at report
      | ok a =>
        simp only [elaborated, Except.toOption, Option.bind_some] at report
        split at report
        next ready =>
          have openArg := (elabConst_symbolic elaborated).mp sym
          obtain ⟨ty, written⟩ := written_of_slot coverage facts mem elaborated
          obtain ⟨fault, eval, eq⟩ := (fault_iff slot ty (a.subst σ) bad written.1).mp report
          exact ⟨slot, ty, written, a, fault, elaborated, openArg, (inputsReady_iff σ a).mp ready, eval, eq⟩
        next => cases report
    next => cases report
  · rintro ⟨slot, ty, written, a, fault, elaborated, sym, inputs, eval, eq⟩
    refine ⟨slot, slot_of_written coverage facts written elaborated, ?_⟩
    dsimp only
    simp only [(elabConst_symbolic elaborated).mpr sym, ↓reduceIte, elaborated, Except.toOption, Option.bind_some,
      (inputsReady_iff σ a).mpr inputs]
    exact (fault_iff slot ty (a.subst σ) bad written.1).mpr ⟨fault, eval, eq⟩

/-! ## Sources of the written slots -/

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {sc : NameScope}

private theorem member_source {g : Generic} {r : DeclRef} {src : NameScope}
    (h : groupScope sc g = some (r, src)) :
    src = NameScope.of sc.pr sc.l3 sc.p src.m src.f src.d := by
  unfold groupScope at h
  split at h
  · split at h
    · split at h
      · obtain ⟨dst, hs, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        obtain ⟨⟨m, f⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hs
        rfl
      · cases h
    · cases h
  · cases h

theorem context_coverage (applications : ConstApplications pr l3 p)
    {m f d} (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m)
    {ρ src σ} (ctx : ConstContext (NameScope.of pr l3 p m f d) ρ src σ) :
    ConstApplicationFacts src ∧ ConstCoverage src (moduleStaged pr l3 p src.m) := by
  rcases ctx with ⟨rfl, rfl⟩ | ⟨gi, g, r, index, _, group, rfl⟩
  · exact ⟨applications m hm f d hd, (constArgumentSources pr l3 p m hm f d hd).2.2.2⟩
  cases bound : Modules.boundUnit p with
  | reject | input => simp [Modules.Program.unitModules, bound] at hm
  | ok u =>
    have localScope : Selection.InUnit u (NameScope.of pr l3 p m f d) := by
      obtain ⟨file, hf, h⟩ := List.mem_flatMap.mp hd
      obtain ⟨decl, mem, eq⟩ := List.mem_map.mp h
      cases eq
      simp only [Modules.Program.unitModules, bound] at hm
      exact ⟨bound, hm, hf, mem⟩
    have v := localScope.member (List.mem_of_getElem? index) group
    have eq : src = NameScope.of pr l3 p src.m src.f src.d := member_source group
    have program : src.p = p := congrArg NameScope.p eq
    have home : src.m ∈ p.unitModules := by
      simpa only [Modules.Program.unitModules, bound] using v.home
    have listed : (src.f, src.d) ∈ moduleDecls p src.m := by
      rw [← program]
      exact List.mem_flatMap.mpr ⟨_, v.file, List.mem_map.mpr ⟨_, v.decl, rfl⟩⟩
    rw [eq]
    exact ⟨applications src.m home src.f src.d listed,
      (constArgumentSources pr l3 p src.m home src.f src.d listed).2.2.2⟩

/-- The source of a context is a declaration of the unit: the template
itself, or the declaration of an interface it introduces (#1318). -/
theorem context_record {m f d} (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m)
    {ρ src σ} (ctx : ConstContext (NameScope.of pr l3 p m f d) ρ src σ) :
    src.m ∈ p.unitModules ∧ (src.f, src.d) ∈ moduleDecls p src.m ∧
      src = NameScope.of pr l3 p src.m src.f src.d := by
  rcases ctx with ⟨rfl, rfl⟩ | ⟨gi, g, r, index, _, group, rfl⟩
  · exact ⟨hm, hd, rfl⟩
  cases bound : Modules.boundUnit p with
  | reject | input => simp [Modules.Program.unitModules, bound] at hm
  | ok u =>
    have localScope : Selection.InUnit u (NameScope.of pr l3 p m f d) := by
      obtain ⟨file, hf, h⟩ := List.mem_flatMap.mp hd
      obtain ⟨decl, mem, eq⟩ := List.mem_map.mp h
      cases eq
      simp only [Modules.Program.unitModules, bound] at hm
      exact ⟨bound, hm, hf, mem⟩
    have v := localScope.member (List.mem_of_getElem? index) group
    have eq : src = NameScope.of pr l3 p src.m src.f src.d := member_source group
    have program : src.p = p := congrArg NameScope.p eq
    have home : src.m ∈ p.unitModules := by
      simpa only [Modules.Program.unitModules, bound] using v.home
    have listed : (src.f, src.d) ∈ moduleDecls p src.m := by
      rw [← program]
      exact List.mem_flatMap.mpr ⟨_, v.file, List.mem_map.mpr ⟨_, v.decl, rfl⟩⟩
    exact ⟨home, listed, eq⟩

/-! ## The arity of each incoming vector -/

theorem const_length {xs : List Argument} (kinds : xs.map Argument.kind = header sc) :
    (constants xs).length = (constBinders sc.d.header.generics).length := by
  rw [(argument_counts xs).2, kinds, PartTypes.header_consts]
  rfl

theorem requested_source {i : Instance} {d : NominalDemand}
    (request : Requested pr l3 p i d) : ∃ a, Demands pr l3 p a d := by
  cases request with
  | argument _ _ _ h _ | inferred _ _ _ _ h _ | written _ _ _ _ _ _ _ _ h _
  | nested _ _ _ _ _ _ _ _ h _ => exact ⟨_, h⟩

/-- A program nominal has no omitted capacity. The inventory entry
selected by fullArgument is the very declaration carried by the request. -/
theorem requested_header (once : InventoryConditionsGiveOnce) (args : ArgumentsPass pr l3 p)
    {a : Argument} {d : NominalDemand} (source : Demands pr l3 p a d)
    (full : fullArgument d.scope [] d.term = true) :
    d.args.map Argument.kind = header d.scope := by
  obtain ⟨hm, hd, kind⟩ := PartTypes.nominal_source.mp source.1
  have mem : (d.scope.f, d.scope.d) ∈ Modules.inventory p d.scope.m := by
    apply List.mem_filter.mpr
    refine ⟨hd, ?_⟩
    apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.or_eq_true_iff.mpr
    right
    change (d.scope.d.kind != .func) = true
    rcases kind with hk | hk <;> rw [hk] <;> rfl
  have fits := (Bool.and_eq_true_iff.mp (show
    (fitsNominal d.scope (.program d.scope.m d.scope.d.name) d.args &&
      fullList d.scope [] d.args) = true by
        simpa only [NominalDemand.term, fullArgument] using full)).1
  have noCapacity : hasRuntimeCapacity (.program d.scope.m d.scope.d.name) = false := rfl
  have program : d.scope.p = p := congrArg NameScope.p source.2.1
  simp only [fitsNominal, nominalHeader, constructionHeader, inventoryScope, program, noCapacity,
    Bool.and_false, Bool.or_false] at fits
  cases get : (Modules.inventory p d.scope.m).find? (fun x =>
      x.2.name == d.scope.d.name && (x.2.kind == .struct || x.2.kind == .enum)) with
  | none => simp [get] at fits
  | some pair =>
    obtain ⟨file, decl⟩ := pair
    have matched := List.find?_some get
    simp only [Bool.and_eq_true, beq_iff_eq] at matched
    have domain : decl.kind.domain = d.scope.d.kind.domain := by
      have nominal (k : Modules.DeclKind) :
          (k == .struct || k == .enum) = true → k.domain = .typeName := by
        cases k <;> decide
      rw [nominal decl.kind matched.2]
      rcases kind with k | k <;> rw [k] <;> rfl
    have eq := once pr l3 p d.scope.m (args _ hm).1 _ (List.mem_of_find?_eq_some get)
      _ mem matched.1 domain
    cases eq
    have scope : NameScope.of d.scope.pr d.scope.l3 p d.scope.m d.scope.f d.scope.d = d.scope := by
      rw [show d.scope.pr = pr from congrArg NameScope.pr source.2.1,
        show d.scope.l3 = l3 from congrArg NameScope.l3 source.2.1]
      exact source.2.1.symm
    simpa [get, scope] using fits

/-! ## From written evaluation to entry checks -/

private theorem checked_scope (applications : ConstApplications pr l3 p)
    (written : WrittenEvaluation pr l3 p) {r : DeclRef} (scope : ScopeOf pr l3 p r sc)
    {xs : List Argument} (kinds : xs.map Argument.kind = header sc) :
    CheckedConsts sc (constants xs) := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  constructor
  · intro literals quiet src σ ctx slot ty use
    obtain ⟨a, n, bits, signed, elaborated, _, eval, range, ok⟩ :=
      written m hm f d hd _ (const_length kinds) literals quiet src σ ctx slot ty use
    exact ⟨a, elaborated, fun _ => ⟨n, bits, signed, eval, range, ok⟩⟩
  · intro bad
    rw [constQuestions_mem]
    constructor
    · rintro ⟨src, σ, ctx, report⟩
      obtain ⟨facts, cover⟩ := context_coverage applications hm hd ctx
      obtain ⟨slot, ty, use, a, fault, failed⟩ := (local_failure cover facts σ bad).mp report
      exact ⟨src, σ, slot, ty, a, fault, ctx, use, failed⟩
    · rintro ⟨src, σ, slot, ty, a, fault, ctx, use, failed⟩
      obtain ⟨facts, cover⟩ := context_coverage applications hm hd ctx
      exact ⟨src, σ, ctx, (local_failure cover facts σ bad).mpr ⟨slot, ty, use, a, fault, failed⟩⟩

/-- A supplied body determines the scope. A pending function still has
the const expressions written in its signature. -/
def ConstChecksAt (e : EntryCase) : Prop :=
  ∀ i, e.reaches i →
    (∀ sc, instanceScope e.pr e.l3 e.p i.fn = some sc → CheckedConsts sc (constants i.args)) ∧
    ∀ d, e.requests i d → CheckedConsts d.scope (constants d.args)

theorem entryConstChecksAt (verdicts : ModuleVerdictSources)
    (once : InventoryConditionsGiveOnce) (e : EntryCase)
    (applications : ConstApplications e.pr e.l3 e.p) (written : WrittenEvaluation e.pr e.l3 e.p) :
    ConstChecksAt e := by
  intro i reach
  obtain ⟨sel, u, passed⟩ := e.modules
  have args := (verdicts _ _ sel _ u passed).1.arguments
  obtain ⟨_, headers, _, full, _⟩ := e.view e.r e.entry i reach
  constructor
  · intro sc selected
    obtain ⟨_, bound⟩ := typedUnitOk passed.raw.bound
    cases defn : Modules.definitionOf e.p i.fn with
    | some src =>
      obtain ⟨m, f, d⟩ := src
      simp only [instanceScope, defn, Option.some.injEq] at selected
      have defined : Defined e.pr e.l3 e.p i.fn sc := ⟨m, f, d, defn, selected.symm⟩
      exact checked_scope applications written (reachable_definition_scope bound e.entry reach defined)
        (headers sc (.inl defined)).1
    | none =>
      have signature : boundaryScope e.pr e.l3 e.p i.fn = some sc := by
        simpa only [instanceScope, defn] using selected
      have home : GeneratedProof.SelectedHead e.p (.function i.fn) := by
        intro m n eq
        exact reachable_module bound e.entry reach m n (GeneratedProof.Head.function.inj eq)
      exact checked_scope applications written (GeneratedProof.boundary_scope home signature)
        (headers sc (.inr signature)).1
  · intro d request
    obtain ⟨a, source⟩ := requested_source request
    exact checked_scope applications written (PartTypes.scope_of_demand source)
      (requested_header once args source (full d request))

/-- Use literal propagation and the const reports of the same entry
directly, including requests that share a visit key. -/
theorem entryConstSuccess (e : EntryCase) (checks : ConstChecksAt e)
    (literals : ∀ i, e.reaches i → LiteralSubterms i.args ∧
      ∀ d, e.requests i d → LiteralSubterms d.args)
    (quiet : ∀ i, e.reaches i →
      (∀ sc, instanceScope e.pr e.l3 e.p i.fn = some sc → constQuestions sc (constants i.args) = []) ∧
      ∀ d, e.requests i d → constQuestions d.scope (constants d.args) = []) :
    ∀ i, e.reaches i →
      (∀ sc, instanceScope e.pr e.l3 e.p i.fn = some sc → ConstSuccess sc (constants i.args)) ∧
      ∀ d, e.requests i d → ConstSuccess d.scope (constants d.args) := by
  intro i reach
  obtain ⟨fn, nominal⟩ := checks i reach
  obtain ⟨args, requests⟩ := literals i reach
  obtain ⟨clear, fields⟩ := quiet i reach
  exact ⟨fun sc hd => (fn sc hd).1 (literalConsts_of_subterms args) (clear sc hd),
    fun d h => (nominal d h).1 (literalConsts_of_subterms (requests d h)) (fields d h)⟩

end L3
open L3

/-- Apply written evaluation to this entry's program. -/
theorem entryConstChecks_of (sources : ConstApplicationSources) (verdicts : ModuleVerdictSources)
    (once : InventoryConditionsGiveOnce) (written : WrittenConstsEvaluate) :
    EntryConstChecks := by
  intro e
  obtain ⟨sel, u, passed⟩ := e.modules
  have applications := sources e.pr e.l3 sel e.p u passed
  exact entryConstChecksAt verdicts once e applications (written e.pr e.l3 sel e.p u passed)

end Kernel
