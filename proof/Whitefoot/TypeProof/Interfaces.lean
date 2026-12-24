import Whitefoot.ExpansionLimit
import Whitefoot.TypeProof.EntryChecks

/-! # Chapter 6 on a module's own records and reachable interfaces

The comparison of arbitrary inputs, entry replacement and recovery of
the source program's reports have different hypotheses. Only recovery
requires a successful unit check. -/

namespace Kernel

open Modules (ModId FileId ScopeView closureScope withEntries)
open L3 (ModuleInput)

/-- #1556. This includes failed formation, missing records and repeated
keys. The full comparison view need never be built by the checker. -/
def ModuleInputDetermined : Prop :=
  ∀ (p q : Modules.Program) (m : ModId),
    ScopeView.of closureScope p m = ScopeView.of closureScope q m →
    ModuleInput.read p m = ModuleInput.read q m

namespace L3.ModuleTables

/-- Every nominal a type names, at any depth, is relevant. -/
def Known (rel : DeclId → Prop) (t : Ty) : Prop := ∀ id ∈ t.namedIn.map Prod.fst, rel id

end L3.ModuleTables

namespace L3.ModuleInput

/-- The full inventory visits each module once, in order, and retains
every record occurrence. Host identities use the program's standard root. -/
theorem fullInventory (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) :
    Inventory.ofProgram pr l3 p =
      let ds := p.unitModules.eraseDups.flatMap fun m =>
        ((moduleDecls p m).filter fun x => x.2.kind == .struct || x.2.kind == .enum).map (m, ·)
      ⟨Prelude.decls ++ Host.decls ++ (ds.filterMap fun (m, f, d) =>
        match DeclId.ofRef p.stdRoot (.decl m d.name) with
        | .program m' n => some (DeclId.program m' n, elaborate (NameScope.of pr l3 p m f d) d)
        | _ => none)⟩ := rfl

theorem fullStages (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) :
    moduleStaged pr l3 p m =
      let c := moduleChecks pr l3 p m (Inventory.ofProgram pr l3 p) p.nominals p.unitOrdinal
      c.perDecl ++ bindingCycleFaults pr l3 p m ++ c.layout ++ c.const2 ++ c.recursion := rfl

theorem sameReports (pr : Modules.Params) (l3 : L3Params)
    (j : Modules.ModuleJudgment) (hj : j ∈ chapter6Judgments pr l3)
    (p q : Modules.Program) (m : ModId) (same : read p m = read q m) :
    j.judge p m = j.judge q m := by
  simp only [chapter6Judgments, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · simp only [judgment, same]
  · simp only [judgment, same]
  · simp only [judgment, same]
  · simp only [ExpansionLimit.judgment, ExpansionLimit.reports, ExpansionLimit.siteOf,
      ExpansionLimit.readsRefusal, ExpansionLimit.moduleRefusal, ExpansionLimit.interfaceRefusal,
      ExpansionLimit.wholeRefusal, ExpansionLimit.moduleTemplates, ExpansionLimit.ownTemplates, same]

theorem readsOnly_of (determined : ModuleInputDetermined) (pr : Modules.Params) (l3 : L3Params) :
    ∀ j ∈ chapter6Judgments pr l3, Modules.ReadsOnly closureScope j := by
  intro j hj p q m h
  rw [sameReports pr l3 j hj p q m (determined p q m h)]

/-- The fixture observes every key used by the interface lookup map,
including misses. The judgments perform no further selection. -/
theorem requested (p : Modules.Program) (m : ModId) :
    (read p m).interfaces = (ofView m (ownView (withEntries p []) m)).requests := by
  simp [read, readView, ofView, Function.comp_def]

/-- Erasure forgets every reader's results, so it also forgets a projection
to one reader's. -/
theorem untyped_forModule (r : Modules.RecordView) (m : ModId) :
    (r.forModule m).untyped = r.untyped := by
  simp only [Modules.RecordView.untyped, Modules.RecordView.forModule, Modules.RecordView.mapDecls,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  cases i <;> rfl

/-- An erased record has no results, so a projection leaves it as it is. -/
theorem forModule_untyped (r : Modules.RecordView) (m : ModId) :
    r.untyped.forModule m = r.untyped := by
  simp only [Modules.RecordView.untyped, Modules.RecordView.forModule, Modules.RecordView.mapDecls,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  cases i <;> rfl

theorem erased_projection (r : Option Modules.RecordView) (m : ModId) :
    (r.map (·.forModule m)).map Modules.RecordView.untyped = r.map Modules.RecordView.untyped := by
  cases r with
  | none => rfl
  | some r => exact congrArg some (untyped_forModule r m)

theorem projected_erasure (r : Option Modules.RecordView) (m : ModId) :
    (r.map Modules.RecordView.untyped).map (·.forModule m) = r.map Modules.RecordView.untyped := by
  cases r with
  | none => rfl
  | some r => exact congrArg some (forModule_untyped r m)

theorem ownView_eq (p : Modules.Program) (m : ModId) :
    ownView p m = ScopeView.of (fun _ _ => []) p.untyped m := by
  simp only [ownView, ScopeView.of, List.map_map, Function.comp_def,
    Modules.Program.untyped, ReportModules.lookupRecord, erased_projection, projected_erasure] <;> rfl

/-- A proof equation only. Moving erasure past each first lookup makes
the existing erasure and entry lemmas applicable without changing what
the executable reader fetches. -/
private theorem normalized (p : Modules.Program) (m : ModId) :
    read p m =
      let q := withEntries p.untyped []
      ofView m (readView m (ScopeView.of (fun _ _ => []) q m) (fun f => q.records.lookup f)) := by
  have hits : hit p = fun f => (withEntries p.untyped []).records.lookup f := by
    funext f
    rw [EntryChange.recordsEq]
    exact (ReportModules.lookupRecord p.records f).symm
  unfold read
  rw [ownView_eq, EntryChange.untypedEntries, hits]

theorem typedRead (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) :
    read (p.typed pr l3) m = read p m := by
  rw [normalized, normalized p, untypedTyped]

theorem entries (p : Modules.Program) (es : List Modules.EntryDecl) (m : ModId) :
    read (withEntries p es) m = read p m := by
  rw [normalized, normalized p, EntryChange.untypedEntries, EntryChange.twice]

end L3.ModuleInput

/-- Exact equality for the two typed inputs of MOD-9, before selection
of a diagnostic. Normalization works even without graph formation. -/
theorem entryJudgmentsIndependent (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) :
    L3.EntryJudgmentsIndependent pr l3 p := by
  intro es q _ _ j hj m
  apply ModuleInput.sameReports pr l3 j hj
  rw [ModuleInput.typedRead, ModuleInput.typedRead]
  exact ModuleInput.entries p es m

namespace L3.ModuleInput

open Modules (DeclView BoundUnit Select)

/-! ## Facts available before transport

The chapter 5 and chapter 6 selections see the same typed unit. -/

structure Clean (c : ModuleChecks) : Prop where
  perDecl : c.perDecl = []
  bindings : c.bindings = []
  layout : c.layout = []
  constants : c.constants = []
  recursion : c.recursion = []

theorem clean_iff (c : ModuleChecks) : Clean c ↔ c.staged = [] := by
  simp only [ModuleChecks.staged, List.append_eq_nil_iff]
  constructor
  · intro h
    refine ⟨⟨⟨⟨h.perDecl, h.bindings⟩, h.layout⟩, ?_⟩, h.recursion⟩
    rw [ModuleChecks.const2, h.perDecl, h.bindings]
    exact h.constants
  · rintro ⟨⟨⟨⟨per, bindings⟩, layout⟩, consts⟩, recursion⟩
    rw [ModuleChecks.const2, per, bindings] at consts
    exact ⟨per, bindings, layout, consts, recursion⟩

structure LocalChecks (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) : Prop where
  aliases : Modules.mod4 pr p m = []
  access : Modules.mod5 p m = []
  prefixes : Modules.mod10StdPrefix p m = []
  inventory : type6Inventory pr l3 (read p m).program m = []
  clean : Clean ((read p m).checks pr l3)
  expansion : ExpansionLimit.reports pr l3 p m = []

/-- Selection and the checks on every supplier are available together.
In particular a binding in another interface has its own FN-3 check. -/
structure Checked (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (u : BoundUnit) : Prop where
  source : SourceFormat p
  bound : Modules.boundUnit (p.typed pr l3) = .ok u
  modules : ∀ m ∈ p.unitModules, m ∈ u.modules ∧ LocalChecks pr l3 p m

theorem checked {pr : Modules.Params} {l3 : L3Params} {sel : Select}
    {p : Modules.Program} {u : BoundUnit} (h : ModulesPass pr l3 sel p u) : Checked pr l3 p u := by
  refine ⟨h.source, h.raw.bound, ?_⟩
  intro m hm
  have sub := ReportModules.selected h.raw.bound
  rw [roundTrip pr l3 p h.source] at sub
  have member := sub hm
  have all := cleanJudgments (u := u) h.raw.selects h.raw.verdict m member
  have five : ∀ j ∈ Modules.chapter5Judgments pr, j.judge (p.typed pr l3) m = [] :=
    fun j hj => all j (List.mem_append_left _ hj)
  have six : ∀ j ∈ chapter6Judgments pr l3, j.judge p m = [] := by
    intro j hj
    rw [← sameReports pr l3 j hj _ _ _ (typedRead pr l3 p m)]
    exact all j (List.mem_append_right _ hj)
  have aliases := ReportModules.mod4 (q := p.typed pr l3) (m := m) pr
    (five (Modules.mod4Judgment pr) (by simp [Modules.chapter5Judgments]))
  have access := ReportModules.mod5 (q := p.typed pr l3) (m := m)
    (five Modules.mod5Judgment (by simp [Modules.chapter5Judgments]))
  have prefixes := ReportModules.mod10 (q := p.typed pr l3) (m := m)
    (five Modules.mod10Judgment (by simp [Modules.chapter5Judgments]))
  rw [roundTrip pr l3 p h.source] at aliases access prefixes
  have inv := six _ List.mem_cons_self
  have res := six _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have sem := six _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have limit := six (ExpansionLimit.judgment pr l3) (by simp [chapter6Judgments])
  simp only [ExpansionLimit.judgment] at limit
  let i := read p m
  have staged := allStages (ReportStages.checks pr l3 i.program m (i.inventory pr l3) i.nominals i.order) res sem
  exact ⟨member, aliases, access, prefixes, inv, (clean_iff _).mpr staged, limit⟩

/-! ## The readers of one module

All equalities below run from the restricted program to the original.
Neither program is reconstructed by erasing the other one's diagnostics. -/

def original (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) :=
  moduleChecks pr l3 p m (Inventory.ofProgram pr l3 p) p.nominals p.unitOrdinal

def retained (p : Modules.Program) (m n : ModId) (f : FileId) (d : DeclView) : Prop :=
  (n = m ∧ (f, d) ∈ moduleDecls p m) ∨
  (n ∈ (read p m).interfaces ∧ (f, d) ∈ interfaceDecls p n)

/-- A scope of the original program at a declaration the input keeps. -/
def Kept (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (sc : NameScope) : Prop :=
  ∃ n f d, retained p m n f d ∧ sc = NameScope.of pr l3 p n f d

/-- A scope that reads the original program. -/
def InProgram (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (sc : NameScope) : Prop :=
  sc.pr = pr ∧ sc.l3 = l3 ∧ sc.p = p

section KeptFields
variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {sc : NameScope}
  (h : Kept pr l3 p m sc)
include h
theorem Kept.pr_eq : sc.pr = pr := by obtain ⟨_, _, _, _, rfl⟩ := h; rfl
theorem Kept.l3_eq : sc.l3 = l3 := by obtain ⟨_, _, _, _, rfl⟩ := h; rfl
theorem Kept.p_eq : sc.p = p := by obtain ⟨_, _, _, _, rfl⟩ := h; rfl
theorem Kept.ret : retained p m sc.m sc.f sc.d := by obtain ⟨_, _, _, r, rfl⟩ := h; exact r
theorem Kept.prog : InProgram pr l3 p sc := ⟨h.pr_eq, h.l3_eq, h.p_eq⟩
end KeptFields

/-- Compare scopes by the module, declaring file and declaration. A
function with a separate body still resolves to its interface header. -/
structure Lookups (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) : Prop where
  selected : ∀ n ∈ (read p m).interfaces, n ∈ closureScope p m ∧ n ∈ p.unitModules
  files : ∀ f ∈ p.recordsOf m, (read p m).program.records.lookup f = p.records.lookup f
  foreign : ∀ n ∈ (read p m).interfaces,
    (read p m).program.records.lookup n.interfaceFile = p.records.lookup n.interfaceFile ∧
    interfaceDecls (read p m).program n = interfaceDecls p n
  own : moduleDecls (read p m).program m = moduleDecls p m
  inventory : type6Inventory pr l3 (read p m).program m = type6Inventory pr l3 p m
  names : ∀ n f d, retained p m n f d →
    let q := (read p m).program
    (∀ x, q.mayName n x = p.mayName n x) ∧
    (∀ a ∈ (p.view f).aliases, Modules.aliasTarget q n f a = Modules.aliasTarget p n f a) ∧
    declSource q (.decl n d.name) d = declSource p (.decl n d.name) d ∧
    (d.kind = .func → (inventoryScope pr l3 q n d.name (· == .func)).map (fun s => (s.m, s.f, s.d)) =
      (inventoryScope pr l3 p n d.name (· == .func)).map (fun s => (s.m, s.f, s.d))) ∧
    ∀ u, SourceRecord.roleCovered f (p.view f) u = true →
      lookup (NameScope.of pr l3 q n f d) u = lookup (NameScope.of pr l3 p n f d) u
  /-- A covered lookup finds only declarations of the modules whose
  nominals the restricted inventory holds. Two packages' modules can share
  an interface record, so this follows from the requests, not the records. -/
  reached : ∀ n f d, retained p m n f d → ∀ u, SourceRecord.roleCovered f (p.view f) u = true →
    ∀ k name d' c, lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl (.decl k name) d') c) →
    k = m ∨ k ∈ (read p m).interfaces
  /-- A declaration a retained lookup finds has the same source in both
  programs and, where it has one, is itself retained. -/
  targets : ∀ n f d, retained p m n f d →
    ∀ u, SourceRecord.roleCovered f (p.view f) u = true →
    ∀ r d' cls, lookup (NameScope.of pr l3 p n f d) u = .ok (.target (.decl r d') cls) →
      declSource (read p m).program r d' = declSource p r d' ∧
      ∀ n' f', declSource p r d' = some (n', f') → retained p m n' f' d'
  /-- A group introduction resolves its interface by `resolvePath`, not by
  `lookup`. Compare it the same way, with the interface it finds. -/
  paths : ∀ n f d, retained p m n f d → ∀ g ∈ d.header.generics, ∀ path, g.group = some path →
    Modules.resolvePath pr (read p m).program n f .typeName path =
      Modules.resolvePath pr p n f .typeName path ∧
    ∀ r i, Modules.resolvePath pr p n f .typeName path = some (.decl r i) →
      declSource (read p m).program r i = declSource p r i ∧
      ∀ n' f', declSource p r i = some (n', f') → retained p m n' f' i

def argumentsAgree (a b : NameScope) (pt : Point) (s : Modules.Site) (xs : List Modules.TyW) : Prop :=
  expandArgs a pt s xs = expandArgs b pt s xs ∧
  (resolveFns a pt s xs).run [] = (resolveFns b pt s xs).run [] ∧
  FullArguments.read a pt s xs = FullArguments.read b pt s xs ∧
  argumentKinds a pt s xs = argumentKinds b pt s xs ∧
  judgedArgs a pt s xs = judgedArgs b pt s xs

/-- A forwarded constant retains its owner, token position and value.
Only the owner's program changes. Member reads observe the whole result
list, including the memo produced by repeated references and failures.
Each read runs at the depth its readers give it (`shapeArgs`, `expandArgs`). -/
def bindingReads (a b : NameScope) (n : ModId) (d : DeclView) : Prop :=
  let r := Modules.DeclRef.decl n d.name
  (bindingShapes (FullArguments.bound a.p) a r d).run [] =
    (bindingShapes (FullArguments.bound b.p) b r d).run [] ∧
  (bindingArgsAt (FullArguments.bound a.p + 1) a r d).run [] =
    (bindingArgsAt (FullArguments.bound b.p + 1) b r d).run [] ∧
  ∀ j, (bindingConst (FullArguments.bound a.p) a j).map
    (fun (sc, k, x) => ({ sc with p := b.p }, k, x)) = bindingConst (FullArguments.bound b.p) b j

/-- These reads precede inventory construction. In particular the
integer reader has no premise about evaluation of constructed values. -/
structure Expansions (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) : Prop where
  cycles : ((read p m).checks pr l3).bindings = (original pr l3 p m).bindings
  scopes : ∀ n f d, retained p m n f d →
    let a := NameScope.of pr l3 (read p m).program n f d
    let b := NameScope.of pr l3 p n f d
    (d.kind = .constDecl → namedConstInt a (.decl n d.name) d = namedConstInt b (.decl n d.name) d) ∧
    (d.kind = .binding → bindingReads a b n d) ∧
    (∀ pt w s, (pt, w, s) ∈ rawItems d → elabTy a pt s w = elabTy b pt s w) ∧
    (∀ f ∈ d.fields, declaredTy a f.ty = declaredTy b f.ty) ∧
    (∀ j c, (j, c) ∈ d.writtenCalls →
      argumentsAgree a b (some j) c.site c.targs ∧ argumentsAgree a b (some j) c.site c.bare) ∧
    ∀ c ∈ d.initializerCalls, argumentsAgree a b none c.site c.bare
  shapes : ∀ n f d, retained p m n f d → ∀ pt w s, (pt, w, s) ∈ rawItems d →
    shapeTy (NameScope.of pr l3 (read p m).program n f d) pt s w =
      shapeTy (NameScope.of pr l3 p n f d) pt s w
  suffixes : ∀ n f d, retained p m n f d → ∀ pt w s, (pt, w, s) ∈ rawItems d → ∀ j,
    shapeArgs (NameScope.of pr l3 (read p m).program n f d) pt s false 1 (w.drop j) =
      shapeArgs (NameScope.of pr l3 p n f d) pt s false 1 (w.drop j)

/-- Include misses in both the own and foreign modules. A foreign
nominal, if declared, must be visible in the retained interface.
Prelude and host rows are fixed for both inventories. -/
def key (p : Modules.Program) (m : ModId) : DeclId → Prop
  | .program n k => n = m ∨ (n ∈ (read p m).interfaces ∧
      ∀ f d, (f, d) ∈ moduleDecls p n → d.name = k → (d.kind = .struct ∨ d.kind = .enum) →
        (f, d) ∈ interfaceDecls p n)
  | _ => True

/-- The portion of #1558 required by #1557's second statement. The
initial types come from actual const items: those of the requested
interfaces and of the module's own interface, which an interface's const
chain can reach through `Lookups.reached`; only an acyclic graph keeps it
from doing so. Evaluation can subsequently enter a type argument, array
element or substituted struct or enum field. -/
structure InventoryAgreement (pr : Modules.Params) (l3 : L3Params)
    (p : Modules.Program) (m : ModId) : Prop where
  find : ∀ id, key p m id → ((read p m).inventory pr l3).find? id = (Inventory.ofProgram pr l3 p).find? id
  rows : ∀ t, ModuleTables.Known (key p m) t →
    let a := (read p m).inventory pr l3
    let b := Inventory.ofProgram pr l3 p
    rowOf a t = rowOf b t ∧ a.declOf t = b.declOf t ∧ elementType a t = elementType b t
  items : ∀ n, (n = m ∨ n ∈ (read p m).interfaces) → ∀ other,
    ∀ c ∈ (constProgramWith pr l3 p n (interfaceDecls p n) other).items, ModuleTables.Known (key p m) c.ty
  arguments : ∀ t, ModuleTables.Known (key p m) t → ∀ arg ∈ t.withArgs, ModuleTables.Known (key p m) arg
  elements : ∀ t, ModuleTables.Known (key p m) t → ∀ e,
    elementType (Inventory.ofProgram pr l3 p) t = some e → ModuleTables.Known (key p m) e
  fields : ∀ id ts cs fs, ModuleTables.Known (key p m) (.named id ts cs fs) →
    ∀ d, (Inventory.ofProgram pr l3 p).find? id = some d →
    ∀ f ∈ d.allFields, ModuleTables.Known (key p m) (f.ty.subst ts cs fs)

/-- At a constructed value, a successful candidate lookup suffices for
the recursive evaluation at each substituted field type. This covers
both the struct and the selected enum payload in evalCV. -/
theorem InventoryAgreement.fieldReads {pr : Modules.Params} {l3 : L3Params}
    {p : Modules.Program} {m : ModId} (h : InventoryAgreement pr l3 p m)
    {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {d : Decl} {f : Field}
    (root : ModuleTables.Known (key p m) (.named id ts cs fs))
    (hit : ((read p m).inventory pr l3).declOf (.named id ts cs fs) = some d)
    (field : f ∈ d.allFields) :
    let t := f.ty.subst ts cs fs
    let a := (read p m).inventory pr l3
    let b := Inventory.ofProgram pr l3 p
    ModuleTables.Known (key p m) t ∧ rowOf a t = rowOf b t ∧
      a.declOf t = b.declOf t ∧ elementType a t = elementType b t := by
  have full := (h.rows _ root).2.1.symm.trans hit
  have child := h.fields id ts cs fs root d full f field
  exact ⟨child, h.rows _ child⟩

/-- Release work has no summary table: `releaseSearch` reads the types themselves. -/
structure Tables (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) : Prop where
  inventory : InventoryAgreement pr l3 p m
  properties : ∀ id, key p m id → ∀ cap,
    let a := (read p m).inventory pr l3
    let b := Inventory.ofProgram pr l3 p
    (∀ follow ∈ [copyFollow, dropFollow, eqFollow, constFollow],
      Table.get (summaries follow a) (id, cap) = Table.get (summaries follow b) (id, cap)) ∧
    PlaceTable.get (placeSummaries a) (id, cap) = PlaceTable.get (placeSummaries b) (id, cap)
  layout : ((read p m).checks pr l3).layout = (original pr l3 p m).layout

/-- Compare the values actually passed to CONST-2. The depth reads only
the graphs, which both programs share. -/
def Environments (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) : Prop :=
  let i := read p m
  ∀ n ∈ i.interfaces,
    interfaceConstEnv pr l3 i.program (i.inventory pr l3) (interfaceDepth i.program) n =
    interfaceConstEnv pr l3 p (Inventory.ofProgram pr l3 p) (interfaceDepth p) n

/-- #1559 must establish this even for a supplier that fails externalAt.
Only the identities of program nominals are constrained. namedIn descends
through Run and all type arguments. A genuine scalar row must survive. -/
structure Operations (l3 : L3Params) : Prop where
  origin : ∀ op ts us t, l3.readResult op ts us = some t →
    l3.opResult op ts us = some t ∧
    ∀ n k, DeclId.program n k ∈ t.namedIn.map Prod.fst →
      DeclId.program n k ∈ (Ty.namedInList (ts ++ us)).map Prod.fst
  rows : ∀ inv ctx op ts us, l3.opResult op ts us = opRowType inv ctx op ts us →
    l3.readResult op ts us = opRowType inv ctx op ts us

/-- Agreement at a declaration includes the final local environment and
writes. Compare the actual slot reports, since a slot's source scope
itself contains a program. Keep the questions as well as their verdict. -/
def declarationReads (a b : NameScope) (ia ib : Inventory) : Prop :=
  let x := typeDeclState a ia
  let y := typeDeclState b ib
  x.1 = y.1 ∧ x.2.locals = y.2.locals ∧ x.2.bounds = y.2.bounds ∧
  argumentReports a ia x.1.staged = argumentReports b ib y.1.staged ∧
  (a.d.constSlots a).flatMap ConstSlot.faults = (b.d.constSlots b).flatMap ConstSlot.faults ∧
  type9Questions a x.2 = type9Questions b y.2 ∧
  (placementReports ia (type9Questions a x.2) = [] →
    placementReports ib (type9Questions b y.2) = [])

structure Typing (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) : Prop where
  signatures : ∀ n f d, retained p m n f d → d.kind = .func →
    let i := read p m
    let a := NameScope.of pr l3 i.program n f d
    let b := NameScope.of pr l3 p n f d
    ∀ σ ρ φ, sourceSig (TCtx.of a (i.inventory pr l3)) n f d σ ρ φ =
      sourceSig (TCtx.of b (Inventory.ofProgram pr l3 p)) n f d σ ρ φ
  declarations : ∀ f d, (f, d) ∈ moduleDecls p m →
    let i := read p m
    declarationReads (NameScope.of pr l3 i.program m f d) (NameScope.of pr l3 p m f d)
      (i.inventory pr l3) (Inventory.ofProgram pr l3 p)
  perDecl : ((read p m).checks pr l3).perDecl = [] → (original pr l3 p m).perDecl = []
  constants : ((read p m).checks pr l3).constants = [] → (original pr l3 p m).constants = []

/-- Keep #1060's choice of graph representation private to the builder.
The ordered reports retain every occurrence, site and argument payload. -/
def Recursion (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) : Prop :=
  ((read p m).checks pr l3).recursion = (original pr l3 p m).recursion

end L3.ModuleInput

open L3.ModuleInput (Checked Lookups Expansions Tables InventoryAgreement Environments
  Operations Typing Recursion)

/-! ## Independent obligations for the six pieces -/

/-- #1556 also supplies ModuleInputDetermined, independently of Checked. -/
def ModuleLookupSources : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules, Lookups pr l3 p m

/-- #1557, before elaborating the nominal declarations. -/
def ModuleExpansionSources : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules,
    Lookups pr l3 p m → Expansions pr l3 p m

/-- #1558 takes only the first of #1557's results and the module's own
lookups. A referenced module's TYPE-6 check, which keeps its implementation
records from redeclaring an interface struct or enum, comes from
`Checked`. -/
def ModuleTableSources : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules,
    Lookups pr l3 p m → Expansions pr l3 p m → Tables pr l3 p m

/-- #1557, after the lookup part of #1558. -/
def ModuleEnvironmentSources : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules,
    Lookups pr l3 p m → Expansions pr l3 p m → InventoryAgreement pr l3 p m →
    Environments pr l3 p m

/-- #1559, for both operation reads, independently of module success. -/
def ModuleOperationSources : Prop := ∀ l3, Operations l3

/-- #1560 transports the declaration and CONST-2 checks. -/
def ModuleTypingSources : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules,
    Lookups pr l3 p m → Expansions pr l3 p m → Tables pr l3 p m →
    Environments pr l3 p m → Operations l3 → Typing pr l3 p m

/-- #1561, using #1060's supplier graph when available. -/
def ModuleRecursionSources : Prop :=
  ∀ pr l3 p u, Checked pr l3 p u → ∀ m ∈ p.unitModules,
    Lookups pr l3 p m → Expansions pr l3 p m → Recursion pr l3 p m

/-- Recover the reports in the original scopes with the original
inventory. No claim about the verdict of a failing unit is needed. -/
theorem moduleReportSources_of (lookupSources : ModuleLookupSources)
    (expansionSources : ModuleExpansionSources) (tableSources : ModuleTableSources)
    (environmentSources : ModuleEnvironmentSources) (operationSources : ModuleOperationSources)
    (typingSources : ModuleTypingSources) (recursionSources : ModuleRecursionSources) :
    ModuleReportSources := by
  intro pr l3 sel p u passed m hm
  have checked := ModuleInput.checked passed
  obtain ⟨member, localChecks⟩ := checked.modules m hm
  have look := lookupSources pr l3 p u checked m hm
  have expand := expansionSources pr l3 p u checked m hm look
  have tables := tableSources pr l3 p u checked m hm look expand
  have env := environmentSources pr l3 p u checked m hm look expand tables.inventory
  have typing := typingSources pr l3 p u checked m hm look expand tables env (operationSources l3)
  have recs := recursionSources pr l3 p u checked m hm look expand
  have h := localChecks.clean
  have staged : moduleStaged pr l3 p m = [] :=
    (ModuleInput.clean_iff (ModuleInput.original pr l3 p m)).mp
      ⟨typing.perDecl h.perDecl, expand.cycles.symm.trans h.bindings,
       tables.layout.symm.trans h.layout, typing.constants h.constants, (Eq.symm recs).trans h.recursion⟩
  obtain ⟨cycles, decls⟩ := L3.details staged
  exact ⟨member, localChecks.aliases, localChecks.access, localChecks.prefixes,
    ReportModules.checkedPaths localChecks.access localChecks.prefixes,
    look.inventory.symm.trans localChecks.inventory, staged, cycles, decls⟩

end Kernel
