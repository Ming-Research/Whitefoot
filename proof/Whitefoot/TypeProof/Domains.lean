import Whitefoot.Chapter6
import Whitefoot.Modules.Statements

/-! # Domains of the chapter 6 statements

The inventory used for an isolated bundle and the one elaborated from all
the records of a bound unit have the same fixed declarations. A placement
or layout rejection can be studied before the corresponding check passes.
-/

namespace Kernel.L3

def ProgramInventory (inv : Inventory) : Prop :=
  ∃ own : List (Modules.ModId × String × Decl),
    inv.decls = Prelude.decls ++ Host.decls ++ own.map fun (m, n, d) => (DeclId.program m n, d)

/-- Only a row with an inline and a cell-content form can omit its capacity. -/
def RuntimeForm (id : DeclId) : Prop :=
  ∃ r s, namedRow id [] = some r ∧ namedRow id [.lit 0] = some s ∧
    r.placement = .cellContent ∧ StorageCell.inline ∈ s.storage

def ConstScoped (nc : Nat) : CArg → Prop
  | .param k => k < nc
  | .op _ a b => ConstScoped nc a ∧ ConstScoped nc b
  | _ => True

def Scoped (nt nc : Nat) (t : Ty) : Prop :=
  (∀ k ∈ t.paramsIn, k < nt) ∧
  ∀ id ts cs, Ty.named id ts cs ∈ t.withArgs → ∀ a ∈ cs, ConstScoped nc a

/-- The projected domain for property queries. Full applications are
checked in written order before erasing their function arguments. -/
def Applied (inv : Inventory) (t : Ty) : Prop :=
  inv.Applies t ∧
  (∀ x ∈ t.withArgs, match x with
    | .int .. | .float _ => primTy x.text = some x
    | _ => True) ∧
  ∀ id ts cs, Ty.named id ts cs ∈ t.withArgs →
    ∃ d, inv.find? id = some d ∧ ts.length = d.tparams.length ∧
      (cs.length = d.cparams ∨ (cs = [] ∧ RuntimeForm id))

def Declarations (inv : Inventory) : Prop :=
  ProgramInventory inv ∧ inv.WellFormed ∧ (inv.decls.map fun x => x.1.text).Nodup ∧
    ∀ id d, (id, d) ∈ inv.decls → ∀ f ∈ d.allFields,
      Applied inv f.ty ∧ Scoped d.tparams.length d.cparams f.ty

/-- The domain of a type question can include a refused placement. -/
def ArgumentType (inv : Inventory) (ctx : List Bound) (nc : Nat) (t : Ty) : Prop :=
  Applied inv t ∧ Scoped ctx.length nc t

def Concrete (inv : Inventory) (t : Ty) : Prop :=
  Applied inv t ∧ Scoped 0 0 t ∧
    (∀ paged elem, Ty.run paged elem ∉ t.withArgs) ∧
    ∀ id ts cs, Ty.named id ts cs ∈ t.withArgs → ∀ c ∈ cs, ∃ n, c = .lit n

def CyclicBelow (inv : Inventory) (t : Ty) : Prop :=
  ∃ u, Reach (layoutStepTys inv) t u ∧ LayoutCycle inv u

/-- Concrete capacities are needed even in an element type obtained by
substituting into a field. Fixed-pair cells stop layout descent. -/
def Stored (inv : Inventory) (t : Ty) : Prop :=
  (∃ s, PlacementHolds inv t s) ∧
  ∀ u, Reach (layoutStepTys inv) t u → Concrete inv u

/-- A scope and an inventory made for the same declaration. -/
def CheckedScope (sc : NameScope) (inv : Inventory) : Prop :=
  sc.m ∈ sc.p.unitModules ∧ (sc.f, sc.d) ∈ moduleDecls sc.p sc.m ∧
  sc = NameScope.of sc.pr sc.l3 sc.p sc.m sc.f sc.d ∧
  recordLocalFaults sc.pr sc.l3 ((Modules.inventory sc.p sc.m).map Prod.snd) sc.d = [] ∧
  type6Inventory sc.pr sc.l3 sc.p sc.m = [] ∧ inv = Inventory.ofProgram sc.pr sc.l3 sc.p

/-- The source of the module assumptions, before entry-specific checks. -/
def ModulesPass (pr : Modules.Params) (l3 : L3Params) (sel : Modules.Select)
    (p : Modules.Program) (u : Modules.BoundUnit) : Prop :=
  Modules.SelectsByContent sel ∧
  Modules.boundUnit (p.typed pr l3) = .ok u ∧
  Modules.unitVerdicts pr sel (chapter6Judgments pr l3) (p.typed pr l3) u.modules [] = none

/-- Keep the graph check separate from layout and entry checks. -/
def PassesFN6 (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) : Prop :=
  ∀ m ∈ p.unitModules, ∀ x ∈ moduleStaged pr l3 p m, x.2.rule ≠ "FN-6"

def argumentFaults (sc : NameScope) : List Staged :=
  let inv := Inventory.ofProgram sc.pr sc.l3 sc.p
  argumentReports sc inv (typeDecl sc inv).1

/-- The separate module-wide check used in moduleStaged. -/
def bindingCycleFaults (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : Modules.ModId) : List Staged :=
  bindingCycles ((moduleDecls p m).map fun (f, d) => (NameScope.of pr l3 p m f d, d))

/-- Reports at a declaration before entry checks. In particular TYPE-9's
search found no rejection at any occurrence. The separate placement
theorem interprets that result. -/
structure DeclarationReports (sc : NameScope) : Prop where
  arguments : argumentFaults sc = []
  typing : (typeDecl sc (Inventory.ofProgram sc.pr sc.l3 sc.p)).1 = []
  slots : ∀ slot ∈ sc.d.constSlots sc, slot.faults = []
  type9 : let inv := Inventory.ofProgram sc.pr sc.l3 sc.p
          ∀ q s, (q, s) ∈ type9Questions sc (typeDecl sc inv).2 →
            (judgeType9 inv [q]).toRejection s = none

/-- The source module's checks, before typing extended its uses. -/
structure ModuleReports (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (m : Modules.ModId) : Prop where
  aliases : Modules.mod4 pr p m = []
  access : Modules.mod5 p m = []
  prefixes : Modules.mod10StdPrefix p m = []
  paths : ∀ f ∈ p.recordsOf m, ∀ use ∈ (p.view f).uses, ∀ dom q,
    use.kind = .path dom q →
    Modules.mod5Path p m f dom q use.site = none ∧ (q.root = .std → m.pkg ≠ p.stdRoot)
  inventory : type6Inventory pr l3 p m = []
  staged : moduleStaged pr l3 p m = []
  cycles : bindingCycleFaults pr l3 p m = []
  declarations : ∀ f d, (f, d) ∈ moduleDecls p m →
    DeclarationReports (NameScope.of pr l3 p m f d)

def OriginalReports (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (u : Modules.BoundUnit) : Prop :=
  ∀ m ∈ p.unitModules, m ∈ u.modules ∧ ModuleReports pr l3 p m

def BindingTarget (sc : NameScope) (q : Modules.Path) (dst : NameScope) : Prop :=
  ∃ r i, groupTarget sc none (sc.d.sitesAt 0 0 sc.d.site).argument q = some (.iface r i) ∧
    scopeOf sc r i = some dst

/-- A qualified path can fail outside chapter 6. The absence of a local
report alone does not show that a constructor was resolved. -/
def InitializersResolved (sc : NameScope) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  ∀ c ∈ sc.d.initializerCalls, ∃ id v,
    (Id.run ((resolveCallee cx none c).run {})).1 = some (.construct id v)

/-- MOD-5 supplies qualified lookups that have no chapter 6 report.
These premises identify declarations without assuming argument kinds
or the values of const arguments. -/
def ArgumentNamesResolved (sc : NameScope) : Prop :=
  (∀ q items, sc.d.bindsTo = some (q, items) → ∃ dst, BindingTarget sc q dst) ∧
  (∀ (root j : Nat) pt w s q k, sc.d.constRoots[root]? = some (pt, w, s) →
    w[j]? = some (Modules.WTok.name q k) → (j ≠ 0 ∨ sc.d.isTypeRoot root = true) →
    groupTarget sc pt s q = none → lookup sc (typeNameUse q pt s) ≠ .error .qualified) ∧
  (∀ pt s q k rest, (pt, s, q, k, rest) ∈ rawTokens sc.d →
    lookup sc (fnArgUse q pt s) ≠ .error .qualified) ∧
  ∀ e ∈ sc.d.entries, lookup sc (fnArgUse e.fn none e.site) ≠ .error .qualified

/-- Expansion can read other bindings, including their entry arguments. -/
def ArgumentsPass (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) : Prop :=
  ∀ m ∈ p.unitModules, type6Inventory pr l3 p m = [] ∧ bindingCycleFaults pr l3 p m = [] ∧
    ∀ f d, (f, d) ∈ moduleDecls p m →
      let sc := NameScope.of pr l3 p m f d
      InitializersResolved sc ∧ ArgumentNamesResolved sc ∧ argumentFaults sc = []

def Formed (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  Declarations inv ∧ ArgumentsPass pr l3 p

/-- FN-6 is judged on the graph of the written applications, which
WrittenEdges relates to the module report only for a program whose
arguments all expand (Formed). -/
def Regular (inv : Inventory) : Prop :=
  Declarations inv ∧ ∃ pr l3 p, inv = Inventory.ofProgram pr l3 p ∧ Formed pr l3 p ∧ PassesFN6 pr l3 p

/-- Retain the ordinal in allFields. Two variants may use the same
field spelling. The ordinal also indexes the source fields in that order. -/
structure LayoutStep where
  owner : Ty
  index : Nat
  child : Ty

def LayoutTrace (inv : Inventory) (start : Ty) : List LayoutStep → Ty → Prop
  | [], t => start = t
  | s :: ss, t =>
    s.owner = start ∧ (∃ name, (layoutFieldSteps inv start)[s.index]? = some (s.child, name)) ∧
    LayoutTrace inv s.child ss t

def cycleNames (steps : List LayoutStep) : List String :=
  steps.filterMap fun s => match s.owner with
    | .named id _ _ => some id.text
    | _ => none

def NamesNominal (sc : NameScope) (f : Modules.FieldView) (id : DeclId) : Prop :=
  ∃ q k, Modules.WTok.name q k ∈ f.ty ∧
    match lookup sc (typeNameUse q none f.site) with
    | .ok (.target (.decl r _) _) => id = DeclId.ofRef r
    | .ok (.target (.prelude n _) _) => id = .prelude n
    | _ => False

/-- Match the ordinal used by elaborate and Decl.allFields. Resolve
names before substitution so that a field written T is ineligible. -/
def CycleField (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (steps : List LayoutStep) (m : Modules.ModId) (file : Modules.FileId)
    (f : Modules.FieldView) : Prop :=
  ∃ d, (m, file, d) ∈ p.nominals ∧
    let fs := d.fields.filter (!·.payload) ++
      d.variants.flatMap fun v => d.fields.filter (·.variant == some v)
    (∃ s ∈ steps, ∃ ts cs, s.owner = .named (.program m d.name) ts cs ∧ fs[s.index]? = some f) ∧
    ∃ s ∈ steps, ∃ id ts cs, s.owner = .named id ts cs ∧
      NamesNominal (NameScope.of pr l3 p m file d) f id

def CycleReport (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (unit : Modules.BoundUnit) (m : Modules.ModId) (t : Ty) (r : Modules.Rejection) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  ∃ u path cycle file f, LayoutTrace inv t path u ∧ cycle ≠ [] ∧ LayoutTrace inv u cycle u ∧
    CycleField pr l3 p cycle m file f ∧
    (∀ n other g, CycleField pr l3 p cycle n other g →
      unit.ordinal file < unit.ordinal other ∨
      (unit.ordinal file = unit.ordinal other ∧ f.site.start ≤ g.site.start)) ∧
    r = condRej "TYPE-2" 4 f.site (cycleNames cycle)

end Kernel.L3
