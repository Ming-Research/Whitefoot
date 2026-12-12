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

def Regular (inv : Inventory) : Prop :=
  Declarations inv ∧ ∃ pr l3 p, inv = Inventory.ofProgram pr l3 p ∧ PassesFN6 pr l3 p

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
    | .named (.program _ n) _ _ => some n
    | _ => none

def CycleField (m : Modules.ModId) (ds : List Modules.DeclView) (steps : List LayoutStep)
    (f : Modules.FieldView) : Prop :=
  (∃ s ∈ steps, ∃ d ∈ ds, ∃ ts cs, s.owner = .named (.program m d.name) ts cs ∧
    d.fields[s.index]? = some f) ∧
  f.ty.any (fun
    | .name q _ => (cycleNames steps).contains (q.comps.getLast?.getD "")
    | _ => false) = true

def CycleReport (inv : Inventory) (m : Modules.ModId) (ds : List Modules.DeclView)
    (t : Ty) (r : Modules.Rejection) : Prop :=
  ∃ u path cycle f, LayoutTrace inv t path u ∧ cycle ≠ [] ∧ LayoutTrace inv u cycle u ∧
    CycleField m ds cycle f ∧
    (∀ g, CycleField m ds cycle g → f.site.start ≤ g.site.start) ∧
    r = condRej "TYPE-2" 4 f.site (cycleNames cycle)

end Kernel.L3
