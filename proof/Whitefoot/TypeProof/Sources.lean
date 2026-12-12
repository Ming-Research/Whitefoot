import Whitefoot.TypeProof.Dependencies

/-! # Sources of the premises supplied to type and instance judgments -/

namespace Kernel
namespace L3
open Modules (Program Params Site Inst DeclRef TyRef)

def OwnHeap (inv : Inventory) (t : Ty) : Prop :=
  let storage := (rowOf inv t).storage
  .cell ∈ storage ∨ .inACell ∈ storage ∨ .inACellWithPages ∈ storage

def ContainsHeap (inv : Inventory) (t : Ty) : Prop :=
  ∃ u, OwnedPart inv t u ∧ OwnHeap inv u

def decode (inv : Inventory) (r : TyRef) : Option Ty :=
  match Ty.ofTyRef inv 0 (r.length + 1) r with
  | some (t, []) => some t
  | _ => none

/-- The two L13 inputs supplied by TYPE-12. Only decoded types are
queried on the typed view. Handles lead to separate roots. -/
def withRows (inv : Inventory) (pr : Params) : Params :=
  { pr with
    ownStorageOnHeap := fun r => (decode inv r).any fun t =>
      (rowOf inv t).storage.any fun c => c == .cell || c == .inACell || c == .inACellWithPages
    partStep := fun r => (decode inv r).toList.flatMap fun t =>
      (ownedStepTys inv t).map (Ty.toTyRef 0) }

def UsesRows (pr : Params) (inv : Inventory) : Prop :=
  pr.ownStorageOnHeap = (withRows inv pr).ownStorageOnHeap ∧
  pr.partStep = (withRows inv pr).partStep

/-- Owned parameters, results and bindings include the values released
at scope exit. Also include intermediate operands and unbound results. -/
def ValueType (cx : TCtx) (t : Ty) : Prop :=
  (∃ place, (t, place) ∈ fnPlaces cx) ∨
  ∃ i : Nat, ∃ stmt, cx.sc.d.stmts[i]? = some stmt ∧
    ((∃ e ∈ stmt.exprs,
      (Id.run ((exprTy cx (some i) e).run {})).1 = some (.owned t) ∨
      ∃ a ∈ e.atoms, (Id.run ((atomTy cx (some i) a).run {})).1 = some (.owned t)) ∨
    ∃ c ∈ stmt.calls, ∃ rs, (Id.run ((callTy cx (some i) c).run {})).1.1 = some rs ∧ .owned t ∈ rs)

def AtInstance (i : Instance) (t : Ty) : Ty :=
  t.subst (typeParts i.args) (constants i.args)

def TypeRoot (pr : Params) (l3 : L3Params) (p : Program) (i : Instance) (t : Ty) : Prop :=
  ∃ sc w, Defined pr l3 p i.fn sc ∧
    ValueType (typeDecl sc (Inventory.ofProgram pr l3 p)).2 w ∧ t = AtInstance i w

/-- The connection is on the same instance key throughout. Calls
include a site, while successors forget the site and remove duplicates. -/
def ViewOf (enc : Encoding) (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  let typed := p.typed pr l3
  let inv := Inventory.ofProgram pr l3 p
  ∀ r, Entry pr l3 p r → ∀ i, Reachable pr l3 p r i →
    let key := enc.pack i
    closedArgs i.args = true ∧
    (∀ sc, Defined pr l3 p i.fn sc →
      i.args.map Argument.kind = header sc ∧ fullList sc [] i.args = true) ∧
    (∀ d, Needed pr l3 p i d → fullArgument d.scope [] d.term = true) ∧
    (∀ t ∈ typeParts i.args, Applied inv t) ∧
    (∀ j site, Modules.CallStep.inst j site ∈ Modules.callsOf pr typed key ↔
      ∃ dst, Requests pr l3 p i dst site ∧ j = enc.pack dst) ∧
    (∀ ref, ref ∈ Modules.typesOf typed key ↔
      ∃ t, TypeRoot pr l3 p i t ∧ ref = t.toTyRef 0)

/-- The layout domain is needed only after the checks at the module
and concrete instance have both passed. -/
def SuccessfulRoots (enc : Encoding) (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  ∀ r, Entry pr l3 p r → ∀ i, Reachable pr l3 p r i →
    chapter6InstanceCheck pr l3 (p.typed pr l3) (enc.pack i) = [] →
    ∀ t, TypeRoot pr l3 p i t → Stored inv t ∧ Concrete inv t ∧ ¬ CyclicBelow inv t

def ScopeTypes (sc : NameScope) (inv : Inventory) : Prop :=
  let cx := (typeDecl sc inv).2
  let ctx := boundsOf sc sc.d
  let nc := (constBinders sc.d.header.generics).length
  (∀ t, ValueType cx t → ArgumentType inv ctx nc t) ∧
  (∀ q s, (q, s) ∈ type9Questions sc cx →
    ∀ t, q.placed = .value t → ArgumentType inv ctx nc t ∧ PlacementHolds inv t q.site) ∧
  (∀ c ty pt site, (c, ty, pt, site) ∈ sc.d.constArgs sc →
    ∀ a, elabConst sc pt site c = .ok a → ConstScoped nc a)

end L3

/-- Even when a work queue is too short, its one-step projections must
agree with Storage and Parts on each complete encoding. -/
def HeapProjection : Prop :=
  ∀ inv pr r t, L3.decode inv r = some t →
    let params := L3.withRows inv pr
    (params.ownStorageOnHeap r = true ↔ L3.OwnHeap inv t) ∧
    params.partStep r = (ownedStepTys inv t).map (Ty.toTyRef 0)

/-- The fixed declarations and unique lookup come from the record
inventory. Typing separately establishes scope and application. -/
def InventorySources : Prop :=
  (∀ pr l3 p, L3.ProgramInventory (Inventory.ofProgram pr l3 p)) ∧
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    let inv := Inventory.ofProgram pr l3 p
    (inv.decls.map Prod.fst).Nodup ∧
    (inv.decls.map fun x => x.1.text).Nodup ∧
    (∀ id d, (id, d) ∈ inv.decls → inv.find? id = some d) ∧
    ∀ m ∈ p.unitModules, type6Inventory pr l3 p m = [] ∧ Modules.mod15 pr p m = [] ∧
      ∀ f d, (f, d) ∈ moduleDecls p m →
        recordLocalFaults pr l3 ((Modules.inventory p m).map Prod.snd) d = [] ∧
        L3.CheckedScope (NameScope.of pr l3 p m f d) inv

def InterfaceConstantsTyped : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    let inv := Inventory.ofProgram pr l3 p
    ∀ m ∈ p.unitModules,
      (∀ x ∈ interfaceConstEnv pr l3 p inv (p.records.length + 1) m, HasType inv x.2.1 x.2.2) ∧
      ∀ writes,
        let cp := constProgramOf pr l3 p inv m writes
        (∀ x ∈ cp.visible, HasType inv x.2.1 x.2.2) ∧
        (∀ c ∈ cp.items, L3.Applied inv c.ty)

/-- In particular, module acceptance supplies the FN-6 premise at
the original records. A leftover call in an empty body has no source.
The instance encoder is common to all programs and their consumers. -/
def TypedViewSources : Prop :=
  (∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    let inv := Inventory.ofProgram pr l3 p
    L3.Formed pr l3 p ∧ L3.PassesFN6 pr l3 p ∧ L3.Regular inv ∧
    (∀ e, L3.Selected pr l3 p e →
      let r := Modules.entryFunction (p.typed pr l3).ownRoot e
      L3.Entry pr l3 p r ∧ ∀ sc, L3.Defined pr l3 p r sc → L3.header sc = []) ∧
    ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      L3.ScopeTypes (NameScope.of pr l3 p m f d) inv) ∧
  ∃ enc, L3.EncodingFaithful enc ∧ ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    L3.ViewOf enc pr l3 p ∧ L3.SuccessfulRoots enc pr l3 p

end Kernel
