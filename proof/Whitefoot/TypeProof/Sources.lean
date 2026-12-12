import Whitefoot.TypeProof.Dependencies

/-! # Sources of the premises supplied to type and instance judgments -/

namespace Kernel
namespace L3
open Modules (Program Params Site Inst DeclRef TyRef Rejection)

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

/-- Include program types nested in inferred results, even below a
prelude wrapper. Their full keys come from the requests of this entry. -/
def rootNominals (t : Ty) : List Ty :=
  t.withArgs.filter fun
    | .named (.program _ _) _ _ => true
    | _ => false

/-- The connection is on the same instance key throughout. Calls
include a site, while successors forget the site and remove duplicates. -/
def ViewOf (enc : Encoding) (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  let typed := p.typed pr l3
  let inv := Inventory.ofProgram pr l3 p
  ∀ r, Entry pr l3 p r → ∀ i, Reachable pr l3 p r i →
    let key := enc.pack i
    closedArgs i.args = true ∧
    (∀ sc, Defined pr l3 p i.fn sc ∨ boundaryScope pr l3 p i.fn = some sc →
      i.args.map Argument.kind = header sc ∧ fullList sc [] i.args = true) ∧
    (∀ s a, Inferred pr l3 p i s a →
      ∃ sc, boundaryScope pr l3 p i.fn = some sc ∧ fullArgument sc [] a = true) ∧
    (∀ d, Requested pr l3 p i d → fullArgument d.scope [] d.term = true) ∧
    (∀ t, TypeRoot pr l3 p i t → ∀ x ∈ rootNominals t,
      ∃ a, Needed pr l3 p r a ∧ typePart a = some x) ∧
    (∀ t ∈ typeParts i.args, Applied inv t) ∧
    (∀ j site, Modules.CallStep.inst j site ∈ Modules.callsOf pr typed key ↔
      ∃ dst, Requests pr l3 p i dst site ∧ j = enc.pack dst) ∧
    (∀ ref, ref ∈ Modules.typesOf typed key ↔
      ∃ t, TypeRoot pr l3 p i t ∧ ref = t.toTyRef 0)

/-- The application immediately enclosing an argument. Headers inside a
written item have their own arity and can be followed by sibling tokens.
The record view stores the outer lists of calls, bindings and destructuring
separately from the name. A binding entry is already a WrittenItem. -/
def ConstApplication (sc : NameScope) (pt : Point) (s : Site) (head : Modules.WTok)
    (items : List Modules.TyW) : Prop :=
  (∃ w pre rest tail : Modules.TyW, WrittenItem sc pt s w ∧ w = pre ++ (head :: rest) ∧
    takeItems (rest.length + 1) items.length rest = some (items, tail)) ∨
  (∃ i c, (i, c) ∈ sc.d.writtenCalls ∧ pt = some i ∧ s = c.site ∧
    ((items = c.targs ∧ head = .fnArg c.callee items.length) ∨
     (items = c.bare ∧ head = .name c.callee items.length))) ∨
  (∃ q, sc.d.bindsTo = some (q, items) ∧ pt = none ∧ s = sc.d.site ∧ head = .name q items.length) ∨
  ∃ i : Nat, ∃ st q bs rest src moved, sc.d.stmts[i]? = some st ∧ pt = some i ∧ s = st.site ∧
    st.kind = .letDestr q items bs rest src moved ∧ head = .name q items.length

/-- Read the receiving declaration through L13, independently of the
collector's traversal. The only prelude nominal const slots are capacities. -/
def ReceivesConst (sc : NameScope) (dom : Modules.Domain) (q : Modules.Path) (j : Nat) (ty : Ty) : Prop :=
  match Modules.resolvePath sc.pr sc.p sc.m sc.f dom q with
  | some (.decl r d) =>
    ∃ dst name, scopeOf sc r d = some dst ∧
      (expandParams dst d.header.generics)[j]? = some (XParam.c name ty)
  | some (.prelude n _) =>
    if dom == .typeName then
      ∃ d, (DeclId.prelude n, d) ∈ Prelude.decls ∧ d.tparams.length ≤ j ∧
        j < d.tparams.length + d.cparams ∧ ty = Ty.u64
    else ∃ sig name, sc.l3.prelSig n = some sig ∧
      (expandParams sc sig.generics)[j]? = some (XParam.c name ty)
  -- MOD-4 permits an alias of a variant only for a nongeneric enum.
  | some (.variant ..) | some (.module _) | none => False

/-- Only the earlier siblings in this list contribute to the receiver
position. FN-3 can expand one of them to several parameters. -/
def WrittenConst (sc : NameScope) (c : Modules.ConstW) (ty : Ty) (pt : Point) (s : Site) : Prop :=
  ∃ prior later : List Modules.TyW, ∃ xs head,
    let items := prior ++ [[Modules.WTok.const c]] ++ later
    ConstApplication sc pt s head items ∧ Expands sc pt s prior xs ∧
    ∃ q, (head = .fnArg q items.length ∧ ReceivesConst sc .callable q xs.length ty) ∨
         (head = .name q items.length ∧ ReceivesConst sc .typeName q xs.length ty)

/-- The template itself and each introduced interface supply separate
sources. FN-3's ordered forwarding determines the member substitution. -/
def ConstContext (sc : NameScope) (ρ : List CArg) (src : NameScope) (σ : List CArg) : Prop :=
  (src = sc ∧ σ = ρ) ∨
  ∃ gi : Nat, ∃ g r, sc.d.header.generics[gi]? = some g ∧ g.kind = "interface" ∧
    groupScope sc g = some (r, src) ∧ σ = (constants (forwards sc gi g)).map (CArg.subst ρ)

/-- Field faults depend only on the instantiated declaration. Attach a
request to the report after choosing one visit for this key. -/
def nominalFaults (inv : Inventory) (d : NominalDemand) : List Rejection :=
  let sc := d.scope
  let ρ := constants d.args
  let fields := sc.d.fields.filterMap fun f =>
    let t := (elabTy! sc none f.ty).subst (typeParts d.args) ρ
    let place := if f.payload then ValuePlace.payloadField else ValuePlace.field
    (judgeType9 inv [⟨.value t, place, .targ⟩]).toRejection f.site
  constQuestions sc ρ ++ fields

/-- A caller may infer a type from a successor whose concrete field
check fails. Only success across this entry justifies layout queries. -/
def EntrySuccess (enc : Encoding) (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Prop :=
  ∀ i, Reachable pr l3 p r i →
    chapter6InstanceCheck pr l3 (p.typed pr l3) (enc.pack i) = [] ∧
    ∀ d, Requested pr l3 p i d → nominalFaults (Inventory.ofProgram pr l3 p) d = []

def SuccessfulRoots (enc : Encoding) (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  ∀ r, Entry pr l3 p r → EntrySuccess enc pr l3 p r → ∀ i, Reachable pr l3 p r i →
    ∀ t, TypeRoot pr l3 p i t → Stored inv t ∧ Concrete inv t ∧ ¬ CyclicBelow inv t

def ScopeTypes (sc : NameScope) (inv : Inventory) : Prop :=
  let cx := (typeDecl sc inv).2
  let ctx := boundsOf sc sc.d
  let nc := (constBinders sc.d.header.generics).length
  (∀ t, ValueType cx t → ArgumentType inv ctx nc t) ∧
  (∀ q s, (q, s) ∈ type9Questions sc cx →
    ∀ t, q.placed = .value t → ArgumentType inv ctx nc t ∧ PlacementHolds inv t q.site) ∧
  (∀ c ty pt site, WrittenConst sc c ty pt site →
    ∃ a, elabConst sc pt site c = .ok a ∧ ConstScoped nc a)

/-- MOD-9 checks freshness and the registered module during graph
formation. Entry independence does not assume successful resolution,
module verdicts or instance checks. -/
def GraphForms (p : Program) : Prop :=
  match p.main with
  | .bundle _ => True
  | .graph root => ∃ w, Modules.graphFormation p root = .ok w

def EntryViewsIndependent (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  ∀ es,
    let q := Modules.withEntries p es
    GraphForms p → GraphForms q →
    Inventory.ofProgram pr l3 p = Inventory.ofProgram pr l3 q ∧
    q.typed pr l3 = Modules.withEntries (p.typed pr l3) es ∧
    Modules.boundUnit (p.typed pr l3) = Modules.boundUnit (q.typed pr l3)

def EntryJudgmentsIndependent (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  ∀ es,
    let q := Modules.withEntries p es
    GraphForms p → GraphForms q →
    ∀ j ∈ chapter6Judgments pr l3, ∀ m, j.judge (q.typed pr l3) m = j.judge (p.typed pr l3) m

end L3

/-- #1057. Cover every written token, recover its receiving type and
account for every collected slot. The check at the writing site also
applies to programs that fail CONST-1 or never reach an entry. -/
def ConstArgumentSources : Prop :=
  ∀ pr l3 p, L3.ArgumentsPass pr l3 p →
    ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      let sc := NameScope.of pr l3 p m f d
      (∀ pt s w, L3.WrittenItem sc pt s w → ∀ c, Modules.WTok.const c ∈ w →
        ∃ ty, L3.WrittenConst sc c ty pt s) ∧
      (∀ c t pt s, (c, t, pt, s) ∈ d.constArgs sc ↔
        ∃ ty, t = some ty ∧ L3.WrittenConst sc c ty pt s) ∧
      ∀ c ty pt s, L3.WrittenConst sc c ty pt s →
        ∀ bad ∈ const1Faults sc c (some ty) pt s, bad ∈ moduleStaged pr l3 p m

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
  (∀ pr l3 p, L3.EntryViewsIndependent pr l3 p) ∧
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
