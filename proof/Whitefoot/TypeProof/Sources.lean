import Whitefoot.TypeProof.Dependencies
import Whitefoot.OpTable

/-! # Sources of the premises supplied to type and instance judgments -/

namespace Kernel
namespace L3
open Modules (Program Params Site Inst DeclRef TyRef Rejection)

/-- A PRE-1 result before substitution. Only the signature's own binders
can supply variable parts. Thus a program nominal at any depth must come
from a type actual, and literal substitution leaves no const expression. -/
def resultTemplate (inv : Inventory) (nt nc : Nat) (t : Ty) : Bool :=
  t.withArgs.all fun
    | .param k => decide (k < nt)
    | .run .. | .named (.program ..) .. => false
    | .named id ts cs fs =>
      (inv.find? id).any fun d =>
        ts.length == d.tparams.length &&
        (cs.length == d.cparams || (cs.isEmpty && hasRuntimeCapacity id)) &&
        (fs.isEmpty && d.fparams == 0) &&
        cs.all fun
          | .param k => decide (k < nc)
          | .lit n => decide (n < 2 ^ 64)
          | _ => false
    | x => primTy x.text == some x

/-- Read the results in the signature's own scope, where `callTy` and
`resultTemplates` read them. -/
def preludeResults (cx : TCtx) (n : String) (sig : Modules.Sig) : Bool :=
  let sc := preludeScope n sig
  sig.results.all fun x =>
    x.kind != "&" && (elabTy sc none default x.ty).toOption.any
      (resultTemplate cx.inv (typeBinders sig.generics).length (constBinders sig.generics).length)

/-- Check the inputs at the same uses as callTy and exprTy, each at the
operand list they pass: both infix operands, or every operand of an
operation call (`operandTypes`). A table disagreement is a failed premise
about the supplier, never a diagnostic. -/
def externalAt (cx : TCtx) (i : Nat) (e : Modules.ExprW) : Bool :=
  let pt := some i
  let operand := fun a => (Id.run ((atomTy cx pt a).run {})).1.bind MT.ownedTy?
  let agrees := fun name args ts =>
    cx.sc.l3.opResult name args ts == opRowType cx.inv cx.bounds name args ts
  match e with
  | .atom _ => true
  | .infix op l r _ =>
    match operand l, operand r with
    | some x, some y => agrees op [] [x, y]
    | _, _ => true
  | .call c =>
    match (Id.run ((resolveCallee cx pt c).run {})).1 with
    | some (.op n) =>
      -- callTy asks the supplier only for the list a complete expansion
      -- gives once it agrees with the family's arity.
      match (expandArgs cx.sc pt c.site c.targs).1.bind (operationTypes n), operandTypes cx pt c with
      | some args, some tys => agrees n args tys
      | _, _ => true
    | some (.prelude n) =>
      match cx.sc.l3.prelSig n with
      | some sig => preludeResults cx n sig
      | none => true
    | _ => true

/-- CONST-1 reads the receiving header independently of the result
template. A literal has no name whose type could expose a noninteger
receiver. Include raw function arguments and introduced interfaces. -/
def integerReceivers (sc : NameScope) : Bool :=
  (sc.d.constSlots sc).all fun slot =>
    match slot.receiver with
    | some ty => ty.intRange?.isSome
    | none => true

def externalResults (pr : Params) (l3 : L3Params) (p : Program) : Bool :=
  let inv := Inventory.ofProgram pr l3 p
  p.unitModules.all fun m => (moduleDecls p m).all fun (f, d) =>
    let sc := NameScope.of pr l3 p m f d
    let cx := (typeDecl sc inv).2
    integerReceivers sc && (d.header.generics.all fun g =>
      g.kind != "interface" || (groupScope sc g).toList.all fun (_, src) => integerReceivers src) &&
    (Modules.indexed d.stmts).all fun (i, s) => s.exprs.all (externalAt cx i)

def ExternalResults (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  externalResults pr l3 p = true

/-- The receivers of a unit declaration's const slots, and of each
interface it introduces, are integer types. -/
theorem ExternalResults.receivers {pr : Params} {l3 : L3Params} {p : Program}
    (h : ExternalResults pr l3 p) {m f d} (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m) :
    integerReceivers (NameScope.of pr l3 p m f d) = true ∧
      ∀ g ∈ d.header.generics, g.kind = "interface" → ∀ r src,
        groupScope (NameScope.of pr l3 p m f d) g = some (r, src) → integerReceivers src = true := by
  unfold ExternalResults externalResults at h
  have each := List.all_eq_true.mp (List.all_eq_true.mp h m hm) (f, d) hd
  simp only [Bool.and_eq_true, List.all_eq_true] at each
  obtain ⟨⟨own, groups⟩, _⟩ := each
  refine ⟨own, fun g hg kind r src get => ?_⟩
  have one := groups g hg
  simp [kind, get] at one
  exact one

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
  t.subst (typeParts i.args) (constants i.args) (fnParts i.args)

def TypeRoot (pr : Params) (l3 : L3Params) (p : Program) (i : Instance) (t : Ty) : Prop :=
  ∃ sc w, Defined pr l3 p i.fn sc ∧
    ValueType (typeDecl sc (Inventory.ofProgram pr l3 p)).2 w ∧ t = AtInstance i w

/-- Include program types nested in inferred results, even below a
prelude wrapper. Their full keys come from the requests of this entry. -/
def rootNominals (t : Ty) : List Ty :=
  t.withArgs.filter fun
    | .named (.program _ _) _ _ _ => true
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
    (∀ t ∈ keyTypes i.args, Applied inv t) ∧
    (∀ j site, Modules.CallStep.inst j site ∈ Modules.callsOf pr typed key ↔
      ∃ dst, Requests pr l3 p i dst site ∧ j = enc.pack dst) ∧
    (∀ ref, ref ∈ Modules.typesOf typed key ↔
      ∃ t, TypeRoot pr l3 p i t ∧ ref = t.toTyRef 0) ∧
    key = encoding.pack i

/-- A call site can name several instances. The forward key keeps the
same requester at its row even when the typed calls admit several views. -/
theorem ViewOf.agree {enc enc' : Encoding} {pr : Params} {l3 : L3Params}
    {p : Program} {r : Modules.DeclRef} {i : Instance}
    (v : ViewOf enc pr l3 p) (w : ViewOf enc' pr l3 p)
    (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i) : enc.pack i = enc'.pack i :=
  (v r entry i reach).2.2.2.2.2.2.2.2.trans (w r entry i reach).2.2.2.2.2.2.2.2.symm

/-- Select an application by its root and head token. A nested FN-3
group contributes to the enclosing header. The interface application
that declares a binding has its own header at the root. -/
def ConstApplication (sc : NameScope) (root head : Nat) (pt : Point) (s : Site)
    (dom : Modules.Domain) (q : Modules.Path) (items : List Modules.TyW) : Prop :=
  ∃ w pre rest tail : Modules.TyW, sc.d.constRoots[root]? = some (pt, w, s) ∧
    pre.length = head ∧ takeItems (rest.length + 1) items.length rest = some (items, tail) ∧
    ((dom = .callable ∧ w = pre ++ (Modules.WTok.fnArg q items.length :: rest)) ∨
     (dom = .typeName ∧ w = pre ++ (Modules.WTok.name q items.length :: rest) ∧
       (head = 0 ∨ groupTarget sc pt s q = none)))

/-- Follow one const position through the written list. Earlier siblings
advance by their full expansion. A binding changes the writing scope
and root. Its use still occupies one token in the caller. -/
inductive SuppliesConst (a : ConstSlot) :
    NameScope → Point → Site → Nat → Nat → List Modules.TyW → Nat → Nat → Prop where
  | direct (sc pt s root tok rest) :
      a.source = sc → a.point = pt → a.origin = (root, tok) →
      SuppliesConst a sc pt s root tok ([.const a.value] :: rest) 0 tok
  | later (sc pt s root tok it rest xs j useTok) :
      Expands sc pt s [it] xs →
      SuppliesConst a sc pt s root (tok + it.length) rest j useTok →
      SuppliesConst a sc pt s root tok (it :: rest) (xs.length + j) useTok
  | forward (sc pt s root tok q r iface gi g) (args : List Modules.TyW) (j : Nat) (rest) :
      groupTarget sc pt s q = some (.iface r iface) → introductionOf sc r args = some (gi, g) →
      args[j]? = some [.const a.value] → a.source = sc → a.point = pt →
      a.origin = (root, tok + 1 + j) →
      SuppliesConst a sc pt s root tok ((.name q args.length :: args.flatten) :: rest) j (tok + 1 + j)
  | binding (sc pt s root tok q r b src target args rest j inner) :
      groupTarget sc pt s q = some (.binding r b) → scopeOf sc r b = some src →
      b.bindsTo = some (target, args) →
      SuppliesConst a src none b.site 0 1 args j inner →
      SuppliesConst a sc pt s root tok ([.name q 0] :: rest) j tok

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
      (expandParams (preludeScope n sig) sig.generics)[j]? = some (XParam.c name ty)
  -- MOD-4 permits an alias of a variant only for a nongeneric enum.
  | some (.variant ..) | some (.module _) | none => False

/-- Identity is the application and its expanded position. The use
span fixes the semantic diagnostic, the source fixes name lookup. -/
def WrittenConst (sc : NameScope) (a : ConstSlot) (ty : Ty) : Prop :=
  a.receiver = some ty ∧ ∃ pt s dom q items,
    ConstApplication sc a.root a.head pt s dom q items ∧
    SuppliesConst a sc pt s a.root (a.head + 1) items a.position a.token ∧
    a.sites = sc.d.sitesAt a.root a.token s ∧ ReceivesConst sc dom q a.position ty

/-- A failed name lookup is visible before there is an expanded list,
a receiving parameter or a value for either operand. -/
def ConstLookups (sc : NameScope) (errors : List Staged) : Prop :=
  ∀ (root tok : Nat) pt w s c, sc.d.constRoots[root]? = some (pt, w, s) →
    w[tok]? = some (Modules.WTok.const c) →
    let sites := sc.d.sitesAt root tok s
    ∀ n site, ((c.left = .name n ∧ site = sites.left.getD sites.argument) ∨
      (∃ op mode, c.op = some (op, mode, .name n) ∧ site = sites.right.getD sites.argument)) →
      let u := constNameUse n pt site
      ∀ miss, lookup sc u = .error miss →
        ∃ r, missRejection u miss = some r ∧ (Modules.Stage.resolution, r) ∈ errors

/-- The value of a literal or a named const that lies outside `u64`. -/
def outsideTerm (a : ConstSlot) (t : Modules.CTerm) : Option Int :=
  (ctermInt a.source a.point a.sites.argument t).bind fun v =>
    if 0 ≤ v ∧ v < 2 ^ 64 then none else some v

/-- Independently require the diagnostics that can be decided at
formation. Resolution is checked even when there is no receiver.
A symbolic argument reports its first term outside `u64` here. Its
divisor, its operation's value and the receiver's range await
substitution. -/
def WrittenReports (a : ConstSlot) (ty : Ty) (errors : List Staged) : Prop :=
  let site := a.sites.argument
  let c := a.value
  let terms := c.left :: (c.op.map (·.2.2)).toList
  let mismatch : Option (String × Ty) := terms.findSome? fun t =>
    match t, ctermTy a.source a.point site t with
    | .name n, some tt => if tt == ty then none else some (n, tt)
    | _, _ => none
  let mode := (c.op.map (·.2.1)).getD ""
  if mode != "" then
    (Modules.Stage.semantic, condRej "CONST-1" 2 (a.sites.operator.getD site)
      [(c.op.map (·.1)).getD "", mode]) ∈ errors
  else match mismatch with
    | some (n, tt) => (Modules.Stage.semantic, condRej "CONST-1" 3 site [n, tt.text, ty.text]) ∈ errors
    | none =>
      (∀ arg fault, elabConst a.source a.point site c = .ok arg → arg.closed = true →
        evalConstArg (some ty) (constNameInt a.source a.point site) arg = some (.error fault) →
        (Modules.Stage.semantic, condRej "CONST-1" 4 site (c.spelling :: fault.payload)) ∈ errors) ∧
      ∀ v, terms.any (ctermSymbolic a.source a.point site) = true → terms.findSome? (outsideTerm a) = some v →
        (Modules.Stage.semantic, condRej "CONST-1" 4 site [c.spelling, toString v, Ty.u64.text]) ∈ errors

def constNominalUse (q : Modules.Path) (pt : Point) : NameUse :=
  let u := typeNameUse q pt default
  { u with admits := .interface :: u.admits }

/-- Compare the targets selected for the application head before reading
any parameters. A local type parameter can compete with an interface
alias in TYPE-6 even when L13 resolves the alias. -/
def ConstHeadAgrees (sc : NameScope) (pt : Point) (s : Site) (dom : Modules.Domain)
    (q : Modules.Path) : Prop :=
  let u := if dom == .typeName then constNominalUse q pt else fnArgUse q pt s
  ∃ t cls, Modules.resolvePath sc.pr sc.p sc.m sc.f dom q = some t ∧
    lookup sc u = .ok (.target t cls)

/-- A forwarding use writes one token per binder in introduction order. -/
def binderItem (n : String) : Modules.TyW :=
  if Modules.isTypeId n then [.name ⟨.here, [n]⟩ 0] else [.const { left := .name n }]

def ForwardedNames (sc : NameScope) (pt : Point) (g : Modules.Generic) : Prop :=
  ∀ n ∈ g.binders, Modules.isTypeId n = false →
    ∃ l, lookup sc (constNameUse n pt default) = .ok (.local l)

/-- The same finite cover used by the full argument reader, including
distinct scopes of a declaration in a shared record. -/
abbrev constDeclarations := FullArguments.keys

/-- Local FN-3 inputs along the binding paths of a written list. Each
descent removes every copy of the key it visits, so a path never returns
to a binding it has read. Siblings may use it again.
Expands.atom already excludes an ordinary reading of a group. -/
inductive ConstSourceInputs : NameScope → Point → List FullArguments.Key →
    List Modules.TyW → Prop where
  | nil {sc pt ds} : ConstSourceInputs sc pt ds []
  | ordinary {sc pt ds it rest} :
      (∀ q k ts, it = Modules.WTok.name q k :: ts → groupTarget sc pt default q = none) →
      ConstSourceInputs sc pt ds rest → ConstSourceInputs sc pt ds (it :: rest)
  | forward {sc pt ds q r iface gi g args rest} :
      groupTarget sc pt default q = some (.iface r iface) →
      introductionOf sc r args = some (gi, g) →
      args = g.binders.map binderItem → ForwardedNames sc pt g →
      ConstSourceInputs sc pt ds rest →
      ConstSourceInputs sc pt ds ((.name q args.length :: args.flatten) :: rest)
  | binding {sc pt ds q r b src target args rest} :
      groupTarget sc pt default q = some (.binding r b) →
      scopeOf sc r b = some src → b.bindsTo = some (target, args) →
      (∃ ir iface cls, groupTarget src none default target = some (.iface ir iface) ∧
        lookup src (constNominalUse target none) = .ok (.target (.decl ir iface) cls)) →
      FullArguments.key src ∈ ds →
      ConstSourceInputs src none (ds.filter (· ≠ FullArguments.key src)) args →
      ConstSourceInputs sc pt ds rest →
      ConstSourceInputs sc pt ds ([.name q 0] :: rest)

/-- Direct and forwarded tokens keep their own check even if another
item fails. Bare tokens outside any argument position have no such use. -/
def ConstTokens (sc : NameScope) (pt : Point) (s : Site) (root head : Nat)
    (items : List Modules.TyW) : Prop :=
  let placed := fun tok c => ∃ a ∈ sc.d.constSlots sc,
    a.root = root ∧ a.head = head ∧ a.token = tok ∧ a.value = c
  ∀ (i : Nat) it, items[i]? = some it →
    let off := head + 1 + (items.take i).flatten.length
    (∀ c, it = [.const c] → placed off c) ∧
    ∀ q k ts r iface args gi g (j : Nat) c, it = .name q k :: ts →
      groupTarget sc pt s q = some (.iface r iface) →
      takeItems (ts.length + 1) k ts = some (args, []) →
      introductionOf sc r args = some (gi, g) → args[j]? = some [.const c] →
      placed (off + 1 + j) c

/-- Compare source, origin, use, position and sites before asking whether
the receiving parameter is a const. Only the typed specialization also
needs agreement about the final head. -/
def ConstExpansion (sc : NameScope) (errors : List Staged) (root head : Nat) (pt : Point)
    (s : Site) (dom : Modules.Domain) (q : Modules.Path) (items : List Modules.TyW)
    (xs : List Argument) : Prop :=
  let slots := sc.d.constSlots sc
  (∀ a : ConstSlot, a.root = root → a.head = head →
    (SuppliesConst a sc pt s root (head + 1) items a.position a.token ∧
      a.sites = sc.d.sitesAt root a.token s ↔ ∃ receiver, { a with receiver } ∈ slots)) ∧
  (∀ (j : Nat) c, xs[j]? = some (.constant c) →
    ∃ a ∈ slots, a.root = root ∧ a.head = head ∧ a.position = j ∧
      elabConst a.source a.point a.sites.argument a.value = .ok c) ∧
  (ConstHeadAgrees sc pt s dom q → ∀ (a : ConstSlot) ty, a.root = root → a.head = head →
    (a ∈ slots ∧ a.receiver = some ty ↔ WrittenConst sc a ty) ∧
    (WrittenConst sc a ty → WrittenReports a ty errors))

/-- Keys and written positions survive partial applications. Receiver
agreement and complete expansion have separate input conditions. -/
def ConstCoverage (sc : NameScope) (errors : List Staged) : Prop :=
  let slots := sc.d.constSlots sc
  (slots.map fun a => (a.root, a.head, a.position)).Nodup ∧
  (∀ a ∈ slots, ∀ ty, a.receiver = some ty → WrittenReports a ty errors) ∧
  ∀ root head pt s dom q items, ConstApplication sc root head pt s dom q items →
    ConstTokens sc pt s root head items ∧
    (ConstHeadAgrees sc pt s dom q → ∀ a ∈ slots, a.root = root → a.head = head →
      ∀ ty, a.receiver = some ty ↔ ReceivesConst sc dom q a.position ty) ∧
    (ConstSourceInputs sc pt (constDeclarations sc.p) items → ∀ xs, Expands sc pt s items xs →
      ConstExpansion sc errors root head pt s dom q items xs)

/-- Declaration facts for one argument of an application, symbolic or
closed (#1379, #1318). The collector can report an arithmetic fault even
with no receiver. Read the parameter at that position independently from
the declaration. -/
def ConstApplicationFacts (sc : NameScope) : Prop :=
  ∀ (slot : ConstSlot) a,
    elabConst slot.source slot.point slot.sites.argument slot.value = .ok a →
    (slot ∈ sc.d.constSlots sc ∨ ∃ ty, WrittenConst sc slot ty) →
    ∀ pt s dom q items, ConstApplication sc slot.root slot.head pt s dom q items →
      ConstHeadAgrees sc pt s dom q ∧
      ConstSourceInputs sc pt (constDeclarations sc.p) items ∧
      (∃ xs, Expands sc pt s items xs) ∧
      (slot ∈ sc.d.constSlots sc → ∃ ty, ReceivesConst sc dom q slot.position ty)

def ConstApplications (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
    ConstApplicationFacts (NameScope.of pr l3 p m f d)

/-- The template itself and each introduced interface supply separate
sources. FN-3's ordered forwarding determines the member substitution. -/
def ConstContext (sc : NameScope) (ρ : List CArg) (src : NameScope) (σ : List CArg) : Prop :=
  (src = sc ∧ σ = ρ) ∨
  ∃ gi : Nat, ∃ g r, sc.d.header.generics[gi]? = some g ∧ g.kind = "interface" ∧
    groupScope sc g = some (r, src) ∧ σ = (constants (forwards sc gi g)).map (CArg.subst ρ)

/-- The elaboration of a written const argument of a unit declaration
with no generic parameters, which the empty substitution instantiates,
and each operand of such an expression. -/
inductive ClosedConst (pr : Params) (l3 : L3Params) (p : Program) : CArg → Prop where
  | written (m f d slot ty c) : m ∈ p.unitModules → (f, d) ∈ moduleDecls p m →
      d.header.generics = [] → WrittenConst (NameScope.of pr l3 p m f d) slot ty →
      elabConst slot.source slot.point slot.sites.argument slot.value = .ok c → ClosedConst pr l3 p c
  | left (o x y) : ClosedConst pr l3 p (.op o x y) → ClosedConst pr l3 p x
  | right (o x y) : ClosedConst pr l3 p (.op o x y) → ClosedConst pr l3 p y

/-- Where a const of an expanded use of `sc` comes from: a parameter of
`sc`; the elaboration of one of its written const arguments; the
elaboration of a written const argument of an introduced interface,
substituted by that introduction's forwarding; a const of a declaration
with no parameters, alone or, read in an introduced interface, substituted
by its forwarding; or an operand of one of these. The cases follow the
two branches of `ConstContext` and the empty vector. A member's signature
names a binding's consts in the interface's scope, and the forwarding folds
an operation over two literals, so the substituted closed const is a
source of its own (#1553, `Fixtures/ConstsTracedProbe.lean`). -/
inductive ConstFrom (sc : NameScope) : CArg → Prop where
  | param (k : Nat) : ConstFrom sc (.param k)
  | written (slot ty c) : WrittenConst sc slot ty →
      elabConst slot.source slot.point slot.sites.argument slot.value = .ok c → ConstFrom sc c
  | member (gi g r src slot ty c) : sc.d.header.generics[gi]? = some g → g.kind = "interface" →
      groupScope sc g = some (r, src) → WrittenConst src slot ty →
      elabConst slot.source slot.point slot.sites.argument slot.value = .ok c →
      ConstFrom sc (c.subst (constants (forwards sc gi g)))
  | memberClosed (gi g r src c) : sc.d.header.generics[gi]? = some g → g.kind = "interface" →
      groupScope sc g = some (r, src) → ClosedConst sc.pr sc.l3 sc.p c →
      ConstFrom sc (c.subst (constants (forwards sc gi g)))
  | closed (c) : ClosedConst sc.pr sc.l3 sc.p c → ConstFrom sc c
  | left (o x y) : ConstFrom sc (.op o x y) → ConstFrom sc x
  | right (o x y) : ConstFrom sc (.op o x y) → ConstFrom sc y

/-- Field faults depend only on the instantiated declaration. Attach a
request to the report after choosing one visit for this key. -/
def nominalFaults (inv : Inventory) (d : NominalDemand) : List Rejection :=
  let sc := d.scope
  let ρ := constants d.args
  constQuestions sc ρ ++ placementReports inv (nominalPlacementQuestions sc (typeParts d.args) ρ (fnParts d.args))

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

/-- Read the written element of a run independently of the whole type.
`referentBody` strips a named run only at arity one. The remaining
tokens must give the actual element, even when `namedTy` would recover
with `unit` or discard extra arguments. TYPE-8 requires ordinary elements. -/
def SignatureType (inv : Inventory) (sc : NameScope) (ref : Bool) (w : Modules.TyW) : Prop :=
  ∃ t, elabTy sc none default w = .ok t ∧ argumentForms inv t = [] ∧
    (match t with
     | .run _ e => ref = true ∧ elabTy sc none default (referentBody sc none default w) = .ok e
     | _ => True) ∧
    ArgumentType inv (boundsOf sc sc.d) (constBinders sc.d.header.generics).length t

/-- Both `paramMT` and `expandParams` read types in the prelude signature.
Require successful elaboration before either can recover with `unit`. -/
def SignatureTypes (inv : Inventory) (n : String) (sig : Modules.Sig) : Prop :=
  let sc := preludeScope n sig
  (∀ x ∈ sig.params ++ sig.results, SignatureType inv sc (x.kind == "&") x.ty) ∧
  ∀ g ∈ sig.generics, g.kind = "const" → SignatureType inv sc false g.ty

/-- Chapter 6 does not supply operation rows or prelude signatures.
The former preserve the domain of the caller, the latter introduce
their own binders before actual arguments are substituted. The prelude
half reads PRE-1 alone (`PreludeSignatureTypes`). -/
def RowsInDomain (l3 : L3Params) : Prop :=
  ∀ inv, ProgramInventory inv →
    (∀ ctx nc op ts us t, l3.opResult op ts us = some t →
      (∀ u ∈ ts ++ us, ArgumentType inv ctx nc u) → ArgumentType inv ctx nc t) ∧
    ∀ n sig, l3.prelSig n = some sig → SignatureTypes inv n sig

def ScopeTypes (sc : NameScope) (inv : Inventory) : Prop :=
  let cx := (typeDecl sc inv).2
  let ctx := boundsOf sc sc.d
  let nc := (constBinders sc.d.header.generics).length
  (∀ t, ValueType cx t → ArgumentType inv ctx nc t) ∧
  (∀ q s, (q, s) ∈ type9Questions sc cx →
    ∀ t, q.placed = .value t → ArgumentType inv ctx nc t ∧ PlacementHolds inv t q.site) ∧
  (∀ slot ty, WrittenConst sc slot ty →
    ∃ a, elabConst slot.source slot.point slot.sites.argument slot.value = .ok a ∧ ConstScoped nc a)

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

/-- Every PRE-1 signature, read in its own scope, writes only types of
that scope's domain, for the inventory of any program. Each is fully
applied, a run is written only as a reference's referent, and no type
argument lacks a placement [PRE-1, TYPE-8, FN-2]. -/
def PreludeSignatureTypes : Prop :=
  ∀ inv, L3.ProgramInventory inv → ∀ n sig, Prelude.signature n = some sig → L3.SignatureTypes inv n sig

/-- Module reports include failed lookups and slot faults even when the
application is incomplete. Coverage states the local inputs for tracing
an expanded argument through FN-3 and checking its receiving type. -/
def ConstArgumentSources : Prop :=
  ∀ pr l3 (p : Modules.Program), ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
    let sc := NameScope.of pr l3 p m f d
    let errors := moduleStaged pr l3 p m
    L3.ConstLookups sc errors ∧
    (∀ pt s w, L3.WrittenItem sc pt s w → ∀ c, Modules.WTok.const c ∈ w →
      ∃ t site, (pt, t, site) ∈ d.constRoots ∧ Modules.WTok.const c ∈ t) ∧
    (∀ slot ∈ d.constSlots sc, ∀ bad ∈ slot.faults, bad ∈ errors) ∧
    L3.ConstCoverage sc errors

/-- Declaration inputs to the instance checks for the same program.
ConstApplications combines expansion, position and receiver facts here. -/
def ConstApplicationSources : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u → L3.ConstApplications pr l3 p

/-- CONST-1 reads the value CONST-2 gives a name of a const argument whose
declared type is the receiver's integer type. With the prelude's value
names given no class, such a name finds a program const, whose declared
type `ctermTy` always reads. Where it reads none the type premise holds
vacuously, and the statement still asks for the value (#1318, #1551). -/
def ConstNameValues : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      let sc := NameScope.of pr l3 p m f d
      ∀ (s : String) pt site (t : Modules.Target) (cls : DeclClass) (ty : Ty),
        lookup sc (constNameUse s pt site) = .ok (.target t cls) → ty.intRange?.isSome = true →
        (∀ tt, ctermTy sc pt site (.name s) = some tt → tt = ty) →
        ∃ n, constNameInt sc pt site s = some n

/-- #1553. In an accepted program every const of a written use or a
signature item of a unit declaration, at any depth, nested applications,
binding entries and forwarded groups included, has a source `ConstFrom`
names; every const of the type of a constant the declaration reads is a
const of that constant's declaration (`ClosedConst`).
`TypeProof/ConstsTraced.lean` proves it from `ConstApplicationSources`. -/
def ConstsTraced : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      let sc := NameScope.of pr l3 p m f d
      (∀ a, ((∃ s, L3.Use sc s a) ∨ L3.SignatureItem sc a) →
        ∀ c, L3.Subterm a (.constant c) → L3.ConstFrom sc c) ∧
      ∀ s src, (s, src) ∈ L3.constantSources sc →
        ∀ a, L3.ItemAt src none src.d.site src.d.constTy a →
          ∀ c, L3.Subterm a (.constant c) → L3.ClosedConst pr l3 p c

/-- #1554. Under MOD-15 a defined function's interface declaration, which
callers and `Inferred.signature` read, has no failed const question at a
literal vector at which its definition has none. `boundaryConstsQuiet` in
`TypeProof/BoundaryTypes.lean` proves it from the cover of the slots and the
group part. -/
def BoundaryConstsQuiet : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u → (∀ m ∈ p.unitModules, Modules.mod15 pr p m = []) →
    ∀ r sc sb, L3.ScopeOf pr l3 p r sc → L3.Defined pr l3 p r sc → L3.boundaryScope pr l3 p r = some sb →
      ∀ ρ : List CArg, ρ.length = (constBinders sc.d.header.generics).length →
        (∀ c ∈ ρ, ∃ n, c = .lit n) → L3.constQuestions sc ρ = [] → L3.constQuestions sb ρ = []

/-- #1658. Under MOD-15 a defined function's interface declaration, whose
header a caller's const arguments are checked against, has at each position a
const parameter of an integer type exactly when its definition has one of the
same type. It says nothing of any other type: `Supply.constInteger` reads the
integer case, the only one a supplied argument admits [CONST-1].
`TypeProof/BoundaryTypes.lean` proves it. -/
def BoundaryConstTypes : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u → (∀ m ∈ p.unitModules, Modules.mod15 pr p m = []) →
    ∀ r sc sb, L3.ScopeOf pr l3 p r sc → L3.Defined pr l3 p r sc → L3.boundaryScope pr l3 p r = some sb →
      ∀ j (ty : Ty), ty.intRange?.isSome = true →
        (slotReceiver (expandParams sc sc.d.header.generics) j = some ty ↔
          slotReceiver (expandParams sb sb.d.header.generics) j = some ty)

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

/-! ## The parts of `TypedViewSources`

Piece 11 proves `TypedViewSources` in parts (#1059): each statement below is
one later part's, and `typedViewSources_of_parts` in `TypeProof/Typing.lean`
derives `TypedViewSources` from the five. -/

/-- #1268. Typing reads no entry: replacing the graph's entry list keeps
the inventory and the bound unit and commutes with typing. -/
def TypedViewsEntryFree : Prop :=
  ∀ pr l3 p, L3.EntryViewsIndependent pr l3 p

/-- The verdict on the typed unit gives the reports of the original
modules. This includes every TYPE-9 question needed by ScopeTypeSources. -/
def ModuleReportSources : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u → L3.OriginalReports pr l3 p u

/-- The type written as a raw exchange argument of a declaration, a
function argument naming the exchange with its own type argument, lies in
the declaration's domain [FN-2, FN-3, TYPE-9]. -/
def RawExchangeTypes (sc : NameScope) (inv : Inventory) : Prop :=
  ∀ pt owner q site, (pt, owner, q, site) ∈ rawExchanges sc id → ∀ u, q.placed = .value u →
    L3.ArgumentType inv (boundsOf sc sc.d) (constBinders sc.d.header.generics).length u

/-- Module acceptance expands each raw exchange argument of a unit
declaration within its scope. -/
def RawExchangeSources : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      RawExchangeTypes (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p)

/-- Part 4c resolves initializers and actual names before ArgumentsPass
is available. -/
def ModuleResolutionSources : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u → L3.OriginalReports pr l3 p u →
    ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      let sc := NameScope.of pr l3 p m f d
      L3.InitializersResolved sc ∧ L3.ArgumentNamesResolved sc

/-- Part 4d includes variant payloads and the fixed prelude and host rows. -/
def ModuleFieldSources : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u → L3.OriginalReports pr l3 p u →
    L3.ArgumentsPass pr l3 p →
    let inv := Inventory.ofProgram pr l3 p
    ∀ id d, (id, d) ∈ inv.decls → ∀ f ∈ d.allFields,
      L3.Applied inv f.ty ∧ L3.Scoped d.tparams.length d.cparams f.ty ∧
        ∀ k ∈ f.ty.fnParams, k < d.fparams

/-- #1269. Module acceptance gives the program's formation, FN-6 and
regularity. Any definition of a selected entry has an empty header. -/
def ModuleVerdictSources : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    let inv := Inventory.ofProgram pr l3 p
    L3.Formed pr l3 p ∧ L3.PassesFN6 pr l3 p ∧ L3.Regular inv ∧
    ∀ e, L3.Selected pr l3 p e →
      let r := Modules.entryFunction (p.typed pr l3).ownRoot e
      L3.Entry pr l3 p r ∧ ∀ sc, L3.Defined pr l3 p r sc → L3.header sc = []

/-- #1270. Given the external results of the typed view and external rows
that keep types in their domain, module acceptance gives each declaration's
value types, placement questions and written const arguments within its
scope (`ScopeTypes`). The proof reads only the rows. -/
def ScopeTypeSources : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u → L3.ExternalResults pr l3 p → L3.RowsInDomain l3 →
    let inv := Inventory.ofProgram pr l3 p
    ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      L3.ScopeTypes (NameScope.of pr l3 p m f d) inv

/-- #1271. One faithful instance encoder relates the typed view of every
accepted program to its instances (`ViewOf`). -/
def ViewSources : Prop :=
  ∃ enc, L3.EncodingFaithful enc ∧ ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    L3.ExternalResults pr l3 p → L3.ViewOf enc pr l3 p

/-- #1272. Under a faithful encoder that relates an accepted program's typed
view to its instances, each type root of a successful entry is stored,
concrete and on no layout cycle. -/
def SuccessfulRootsHold : Prop :=
  ∀ enc, L3.EncodingFaithful enc → ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    L3.ExternalResults pr l3 p → L3.ViewOf enc pr l3 p → L3.SuccessfulRoots enc pr l3 p

/-- In particular, module acceptance supplies the FN-6 premise at
the original records. The instance encoder is common to all programs and
their consumers. -/
def TypedViewSources : Prop :=
  (∀ pr l3 p, L3.EntryViewsIndependent pr l3 p) ∧
  (∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    let inv := Inventory.ofProgram pr l3 p
    L3.Formed pr l3 p ∧ L3.PassesFN6 pr l3 p ∧ L3.Regular inv ∧
    (∀ e, L3.Selected pr l3 p e →
      let r := Modules.entryFunction (p.typed pr l3).ownRoot e
      L3.Entry pr l3 p r ∧ ∀ sc, L3.Defined pr l3 p r sc → L3.header sc = []) ∧
    (L3.ExternalResults pr l3 p → L3.RowsInDomain l3 → ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
      L3.ScopeTypes (NameScope.of pr l3 p m f d) inv)) ∧
  ∃ enc, L3.EncodingFaithful enc ∧ ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    L3.ExternalResults pr l3 p → L3.ViewOf enc pr l3 p ∧ L3.SuccessfulRoots enc pr l3 p

end Kernel
