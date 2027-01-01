module

public import Whitefoot.Chapter6
public import Whitefoot.ExpansionLimit
public import Whitefoot.Modules.Statements
public import Whitefoot.Terminals

/-! # Domains of the chapter 6 statements

The inventory used for an isolated bundle and the one elaborated from all
the records of a bound unit have the same fixed declarations. A placement
or layout rejection can be studied before the corresponding check passes.
-/

@[expose] public section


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

mutual
/-- The type and const parameters a type inside a function argument names, at
every depth. -/
def ScopedIn (nt nc : Nat) : Ty → Prop
  | .param k => k < nt
  | .run _ e => ScopedIn nt nc e
  | .named _ ts cs fs => ScopedTys nt nc ts ∧ (∀ c ∈ cs, ConstScoped nc c) ∧ ScopedFns nt nc fs
  | _ => True

def ScopedTys (nt nc : Nat) : List Ty → Prop
  | [] => True
  | t :: ts => ScopedIn nt nc t ∧ ScopedTys nt nc ts

/-- The same for a function argument, whose own function parameters
`Ty.fnParams` lists. -/
def ScopedFn (nt nc : Nat) : FnTy → Prop
  | .param _ => True
  | .fn _ ts cs fs => ScopedTys nt nc ts ∧ (∀ c ∈ cs, ConstScoped nc c) ∧ ScopedFns nt nc fs

def ScopedFns (nt nc : Nat) : List FnTy → Prop
  | [] => True
  | f :: fs => ScopedFn nt nc f ∧ ScopedFns nt nc fs
end

/-- The parameters a type names: the first two conditions range over its type
arguments, which a property query reads, and the last over its function
arguments, which its key also holds. -/
def Scoped (nt nc : Nat) (t : Ty) : Prop :=
  (∀ k ∈ t.paramsIn, k < nt) ∧
  (∀ id ts cs fas, Ty.named id ts cs fas ∈ t.withArgs → ∀ a ∈ cs, ConstScoped nc a) ∧
  ∀ g ∈ t.fnArgs, ScopedFn nt nc g

/-- As many arguments of each kind as the declaration has parameters. -/
def Arity (inv : Inventory) (id : DeclId) (ts : List Ty) (cs : List CArg) (fs : List FnTy) : Prop :=
  ∃ d, inv.find? id = some d ∧ ts.length = d.tparams.length ∧
    (cs.length = d.cparams ∨ (cs = [] ∧ RuntimeForm id)) ∧ fs.length = d.fparams

mutual
/-- The applications a type inside a function argument writes, at every
depth. -/
def AppliedIn (inv : Inventory) : Ty → Prop
  | .int b s => primTy (Ty.int b s).text = some (.int b s)
  | .float b => primTy (Ty.float b).text = some (.float b)
  | .run _ e => AppliedIn inv e
  | .named id ts cs fs => Arity inv id ts cs fs ∧ AppliedTys inv ts ∧ AppliedFns inv fs
  | _ => True

def AppliedTys (inv : Inventory) : List Ty → Prop
  | [] => True
  | t :: ts => AppliedIn inv t ∧ AppliedTys inv ts

/-- The types a function argument writes are applied. The function's own
argument list is judged against its header where it is written. -/
def AppliedFn (inv : Inventory) : FnTy → Prop
  | .param _ => True
  | .fn _ ts _ fs => AppliedTys inv ts ∧ AppliedFns inv fs

def AppliedFns (inv : Inventory) : List FnTy → Prop
  | [] => True
  | f :: fs => AppliedFn inv f ∧ AppliedFns inv fs
end

/-- The domain for property queries: a nominal type has as many arguments of
each kind as its declaration has parameters, at every depth of the type and
of its function arguments. -/
def Applied (inv : Inventory) (t : Ty) : Prop :=
  inv.Applies t ∧
  (∀ x ∈ t.withArgs, match x with
    | .int .. | .float _ => primTy x.text = some x
    | _ => True) ∧
  (∀ id ts cs fas, Ty.named id ts cs fas ∈ t.withArgs → Arity inv id ts cs fas) ∧
  ∀ g ∈ t.fnArgs, AppliedFn inv g

def Declarations (inv : Inventory) : Prop :=
  ProgramInventory inv ∧ inv.WellFormed ∧ (inv.decls.map fun x => x.1.text).Nodup ∧
    ∀ id d, (id, d) ∈ inv.decls → ∀ f ∈ d.allFields,
      Applied inv f.ty ∧ Scoped d.tparams.length d.cparams f.ty ∧ ∀ k ∈ f.ty.fnParams, k < d.fparams

/-- The domain of a type question can include a refused placement. -/
def ArgumentType (inv : Inventory) (ctx : List Bound) (nc : Nat) (t : Ty) : Prop :=
  Applied inv t ∧ Scoped ctx.length nc t

def Concrete (inv : Inventory) (t : Ty) : Prop :=
  Applied inv t ∧ Scoped 0 0 t ∧
    (∀ paged elem, Ty.run paged elem ∉ t.withArgs) ∧
    ∀ id ts cs fas, Ty.named id ts cs fas ∈ t.withArgs → ∀ c ∈ cs, ∃ n, c = .lit n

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

/-! ## What the syntax projection must supply

The conditions concern the shared record view. They can be read
without a declaration inventory, a lookup result or a typing judgment. -/

namespace SourceRecord
open Modules (FileId RecordView DeclView TyW WTok CVTok Param FnSigW)

/-- Path tokens keep a single name distinct from a qualified occurrence.
recordModules reads the alias header separately from declaration uses.
MOD-4 and MOD-5 judge that header. -/
def covered (f : FileId) (r : RecordView) (dom : Modules.Domain) (q : Modules.Path) : Bool :=
  q.single?.isSome || r.uses.any fun u => u.site.file == f && u.kind == .path dom q

def roleCovered (f : FileId) (r : RecordView) (u : NameUse) : Bool :=
  (u.domain.qualifiedDomains u.admits).all fun dom => covered f r dom u.path

/-- A type or group and a raw function actual have different lookup
roles even inside the same prefix stream. -/
def tokensCovered (f : FileId) (r : RecordView) (w : TyW) : Bool :=
  w.all fun
    | .name q _ => roleCovered f r (typeNameUse q none default)
    | .fnArg q .. => roleCovered f r (fnArgNameUse q none default)
    | _ => true

/-- The domain a path of a clause is looked up in by the spelling of its last
name [TYPE-6]. -/
def pathDomain (q : Modules.Path) : Modules.Domain :=
  if isTypeSpelling (q.comps.getLast?.getD "") then .typeName else .callable

/-- Whether each path of a clause's tokens has its use, `prev` being the token
before them. A path right after `fn` is a function argument's, so without a
member it is looked up as a function whatever its spelling [FN-3]. -/
def clausePaths (f : FileId) (r : RecordView) : Option Modules.STok → List Modules.STok → Bool
  | _, [] => true
  | prev, t :: ts =>
    (match t with
      | .path q => covered f r (pathDomain q) q || (prev == some (.lit "fn") && covered f r .callable q)
      | _ => true) && clausePaths f r (some t) ts

def signaturePaths (f : FileId) (r : RecordView) (row : List Modules.STok)
    (clauses : List Modules.Clause) : Bool :=
  clausePaths f r none (row ++ clauses.flatMap Modules.Clause.toks)

/-- rawItems includes the ordinary signature, fields, function formals,
interface members, initializer constructions and every argument stream.
Also inspect names stored apart from the arguments, even at arity zero. -/
def paths (f : FileId) (r : RecordView) (d : DeclView) : Bool :=
  let nominal := fun q => roleCovered f r (groupUse q none default)
  let function := fun q => roleCovered f r (fnArgUse q none default)
  let sig := fun (s : FnSigW) => signaturePaths f r s.row s.clauses
  (rawItems d).all (fun (_, w, _) => tokensCovered f r w) &&
  d.bindsTo.all (fun x => nominal x.1) &&
  d.entries.all (fun e => roleCovered f r (fnArgNameUse e.fn none default)) &&
  d.header.generics.all (fun g => g.group.all nominal && g.fnSig.all sig) &&
  d.members.all (fun m => sig m.sig) &&
  signaturePaths f r d.header.row d.header.clauses &&
  d.clientNames.all (fun x => match x.1.kind with
    | .path dom q => covered f r dom q
    | _ => true) &&
  d.writtenCalls.all (fun (_, c) =>
    if c.member.isSome || isTypeSpelling (c.callee.comps.getLast?.getD "") then nominal c.callee
    else function c.callee) &&
  d.stmts.all fun s => match s.kind with
    | .letDestr q _ _ _ _ _ => nominal q
    | .matchS _ arms => arms.all fun a => match a.head with
      | .lit _ suffix => tokensCovered f r suffix
      | _ => true
    | _ => true

/-- One complete name token. The lexer may skip trivia, so require the
token itself to account for the whole spelling in the record. -/
def token (roles : List Terminal) (s : String) : Bool :=
  match formSegment 0 (bytesOf s) with
  | .ok [t] => t.text == s && roles.any (satisfies t)
  | _ => false

/-- A path ends in an identifier or a type name. An operation token
stands alone in callee position [GRAM-5]. -/
def pathShape (q : Modules.Path) : Bool :=
  match q.root with
  | .here => q.single?.any (token [.ident, .typeid, .opname])
  | root =>
    (match root with | .ident s => token [.ident] s | _ => true) &&
    q.comps.dropLast.all (token [.ident]) && q.comps.getLast?.any (token [.ident, .typeid])

def typePath (q : Modules.Path) : Bool :=
  pathShape q && Modules.isTypeId (q.comps.getLast?.getD "")

/-- GRAM-5 attaches bare arguments to a pack_use, never to the IDENT
of an ordinary function. The separate trailing list follows `::`.
Only the qualifier of a member is a module or lexical name use. -/
def callablePath (q : Modules.Path) (qualifiers : Nat) : Bool :=
  match q.memberQualifier? with
  | some group => typePath group && q.comps.getLast?.any (token [.ident, .typeid])
  | none => pathShape q && (qualifiers == 0 || q.comps.getLast?.any Modules.isTypeId)

theorem no_qualifiers {q : Modules.Path} {n : Nat} (h : callablePath q n = true)
    (ordinary : q.memberQualifier? = none) (ident : q.comps.getLast?.any Modules.isTypeId = false) :
    n = 0 := by
  simp only [callablePath, ordinary, ident, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

def constTerm : Modules.CTerm → Bool
  | .num _ => true
  | .name s => token [.ident] s

/-- CONST-1 stores the operator and its mode separately. The single
operator character and mode together must spell a GRAM-5 infix_op. -/
def constArgument (c : Modules.ConstW) : Bool :=
  constTerm c.left && c.op.all fun (op, mode, right) =>
    op.length == 1 && (production? "infix_op").any (fun p => p.rhs.atoms.contains (op ++ mode)) &&
    constTerm right

/-- The number of argument positions left in the prefix stream. A child
is always a GRAM-3 targ. No child can start a reference parameter. -/
def arguments : Nat → TyW → Bool
  | 0, ts => ts.isEmpty
  | _ + 1, [] => false
  | n + 1, t :: ts =>
    match t with
    | .prim kw => (primTy kw).isSome && arguments n ts
    | .name q k => typePath q && arguments (n + k) ts
    | .fnArg q k a => callablePath q a && arguments (n + (a + k)) ts
    | .const c => constArgument c && arguments n ts
    | .run => false
termination_by _ ts => ts.length

def typeTokens : TyW → Bool
  | .prim kw :: ts => (primTy kw).isSome && ts.isEmpty
  | .name q k :: ts => typePath q && arguments k ts
  | _ => false

def parameter (p : Param) : Bool :=
  match p.ty with
  | .run :: ts => p.kind == "&" && typeTokens ts
  | ts => (p.kind == "" || p.kind == "&") && typeTokens ts

/-- GRAM-2 names each `param` and `result_binding` by an IDENT. A header, an
interface member and a function parameter's `fn_sig` all write their
parameters and results this way. -/
def signature (ps rs : List Param) : Bool :=
  (ps ++ rs).all (token [.ident] ·.name) &&
    (ps.all parameter && rs.all fun p => p.kind == "" && typeTokens p.ty)

/-- A separately stored argument must fill exactly its own position.
Flattening first would let an incomplete argument consume its neighbour. -/
def items (xs : List TyW) : Bool := xs.all (arguments 1)

/-- FORM-5 permits a numeric keyword or the single parameter name of
an identity literal. Only the unit literal has an empty suffix. -/
def literal (text : String) : TyW → Bool
  | [] => text == "unit"
  | [.prim kw] =>
    (primTy kw).any (fun t => t.isInteger || t.isFloat) &&
      ((numericShape s!"{text}_{kw}").isSome || (charShape s!"{text}_{kw}").isSome)
  | [.name q 0] => q.single?.any fun name =>
    match numericShape s!"{text}_{name}" with
    | some (.generic ..) => true
    | _ => false
  | _ => false

/-- CONST-2's list has at least one element. A constructor has one value
per field, and a separate stream for each of its written arguments. -/
def values : Nat → List CVTok → Bool
  | 0, ts => ts.isEmpty
  | _ + 1, [] => false
  | n + 1, t :: ts =>
    match t with
    | .list k => k != 0 && values (n + k) ts
    | .construct q xs v fields =>
      typePath q && v.all (token [.typeid]) && fields.all (token [.ident]) &&
      items xs && values (n + fields.length) ts
    | .num i suffix => (numericShape s!"{i}_{suffix}").isSome && values n ts
    | .float text suffix =>
      match numericShape s!"{text}_{suffix}" with
      | some (.float ..) => values n ts
      | _ => false
    | .ident s => token [.ident] s && values n ts
    | .unitLit | .str _ => values n ts
termination_by _ ts => ts.length

/-- GRAM-2 ends every `fn_decl` and `fn_sig` in its `effects`, which EFF-1
starts with `pure` or with an effect's `reads` or `writes`. -/
def effectRow : List Modules.STok → Bool
  | .lit w :: _ => w == "pure" || w == "reads" || w == "writes"
  | _ => false

/-- Each GRAM-2 gparam carries the fields of its own alternative.
A named bound need only be a TYPEID. FN-3 checks its meaning and
whether a group argument can serve as a fresh binder. -/
def genericParam (g : Modules.Generic) : Bool :=
  match g.kind, g.bound, g.ty, g.fnSig, g.group, g.binders, g.others with
  | "", bound, [], none, none, [], [] =>
    token [.typeid] g.name && bound.all fun b =>
      token [.typeid] b || (production? "capability_bound").any (fun p => p.rhs.atoms.contains b)
  | "const", none, ty, none, none, [], [] => token [.ident] g.name && typeTokens ty
  | "fn", none, [], some s, none, [], [] =>
    token [.ident] g.name && !s.results.isEmpty && signature s.params s.results && effectRow s.row
  | "interface", none, [], none, some q, bs, os =>
    token [.typeid] g.name && typePath q &&
      bs.all (fun b => token [.typeid, .ident] b || concreteArg b) && os.all (arguments 1 ·.2)
  | _, _, _, _, _, _, _ => false

/-- GRAM-2 gives a generic list to exactly these declaration forms.
A binding's arguments are read in a scope with no generic parameters. -/
def genericHeader (d : DeclView) : Bool :=
  match d.kind with
  | .binding | .constDecl => d.header.generics.isEmpty
  | .func | .struct | .enum | .interface => d.header.generics.all genericParam

/-- A const's IDENT cannot contain the separator in a foreign
declaration's key in the CONST-2 environment. -/
def constName (s : String) : Bool := !s.toList.contains ':'

/-- A `truth_apply` writes one of the fixed words of `truth_row` where a
call writes its callee [GRAM-5]. -/
def truthRow (q : Modules.Path) : Bool :=
  q.single?.any fun s => (production? "truth_row").any fun p => p.rhs.atoms.contains s

def shape (d : DeclView) : Bool :=
  genericHeader d && signature d.header.params d.header.results &&
  d.members.all (fun m => signature m.sig.params m.sig.results) &&
  d.fields.all (fun f => typeTokens f.ty) &&
  (if d.kind == .constDecl then constName d.name && typeTokens d.constTy && values 1 d.cvalue
   else d.constTy.isEmpty && d.cvalue.isEmpty) &&
  (d.bindsTo.isSome == (d.kind == .binding)) &&
  d.bindsTo.all (fun (q, xs) => typePath q && items xs) &&
  d.entries.all (fun e => token [.ident] e.member && callablePath e.fn e.qualifier.length &&
    items (e.qualifier ++ e.targs)) &&
  d.writtenCalls.all (fun (_, c) =>
    (if c.bare.isEmpty && c.member.isNone then pathShape c.callee || truthRow c.callee else typePath c.callee) &&
    c.member.all (token [.ident, .typeid]) && items c.bare && items c.targs) &&
  d.stmts.all fun s =>
    s.literalAtoms.all (fun
      | .lit text suffix _ => literal text suffix
      | _ => true) &&
    match s.kind with
    | .letDestr q xs _ _ _ _ => typePath q && xs.isEmpty
    | .matchS _ arms => arms.all fun a => match a.head with
      | .lit text suffix => literal text suffix
      | _ => true
    | _ => true

/-- GRAM-2 names a `struct_decl`, `enum_decl`, `interface_decl` and
`binding_decl` by a TYPEID and a `fn_decl` and a `const_decl` by an IDENT.
A TYPEID starts with an uppercase letter and an IDENT with a lowercase one
[GRAM-1], so the first letter tells the two classes apart; a spelling the
program writes as a type name is then never one it writes as a function or a
const name. -/
def nameClass (d : DeclView) : Bool :=
  match d.kind with
  | .func | .constDecl => !Modules.isTypeId d.name
  | .struct | .enum | .interface | .binding => Modules.isTypeId d.name

/-- GRAM-2 spells an alias by an IDENT or a TYPEID, and the alias records
which: `upper` is true exactly for a TYPEID. -/
def aliasClass (a : Modules.AliasView) : Bool := a.upper == Modules.isTypeId a.name

/-- The parts each declaration form has, apart from its name. A field and an
interface member are named by an IDENT and a variant by a TYPEID; `signature`
checks the names of parameters and results. -/
def formParts (d : DeclView) : Bool :=
  let fnParts := d.header.params.isEmpty && d.header.results.isEmpty && d.header.row.isEmpty &&
    !d.header.waits && !d.header.repeatable && d.header.clauses.isEmpty && !d.body && !d.doc && d.stmts.isEmpty
  let typeParts := d.fields.isEmpty && d.variants.isEmpty && decide (d.modifier = .none) && !d.isOpaque
  let ifaceParts := d.members.isEmpty
  let bindingParts := d.bindsTo.isNone && d.entries.isEmpty
  let constParts := d.constTy.isEmpty && d.cvalue.isEmpty
  match d.kind with
  | .func =>
    effectRow d.header.row && (d.body || d.stmts.isEmpty) && typeParts && ifaceParts && bindingParts &&
      constParts
  | .struct =>
    fnParts && d.fields.all (fun f => token [.ident] f.name && f.variant.isNone) && d.variants.isEmpty && ifaceParts && bindingParts &&
      constParts
  | .enum =>
    fnParts && d.variants.all (token [.typeid]) &&
      d.fields.all (fun f => token [.ident] f.name && f.variant.any d.variants.contains) && !d.isOpaque &&
      ifaceParts && bindingParts && constParts
  | .interface =>
    fnParts && d.members.all (fun m => token [.ident] m.name && effectRow m.sig.row) && typeParts &&
      bindingParts && constParts
  | .binding => fnParts && typeParts && ifaceParts && constParts
  | .constDecl => fnParts && typeParts && ifaceParts && bindingParts

/-- GRAM-2 gives each declaration form its name class (`nameClass`) and its
own parts: a `fn_decl` its
parameters, results, effect row, `waits`, contract, `doc` entry and body,
whose statements only a written body has; a `struct_decl` its fields, none
of which names a variant, its capability modifier and `opaque`; an
`enum_decl` its variants, payload fields that each name one of them, and
its capability modifier; an `interface_decl` its member signatures; a
`binding_decl` its interface application and entries; a `const_decl` its
type and value. A part's name has the class GRAM-2 gives it. Every part of
another form is empty. A function's row and
each member signature's row are its `effects`. Typing results and written
sites are not parts of a form. -/
def kindShape (d : DeclView) : Bool := nameClass d && formParts d

/-- MOD-2. An interface view containing declarations must come from
one of the module's files. A bundle has only implementation records. -/
def interfaceRecorded (p : Modules.Program) (n : Modules.ModId) : Bool :=
  !(p.isRegistered n) || (p.view n.interfaceFile).decls.isEmpty ||
    (p.recordsOf n).contains n.interfaceFile

end SourceRecord

structure SourceFormat (p : Modules.Program) : Prop where
  unfilled : p.untyped.records = p.records
  paths : ∀ f d, d ∈ (p.view f).decls → SourceRecord.paths f (p.view f) d = true
  shape : ∀ f d, d ∈ (p.view f).decls → SourceRecord.shape d = true
  kinds : ∀ f d, d ∈ (p.view f).decls → SourceRecord.kindShape d = true
  aliases : ∀ f a, a ∈ (p.view f).aliases → SourceRecord.aliasClass a = true
  interfaces : ∀ n, SourceRecord.interfaceRecorded p n = true
  /-- A graph row's module path is IDENTs below its root [MOD-1], so a
  path whose prefix ends in a TYPEID names no module. -/
  modulePaths : ∀ d, ∀ path ∈ Modules.registeredIn (p.graphAt d), ∀ s ∈ path, Modules.isTypeId s = false

/-- Executable module acceptance, even for hand-built records. -/
structure RawModulesPass (pr : Modules.Params) (l3 : L3Params) (sel : Modules.Select)
    (p : Modules.Program) (u : Modules.BoundUnit) : Prop where
  selects : Modules.SelectsByContent sel
  bound : Modules.boundUnit (p.typed pr l3) = .ok u
  verdict : Modules.unitVerdicts pr sel (chapter6Judgments pr l3) (p.typed pr l3) u.modules [] = none

/-- Source typing additionally uses the syntax projection's evidence. -/
structure ModulesPass (pr : Modules.Params) (l3 : L3Params) (sel : Modules.Select)
    (p : Modules.Program) (u : Modules.BoundUnit) : Prop where
  raw : RawModulesPass pr l3 sel p u
  source : SourceFormat p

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
  (∀ pt s q k a rest, (pt, s, q, k, a, rest) ∈ rawTokens sc.d →
    lookup sc (fnArgNameUse q pt s) ≠ .error .qualified) ∧
  ∀ e ∈ sc.d.entries, lookup sc (fnArgNameUse e.fn none e.site) ≠ .error .qualified

/-- Expansion can read other bindings, including their entry arguments. -/
def ArgumentsPass (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) : Prop :=
  ∀ m ∈ p.unitModules, type6Inventory pr l3 p m = [] ∧ bindingCycleFaults pr l3 p m = [] ∧
    ∀ f d, (f, d) ∈ moduleDecls p m →
      let sc := NameScope.of pr l3 p m f d
      InitializersResolved sc ∧ ArgumentNamesResolved sc ∧ argumentFaults sc = []

structure Formed (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) : Prop where
  declarations : Declarations (Inventory.ofProgram pr l3 p)
  arguments : ArgumentsPass pr l3 p
  source : SourceFormat p

/-- FN-6 is judged on the graph of the written applications, which
WrittenEdges relates to the module report only for a program whose
arguments all expand (Formed). -/
def Regular (inv : Inventory) : Prop :=
  Declarations inv ∧ ∃ pr l3 p, inv = Inventory.ofProgram pr l3 p ∧ Formed pr l3 p ∧ PassesFN6 pr l3 p

def NamesNominal (sc : NameScope) (f : Modules.FieldView) (id : DeclId) : Prop :=
  ∃ q k, Modules.WTok.name q k ∈ f.ty ∧
    match lookup sc (typeNameUse q none f.site) with
    | .ok (.target (.decl r _) _) => id = DeclId.ofRef sc.p.stdRoot r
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
    (∃ s ∈ steps, ∃ ts cs fas, s.owner = .named (.program m d.name) ts cs fas ∧ fs[s.index]? = some f) ∧
    ∃ s ∈ steps, ∃ id ts cs fas, s.owner = .named id ts cs fas ∧
      NamesNominal (NameScope.of pr l3 p m file d) f id

/-- The field and payload refer to the same returning segment. -/
def CycleDiagnostic (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (unit : Modules.BoundUnit) (m : Modules.ModId) (cycle : List LayoutStep) (r : Modules.Rejection) : Prop :=
  ∃ file f, CycleField pr l3 p cycle m file f ∧
    (∀ n other g, CycleField pr l3 p cycle n other g →
      unit.ordinal file < unit.ordinal other ∨
      (unit.ordinal file = unit.ordinal other ∧ f.site.start ≤ g.site.start)) ∧
    r.repair.isSome = true ∧
    { r with repair := none } = condRej "TYPE-2" 4 f.site (cycleNames cycle)

def CycleReport (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (unit : Modules.BoundUnit) (m : Modules.ModId) (t : Ty) (r : Modules.Rejection) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  ∃ u path cycle, LayoutTrace inv t path u ∧ cycle ≠ [] ∧ LayoutTrace inv u cycle u ∧
    CycleDiagnostic pr l3 p unit m cycle r

/-- The stored path lists the predecessors of the destination in reverse
order, starting with its immediate predecessor. -/
def DependencyBack (inv : Inventory) (x : DeclId) : List DeclId → DeclId → Prop
  | [], y => x = y
  | z :: zs, y => LayoutSearch.Arc inv z y ∧ DependencyBack inv x zs z

/-- The excluded field is reachable and has a non-bare, open argument
on an application whose written dependencies return to its owner. -/
def LayoutObstruction (inv : Inventory) (t : Ty) (b : LayoutSearch.Obstruction) : Prop :=
  Reach (layoutStepTys inv) t b.owner ∧
  ∃ id ts cs fas d f x us ds gs,
    b.owner = .named id ts cs fas ∧ inv.find? id = some d ∧ d.allFields[b.index]? = some f ∧
    LayoutSearch.fieldBlock inv id f = some b.reason ∧
    b.reason.application = .named x us ds gs ∧ b.reason.application ∈ f.ty.withArgs ∧
    b.reason.arg ∈ LayoutSearch.badArgs us ds gs ∧ DependencyBack inv x b.reason.back id

def ReportedBelow (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (unit : Modules.BoundUnit) (checking : Modules.ModId) (t : Ty) : Prop :=
  ∃ r ∈ layoutCycleFaults pr l3 p (Inventory.ofProgram pr l3 p) p.nominals p.unitOrdinal
    checking,
    ∃ owner, CycleReport pr l3 p unit owner t r

end Kernel.L3
