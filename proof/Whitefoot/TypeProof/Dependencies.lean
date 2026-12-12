import Whitefoot.TypeProof.Expansion

/-! # Written dependencies and calls of concrete instances

A function actual is an FN-6 dependency at the point of supply. Only
a written call, possibly through that actual, is an execution step.
-/

namespace Kernel
namespace L3
open Modules (DeclRef Site Program Params)

def ScopeOf (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) (sc : NameScope) : Prop :=
  ∃ m ∈ p.unitModules, ∃ f d, (f, d) ∈ moduleDecls p m ∧
    (d.kind = .func ∨ d.kind = .struct ∨ d.kind = .enum) ∧
    r = .decl m d.name ∧ sc = NameScope.of pr l3 p m f d

/-- The same name may have both a signature record and a definition. -/
def Defined (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) (sc : NameScope) : Prop :=
  ∃ m f d, Modules.definitionOf p r = some (m, f, d) ∧ sc = NameScope.of pr l3 p m f d

/-- Resolve the target, retaining the uninstantiated ordered actuals.
A formal includes a member of an expanded introduction. -/
def TargetOf (sc : NameScope) (i : Nat) (c : Modules.CallW) (target : Argument) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  match (Id.run ((resolveCallee cx (some i) c).run {})).1 with
  | some (.formal g) =>
    ∃ k : Nat, (fnBinders sc)[k]? = some g.name ∧ target = .fnParam k
  | some (.member r iface name) =>
    ∃ gi g, memberApp sc r c = .ok (gi, g) ∧
      ∃ j k : Nat, ∃ mem, iface.members[j]? = some mem ∧ mem.name = name ∧
        (fnBinders sc)[k]? = some s!"#{gi}.{j} {mem.name}" ∧ target = .fnParam k
  | some (.source m _ d) =>
    ∃ args, Expands sc (some i) c.site c.targs args ∧ target = .function (.decl m d.name) args
  | some (.prelude n) =>
    sc.l3.opKind n = none ∧
    ∃ args, Expands sc (some i) c.site c.targs args ∧ target = .function (.prel n) args
  | _ => False

def Call (sc : NameScope) (site : Site) (target : Argument) : Prop :=
  ∃ i c, (i, c) ∈ sc.d.writtenCalls ∧ site = c.site ∧ TargetOf sc i c target

inductive Subterm : Argument → Argument → Prop where
  | self (a : Argument) : Subterm a a
  | nominal (d xs x a) : x ∈ xs → Subterm x a → Subterm (.nominal d xs) a
  | function (r xs x a) : x ∈ xs → Subterm x a → Subterm (.function r xs) a
  | left (o x y a) : Subterm (.constant x) a → Subterm (.constant (.op o x y)) a
  | right (o x y a) : Subterm (.constant y) a → Subterm (.constant (.op o x y)) a

/-- A reference contributes the applications in its referent. Resolve
the prelude Run before stripping its wrapper. -/
def referentBody (sc : NameScope) (pt : Point) (s : Site) (w : Modules.TyW) : Modules.TyW :=
  match w with
  | .run :: rest => rest
  | .name q 1 :: rest =>
    match lookup sc (typeNameUse q pt s) with
    | .ok (.target (.prelude "Run" _) _) => rest
    | _ => w
  | _ => w

def ItemAt (sc : NameScope) (pt : Point) (s : Site) (w : Modules.TyW) (a : Argument) : Prop :=
  ∃ xs, Expands sc pt s [referentBody sc pt s w] xs ∧ a ∈ xs

def signatureTypes (sig : Modules.FnSigW) : List Modules.TyW :=
  (sig.params ++ sig.results).map (·.ty)

def formalTypes (d : Modules.DeclView) : List Modules.TyW :=
  (d.header.generics.filterMap (·.fnSig)).flatMap signatureTypes

def WrittenItem (sc : NameScope) (pt : Point) (s : Site) (w : Modules.TyW) : Prop :=
  (pt, w, s) ∈ sc.d.writtenTypes ∨
  (pt = none ∧
    ((s = sc.d.site ∧ w ∈ formalTypes sc.d) ∨
     (∃ mem ∈ sc.d.members, s = mem.site ∧ w ∈ signatureTypes mem.sig) ∨
     (∃ entry ∈ sc.d.entries, s = entry.site ∧ w = entryItem entry) ∨
     (s = sc.d.site ∧ ∃ q items, sc.d.bindsTo = some (q, items) ∧ w ∈ items)))

/-- Read a member in its interface and rename the interface parameters
into the introducing header, including earlier groups' offsets. -/
def MemberUse (sc : NameScope) (s : Site) (a : Argument) : Prop :=
  s = sc.d.site ∧ ∃ gi : Nat, ∃ g, sc.d.header.generics[gi]? = some g ∧
    ∃ r isc, groupScope sc g = some (r, isc) ∧ ∃ mem ∈ isc.d.members,
      ∃ w b, w ∈ signatureTypes mem.sig ∧ ItemAt isc none mem.site w b ∧
        substitute (forwards sc gi g) b = some a

def Construction (sc : NameScope) (s : Site) (id : DeclId) (xs : List Argument) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  ∃ i c, (i, c) ∈ sc.d.writtenCalls ∧ s = c.site ∧
    (∃ variant, (Id.run ((resolveCallee cx (some i) c).run {})).1 = some (.construct id variant)) ∧
    Expands sc (some i) s c.bare xs

def Use (sc : NameScope) (s : Site) (a : Argument) : Prop :=
  Call sc s a ∨ MemberUse sc s a ∨
  (∃ pt w, WrittenItem sc pt s w ∧ ItemAt sc pt s w a) ∨
  ∃ id xs, Construction sc s id xs ∧ a = .nominal id xs

def argumentFaults (sc : NameScope) : List Staged :=
  let d := sc.d
  (typeDecl sc (Inventory.ofProgram sc.pr sc.l3 sc.p)).1 ++
    groupFaults sc d ++ applicationFaults sc d ++ bindingFaults sc d ++
    rawArgsOf sc d ++ entryFaults sc d

def Cites (faults : List Staged) (s : Site) (rule : String) (k : Nat) : Prop :=
  ∃ payload, (Modules.Stage.semantic, condRej rule k s payload) ∈ faults

/-- The outer constructor is judged by TYPE-5. Nested applications,
including its arguments, still owe FN-2. A missing introduction fails
before an expanded argument vector can exist. -/
def ApplicationChecks (sc : NameScope) : Prop :=
  let errors := argumentFaults sc
  let inv := Inventory.ofProgram sc.pr sc.l3 sc.p
  (errors = [] →
    (∀ pt s w, WrittenItem sc pt s w → ∃ xs, Expands sc pt s [referentBody sc pt s w] xs) ∧
    ∀ s a, Use sc s a → fullArgument sc (header sc) a = true ∧
      ∀ b, Subterm a b → ∀ t, typePart b = some t →
        ArgumentType inv (boundsOf sc sc.d) ((header sc).count .const) t) ∧
  (∀ pt s w, WrittenItem sc pt s w →
    ∀ left q k rest, w = left ++ (Modules.WTok.name q k :: rest) →
    ∀ r d, groupTarget sc pt s q = some (.iface r d) →
    ∀ items tail, takeItems (rest.length + 1) k rest = some (items, tail) →
      introductionOf sc r items = none → Cites (applicationFaults sc sc.d) s "FN-3" 3) ∧
  (∀ s a, Use sc s a → ∀ r xs ks, Subterm a (.function r xs) →
    functionHeader sc r = some ks → xs.map Argument.kind ≠ ks → Cites errors s "FN-2" 1) ∧
  ∀ s a, Use sc s a → ∀ id xs, Subterm a (.nominal id xs) →
    (nominalHeader sc id).isSome = true → fitsNominal sc id xs = false →
      (Construction sc s id xs ∧ a = .nominal id xs ∧ Cites errors s "TYPE-5" 6) ∨
      (¬ (Construction sc s id xs ∧ a = .nominal id xs) ∧ Cites errors s "FN-2" 1)

def Written (sc : NameScope) (s : Site) (dst : DeclRef) (args : List Argument) : Prop :=
  ∃ a, Use sc s a ∧ (Subterm a (.function dst args) ∨
    ∃ m n, dst = .decl m n ∧ Subterm a (.nominal (.program m n) args))

/-- Resolve forwarding by a finite derivation over supplies. Keep the
supplier's scope for the variables in the term it wrote. -/
inductive Supplies (pr : Params) (l3 : L3Params) (p : Program) (ms : List Modules.ModId) :
    DeclRef → Nat → NameScope → Site → Argument → Prop where
  | binds (r sc site dst xs j f ys) :
      ScopeOf pr l3 p r sc → sc.m ∈ ms → Written sc site dst xs →
      actual xs .fn j = some (.function f ys) → Supplies pr l3 p ms dst j sc site (.function f ys)
  | forward (r sc site dst xs j k owner origin a) :
      ScopeOf pr l3 p r sc → sc.m ∈ ms → Written sc site dst xs →
      actual xs .fn j = some (.fnParam k) → Supplies pr l3 p ms r k owner origin a →
      Supplies pr l3 p ms dst j owner origin a

structure Dependency where
  src : DeclRef
  dst : DeclRef
  site : Site
  origin : Site
  args : List Argument
  scope : NameScope
  receiver : NameScope

def DependencyIn (pr : Params) (l3 : L3Params) (p : Program) (ms : List Modules.ModId)
    (e : Dependency) : Prop :=
  ∃ src, ScopeOf pr l3 p e.src src ∧ ScopeOf pr l3 p e.dst e.receiver ∧
    src.m ∈ ms ∧ e.receiver.m ∈ ms ∧
    ((e.scope = src ∧ e.origin = e.site ∧ Written src e.site e.dst e.args) ∨
      ∃ j, Call src e.site (.fnParam j) ∧
        Supplies pr l3 p ms e.src j e.scope e.origin (.function e.dst e.args))

/-- Composition resolves calls across the unit. For a module judgment
Written already gives a direct edge to each function supplied to a
foreign call, including each expanded member. No foreign call through
a formal can affect that judgment. -/
def DependencyOf (pr : Params) (l3 : L3Params) (p : Program) (e : Dependency) : Prop :=
  DependencyIn pr l3 p p.unitModules e

inductive Walk {α : Type} (step : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Walk step x x
  | next (x y z : α) : step x y → Walk step y z → Walk step x z

def Arc (pr : Params) (l3 : L3Params) (p : Program) (m : Modules.ModId) (x y : DeclRef) : Prop :=
  ∃ e, DependencyIn pr l3 p [m] e ∧ e.src = x ∧ e.dst = y

def Invalid (pr : Params) (l3 : L3Params) (p : Program) (e : Dependency) (k : Nat) : Prop :=
  DependencyIn pr l3 p [e.scope.m] e ∧ Walk (Arc pr l3 p e.scope.m) e.dst e.src ∧
  ∃ a, e.args[k]? = some a ∧ admitted (header e.scope) (header e.receiver) k a = false

/-- Checkable evidence for the path back from the receiving template. -/
def Route (arc : DeclRef → DeclRef → Prop) (last : DeclRef) : DeclRef → List DeclRef → Prop
  | x, [] => x = last
  | x, y :: ys => arc x y ∧ Route arc last y ys

def ReportsChange (pr : Params) (l3 : L3Params) (p : Program) (e : Dependency)
    (k : Nat) (r : Modules.Rejection) : Prop :=
  r.rule = "FN-6" ∧ r.site = e.origin ∧ r.repair.isSome = true ∧
  ∃ path a, Route (Arc pr l3 p e.scope.m) e.src e.dst path ∧ e.args[k]? = some a ∧
    r.payload = (e.src :: e.dst :: path).map Modules.DeclRef.text ++ [reprStr a]

/-- The decision takes the finite written graph alone. The equality
below connects its result to the module that reports the error. -/
structure GraphOps where
  build : Params → L3Params → Program → List Modules.ModId → List Dependency
  faults : List Dependency → Modules.ModId → List Staged

def GraphDecides (op : GraphOps) (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  (∀ e, e ∈ op.build pr l3 p p.unitModules ↔ DependencyOf pr l3 p e) ∧
  ∀ m ∈ p.unitModules,
    let es := op.build pr l3 p [m]
    let faults := op.faults es m
    (∀ e, e ∈ es ↔ DependencyIn pr l3 p [m] e) ∧
    faults = (moduleStaged pr l3 p m).filter (fun x => x.2.rule == "FN-6") ∧
    (∀ e k, Invalid pr l3 p e k → e.scope.m = m →
      ∃ r, (Modules.Stage.semantic, r) ∈ faults ∧ ReportsChange pr l3 p e k r) ∧
    ∀ x ∈ faults, x.1 = .semantic ∧ ∃ e : Dependency, ∃ k, e.scope.m = m ∧
      Invalid pr l3 p e k ∧ ReportsChange pr l3 p e k x.2

def Formed (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  Declarations inv ∧
  ∀ m ∈ p.unitModules, type6Inventory pr l3 p m = [] ∧
    ∀ f d, (f, d) ∈ moduleDecls p m → argumentFaults (NameScope.of pr l3 p m f d) = []

/-- This relation reads only written calls at the resolved definition.
It has no queue, fuel, or hypothesis about expansion cost. -/
def Requests (pr : Params) (l3 : L3Params) (p : Program) (i j : Instance) (s : Site) : Prop :=
  ∃ sc a, Defined pr l3 p i.fn sc ∧ Call sc s a ∧
    substitute i.args a = some (.function j.fn j.args)

def Calls (pr : Params) (l3 : L3Params) (p : Program) (i j : Instance) : Prop :=
  ∃ s, Requests pr l3 p i j s

def Reachable (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Instance → Prop :=
  Walk (Calls pr l3 p) (root r)

/-- PROG-3 supplies an ordinary invocation. The root key carries no
generic arguments. Check the actual header even in a bundle, for which
MOD-9 has no entry declaration to judge. -/
def emptyEntryHeader (d : Modules.DeclView) : Bool :=
  d.kind == .func && d.header.generics.isEmpty

def Invocation (p : Program) (r : DeclRef) : Prop :=
  match r with
  | .prel _ => False
  | .decl m n =>
    match p.main with
    | .bundle _ => ∃ f d, Modules.definitionOf p r = some (m, f, d) ∧ emptyEntryHeader d = true
    | .graph _ => ∃ d ∈ (p.view m.interfaceFile).decls,
        d.name = n ∧ d.isPublic = true ∧ emptyEntryHeader d = true

def Selected (pr : Params) (l3 : L3Params) (p : Program) (e : Modules.EntryDecl) : Prop :=
  let typed := p.typed pr l3
  e ∈ Modules.namedEntries typed ∧ Modules.entryFunctionFailure typed e = none ∧
    Invocation p (Modules.entryFunction typed.ownRoot e)

def Entry (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Prop :=
  ∃ e, Selected pr l3 p e ∧ r = Modules.entryFunction (p.typed pr l3).ownRoot e ∧
    ∀ m ∈ p.unitModules, Modules.mod15 pr p m = []

/-- A request retains the written use in the instantiated function
through any number of fields. An argument of the function itself
inherits the request for that function at composition. -/
structure NominalDemand where
  scope : NameScope
  args : List Argument
  request : Site

def NominalDemand.term (d : NominalDemand) : Argument :=
  .nominal (.program d.scope.m d.scope.d.name) d.args

def Demands (pr : Params) (l3 : L3Params) (p : Program) (a : Argument) (d : NominalDemand) : Prop :=
  (d.scope.m, d.scope.f, d.scope.d) ∈ p.nominals ∧
  d.scope = NameScope.of pr l3 p d.scope.m d.scope.f d.scope.d ∧
  Subterm a d.term

/-- Only the type applications in a supplied callback's arguments are
included here. Its body is reached separately by Requests. -/
inductive Needed (pr : Params) (l3 : L3Params) (p : Program) (i : Instance) :
    NominalDemand → Prop where
  | argument (sc d) : Defined pr l3 p i.fn sc →
      Demands pr l3 p (.function i.fn i.args) d → d.request = sc.d.site → Needed pr l3 p i d
  | written (sc s a b d) : Defined pr l3 p i.fn sc → Use sc s a →
      substitute i.args a = some b → Demands pr l3 p b d → d.request = s → Needed pr l3 p i d
  | nested (parent s a b d) : Needed pr l3 p i parent → Use parent.scope s a →
      substitute parent.args a = some b → Demands pr l3 p b d →
      d.request = parent.request → Needed pr l3 p i d

def FiniteSet {α : Type} (mem : α → Prop) : Prop :=
  ∃ xs : List α, xs.Nodup ∧ ∀ x, x ∈ xs ↔ mem x

/-- Also count instantiated nominal uses, nested actuals and the terms
generated in fields of a nominal instance. -/
inductive Generated (pr : Params) (l3 : L3Params) (p : Program) : Argument → Prop where
  | seed (r sc) : ScopeOf pr l3 p r sc → sc.d.kind = .func →
      Generated pr l3 p (.function r ((positions (header sc)).map fun x => .formal x.kind x.index))
  | nominal (m n sc) : ScopeOf pr l3 p (.decl m n) sc → (sc.d.kind = .struct ∨ sc.d.kind = .enum) →
      Generated pr l3 p (.nominal (.program m n) ((positions (header sc)).map fun x => .formal x.kind x.index))
  | use (r sc xs s a b) : ScopeOf pr l3 p r sc → Generated pr l3 p (.function r xs) →
      Use sc s a → substitute xs a = some b → Generated pr l3 p b
  | field (m n sc xs s a b) : ScopeOf pr l3 p (.decl m n) sc →
      Generated pr l3 p (.nominal (.program m n) xs) →
      Use sc s a → substitute xs a = some b → Generated pr l3 p b
  | part (a b) : Generated pr l3 p a → Subterm a b → Generated pr l3 p b

def FiniteInstances (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  FiniteSet (Generated pr l3 p) ∧ ∀ r, Entry pr l3 p r → FiniteSet (Reachable pr l3 p r) ∧
    (∀ i, Reachable pr l3 p r i →
      FiniteSet (Needed pr l3 p i) ∧ ∀ d, Needed pr l3 p i d → Generated pr l3 p d.term) ∧
    ∀ i j s, Reachable pr l3 p r i → Requests pr l3 p i j s →
      Generated pr l3 p (.function j.fn j.args) ∧
      (∀ sc, Defined pr l3 p j.fn sc →
        ∃ e, DependencyOf pr l3 p e ∧ e.src = i.fn ∧ e.dst = j.fn ∧ e.site = s)

end L3

def ExpandedArguments : Prop :=
  (∀ pr l3 p m, m ∈ Modules.Program.unitModules p →
    type6Inventory pr l3 p m = [] →
    ∀ file d, (file, d) ∈ moduleDecls p m →
      L3.ApplicationChecks (NameScope.of pr l3 p m file d)) ∧
  (∀ ks, L3.Numbering ks) ∧
  (∀ sc, (L3.parameters sc).map Prod.fst = L3.positions (L3.header sc) ∧
    (L3.parameters sc).map Prod.snd = L3.origins sc) ∧
  (∀ xs a b, L3.substitute xs a = some b →
    b.kind = a.kind ∧
    (L3.typePart b = (L3.typePart a).map (Ty.subst (L3.typeParts xs) (L3.constants xs)))) ∧
  (∀ inv ctx site d ts cs decl, Inventory.find? inv d = some decl →
    instantiationFaults inv ctx site (.named d ts cs) = [] →
    ts.length = decl.tparams.length ∧ (cs.length = decl.cparams ∨ (cs = [] ∧ L3.RuntimeForm d))) ∧
  ∃ enc, L3.EncodingFaithful enc

/-- FN-6 is decided on the written graph, even for growth cycles for
which computing the execution closure would not terminate. -/
def WrittenEdges : Prop :=
  ∃ op, ∀ pr l3 p, L3.Formed pr l3 p →
    L3.GraphDecides op pr l3 p ∧
    (L3.PassesFN6 pr l3 p ↔ ∀ e k, ¬ L3.Invalid pr l3 p e k)

def PartTypesFinite : Prop :=
  ∀ inv t, L3.Regular inv → L3.Concrete inv t → L3.FiniteSet (OwnedPart inv t)

end Kernel
