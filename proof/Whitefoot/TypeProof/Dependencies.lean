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
    (sc.l3.exchange n = true ∨ sc.l3.opKind n = none) ∧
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

def WrittenItem (sc : NameScope) (pt : Point) (s : Site) (w : Modules.TyW) : Prop :=
  (pt, w, s) ∈ rawItems sc.d ∨
    (pt = none ∧ ∃ entry ∈ sc.d.entries, s = entry.site ∧ w = entryItem entry)

/-- Read a member in its interface and rename the interface parameters
into the introducing header, including earlier groups' offsets. -/
def MemberUse (sc : NameScope) (s : Site) (a : Argument) : Prop :=
  s = sc.d.site ∧ ∃ gi : Nat, ∃ g, sc.d.header.generics[gi]? = some g ∧
    ∃ r isc, groupScope sc g = some (r, isc) ∧ ∃ mem ∈ isc.d.members,
      ∃ w b, w ∈ signatureTypes mem.sig ∧ ItemAt isc none mem.site w b ∧
        substitute (forwards sc gi g) b = some a

def Construction (sc : NameScope) (s : Site) (id : DeclId) (xs : List Argument) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  ∃ pt c, ((∃ i, pt = some i ∧ (i, c) ∈ sc.d.writtenCalls) ∨
      (pt = none ∧ c ∈ sc.d.initializerCalls)) ∧ s = c.site ∧
    (∃ variant, (Id.run ((resolveCallee cx pt c).run {})).1 = some (.construct id variant)) ∧
    Expands sc pt s c.bare xs

def ArgumentUse (sc : NameScope) (s : Site) (a : Argument) : Prop :=
  MemberUse sc s a ∨
  (∃ pt w, WrittenItem sc pt s w ∧ ItemAt sc pt s w a) ∨
  ∃ id xs, Construction sc s id xs ∧ a = .nominal id xs

def Use (sc : NameScope) (s : Site) (a : Argument) : Prop :=
  Call sc s a ∨ ArgumentUse sc s a

def Cites (faults : List Staged) (s : Site) (rule : String) (k : Nat) : Prop :=
  ∃ payload, (Modules.Stage.semantic, condRej rule k s payload) ∈ faults

/-- The argument's own prefix determines its arity. A sibling in the
surrounding type or call cannot supply a missing argument. -/
def RawFunction (sc : NameScope) (pt : Point) (s qualifierSite : Site) (q : Modules.Path)
    (qualifier items : List Modules.TyW) : Prop :=
  ∃ ordinal k a rest tail, (rawTokens sc.d)[ordinal]? = some (pt, s, q, k, a, rest) ∧
    qualifierSite = (sc.d.rawQualifierSites.lookup ordinal).getD s ∧
    fnArgumentItems k a rest = some (qualifier, items, tail)

/-- FN-3 condition 6 concerns a generic actual's complete list. Condition 9
reads the written items of a callable with no further parameters, before
group expansion. Both name the raw argument's own site. -/
def RawChecks (sc : NameScope) (errors : List Staged) : Prop :=
  ∀ pt s qualifierSite q qualifier items, RawFunction sc pt s qualifierSite q qualifier items →
    let partialArg := ∃ payload, (Modules.Stage.semantic, condRej "FN-3" 6 s (q.text :: payload)) ∈ errors
    match fnArgTarget sc q pt s qualifier with
    | .error miss =>
      if q.single?.isSome && sc.l3.opNames.contains ((q.comps.getLast?).getD "") then partialArg
      else ∀ r ∈ fnArgNameFaults sc q pt s qualifierSite qualifier miss, r ∈ errors
    | .ok target =>
      (target.takesArguments sc = false → items ≠ [] →
        (Modules.Stage.semantic, condRej "FN-3" 9 s
          (qualifiedCalleeSpelling q (qualifier.map argumentSpelling) :: items.map argumentSpelling)) ∈ errors) ∧
      (target.takesArguments sc = true →
        (∃ r xs ks, target.ordinaryRef = some r ∧ Expands sc pt s items xs ∧
          functionHeader sc r = some ks ∧ xs.map Argument.kind ≠ ks) → partialArg)

/-- A binding applies the interface directly. Its arguments can expand
to several positions before the first member. An empty member table
still owes the complete header and the FN-3 rejection at its use. -/
def BindingApplication (sc : NameScope) (errors : List Staged) : Prop :=
  ∀ q items, sc.d.bindsTo = some (q, items) →
    let site := (sc.d.sitesAt 0 0 sc.d.site).argument
    (ArgumentsPass sc.pr sc.l3 sc.p → ∃ dst xs, BindingTarget sc q dst ∧
      Expands sc none site items xs ∧ xs.map Argument.kind = header dst ∧
      fullList sc (header sc) xs = true) ∧
    ∀ dst xs, BindingTarget sc q dst → Expands sc none site items xs → xs.map Argument.kind ≠ header dst →
      Cites errors site "FN-3" 3

/-- A binding contributes a fixed argument list. Inspect each written
use before expansion, since an applied binding has no Expands derivation.
The binding declaration's own head names its interface. -/
def BindingUses (sc : NameScope) (errors : List Staged) : Prop :=
  ∀ (root j : Nat) pt w parent q n r b,
    sc.d.constRoots[root]? = some (pt, w, parent) → 0 < j →
    w[j]? = some (Modules.WTok.name q n) →
    groupTarget sc pt parent q = some (.binding r b) →
      (ArgumentsPass sc.pr sc.l3 sc.p → n = 0) ∧
      (n ≠ 0 → Cites errors (sc.d.sitesAt root j parent).argument "FN-3" 3)

/-- A binding writes its selected instantiation at the entry. Its own
FN-3 table and FN-4 refinement checks stay at the declaration, even if
no client ever expands the binding. -/
def BindingEntries (sc : NameScope) (errors : List Staged) : Prop :=
  (∀ e ∈ sc.d.entries,
    match fnArgTarget sc e.fn none e.site e.qualifier with
    | .error miss =>
      ∀ r ∈ fnArgNameFaults sc e.fn none e.site (e.qualifierSite.getD e.site) e.qualifier miss, r ∈ errors
    | .ok target =>
      (target.takesArguments sc = false → e.targs ≠ [] →
        (Modules.Stage.semantic, condRej "FN-3" 9 e.site
          (qualifiedCalleeSpelling e.fn (e.qualifier.map argumentSpelling) :: e.targs.map argumentSpelling)) ∈ errors) ∧
      (target.takesArguments sc = true →
        ∀ r xs ks, target.ordinaryRef = some r →
          Expands sc none e.site [entryItem e] [.function r xs] →
          functionHeader sc r = some ks → xs.map Argument.kind ≠ ks → Cites errors e.site "FN-2" 1)) ∧
  ∀ bad ∈ entryFaults sc sc.d, bad ∈ errors ∧ ∃ e ∈ sc.d.entries, bad.2.site = e.site

def DirectChecks (sc : NameScope) (errors : List Staged) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  ∀ i c, (i, c) ∈ sc.d.writtenCalls →
    let callee := (Id.run ((resolveCallee cx (some i) c).run {})).1
    let generics := match callee with
      | some (.source _ _ d) => some d.header.generics
      | some (.prelude n) => (sc.l3.prelSig n).map (·.generics)
      | _ => none
    (generics = some [] → c.targs ≠ [] →
      (Modules.Stage.semantic, condRej "FN-2" 4 (calleeArgumentSite sc.d (some i) c)
        (c.callee.text :: c.targs.map argumentSpelling)) ∈ errors) ∧
    ∀ r xs ks, TargetOf sc i c (.function r xs) → directHeader sc r = some ks →
      xs.map Argument.kind ≠ ks → generics ≠ some [] →
        match r with
        | .prel n =>
          if sc.l3.exchange n then
            ∃ bad, (Modules.Stage.semantic, bad) ∈ errors ∧ bad.rule = "OP-10" ∧ bad.site = c.site
          else Cites errors c.site "FN-2" 1
        | _ => Cites errors c.site "FN-2" 1

/-- Each cvalue constructor has a resolved nominal and a complete
ordered instantiation. A shape error belongs to the constructor even
when the const item's declared type is well formed. -/
def InitializerChecks (sc : NameScope) (errors : List Staged) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  ∀ c ∈ sc.d.initializerCalls,
    let result := Id.run ((resolveCallee cx none c).run {})
    (∀ bad ∈ result.2.staged, bad ∈ errors) ∧
    (ArgumentsPass sc.pr sc.l3 sc.p → ∃ id v xs,
      result.1 = some (.construct id v) ∧ Expands sc none c.site c.bare xs ∧
      nominalHeader sc id = some (xs.map Argument.kind) ∧ fullList sc (header sc) xs = true) ∧
    ∀ id v xs ks, result.1 = some (.construct id v) → Expands sc none c.site c.bare xs →
      nominalHeader sc id = some ks → xs.map Argument.kind ≠ ks → Cites errors c.site "TYPE-5" 6

/-- Locate a nominal in a written type or inside an argument list.
The prefix selects the occurrence and the arity delimits its children.
The enclosing application need not elaborate for this occurrence to
have an FN-2 obligation. -/
def NominalAt (sc : NameScope) (parent site : Site) (id : DeclId) (xs : List Argument) : Prop :=
  ∃ root : Nat, ∃ pre : Modules.TyW, ∃ pt q k rest items tail,
    sc.d.constRoots[root]? = some (pt, pre ++ (Modules.WTok.name q k :: rest), parent) ∧
    (pre ≠ [] ∨ root < sc.d.constHeader.length) ∧ groupTarget sc pt parent q = none ∧
    takeItems (rest.length + 1) k rest = some (items, tail) ∧
    site = (sc.d.sitesAt root pre.length parent).argument ∧
    Expands sc pt site [Modules.WTok.name q k :: items.flatten] [.nominal id xs]

inductive Walk {α : Type} (step : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Walk step x x
  | next (x y z : α) : step x y → Walk step y z → Walk step x z

/-- Read the dependencies before expanding any group. A forwarded
member depends on the binding that supplies it. -/
def BindingStep (pr : Params) (l3 : L3Params) (p : Program) (x y : DeclRef) : Prop :=
  ∃ m ∈ p.unitModules, ∃ f d, (f, d) ∈ moduleDecls p m ∧ d.kind = .binding ∧ x = .decl m d.name ∧
    let sc := NameScope.of pr l3 p m f d
    (∃ w s, ((s = d.site ∧ ∃ iface items, d.bindsTo = some (iface, items) ∧ w ∈ items) ∨
      (∃ e ∈ d.entries, s = e.site ∧ w ∈ e.qualifier ++ e.targs)) ∧
      ∃ q b, Modules.WTok.name q 0 ∈ w ∧ groupTarget sc none s q = some (.binding y b)) ∨
    (∃ e ∈ d.entries, e.qualifier = [] ∧ ∃ b j, fnArgTarget sc e.fn none e.site = .ok (.member y b j)) ∨
    (∃ pt s q k rest, (pt, s, q, k, 0, rest) ∈ rawTokens d ∧
      ∃ b j, fnArgTarget sc q pt s = .ok (.member y b j))

/-- A binding that a group use written in the declaration names, directly or
through the bindings its own lists name, whose declaration cites FN-2
condition 1. A misapplied nominal a binding supplies is reported at the
binding that writes it [DIAG-4], not again at each use. -/
def SuppliedMisfit (sc : NameScope) : Prop :=
  ∃ pt s w q y b z, WrittenItem sc pt s w ∧ Modules.WTok.name q 0 ∈ w ∧
    groupTarget sc pt s q = some (.binding y b) ∧ Walk (BindingStep sc.pr sc.l3 sc.p) y z ∧
    ∃ m f d, (f, d) ∈ moduleDecls sc.p m ∧ z = .decl m d.name ∧
      ∃ site, Cites (argumentFaults (NameScope.of sc.pr sc.l3 sc.p m f d)) site "FN-2" 1

/-- The outer constructor is judged by TYPE-5. Nested applications,
including its arguments, still owe FN-2, at the use or at a binding that
supplies them. A missing introduction fails before an expanded argument
vector can exist. -/
def ApplicationChecks (sc : NameScope) : Prop :=
  let errors := argumentFaults sc
  let inv := Inventory.ofProgram sc.pr sc.l3 sc.p
  (ArgumentsPass sc.pr sc.l3 sc.p →
    (∀ pt s w, WrittenItem sc pt s w → ∃ xs, Expands sc pt s [referentBody sc pt s w] xs) ∧
    (∀ s a, Call sc s a → fullCall sc a = true) ∧
    (∀ s a, ArgumentUse sc s a → fullArgument sc (header sc) a = true) ∧
    ∀ s a, Use sc s a →
      ∀ b, Subterm a b → ∀ t, typePart b = some t →
        ArgumentType inv (boundsOf sc sc.d) ((header sc).count .const) t) ∧
  (∀ pt s w, WrittenItem sc pt s w →
    ∀ left q k rest, w = left ++ (Modules.WTok.name q k :: rest) →
    ∀ r d, groupTarget sc pt s q = some (.iface r d) →
    ∀ items tail, takeItems (rest.length + 1) k rest = some (items, tail) →
      introductionOf sc r items = none → Cites (applicationFaults sc sc.d) s "FN-3" 3) ∧
  DirectChecks sc errors ∧ RawChecks sc errors ∧ BindingApplication sc errors ∧
  BindingUses sc errors ∧ BindingEntries sc errors ∧ InitializerChecks sc errors ∧
  (∀ bad ∈ errors, bad ∈ moduleStaged sc.pr sc.l3 sc.p sc.m) ∧
  (∀ parent site id xs, NominalAt sc parent site id xs →
    (nominalHeader sc id).isSome = true → fitsNominal sc id xs = false → Cites errors site "FN-2" 1) ∧
  ∀ s a, Use sc s a → ∀ id xs, Subterm a (.nominal id xs) →
    (nominalHeader sc id).isSome = true → fitsNominal sc id xs = false →
      (Construction sc s id xs ∧ a = .nominal id xs ∧ Cites errors s "TYPE-5" 6) ∨
      (¬ (Construction sc s id xs ∧ a = .nominal id xs) ∧
        (Cites errors s "FN-2" 1 ∨ (∃ site, NominalAt sc s site id xs ∧ Cites errors site "FN-2" 1) ∨
          SuppliedMisfit sc))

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

def Arc (pr : Params) (l3 : L3Params) (p : Program) (m : Modules.ModId) (x y : DeclRef) : Prop :=
  ∃ e, DependencyIn pr l3 p [m] e ∧ e.src = x ∧ e.dst = y

/-- A written arc of the unit: a declaration of a unit module whose written
use names another declaration of a unit module. -/
def WrittenArc (pr : Params) (l3 : L3Params) (p : Program) (x y : DeclRef) : Prop :=
  ∃ sc s args, ScopeOf pr l3 p x sc ∧ Written sc s y args ∧ ∃ sc', ScopeOf pr l3 p y sc'

def Invalid (pr : Params) (l3 : L3Params) (p : Program) (e : Dependency) (k : Nat) : Prop :=
  DependencyIn pr l3 p [e.scope.m] e ∧ Walk (Arc pr l3 p e.scope.m) e.dst e.src ∧
  ∃ a, e.args[k]? = some a ∧ admitted (header e.scope) (header e.receiver) k a = false

/-- Checkable evidence for the path back from the receiving template. -/
def Route (arc : DeclRef → DeclRef → Prop) (last : DeclRef) : DeclRef → List DeclRef → Prop
  | x, [] => x = last
  | x, y :: ys => arc x y ∧ Route arc last y ys

/-- FN-3 condition 7 has a nonempty witness even for a single binding.
Neither direction assumes successful expansion or passing FN-6. -/
def BindingChecks (pr : Params) (l3 : L3Params) (p : Program) (m : Modules.ModId) : Prop :=
  let step := BindingStep pr l3 p
  let faults := bindingCycleFaults pr l3 p m
  (∀ f d, (f, d) ∈ moduleDecls p m → d.kind = .binding →
    ∀ y, step (.decl m d.name) y → Walk step y (.decl m d.name) → Cites faults d.site "FN-3" 7) ∧
  ∀ bad ∈ faults, bad ∈ moduleStaged pr l3 p m ∧
    ∃ f d, (f, d) ∈ moduleDecls p m ∧ d.kind = .binding ∧
      ∃ y path, step (.decl m d.name) y ∧ Route step (.decl m d.name) y path ∧
        bad = (Modules.Stage.semantic, condRej "FN-3" 7 d.site ((y :: path).map Modules.DeclRef.name))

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

/-- A request carries evidence for a diagnostic. Only its term, the
declaration and full ordered arguments, identifies a nominal instance. -/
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

/-- Keep the read site in the caller, but resolve the type in the
constant's own record. A local of the same spelling supplies no item. -/
def constantSources (sc : NameScope) : List (Site × NameScope) :=
  (Modules.indexed sc.d.stmts).flatMap fun (i, st) =>
    let atoms := st.exprs.flatMap Modules.ExprW.atoms
    let places := atoms.filterMap fun
      | .read pl | .move pl | .borrow pl => some pl
      | _ => none
    let roots := match st.kind with
      | .letDestr _ _ _ _ src _ => src :: places
      | _ => places
    roots.filterMap fun pl =>
      match lookup sc (placeBaseUse pl (some i)) with
      | .ok (.target (.decl (.decl m n) _) .namedConst) =>
        (inventoryScope sc.pr sc.l3 sc.p m n (· == .constDecl)).map fun source => (pl.site, source)
      | _ => none

/-- The applications in the type of a constant a declaration reads,
expanded in the constant's own record. -/
def ConstantItem (sc : NameScope) (a : Argument) : Prop :=
  ∃ s source, (s, source) ∈ constantSources sc ∧ ItemAt source none source.d.site source.d.constTy a

/-- The applications in a function's signature, read at its declaration:
its members' and its parameters', results' and function parameters'
types. -/
def SignatureItem (sc : NameScope) (a : Argument) : Prop :=
  MemberUse sc sc.d.site a ∨
    ∃ w ∈ (sc.d.header.params ++ sc.d.header.results).map (·.ty) ++ formalTypes sc.d,
      ItemAt sc none sc.d.site w a

/-- A bundle selects the standard library modules its records name
[MOD-10, PROG-2]. Every function that a written use of a unit
declaration names, by a call, a function argument at any depth or a
binding's entry, or that the type of a constant it reads names, is
declared in a selected module. -/
def CallTargetsSelected (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  ∀ r sc, ScopeOf pr l3 p r sc → ∀ a n name xs, ((∃ s, Use sc s a) ∨ ConstantItem sc a) →
    Subterm a (.function (.decl n name) xs) → n ∈ p.unitModules

/-- Types supplied by other records. Expand the written term before
projecting any Ty. A constant is closed, whereas a function boundary
uses the callee's entire actual vector, including function bindings. -/
inductive Inferred (pr : Params) (l3 : L3Params) (p : Program) (i : Instance) :
    Site → Argument → Prop where
  | constant (sc s source a) : Defined pr l3 p i.fn sc → (s, source) ∈ constantSources sc →
      ItemAt source none source.d.site source.d.constTy a → Inferred pr l3 p i s a
  | signature (sc a b) : boundaryScope pr l3 p i.fn = some sc →
      (MemberUse sc sc.d.site a ∨
        ∃ w ∈ (sc.d.header.params ++ sc.d.header.results).map (·.ty) ++ formalTypes sc.d,
          ItemAt sc none sc.d.site w a) →
      substitute i.args a = some b → Inferred pr l3 p i sc.d.site b

/-- Only the type applications in a supplied callback's arguments are
included here. Its body is reached separately by Requests. -/
inductive Requested (pr : Params) (l3 : L3Params) (p : Program) (i : Instance) :
    NominalDemand → Prop where
  | argument (sc d) : boundaryScope pr l3 p i.fn = some sc →
      Demands pr l3 p (.function i.fn i.args) d → d.request = sc.d.site → Requested pr l3 p i d
  | inferred (s a d) : Inferred pr l3 p i s a → Demands pr l3 p a d →
      d.request = s → Requested pr l3 p i d
  | written (sc s a b d) : Defined pr l3 p i.fn sc → Use sc s a →
      substitute i.args a = some b → Demands pr l3 p b d → d.request = s → Requested pr l3 p i d
  | nested (parent s a b d) : Requested pr l3 p i parent → Use parent.scope s a →
      substitute parent.args a = some b → Demands pr l3 p b d →
      d.request = parent.request → Requested pr l3 p i d

/-- All requests in one execution closure contribute to a single set.
In particular a callee's result can supply a type inferred by its caller. -/
def Needed (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) (key : Argument) : Prop :=
  ∃ i d, Reachable pr l3 p r i ∧ Requested pr l3 p i d ∧ d.term = key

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
  | inferred (i : Instance) (s a) : Generated pr l3 p (.function i.fn i.args) →
      Inferred pr l3 p i s a → Generated pr l3 p a
  | field (m n sc xs s a b) : ScopeOf pr l3 p (.decl m n) sc →
      Generated pr l3 p (.nominal (.program m n) xs) →
      Use sc s a → substitute xs a = some b → Generated pr l3 p b
  | part (a b) : Generated pr l3 p a → Subterm a b → Generated pr l3 p b

/-- The terms the nominals of the unit generate through their fields
alone: `Generated`'s nominal, field and part rules. -/
inductive FieldGenerated (pr : Params) (l3 : L3Params) (p : Program) : Argument → Prop where
  | nominal (m n sc) : ScopeOf pr l3 p (.decl m n) sc → (sc.d.kind = .struct ∨ sc.d.kind = .enum) →
      FieldGenerated pr l3 p (.nominal (.program m n) ((positions (header sc)).map fun x => .formal x.kind x.index))
  | field (m n sc xs s a b) : ScopeOf pr l3 p (.decl m n) sc →
      FieldGenerated pr l3 p (.nominal (.program m n) xs) →
      Use sc s a → substitute xs a = some b → FieldGenerated pr l3 p b
  | part (a b) : FieldGenerated pr l3 p a → Subterm a b → FieldGenerated pr l3 p b

def FiniteInstances (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  FiniteSet (Generated pr l3 p) ∧ ∀ r, Entry pr l3 p r → FiniteSet (Reachable pr l3 p r) ∧
    FiniteSet (fun a => ∃ i s, Reachable pr l3 p r i ∧ Inferred pr l3 p i s a) ∧
    (∀ i s a, Reachable pr l3 p r i → Inferred pr l3 p i s a → Generated pr l3 p a) ∧
    FiniteSet (Needed pr l3 p r) ∧
    (∀ key, Needed pr l3 p r key → Generated pr l3 p key) ∧
    ∀ i j s, Reachable pr l3 p r i → Requests pr l3 p i j s →
      Generated pr l3 p (.function j.fn j.args) ∧
      (∀ sc, Defined pr l3 p j.fn sc →
        ∃ e, DependencyOf pr l3 p e ∧ e.src = i.fn ∧ e.dst = j.fn ∧ e.site = s)

end L3

def ExpandedArguments : Prop :=
  (∀ pr l3 p m, m ∈ Modules.Program.unitModules p →
    type6Inventory pr l3 p m = [] →
    L3.BindingChecks pr l3 p m ∧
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

/-- An applied type has finitely many owned parts, even before the
instance checks establish concrete capacities. -/
def PartTypesFinite : Prop :=
  ∀ inv t, L3.Regular inv → L3.Applied inv t → L3.FiniteSet (OwnedPart inv t)

end Kernel
