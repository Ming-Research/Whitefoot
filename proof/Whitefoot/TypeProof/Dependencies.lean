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

def Use (sc : NameScope) (s : Site) (a : Argument) : Prop :=
  Call sc s a ∨
  ∃ w, ((∃ f ∈ sc.d.fields, w = f.ty ∧ s = f.site) ∨
        (∃ x ∈ sc.d.header.params ++ sc.d.header.results, w = x.ty ∧ s = sc.d.site)) ∧
    (Expands sc none s [w] [a] ∨
      ∃ rest, w = Modules.WTok.run :: rest ∧ Expands sc none s [rest] [a])

def Written (sc : NameScope) (s : Site) (dst : DeclRef) (args : List Argument) : Prop :=
  ∃ a, Use sc s a ∧ (Subterm a (.function dst args) ∨
    ∃ m n, dst = .decl m n ∧ Subterm a (.nominal (.program m n) args))

/-- Resolve forwarding by a finite derivation over supplies. Keep the
supplier's scope for the variables in the term it wrote. -/
inductive Supplies (pr : Params) (l3 : L3Params) (p : Program) :
    DeclRef → Nat → NameScope → Argument → Prop where
  | binds (r sc site dst xs j f ys) :
      ScopeOf pr l3 p r sc → Written sc site dst xs →
      actual xs .fn j = some (.function f ys) → Supplies pr l3 p dst j sc (.function f ys)
  | forward (r sc site dst xs j k owner a) :
      ScopeOf pr l3 p r sc → Written sc site dst xs →
      actual xs .fn j = some (.fnParam k) → Supplies pr l3 p r k owner a →
      Supplies pr l3 p dst j owner a

structure Dependency where
  src : DeclRef
  dst : DeclRef
  site : Site
  args : List Argument
  scope : NameScope
  receiver : NameScope

def DependencyOf (pr : Params) (l3 : L3Params) (p : Program) (e : Dependency) : Prop :=
  ∃ src, ScopeOf pr l3 p e.src src ∧ ScopeOf pr l3 p e.dst e.receiver ∧
    ((e.scope = src ∧ Written src e.site e.dst e.args) ∨
      ∃ j, Call src e.site (.fnParam j) ∧
        Supplies pr l3 p e.src j e.scope (.function e.dst e.args))

inductive Walk {α : Type} (step : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Walk step x x
  | next (x y z : α) : step x y → Walk step y z → Walk step x z

def Arc (pr : Params) (l3 : L3Params) (p : Program) (x y : DeclRef) : Prop :=
  ∃ e, DependencyOf pr l3 p e ∧ e.src = x ∧ e.dst = y

def Invalid (pr : Params) (l3 : L3Params) (p : Program) (e : Dependency) (k : Nat) : Prop :=
  DependencyOf pr l3 p e ∧ Walk (Arc pr l3 p) e.dst e.src ∧
  ∃ a, e.args[k]? = some a ∧ admitted (header e.scope) (header e.receiver) k a = false

/-- Checkable evidence for the path back from the receiving template. -/
def Route (arc : DeclRef → DeclRef → Prop) (last : DeclRef) : DeclRef → List DeclRef → Prop
  | x, [] => x = last
  | x, y :: ys => arc x y ∧ Route arc last y ys

def ReportsChange (pr : Params) (l3 : L3Params) (p : Program) (e : Dependency)
    (k : Nat) (r : Modules.Rejection) : Prop :=
  r.rule = "FN-6" ∧ r.site = e.site ∧ r.repair.isSome = true ∧
  ∃ path a, Route (Arc pr l3 p) e.src e.dst path ∧ e.args[k]? = some a ∧
    r.payload = (e.src :: e.dst :: path).map Modules.DeclRef.text ++ [reprStr a]

/-- The decision takes the finite written graph alone. The equality
below connects its result to the module that reports the error. -/
structure GraphOps where
  build : Params → L3Params → Program → List Dependency
  faults : List Dependency → Modules.ModId → List Staged

def GraphDecides (op : GraphOps) (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  let es := op.build pr l3 p
  (∀ e, e ∈ es ↔ DependencyOf pr l3 p e) ∧
  ∀ m ∈ p.unitModules,
    let faults := op.faults es m
    faults = (moduleStaged pr l3 p m).filter (fun x => x.2.rule == "FN-6") ∧
    (∀ e k, Invalid pr l3 p e k → (∃ n, e.src = .decl m n) →
      ∃ r, (Modules.Stage.semantic, r) ∈ faults ∧ ReportsChange pr l3 p e k r) ∧
    ∀ x ∈ faults, x.1 = .semantic ∧ ∃ e : Dependency, ∃ k n, e.src = .decl m n ∧
      Invalid pr l3 p e k ∧ ReportsChange pr l3 p e k x.2

def Formed (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  Declarations inv ∧
  ∀ m ∈ p.unitModules, type6Inventory pr l3 p m = [] ∧
    ∀ f d, (f, d) ∈ moduleDecls p m →
      let sc := NameScope.of pr l3 p m f d
      (typeDecl sc inv).1 = [] ∧ groupFaults sc d = [] ∧ applicationFaults sc d = [] ∧
      bindingFaults sc d = [] ∧ rawArgsOf sc d = [] ∧ entryFaults sc d = []

/-- This relation reads only written calls at the resolved definition.
It has no queue, fuel, or hypothesis about expansion cost. -/
def Requests (pr : Params) (l3 : L3Params) (p : Program) (i j : Instance) (s : Site) : Prop :=
  ∃ sc a, Defined pr l3 p i.fn sc ∧ Call sc s a ∧
    substitute i.args a = some (.function j.fn j.args)

def Calls (pr : Params) (l3 : L3Params) (p : Program) (i j : Instance) : Prop :=
  ∃ s, Requests pr l3 p i j s

def Reachable (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Instance → Prop :=
  Walk (Calls pr l3 p) (root r)

def Entry (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Prop :=
  let typed := p.typed pr l3
  ∃ e ∈ Modules.namedEntries typed, Modules.entryFunctionFailure typed e = none ∧
    r = Modules.entryFunction typed.ownRoot e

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
    ∀ i j s, Reachable pr l3 p r i → Requests pr l3 p i j s →
      Generated pr l3 p (.function j.fn j.args) ∧
      (∀ sc, Defined pr l3 p j.fn sc →
        ∃ e, DependencyOf pr l3 p e ∧ e.src = i.fn ∧ e.dst = j.fn ∧ e.site = s)

end L3

/-- FN-6 is decided on the written graph, even for growth cycles for
which computing the execution closure would not terminate. -/
def WrittenEdges : Prop :=
  ∃ op, ∀ pr l3 p, L3.Formed pr l3 p →
    L3.GraphDecides op pr l3 p ∧
    (L3.PassesFN6 pr l3 p ↔ ∀ e k, ¬ L3.Invalid pr l3 p e k)

def PartTypesFinite : Prop :=
  ∀ inv t, L3.Regular inv → L3.Concrete inv t → L3.FiniteSet (OwnedPart inv t)

end Kernel
