module

public import Whitefoot.ArgumentReader
public import Whitefoot.Typing

/-! # Ordered arguments at written uses

The module judgment and entry discovery read the same written argument
lists, before any concrete call is instantiated. -/

@[expose] public section


namespace Kernel.L3
open Modules (Site TyW CallW DeclRef)

def actual (xs : List Argument) (k : Kind) (j : Nat) : Option Argument :=
  (xs.filter fun x => x.kind == k)[j]?

mutual
def substitute (xs : List Argument) : Argument → Option Argument
  | .typeParam j => actual xs .ty j
  | .fnParam j => actual xs .fn j
  | .constant c => some (.constant (c.subst (constants xs)))
  | .function r ys => (substituteList xs ys).map (.function r)
  | .nominal d ys => (substituteList xs ys).map (.nominal d)
  | a => some a

def substituteList (xs : List Argument) : List Argument → Option (List Argument)
  | [] => some []
  | a :: ys => do
    let b ← substitute xs a
    let zs ← substituteList xs ys
    return b :: zs
end

def memberRoot (d : Modules.DeclView) (mi pi : Nat) : Nat :=
  d.constHeaderPrefix.length + (formalTypes d).length +
    ((d.members.take mi).flatMap fun mem => signatureTypes mem.sig).length + pi

structure Dependency where
  src : DeclRef
  dst : DeclRef
  site : Site
  origin : Site
  args : List Argument
  scope : NameScope
  receiver : NameScope

namespace Discovery

variable {α β : Type}

/-- A failed lookup contributes no witnesses. -/
def through (x : Option α) (f : α → List β) : List β :=
  match x with
  | none => []
  | some a => f a

def atSite (s : Site) (xs : List α) := xs.map (s, ·)

/-- Keep all matching indices, including in headers with repeated names. -/
def positions (xs : List α) (f : Nat → α → List β) : List β :=
  (List.range xs.length).flatMap fun i => through xs[i]? (f i)

def binders (sc : NameScope) (name : String) : List Argument :=
  positions (fnBinders sc) fun k n => if n = name then [.fnParam k] else []

def callee (sc : NameScope) (pt : Point) (c : CallW) :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  (Id.run ((resolveCallee cx pt c).run {})).1

variable (read : FullReader)

def targets (sc : NameScope) (i : Nat) (c : CallW) : List Argument :=
  match callee sc (some i) c with
  | some (.formal g) => binders sc g.name
  | some (.member r iface name) =>
    match memberApp sc r c with
    | .ok (gi, _) =>
      positions iface.members fun j mem =>
        if mem.name = name then binders sc s!"#{gi}.{j} {mem.name}" else []
    | .error _ => []
  | some (.source m _ d) =>
    through (read sc (some i) c.site c.targs) fun xs => [.function (.decl m d.name) xs]
  | some (.prelude n) =>
    if sc.l3.exchange n = true ∨ sc.l3.opKind n = none then
      through (read sc (some i) c.site c.targs) fun xs => [.function (.prel n) xs]
    else []
  | _ => []

def calls (sc : NameScope) : List (Site × Argument) :=
  sc.d.writtenCalls.flatMap fun ic => atSite ic.2.site (targets read sc ic.1 ic.2)

def items (sc : NameScope) (pt : Point) (s : Site) (w : TyW) : List Argument :=
  through (read sc pt s (referentItems sc pt s w)) id

def written (sc : NameScope) : List (Site × Argument) :=
  let ws := expansionItems sc.d ++ sc.d.entries.map fun e => (none, entryItem e, e.site)
  ws.flatMap fun x => atSite x.2.2 (items read sc x.1 x.2.2 x.2.1)

/-- One substitution environment per introduction. A failed child makes
its whole parent fail. A failed root leaves the other roots intact. -/
def renameStep (env : List Argument) : Argument → (Argument → Option Argument) → Option Argument
  | .nominal d xs, f => (xs.mapM f).map (.nominal d)
  | .function r xs, f => (xs.mapM f).map (.function r)
  | .constant (.op o x y), f =>
    match f (.constant x), f (.constant y) with
    | some (.constant l), some (.constant r) =>
      -- Apply the existing folding rule to the two already renamed
      -- operands, without substituting in either of them again.
      some (.constant ((CArg.op o (.param 0) (.param 1)).subst [l, r]))
    | _, _ => none
  | a, _ => substitute env a

def renamed (env roots : List Argument) : List Argument × ArgumentTable.Prepared (Option Argument) :=
  let t := ArgumentTable.prepare none (renameStep env) roots
  (t.roots.filterMap (ArgumentTable.get none t.table), t)

def memberInputs (isc : NameScope) : List Argument :=
  isc.d.members.flatMap fun mem =>
    (signatureTypes mem.sig).flatMap fun w => items read isc none mem.site w

def members (sc : NameScope) : List Argument :=
  positions sc.d.header.generics fun gi g =>
    through (groupScope sc g) fun pair =>
      (renamed (forwards sc gi g) (memberInputs read pair.2)).1

def constructionSites (sc : NameScope) : List (Point × CallW) :=
  sc.d.writtenCalls.map (fun x => (some x.1, x.2)) ++ sc.d.initializerCalls.map (none, ·)

def constructs (sc : NameScope) (pt : Point) (c : CallW) : List Argument :=
  match callee sc pt c with
  | some (.construct d _) => through (read sc pt c.site c.bare) fun xs => [.nominal d xs]
  | _ => []

def constructions (sc : NameScope) : List (Site × Argument) :=
  (constructionSites sc).flatMap fun x => atSite x.2.site (constructs read sc x.1 x.2)

def uses (sc : NameScope) : List (Site × Argument) :=
  calls read sc ++ (atSite sc.d.site (members read sc) ++
    (written read sc ++ constructions read sc))

end Discovery
end Kernel.L3
