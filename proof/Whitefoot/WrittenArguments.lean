import Whitefoot.ArgumentTable
import Whitefoot.BindingKeys
import Whitefoot.Typing

/-! # Ordered arguments at written uses

The module judgment and entry discovery read the same written argument
lists, before any concrete call is instantiated. -/

namespace Kernel.L3
open Modules (Site TyW CallW DeclRef)

def constants (xs : List Argument) : List CArg :=
  xs.filterMap fun | .constant c => some c | _ => none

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

/-- An interface use forwards the binders followed by its member
parameters. The binding case of Expands instead reads each entry in
the declaring scope of the binding. -/
def forwards (sc : NameScope) (gi : Nat) (g : Modules.Generic) : List Argument :=
  g.binders.map (fun b =>
    if Modules.isTypeId b then Argument.typeParam (typeParamIndex sc.d b)
    else .constant (.param (constParamIndex sc.d b))) ++
  (Modules.indexed (fnBinders sc)).filterMap fun (j, n) =>
    if n.startsWith s!"#{gi}." then some (.fnParam j) else none

-- At a named type the type projection would forget function arguments.
def atomOf : Ty → Option Argument
  | .param j => some (.typeParam j)
  | .int n signed => some (.int n signed)
  | .float n => some (.float n)
  | .unit => some .unit
  | _ => none

abbrev FullReader := NameScope → Point → Site → List Modules.TyW → Option (List Argument)

/-- External prelude signatures write a single element directly.
Source declarations can abbreviate the list with groups. -/
def referentBody (sc : NameScope) (pt : Point) (s : Site) (w : Modules.TyW) : Modules.TyW :=
  match w with
  | .run :: rest => rest
  | .name q 1 :: rest =>
    match lookup sc (typeNameUse q pt s) with
    | .ok (.target (.prelude "Run" _) _) => rest
    | _ => w
  | _ => w

/-- Remove only a reference wrapper. FN-2 counts expanded positions,
so the one element of Run can have empty groups on either side.
A short prefix or an extra tail retains the unreadable wrapper. -/
def referentItems (sc : NameScope) (pt : Point) (s : Site) (w : Modules.TyW) : List Modules.TyW :=
  match w with
  | .run :: rest => [rest]
  | .name q k :: rest =>
    match lookup sc (typeNameUse q pt s) with
    | .ok (.target (.prelude "Run" _) _) =>
      match takeItems (rest.length + 1) k rest with
      | some (items, []) => items
      | _ => [w]
    | _ => [w]
  | _ => [w]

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

namespace FullArguments

open Modules (DeclView)

structure Table where
  known : List Key := []
  done : List (Key × List Argument) := []

def Table.get (t : Table) (k : Key) : Option (List Argument) :=
  (t.done.find? fun row => decide (row.1 = k)).map Prod.snd

inductive Answer where
  | ok (xs : List Argument)
  | need (k : Key)
  | bad

def Answer.thenRead (a : Answer) (f : List Argument → Answer) : Answer :=
  match a with
  | .ok xs => f xs
  | .need k => .need k
  | .bad => .bad

def many (one : TyW → Answer) : List TyW → Answer
  | [] => .ok []
  | w :: ws => (one w).thenRead fun xs =>
    (many one ws).thenRead fun ys => .ok (xs ++ ys)

/-- A single head can supply any number of arguments. Only a function
or nominal application recursively reads the children as actuals. -/
inductive Head where
  | ready (xs : List Argument)
  | node (build : List Argument → Argument) (items : List TyW)
  | binding (k : Key)
  | member (k : Key) (b : DeclView) (ordinal : Nat)
  | invalid

def typed (sc : NameScope) (pt : Point) (s : Site) (w : TyW) : Head :=
  match elabTy sc pt s w with
  | .error _ => .invalid
  | .ok ty =>
    match atomOf ty with
    | some a => .ready [a]
    | none =>
      match ty, w with
      | .named d _ _, .name _ n :: rest =>
        match takeItems (rest.length + 1) n rest with
        | some (items, []) => .node (.nominal d) items
        | _ => .invalid
      | _, _ => .invalid

def named (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path) (n : Nat) (rest : TyW) : Head :=
  match groupTarget sc pt s q with
  | none => typed sc pt s (.name q n :: rest)
  | some (.iface r _) =>
    match takeItems (rest.length + 1) n rest with
    | some (items, []) =>
      match introductionOf sc r items with
      | some (gi, g) => .ready (forwards sc gi g)
      | none => .invalid
    | _ => .invalid
  | some (.binding r b) =>
    if n = 0 ∧ rest = [] then
      match scopeOf sc r b with
      | some src => .binding (key src)
      | none => .invalid
    else .invalid

def callable (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path) (n a : Nat) (rest : TyW) : Head :=
  if a == 0 then
    match fnArgTarget sc q pt s with
    | .ok (.formal j) => if n = 0 ∧ rest = [] then .ready [.fnParam j] else .invalid
    | .ok (.member r b j) =>
      if n = 0 ∧ rest = [] then
        match scopeOf sc r b with
        | some src => .member (key src) b j
        | none => .invalid
      else .invalid
    | .ok target =>
      if target.takesArguments sc || n == 0 then
        match target.ordinaryRef, takeItems (rest.length + 1) n rest with
        | some r, some (items, []) => .node (.function r) items
        | _, _ => .invalid
      else .invalid
    | .error _ => .invalid
  else if n == 0 then
    match takeItems (rest.length + 1) a rest with
    | some (qualifier, []) =>
      match fnArgTarget sc q pt s qualifier with
      | .ok (.formal j) => .ready [.fnParam j]
      | _ => .invalid
    | _ => .invalid
  else .invalid

def decode (sc : NameScope) (pt : Point) (s : Site) : TyW → Head
  | [.const c] =>
    match elabConst sc pt s c with
    | .ok a => .ready [.constant a]
    | .error _ => .invalid
  | .fnArg q n a :: rest => callable sc pt s q n a rest
  | .name q n :: rest => named sc pt s q n rest
  | w => typed sc pt s w

def Head.run (h : Head) (t : Table) (children : List TyW → Answer) : Answer :=
  match h with
  | .ready xs => .ok xs
  | .node build items => (children items).thenRead fun xs => .ok [build xs]
  | .binding k =>
    match t.get k with
    | some xs => .ok xs
    | none => .need k
  | .member k b j =>
    match t.get k with
    | some xs =>
      match bindingMemberArg b j xs with
      | some x => if x.kind = .fn then .ok [x] else .bad
      | none => .bad
    | none => .need k
  | .invalid => .bad

def items (t : Table) (sc : NameScope) (pt : Point) (s : Site) : Nat → List TyW → Answer
  | 0, _ => .bad
  | depth + 1, ws =>
    many (fun w => (decode sc pt s w).run t (items t sc pt s depth)) ws

def readList (t : Table) (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) : Answer :=
  items t sc pt s (ws.flatten.length + 1) ws

def destination (src : NameScope) (q : Modules.Path) : Option NameScope :=
  match groupTarget src none (src.d.sitesAt 0 0 src.d.site).argument q with
  | some (.iface r i) => scopeOf src r i
  | _ => none

def body (t : Table) (src : NameScope) : Answer :=
  let b := src.d
  match b.bindsTo with
  | none => .bad
  | some (target, args) =>
    match destination src target with
    | none => .bad
    | some dst =>
      if b.entries.map (·.member) = dst.d.members.map (·.name) then
        (readList t src none (b.sitesAt 0 0 b.site).argument args).thenRead fun xs =>
          if xs.map (some ·.kind) = interfacePositions dst.d then
            (readList t src none b.site (b.entries.map entryItem)).thenRead fun ys => .ok (xs ++ ys)
          else .bad
      else .bad

/-- An attempt can discover a declaration or complete one. A second
request for a pending key leaves the other declarations to be tried. -/
def discover (t : Table) (k : Key) : Option Table :=
  if k ∈ t.known then none else some { t with known := k :: t.known }

def attempt (sc : NameScope) (t : Table) (k : Key) : Option Table :=
  match t.get k with
  | some _ => none
  | none =>
    match body t (k.scope sc) with
    | .ok xs => some { t with done := (k, xs) :: t.done }
    | .need other => discover t other
    | .bad => none

def advance (sc : NameScope) (t : Table) (root : Answer) : Option Table :=
  match root with
  | .need k => (discover t k).orElse fun _ => t.known.findSome? (attempt sc t)
  | _ => none

def settle (sc : NameScope) (root : Table → Answer) : Nat → Table → Answer × Table
  | 0, t => (root t, t)
  | n + 1, t =>
    let a := root t
    match advance sc t a with
    | none => (a, t)
    | some t' => settle sc root n t'

def run (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) : Answer × Table :=
  let root := fun t => readList t sc pt s ws
  let a := root {}
  match advance sc {} a with
  | none => (a, {})
  | some t => settle sc root (2 * bound sc.p - 1) t

def read : FullReader := fun sc pt s ws =>
  match (run sc pt s ws).1 with
  | .ok xs => some xs
  | _ => none

end FullArguments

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
