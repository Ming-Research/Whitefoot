import Whitefoot.TypeProof.InstanceChecks
import Whitefoot.TypeProof.SelectedItems

/-! # Reading the full written argument list (L3, piece 14.4)

The type projection forgets functions nested inside nominal types.
Use the elaborated head for its identity and the written children for
its arguments. A binding changes both the scope and the source of tokens.
-/

namespace Kernel.L3.FullArguments

open Modules (DeclRef DeclView FileId ModId Site TyW)

/-- Within one program a binding's own scope determines both its lists.
Keep the declaration itself even when the inventory has duplicate names. -/
structure Key where
  m : ModId
  f : FileId
  d : DeclView
  deriving DecidableEq

def key (sc : NameScope) : Key := ⟨sc.m, sc.f, sc.d⟩

def Key.scope (k : Key) (sc : NameScope) : NameScope :=
  NameScope.of sc.pr sc.l3 sc.p k.m k.f k.d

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

def callable (sc : NameScope) (pt : Point) (s : Site) (q : Modules.Path) (n : Nat) (rest : TyW) : Head :=
  match q.single?.bind fun nm => (fnBinders sc).findIdx? (· == nm) with
  | some j => if n = 0 ∧ rest = [] then .ready [.fnParam j] else .invalid
  | none =>
    match fnTarget sc q pt s, takeItems (rest.length + 1) n rest with
    | some r, some (items, []) => .node (.function r) items
    | _, _ => .invalid

def decode (sc : NameScope) (pt : Point) (s : Site) : TyW → Head
  | [.const c] =>
    match elabConst sc pt s c with
    | .ok a => .ready [.constant a]
    | .error _ => .invalid
  | .fnArg q n :: rest => callable sc pt s q n rest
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

def settle (sc : NameScope) (root : Table → Answer) : Nat → Table → Table
  | 0, t => t
  | n + 1, t =>
    match advance sc t (root t) with
    | none => t
    | some t' => settle sc root n t'

/-- A record belongs either to the bundle or to a module whose package
is a prefix of the directory. Count all splits even on an unverified graph. -/
def bound (p : Modules.Program) : Nat :=
  (p.records.map fun (f, v) => (f.1.length + 2) * v.decls.length).sum

def run (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) : Answer × Table :=
  let root := fun t => readList t sc pt s ws
  let t := settle sc root (2 * bound sc.p) {}
  (root t, t)

def read : FullReader := fun sc pt s ws =>
  match (run sc pt s ws).1 with
  | .ok xs => some (xs.map Argument.erase)
  | _ => none

end Kernel.L3.FullArguments
