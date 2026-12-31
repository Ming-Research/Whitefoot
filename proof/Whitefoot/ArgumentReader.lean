module

public import Whitefoot.ArgumentTable
public import Whitefoot.BindingKeys

/-! # Reading a written argument list in full

The reader keeps every argument of a list, function arguments included, at
every depth. A written type, the arguments of a call and FN-6's graph all
take their function arguments from it. -/

@[expose] public section


namespace Kernel.L3
open Modules (Site TyW DeclRef)

def constants (xs : List Argument) : List CArg :=
  xs.filterMap fun | .constant c => some c | _ => none

mutual
/-- The type of a type argument. A function argument inside a nominal is part
of its type [FN-2]. -/
def typePart : Argument → Option Ty
  | .typeParam j => some (.param j)
  | .int b s => some (.int b s)
  | .float b => some (.float b)
  | .unit => some .unit
  | .nominal d xs => some (.named d (typeParts xs) (constants xs) (fnParts xs))
  | _ => none

/-- The type arguments of a list, in order. -/
def typeParts : List Argument → List Ty
  | [] => []
  | a :: xs => (typePart a).toList ++ typeParts xs

/-- A function argument as a type holds it. -/
def fnPart : Argument → Option FnTy
  | .fnParam j => some (.param j)
  | .function r xs => some (.fn r (typeParts xs) (constants xs) (fnParts xs))
  | _ => none

/-- The function arguments of a list, in order. -/
def fnParts : List Argument → List FnTy
  | [] => []
  | a :: xs => (fnPart a).toList ++ fnParts xs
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

-- A named type's shape has lost its function arguments, so its written
-- items supply its arguments.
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
  match shapeTy sc pt s w with
  | .error _ => .invalid
  | .ok ty =>
    match atomOf ty with
    | some a => .ready [a]
    | none =>
      match ty, w with
      | .named d .., .name _ n :: rest =>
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

end Kernel.L3
