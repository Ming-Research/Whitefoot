import Whitefoot.ModuleInputs
import Whitefoot.TypeLayers

/-! # The limit on generic expansion

FN-6 makes the instances of a program finitely many. This limit makes their
number a polynomial in what is written. For a declaration and a source
declaration it leads to, it compares two counts: the different argument
vectors that arrive there, and the different written applications on the
way. `factor` is the number of vectors one written application may stand
for at one declaration.

The nodes are the source functions, structs and enums. A prelude
declaration writes no application, so it is no node. An application is open
when a parameter of its writer occurs in it. A closed application starts at
its target's own row and is no edge. The limit neither reads nor assumes
FN-6. -/

namespace Kernel.L3.ExpansionLimit

open Modules (Params Program ModId Site DeclRef)
open WrittenGraph (Template templates edgesOf distinct atKey paths)

def factor : Nat := 16

/-! ## The graph of open applications -/

/-- A written application. Its writer, target and arguments identify it, so
an exact repeat is the same application. -/
structure Application where
  src : DeclRef
  dst : DeclRef
  args : List Argument
  deriving DecidableEq, Repr

/-- A declaration's own parameters in its expanded header's order. -/
def parameters (sc : NameScope) : List Argument :=
  (positions (header sc)).map fun x => .formal x.kind x.index

/-- The open applications of source declarations, each with its site. A
function argument is an application where it is supplied, and a call through
a function parameter is none. -/
def openEdges (ts : List Template) : List (Application × Site) :=
  ts.flatMap fun (r, sc) => (edgesOf sc).filterMap fun e =>
    match e.dst with
    | .decl .. => if closedArgs e.args then none else some (⟨r, e.dst, e.args⟩, e.origin)
    | .prel _ => none

def applications (ts : List Template) : List Application :=
  (openEdges ts).map Prod.fst

/-! ## The limit -/

section Rule
variable (es : List Application)

/-- The vector that a sequence of open applications, the last one first,
carries from the declaration `g` at `start`. -/
inductive Trace (g : DeclRef) (start : List Argument) :
    List Application → DeclRef → List Argument → Prop where
  | start : Trace g start [] g start
  | step (p : List Application) (e : Application) (xs ys : List Argument) :
      Trace g start p e.src xs → e ∈ es → substituteList xs e.args = some ys →
      Trace g start (e :: p) e.dst ys

/-- The vector `g` starts from arrives at `g` only if an open application
returns it there. -/
def Arrives (g : DeclRef) (start : List Argument) (d : DeclRef) (ys : List Argument) : Prop :=
  ∃ p, p ≠ [] ∧ Trace es g start p d ys

def Step (x y : DeclRef) : Prop := ∃ e ∈ es, e.src = x ∧ e.dst = y

/-- An application on a path from `g` to `d` whose applications are all
open. One behind a closed application is on none. -/
def Leads (g d : DeclRef) (e : Application) : Prop :=
  e ∈ es ∧ Walk (Step es) g e.src ∧ Walk (Step es) e.dst d

/-- At each declaration `d`, the different vectors that arrive from `g` are
at most `factor` times the different applications that lead there. -/
def WithinLimit (g : DeclRef) (start : List Argument) : Prop :=
  ∀ d, ∀ (vs : List (List Argument)) (ws : List Application), vs.Nodup → (∀ v ∈ vs, Arrives es g start d v) →
    ws.Nodup → (∀ e, e ∈ ws ↔ Leads es g d e) → vs.length ≤ factor * ws.length

end Rule

/-- The limit for each judged declaration on the graph of the records `ts`. -/
def Within (ts judged : List Template) : Prop :=
  ∀ t ∈ judged, WithinLimit (applications ts) t.1 (parameters t.2)

/-! ## The search

One breadth-first search from each declaration. It checks the allowance at
each new vector and stops at the first excess, so its cost has the bound the
allowances give, on acceptance and on refusal. -/

def holds {α : Type} [DecidableEq α] (xs : List α) (x : α) : Bool := decide (x ∈ xs)

def reached (es : List Application) (g : DeclRef) : List DeclRef :=
  (paths (es.map fun e => (e.dst, e.src)) [g]).map fun r => r.1.2

/-- The different applications whose writers `g` reaches. The search reads
no other. -/
def searched (es : List Application) (g : DeclRef) : List Application :=
  let front := reached es g
  distinct (es.filter fun e => holds front e.src)

def targets (es : List Application) : List DeclRef := distinct (es.map (·.dst))

/-- The allowance at each target of `es`. -/
def allowances (es : List Application) : List (DeclRef × Nat) :=
  let ds := targets es
  let back := (paths (es.map fun e => (e.src, e.dst)) ds).map Prod.fst
  ds.map fun d =>
    let sources := atKey back d
    (d, factor * (es.filter fun e => holds sources e.dst).length)

def allowance (table : List (DeclRef × Nat)) (d : DeclRef) : Nat := (atKey table d).headD 0

/-- A vector the search found, with the applications that carry it there,
the last one first. A path shares its tail with its predecessor's. -/
structure Found where
  decl : DeclRef
  args : List Argument
  path : List Application := []

def Found.key (x : Found) : DeclRef × List Argument := (x.decl, x.args)

/-- `keys` counts the vectors expanded, `tried` the applications
substituted, and `nodes` the argument nodes those substitutions build. -/
structure Cost where
  keys : Nat := 0
  tried : Nat := 0
  nodes : Nat := 0
  deriving Repr, DecidableEq

def constNodes : CArg → Nat
  | .op _ a b => constNodes a + constNodes b + 1
  | _ => 1

mutual
/-- The nodes `substitute` builds: one for each written node except a type or
function parameter, for which it returns the vector's own argument. -/
def nodes : Argument → Nat
  | .typeParam _ | .fnParam _ => 0
  | .constant c => constNodes c
  | .nominal _ xs | .function _ xs => nodesList xs + 1
  | _ => 1

def nodesList : List Argument → Nat
  | [] => 0
  | a :: xs => nodes a + nodesList xs
end

structure State where
  found : List Found := []
  cost : Cost := {}

/-- The first target with more vectors than its allowance, and all of those
vectors: one more than the allowance. -/
structure Excess where
  target : DeclRef
  allowance : Nat
  found : List Found
  cost : Cost

def vectorsAt (d : DeclRef) (found : List Found) : List Found :=
  found.filter fun y => decide (y.decl = d)

def charge (c : Cost) (e : Application) : Cost :=
  ⟨c.keys, c.tried + 1, c.nodes + nodesList e.args⟩

def attempt (limit : DeclRef → Nat) (x : Found) (e : Application) (s : State) : Except Excess State :=
  match substituteList x.args e.args with
  | none => .ok ⟨s.found, charge s.cost e⟩
  | some ys =>
    if s.found.any (fun y => decide (y.decl = e.dst ∧ y.args = ys)) then
      .ok ⟨s.found, charge s.cost e⟩
    else if (vectorsAt e.dst (s.found ++ [⟨e.dst, ys, e :: x.path⟩])).length ≤ limit e.dst then
      .ok ⟨s.found ++ [⟨e.dst, ys, e :: x.path⟩], charge s.cost e⟩
    else
      .error ⟨e.dst, limit e.dst, vectorsAt e.dst (s.found ++ [⟨e.dst, ys, e :: x.path⟩]),
        charge s.cost e⟩

def attempts (limit : DeclRef → Nat) (x : Found) : List Application → State → Except Excess State
  | [], s => .ok s
  | e :: es, s =>
    match attempt limit x e s with
    | .ok t => attempts limit x es t
    | .error b => .error b

def expand (limit : DeclRef → Nat) (es : List Application) (x : Found) (s : State) :
    Except Excess State :=
  attempts limit x (es.filter fun e => decide (e.src = x.decl))
    ⟨s.found, { s.cost with keys := s.cost.keys + 1 }⟩

/-- Expand the vectors in the order they were found, from the one at `i`.
The first argument only makes the recursion structural. -/
def walk (limit : DeclRef → Nat) (es : List Application) : Nat → Nat → State → Except Excess State
  | 0, _, s => .ok s
  | n + 1, i, s =>
    match s.found[i]? with
    | none => .ok s
    | some x =>
      match expand limit es x s with
      | .ok t => walk limit es n (i + 1) t
      | .error b => .error b

/-- The most vectors the allowances admit over all targets. -/
def capacity (es : List Application) : Nat := (targets es).length * (factor * es.length)

def search (es : List Application) (g : DeclRef) (start : List Argument) : Except Excess State :=
  let own := searched es g
  let limit := allowance (allowances own)
  match expand limit own ⟨g, start, []⟩ {} with
  | .ok s => walk limit own (capacity own + 1) 0 s
  | .error b => .error b

/-! ## The judgment -/

/-- What a refusal reports: the declaration whose applications multiply, the
target, its allowance, and for each vector its applications in order from
the declaration, each with a site that writes it. -/
structure Report where
  origin : DeclRef
  target : DeclRef
  allowance : Nat
  routes : List (List Argument × List (Application × Site))

def report (written : List (Application × Site)) (g : DeclRef) (b : Excess) : Report :=
  { origin := g, target := b.target, allowance := b.allowance
    routes := b.found.map fun x =>
      (x.args, x.path.reverse.map fun e => (e, (atKey written e).headD default)) }

/-- The first excess in the order of the judged declarations. -/
def refusal (ts judged : List Template) : Option Report :=
  let written := openEdges ts
  let es := written.map Prod.fst
  judged.findSome? fun (g, sc) =>
    match search es g (parameters sc) with
    | .ok _ => none
    | .error b => some (report written g b)

/-- The records a module's verdict reads: its own, and the interface records
of the modules it may read. -/
def moduleTemplates (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : List Template :=
  let i := ModuleInput.read p m
  templates pr l3 i.program (m :: i.interfaces)

/-- The module's own declarations, which its verdict judges. -/
def ownTemplates (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : List Template :=
  templates pr l3 (ModuleInput.read p m).program [m]

def moduleRefusal (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : Option Report :=
  refusal (moduleTemplates pr l3 p m) (ownTemplates pr l3 p m)

/-- Composition judges the declarations of every selected module on the
whole graph. It judges what a module's verdict does too, since the module's
smaller graph has the smaller allowance. -/
def compositionRefusal (pr : Params) (l3 : L3Params) (p : Program) : Option Report :=
  let ts := templates pr l3 p p.unitModules
  refusal ts ts

end Kernel.L3.ExpansionLimit
