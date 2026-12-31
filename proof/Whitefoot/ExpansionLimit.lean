module

public import Whitefoot.ModuleInputs
public import Whitefoot.TypeLayers

/-! # The limit on generic expansion

FN-6 makes the instances of a program finitely many. This limit makes the
number that one module's input generates a polynomial in what that input
writes. For a declaration and a source declaration it leads to, it compares
two counts: the different argument vectors that arrive there, and the
different written applications on the way. `factor` is the number of vectors
one written application may stand for at one declaration.

The nodes are the source functions, structs and enums. A prelude
declaration writes no application, so it is no node. An application is open
when a parameter of its writer occurs in it. A closed application starts at
its target's own row and is no edge. The limit neither reads nor assumes
FN-6. -/

@[expose] public section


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

-- spec FN-12 ce71e1645b4e3cde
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

-- spec FN-12 254420c0aba3caf3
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

-- spec FN-12 f908c9806678aba6
/-- At each declaration `d`, the different vectors that arrive from `g` are
at most `factor` times the different applications that lead there. -/
def WithinLimit (g : DeclRef) (start : List Argument) : Prop :=
  ∀ d, ∀ (vs : List (List Argument)) (ws : List Application), vs.Nodup → (∀ v ∈ vs, Arrives es g start d v) →
    ws.Nodup → (∀ e, e ∈ ws ↔ Leads es g d e) → vs.length ≤ factor * ws.length

end Rule

/-- The limit for each judged declaration on the graph of the records `ts`. -/
def Within (ts judged : List Template) : Prop :=
  ∀ t ∈ judged, WithinLimit (applications ts) t.1 (parameters t.2)

/-! ## Shared subterms

Two equal vectors can arrive along different paths, built apart. Comparing
their terms would read a repeated child once for each occurrence, twice as
often at each level of `Pair<T, T>`. So the search keeps one table of the
subterms its vectors hold. A row names its children by their numbers, and two
terms are equal exactly when their numbers are. -/

-- spec FN-12 cf9578c469055562
/-- A term whose children are rows. An atom has no children. -/
inductive Node where
  | atom (a : Argument)
  | nominal (d : DeclId) (children : List Nat)
  | function (r : DeclRef) (children : List Nat)
  | op (o : String) (left right : Nat)
  deriving DecidableEq

/-- `term` is what the row stands for. No lookup reads it. -/
structure Row where
  node : Node
  term : Argument

/-- `read` counts the rows that lookups compare, all of them for each. -/
structure Table where
  rows : List Row := []
  read : Nat := 0

def intern (n : Node) (a : Argument) (t : Table) : Nat × Table :=
  match t.rows.findIdx? fun r => decide (r.node = n) with
  | some i => (i, ⟨t.rows, t.read + t.rows.length⟩)
  | none => (t.rows.length, ⟨t.rows ++ [⟨n, a⟩], t.read + t.rows.length⟩)

/-- A vector's arguments, each with its number. -/
abbrev Numbered := List (Argument × Nat)

def numberedConstants (env : Numbered) : List (CArg × Nat) :=
  env.filterMap fun x =>
    match x.1 with
    | .constant c => some (c, x.2)
    | _ => none

/-- An operation over substituted operands, folded as `CArg.subst` does. -/
def folded (o : String) : CArg → CArg → CArg
  | .lit x, .lit y =>
    match CArg.foldOp o x y with
    | some v => .lit v
    | none => .op o (.lit x) (.lit y)
  | a, b => .op o a b

def joined (subst : Bool) (o : String) (a b : CArg) : CArg :=
  match subst with
  | true => folded o a b
  | false => .op o a b

/-- Number the value `c` of an operation over the numbered `x` and `y`. A
folded value is an atom. -/
def internOp (o : String) (x y : CArg × Nat) (c : CArg) (t : Table) : Nat × Table :=
  match c with
  | .op .. => intern (.op o x.2 y.2) (.constant c) t
  | _ => intern (.atom (.constant c)) (.constant c) t

/-- The value and number of `c`, with `env`'s constants for its parameters.
Without `subst` the term stays as written, and `env` is empty. -/
def internConst (subst : Bool) (env : Numbered) : CArg → Table → (CArg × Nat) × Table
  | .param j, t =>
    match (numberedConstants env)[j]? with
    | some x => (x, t)
    | none =>
      let r := intern (.atom (.constant (.param j))) (.constant (.param j)) t
      ((.param j, r.1), r.2)
  | .op o a b, t =>
    let x := internConst subst env a t
    let y := internConst subst env b x.2
    let c := joined subst o x.1.1 y.1.1
    let r := internOp o x.1 y.1 c y.2
    ((c, r.1), r.2)
  | .lit n, t =>
    let r := intern (.atom (.constant (.lit n))) (.constant (.lit n)) t
    ((.lit n, r.1), r.2)
  | .named n, t =>
    let r := intern (.atom (.constant (.named n))) (.constant (.named n)) t
    ((.named n, r.1), r.2)

mutual
/-- The number of the term `substitute` gives, or without `subst` of the
term itself. A parameter's number is the vector's, with no lookup. -/
def internArg (subst : Bool) (env : Numbered) : Argument → Table → (Argument × Nat) × Table
  | .typeParam j, t =>
    match (env.filter fun x => x.1.kind == .ty)[j]? with
    | some x => (x, t)
    | none => let r := intern (.atom (.typeParam j)) (.typeParam j) t; ((.typeParam j, r.1), r.2)
  | .fnParam j, t =>
    match (env.filter fun x => x.1.kind == .fn)[j]? with
    | some x => (x, t)
    | none => let r := intern (.atom (.fnParam j)) (.fnParam j) t; ((.fnParam j, r.1), r.2)
  | .constant c, t =>
    let r := internConst subst env c t
    ((.constant r.1.1, r.1.2), r.2)
  | .nominal d xs, t =>
    let ys := internList subst env xs t
    let a := .nominal d (ys.1.map Prod.fst)
    let r := intern (.nominal d (ys.1.map Prod.snd)) a ys.2
    ((a, r.1), r.2)
  | .function f xs, t =>
    let ys := internList subst env xs t
    let a := .function f (ys.1.map Prod.fst)
    let r := intern (.function f (ys.1.map Prod.snd)) a ys.2
    ((a, r.1), r.2)
  | .int n s, t => let r := intern (.atom (.int n s)) (.int n s) t; ((.int n s, r.1), r.2)
  | .float n, t => let r := intern (.atom (.float n)) (.float n) t; ((.float n, r.1), r.2)
  | .unit, t => let r := intern (.atom .unit) .unit t; ((.unit, r.1), r.2)

def internList (subst : Bool) (env : Numbered) : List Argument → Table → Numbered × Table
  | [], t => ([], t)
  | a :: xs, t =>
    let r := internArg subst env a t
    let rs := internList subst env xs r.2
    (r.1 :: rs.1, rs.2)
end

/-! ## The search

One breadth-first search from each declaration. It checks the allowance at
each new vector and stops at the first excess, so the allowances bound its
work on acceptance and on refusal. It compares vectors by the numbers of their
arguments. -/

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

/-- A vector the search found, with the number of each argument and the
applications that carry it there, the last one first. A path shares its tail
with its predecessor's. -/
structure Found where
  decl : DeclRef
  args : List Argument
  numbers : List Nat
  path : List Application := []

def Found.key (x : Found) : DeclRef × List Argument := (x.decl, x.args)

/-- `keys` counts the vectors expanded, `tried` the applications
substituted, `nodes` the written argument nodes those substitutions visit,
`rows` the table rows compared to number their results, and `vectors` the
vectors compared to find a repeat. A row and a vector hold at most one number
for each argument of one written list. -/
structure Cost where
  keys : Nat := 0
  tried : Nat := 0
  nodes : Nat := 0
  rows : Nat := 0
  vectors : Nat := 0
  deriving Repr, DecidableEq

def constNodes : CArg → Nat
  | .op _ a b => constNodes a + constNodes b + 1
  | _ => 1

mutual
/-- The nodes of an argument, each occurrence counted. -/
def nodes : Argument → Nat
  | .constant c => constNodes c
  | .nominal _ xs | .function _ xs => nodesList xs + 1
  | _ => 1

def nodesList : List Argument → Nat
  | [] => 0
  | a :: xs => nodes a + nodesList xs
end

structure State where
  found : List Found := []
  table : Table := {}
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

/-- `t` is the table after the application, and `n` vectors were compared. -/
def charge (c : Cost) (e : Application) (t : Table) (n : Nat) : Cost :=
  ⟨c.keys, c.tried + 1, c.nodes + nodesList e.args, t.read, c.vectors + n⟩

def attempt (limit : DeclRef → Nat) (x : Found) (e : Application) (s : State) : Except Excess State :=
  match substituteList x.args e.args with
  | none => .ok ⟨s.found, s.table, charge s.cost e s.table 0⟩
  | some ys =>
    let r := internList true (x.args.zip x.numbers) e.args s.table
    let ns := r.1.map Prod.snd
    let cost := charge s.cost e r.2 s.found.length
    if s.found.any (fun y => decide (y.decl = e.dst ∧ y.numbers = ns)) then
      .ok ⟨s.found, r.2, cost⟩
    else if (vectorsAt e.dst (s.found ++ [⟨e.dst, ys, ns, e :: x.path⟩])).length ≤ limit e.dst then
      .ok ⟨s.found ++ [⟨e.dst, ys, ns, e :: x.path⟩], r.2, cost⟩
    else
      .error ⟨e.dst, limit e.dst, vectorsAt e.dst (s.found ++ [⟨e.dst, ys, ns, e :: x.path⟩]), cost⟩

def attempts (limit : DeclRef → Nat) (x : Found) : List Application → State → Except Excess State
  | [], s => .ok s
  | e :: es, s =>
    match attempt limit x e s with
    | .ok t => attempts limit x es t
    | .error b => .error b

def expand (limit : DeclRef → Nat) (es : List Application) (x : Found) (s : State) :
    Except Excess State :=
  attempts limit x (es.filter fun e => decide (e.src = x.decl))
    ⟨s.found, s.table, { s.cost with keys := s.cost.keys + 1 }⟩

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

/-- The vector the search starts from, numbered as it stands. -/
def startVector (g : DeclRef) (start : List Argument) : Found :=
  ⟨g, start, (internList false [] start {}).1.map Prod.snd, []⟩

def initial (start : List Argument) : State :=
  let t := (internList false [] start {}).2
  ⟨[], t, { rows := t.read }⟩

def search (es : List Application) (g : DeclRef) (start : List Argument) : Except Excess State :=
  let own := searched es g
  let limit := allowance (allowances own)
  match expand limit own (startVector g start) (initial start) with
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

/-- The nodes that the interface records of `ms` declare. A name's
interface record and its definition are two records of one node. -/
def interfaceTemplates (pr : Params) (l3 : L3Params) (p : Program) (ms : List ModId) : List Template :=
  (templates pr l3 p ms).filter fun t => Modules.isInterface t.2.f

/-- What a module's input holds: its own records, and the interface records
of the modules it may read. -/
def moduleTemplates (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : List Template :=
  let i := ModuleInput.read p m
  templates pr l3 i.program [m] ++ interfaceTemplates pr l3 i.program i.interfaces

/-- The module's own declarations. -/
def ownTemplates (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : List Template :=
  templates pr l3 (ModuleInput.read p m).program [m]

/-- The part of a module's verdict that every reader of its interface can
repeat: the declarations of its interface record, on interface records
alone. The bodies are left out because a body can raise an allowance, and a
reader of the interface does not see it. -/
def interfaceRefusal (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : Option Report :=
  let i := ModuleInput.read p m
  refusal (interfaceTemplates pr l3 i.program (m :: i.interfaces))
    (interfaceTemplates pr l3 i.program [m])

/-- All the module's declarations, on everything its input holds. -/
def wholeRefusal (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : Option Report :=
  refusal (moduleTemplates pr l3 p m) (ownTemplates pr l3 p m)

/-- The limit's verdict on a module. No other judgment applies the limit:
composition does not count, and the growth that a chain of modules builds
through their bodies is judged nowhere. -/
def moduleRefusal (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : Option Report :=
  match interfaceRefusal pr l3 p m with
  | some r => some r
  | none => wholeRefusal pr l3 p m

/-- The limit on the declarations of the interface records `m` reads. A
check of `m` runs it before it expands any instance, since an instance of
`m` can enter those declarations. A refusal is the verdict of the module
that declares its origin and none on `m`. -/
def readsRefusal (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : Option Report :=
  let i := ModuleInput.read p m
  refusal (moduleTemplates pr l3 p m) (interfaceTemplates pr l3 i.program i.interfaces)

/-- The declaration a refusal names: its interface record's where it has
one, as a definition repeats that declaration [MOD-15]. -/
def siteOf (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (r : DeclRef) : Site :=
  let i := ModuleInput.read p m
  let ts := interfaceTemplates pr l3 i.program (m :: i.interfaces) ++ ownTemplates pr l3 p m
  ((ts.find? fun t => decide (t.1 = r)).map (·.2.d.site)).getD default

/-- The rejection of a refusal at `site`: the target, its allowance, and
each vector's applications in order, each with its target and its site. -/
def Report.rejection (site : Site) (r : Report) : Modules.Rejection :=
  { rule := "FN-12", site
    payload := r.target.text :: toString r.allowance :: r.routes.map fun route =>
      " ".intercalate (route.2.map fun e => s!"{e.1.dst.text}@{e.2.start}")
    repair := some "Close, share or move applications on the way until the vectors that arrive are at most 16 for each open application left." }

-- spec FN-12 9e8a30a65bf60f16
-- spec FN-12 e0b8df875128772b
-- spec FN-12 8852b20e11dc1e35
-- spec FN-12 99af4131359b8f8f
-- spec FN-12 c85d289aa50d961c
-- spec FN-12 5fdb41d7f9c3c2c1
-- spec FN-12 af63f04c86020e88
-- spec FN-12 eb892c30656f95f1
-- spec FN-12 2bf64940ff137797
-- spec FN-12 d9437a2e4d437d39
-- spec FN-12 abb917d9e46f2eae
-- spec FN-12 f345de2ac367640a
-- spec FN-12 ce7d01f6a3482e37
-- spec FN-12 21ab60044be41602
-- spec FN-12 68d99403db02c20b
/-- The limit as a judgment of `m`'s check. FN-6 comes first, so a module
with a report of FN-6 has none here. Then come the interfaces `m` reads and
`m`'s own verdict, before any instance is formed. -/
def reports (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : List Modules.Rejection :=
  if (WrittenGraph.faults (WrittenGraph.build pr l3 (ModuleInput.read p m).program [m]) m).isEmpty then
    match readsRefusal pr l3 p m with
    | some r => [r.rejection (siteOf pr l3 p m r.origin)]
    | none =>
      match moduleRefusal pr l3 p m with
      | some r => [r.rejection (siteOf pr l3 p m r.origin)]
      | none => []
  else []

def judgment (pr : Params) (l3 : L3Params) : Modules.ModuleJudgment :=
  { stage := .semantic, judge := reports pr l3 }

end Kernel.L3.ExpansionLimit

namespace Kernel

-- spec TYPE-2 f143dae5badee8e4
-- spec TYPE-7 f143dae5badee8e4
-- spec SET-1 f143dae5badee8e4
-- spec FN-2 f143dae5badee8e4
-- spec TYPE-5 4b86965c732814da
-- spec CONST-1 4b86965c732814da
-- spec FN-3 4b86965c732814da
-- spec FN-5 4122f013a2e4f148
-- spec TYPE-6 22c69af72deda699
-- spec TYPE-6 9510ed7f0645d39d
/-- Chapter 6's module judgments, each at its stage of DIAG-4: TYPE-6's
conditions 1 to 5 in the inventory stage; every failed lookup in the
resolution stage; every other condition in the semantic stage, FN-12 as a
judgment of its own. Each reads the module's own records as written and the
interfaces it reaches (`ModuleInput.read`), not the view fields typing fills
in [MOD-8]. -/
def chapter6Judgments (pr : Modules.Params) (l3 : L3Params) : List Modules.ModuleJudgment :=
  [L3.ModuleInput.judgment pr l3 .inventory, L3.ModuleInput.judgment pr l3 .resolution,
   L3.ModuleInput.judgment pr l3 .semantic, L3.ExpansionLimit.judgment pr l3]

end Kernel
