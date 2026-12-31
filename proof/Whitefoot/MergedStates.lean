module

public import Whitefoot.StateReading

/-!
# Two states of two members in one (PAR-1)

[PAR-1] compares two accesses of two members with all that each member has
established where it makes its access. Each member's state goes on from the one
state both are launched in, and names its values and versions as if it ran
alone, so two members, or two iterations, may give one name two contents. This
file puts one member's state beside another over their launch (`mergeSide`):
what is the launch's keeps its name, and what a member made has the member's
tag before it, with every name inside its nodes, facts and joins changed alike.

A value that its kind alone gives from values and versions that keep their
names, such as a literal, an operation's result or a read, is one value whoever
made it [STATE-3], and keeps its name too (`NodeKind.settled`).

The state that results is of no one store: a value or a version is what it is
at every later point, but a root has one version at a time and the members may
have given it two. So it keeps the launch's roots, names, formal observations
and carried forms, and a member's own of those are left out. What reads the
state names the values it asks about.
-/

@[expose] public section


namespace Kernel

/-- What a member's names are in the state of two: `node` of a value or a
version, `join` of a join and `root` of a root. -/
structure SideNames where
  node : String → String
  join : String → String
  root : String → String

namespace SideNames

variable (g : SideNames)

def cond (c : Cond) : Cond := c.map fun t => { t with join := g.join t.join }

def path (p : SPath) : SPath := p.canonical g.node

def target (t : RefTarget) : RefTarget :=
  { t with cond := g.cond t.cond, root := g.root t.root, ver := g.node t.ver, path := g.path t.path,
           capture := t.capture.canonical g.node, projection := t.projection.map g.node, choice := t.choice.map g.node }

def source (s : RangeSource) : RangeSource :=
  { root := g.root s.root, ref := g.node s.ref, projection := s.projection.map g.node }

def refRead (r : RefRead) : RefRead :=
  { target := g.target r.target, version := g.node r.version, path := g.path r.path, origin := g.node r.origin,
    source := r.source.map g.source }

def selection (s : RefSelection) : RefSelection :=
  { root := g.node s.root,
    joins := s.joins.map fun (x, j) =>
      (g.node x, { choice := g.join j.choice, inputs := j.inputs.map fun (i, y) => (i, g.node y) }) }

def tableTarget (t : TableTarget) : TableTarget :=
  { target := g.target t.target, src := g.source t.src, before := g.node t.before }

def call (c : TableCall) : TableCall :=
  { c with operands := c.operands.map fun
      | .value x => .value (g.node x)
      | .ref ts => .ref (ts.map g.tableTarget) }

/-- A selection of an entry, its positions renamed. -/
def selects : SRowSelection → SRowSelection
  | .interval lo hi => .interval (g.node lo) (g.node hi)
  | .page i => .page (g.node i)
  | .segment i => .segment (g.node i)
  | s => s

/-- An entry of a call's row, its positions renamed. -/
def row (r : RowRegion) : RowRegion :=
  { path := g.path r.path, selection := g.selects r.selection, suffix := g.path r.suffix,
    rest := r.rest.map fun x => (g.selects x.1, g.path x.2) }

def written : WriteKind → WriteKind
  | .value x => .value (g.node x)
  | w => w

def value : SVal → SVal
  | .own => .own
  | .lit v => .lit v
  | .row r args => .row r (args.map g.node)
  | .construct tag fields => .construct tag (fields.map fun (s, x) => (s, g.node x))
  | .read ver p => .read (g.node ver) (g.path p)
  | .refRead reads s => .refRead (reads.map g.refRead) (g.selection s)
  | .slot ver src p => .slot (g.node ver) (g.source src) (g.path p)
  | .projection ver src => .projection (g.node ver) (g.source src)
  | .extent ref => .extent (g.node ref)
  | .measure x m => .measure (g.node x) m
  | .ref ts => .ref (ts.map g.target)
  | .summary ts => .summary (ts.map g.target)
  | .guarded ts src => .guarded (ts.map g.target) (src.map g.node)
  | .handed c => .handed (g.call c)

/-- A version, renamed. The places a header's version changes stand for any
offset [STATE-5], and name none. -/
def version : Ver → Ver
  | .base => .base
  | .value x => .value (g.node x)
  | .write old place w => .write (g.node old) (g.path place) (g.written w)
  | .slots old src place w => .slots (g.node old) (g.source src) (g.path place) (g.written w)
  | .region old before src r => .region (g.node old) (g.node before) (g.source src) (g.row r)
  | .stored old c k t => .stored (g.node old) (g.call c) k (g.tableTarget t)
  | .cond c choice chosen other => .cond (g.cond c) (choice.map g.node) (g.node chosen) (g.node other)
  | .joined j inputs => .joined (g.join j) (inputs.map g.node)
  | .header entering changes projected => .header (g.node entering) changes projected

def kind : NodeKind → NodeKind
  | .val v => .val (g.value v)
  | .ver v => .ver (g.version v)

end SideNames

/-- Whether a node's kind alone gives its content from what it reads, whoever
made it [STATE-3]. A value of its own, a join's, a reference's and what a call
or a loop leaves are not so read here. -/
def NodeKind.settled : NodeKind → Bool
  | .val (.lit _) | .val (.row ..) | .val (.construct ..) => true
  | .val (.read ..) | .val (.measure ..) | .val (.extent _) => true
  | .ver (.value _) | .ver (.write _ _ (.value _)) => true
  | _ => false

/-- The joins a state names: those of its conditions, its versions and its
references' reads. -/
def State.joinNames {σ : StateSetting} (st : State σ) : List String :=
  let of := fun (c : Cond) => c.map (·.join)
  ((st.joins.flatMap fun (c, j, _) => j :: of c) ++ st.facts.flatMap (fun f => of f.cond) ++
    st.nodes.flatMap fun n =>
      match n.kind with
      | .ver (.joined j _) => [j]
      | .ver (.cond c _ _ _) => of c
      | .val (.refRead reads s) => s.joins.map (·.2.choice) ++ reads.flatMap fun r => of r.target.cond
      | .val (.ref ts) | .val (.summary ts) | .val (.guarded ts _) => ts.flatMap fun t => of t.cond
      | _ => []).eraseDups

/-- The state `st`, which goes on from `launch`, with what a member has in its
state `here`, which goes on from `launch` too, and the names the member's values
have in it. `own` are the launch's values and versions of which each member has
its own, as each iteration has of its binder [PAR-2]. -/
def mergeSide {σ : StateSetting} (launch : State σ) (own : List String) (tag : String) (st here : State σ) :
    State σ × (String → Option String) :=
  let joins := launch.joinNames
  let roots := launch.roots.map (·.1) ++ launch.nodeRoots
  let named := fun (names : List (String × String)) (x : String) => names.lookup (here.canon x)
  let g : List (String × String) → SideNames := fun names =>
    { node := fun x => (named names x).getD x
      join := fun j => if joins.contains j then j else tag ++ j
      root := fun r => if roots.contains r then r else tag ++ r }
  let (st, names) := here.nodes.reverse.foldl (init := (st, ([] : List (String × String)))) fun (st, names) n =>
    let kind := (g names).kind n.kind
    let kept : Bool := !own.contains n.name &&
      match st.node? n.name with
      | some m => decide (m.kind = kind) && σ.sameTy m.ty n.ty
      | none => kind.settled && decide (kind = n.kind) && n.reads.all fun x => (named names x) == some x
    let name := if kept then n.name else tag ++ n.name
    (st.addNode name kind n.ty, (n.name, name) :: names)
  let g := g names
  let st := here.facts.foldl (init := st) fun st f =>
    let moved := f.stated.names.filterMap fun x =>
      (named names x).bind fun y => if y == x then none else some (x, Term.name y)
    let cond := g.cond f.cond
    let route := f.route.map fun (x, v) => (g.node x, v)
    if moved.isEmpty && cond == f.cond && route == f.route then st.addFact f.id cond f.stated f.source route
    else st.addFact (tag ++ f.id) cond (f.stated.substMany moved) f.source route
  let more := here.joins.filterMap fun (c, j, ins) =>
    if st.joins.any (·.2.1 == g.join j) then none else some (g.cond c, g.join j, ins)
  ({ st with joins := st.joins ++ more }, named names)

end Kernel
