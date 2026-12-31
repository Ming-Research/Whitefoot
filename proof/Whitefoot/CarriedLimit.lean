module

public import Whitefoot.Carried

/-!
# The limit on carried invariants (part L11)

INV-2 lets a type carry a declared invariant once for each path that reaches
its declaring type, and those paths can double at each level of a program's
types. This file states the limit the model puts on them, and gives a
procedure that decides it without building the paths of a type over the
limit.

The rule is in the first section and reads only `carried`, the types' steps
and which type leads to which: a declared invariant lies on at most
`carryFactor` nonempty carried paths for each distinct step on a way to its
declaring type. `research/investigations/carried-invariants/LIMIT.md` gives
the reasons for its form. `carryLimitRejection` of `DeclaredInvariants.lean`
judges it at the positions that carry invariants.

The rest is the procedure. It numbers the types a root reaches
(`carryGraphC`), so that after the graph is built only numbers are compared.
A search from the declarations backward (`searchTable`) finds, for a prefix
of a path, which steps can still end at a declaration without returning to a
type of the prefix, and how far away the nearest is. A prefix no step of
which can end is dropped, so every prefix kept lies on a carried path, and a
count of prefixes is a lower bound on the number of paths. The decision for
one invariant stops as soon as that count exceeds the invariant's allowance.

Every function that loops is a `Counted` one and charges the work to a
counter of `CarryCost` where it does it. One comparison of two types is one
unit of `typeCompares`: what a comparison costs in the size of the types'
text is the concern of shared type arguments, not of this file.
-/

@[expose] public section


namespace Kernel

/-! ## The rule -/

-- spec INV-2 2024a9a4e9a4d61e
/-- The nonempty paths a declared invariant may lie on for each distinct step
on a way to its declaring type. -/
def carryFactor : Nat := 16

section Rule

variable (base : RelSetting) (inp : CarryInputs base)

/-- A type leads to another when owned-part steps reach the one from the
other. Types may repeat on the way and subscripts are not counted. -/
inductive PartLeads : base.Ty → base.Ty → Prop
  | refl (U : base.Ty) : PartLeads U U
  | step {U d : base.Ty} {s : PartStep base.Ty} :
      s ∈ inp.steps U → PartLeads s.ty d → PartLeads U d

/-- A step on a way from `T` to `d`, as the type it is a step of and its
place among that type's steps: the type is one `T` leads to, and the step's
part leads to `d`. This is plain reachability. A step that lies on no path
INV-2 allows counts too, because deciding whether one does means finding two
disjoint paths in a directed graph. -/
def IsWay (T d : base.Ty) (w : base.Ty × Nat) : Prop :=
  PartLeads base inp T w.1 ∧ ∃ s, (inp.steps w.1)[w.2]? = some s ∧ PartLeads base inp s.ty d

/-- `n` is the number of distinct steps on a way from `T` to `d`. -/
def Ways (T d : base.Ty) (n : Nat) : Prop :=
  ∃ l : List (base.Ty × Nat), l.Nodup ∧ (∀ w, w ∈ l ↔ IsWay base inp T d w) ∧ l.length = n

/-- The items of the carried set that lift, over a nonempty path, the
invariant of place `rank` among those `d` declares. The invariants `T`
declares itself have the empty path and are not counted. -/
def carriedPaths (T d : base.Ty) (rank : Nat) : List (Lifted base.Ty) :=
  (carried base inp T).filter fun c => !c.path.isEmpty && (base.sameTy c.owner d && c.rank == rank)

/-- The invariant of place `rank` among those `d` declares lies on more
nonempty carried paths of `T` than its allowance. -/
def OverCarryLimit (T d : base.Ty) (rank : Nat) : Prop :=
  ∃ n, Ways base inp T d n ∧ carryFactor * n < (carriedPaths base inp T d rank).length

/-- The limit: `T` carries each declared invariant on no more nonempty paths
than its allowance. -/
def WithinCarryLimit (T : base.Ty) : Prop := ∀ d rank, ¬ OverCarryLimit base inp T d rank

/-- The item a refusal of `T` names: the first of the carried set, in its
order, that has a nonempty path and whose invariant is over its allowance. It
fixes both the invariant and the path. -/
def CarryExcess (T : base.Ty) (c : Lifted base.Ty) : Prop :=
  ∃ before after, carried base inp T = before ++ c :: after ∧ c.path ≠ [] ∧
    OverCarryLimit base inp T c.owner c.rank ∧
    ∀ b ∈ before, b.path ≠ [] → ¬ OverCarryLimit base inp T b.owner b.rank

end Rule

namespace CarryLimit

/-! ## Counting the work -/

/-- What the procedure counts. -/
inductive Counter where
  /-- Comparisons of two types while the types a root reaches are numbered. -/
  | typeCompares
  /-- Nodes visited to build a graph or to copy it with other declarations. -/
  | nodesBuilt
  /-- Steps built. -/
  | stepsBuilt
  /-- Declarations built. -/
  | declsBuilt
  /-- Nodes and steps visited to count the ways of one invariant. -/
  | waySteps
  /-- States visited by the backward searches. -/
  | searchStates
  /-- Steps visited by the backward searches. -/
  | searchSteps
  /-- Comparisons of a node with the nodes of a prefix. -/
  | blockedChecks
  /-- Steps tried from a prefix, kept or dropped. -/
  | children
  /-- Declarations read at a node. -/
  | declsRead
  /-- Cells written for lists of prefixes and items, and for paths. -/
  | pathCells
  /-- Comparisons that find the invariant of the item a refusal names. -/
  | orderCompares

/-- An amount for each counter. -/
structure CarryCost where
  typeCompares : Nat := 0
  nodesBuilt : Nat := 0
  stepsBuilt : Nat := 0
  declsBuilt : Nat := 0
  waySteps : Nat := 0
  searchStates : Nat := 0
  searchSteps : Nat := 0
  blockedChecks : Nat := 0
  children : Nat := 0
  declsRead : Nat := 0
  pathCells : Nat := 0
  orderCompares : Nat := 0

namespace CarryCost

/-- The amount of one counter. -/
def get (c : CarryCost) : Counter → Nat
  | .typeCompares => c.typeCompares
  | .nodesBuilt => c.nodesBuilt
  | .stepsBuilt => c.stepsBuilt
  | .declsBuilt => c.declsBuilt
  | .waySteps => c.waySteps
  | .searchStates => c.searchStates
  | .searchSteps => c.searchSteps
  | .blockedChecks => c.blockedChecks
  | .children => c.children
  | .declsRead => c.declsRead
  | .pathCells => c.pathCells
  | .orderCompares => c.orderCompares

/-- Two amounts together. -/
def add (a b : CarryCost) : CarryCost where
  typeCompares := a.typeCompares + b.typeCompares
  nodesBuilt := a.nodesBuilt + b.nodesBuilt
  stepsBuilt := a.stepsBuilt + b.stepsBuilt
  declsBuilt := a.declsBuilt + b.declsBuilt
  waySteps := a.waySteps + b.waySteps
  searchStates := a.searchStates + b.searchStates
  searchSteps := a.searchSteps + b.searchSteps
  blockedChecks := a.blockedChecks + b.blockedChecks
  children := a.children + b.children
  declsRead := a.declsRead + b.declsRead
  pathCells := a.pathCells + b.pathCells
  orderCompares := a.orderCompares + b.orderCompares

/-- An amount for one counter alone. -/
def single : Counter → Nat → CarryCost
  | .typeCompares, n => { typeCompares := n }
  | .nodesBuilt, n => { nodesBuilt := n }
  | .stepsBuilt, n => { stepsBuilt := n }
  | .declsBuilt, n => { declsBuilt := n }
  | .waySteps, n => { waySteps := n }
  | .searchStates, n => { searchStates := n }
  | .searchSteps, n => { searchSteps := n }
  | .blockedChecks, n => { blockedChecks := n }
  | .children, n => { children := n }
  | .declsRead, n => { declsRead := n }
  | .pathCells, n => { pathCells := n }
  | .orderCompares, n => { orderCompares := n }

end CarryCost

/-- A result with the work that made it. -/
structure Counted (α : Type) where
  val : α
  cost : CarryCost

instance : Monad Counted where
  pure a := ⟨a, {}⟩
  bind x f := let y := f x.val; ⟨y.val, x.cost.add y.cost⟩

/-- Charge `n` to a counter. -/
def tick (k : Counter) (n : Nat) : Counted Unit := ⟨(), .single k n⟩

/-- The lists `f` gives for the elements of a list, one after another. Each
element charges one, its list's length, and what `f` charges. -/
def flatMapC {α β : Type} (k : Counter) (f : α → Counted (List β)) : List α → Counted (List β)
  | [] => pure []
  | x :: xs => do
    let ys ← f x
    let zs ← flatMapC k f xs
    let _ ← tick k (1 + ys.length)
    pure (ys ++ zs)

/-! ## The graph -/

/-- A step of a node: its place among the node's steps, the step itself, 1
for a subscript and 0 otherwise, and the node it leads to. -/
structure GStep (Ty : Type) where
  place : Nat
  step : PartStep Ty
  cost : Nat
  to : Nat

/-- A declared invariant of a node: its place among the type's invariants,
the invariant, and the number of its own bound variables. -/
structure GDecl where
  rank : Nat
  inv : TypeInvariant
  need : Nat

/-- A type a root reaches. -/
structure GNode (Ty : Type) where
  ty : Ty
  steps : List (GStep Ty)
  decls : List GDecl

/-- The types a root reaches, the root first. A step names the type of its
part by that type's index. Two steps of one node to one node stay two
steps. -/
structure CarryGraph (Ty : Type) where
  nodes : Array (GNode Ty)

namespace CarryGraph

variable {Ty : Type}

/-- The number of types. -/
def size (g : CarryGraph Ty) : Nat := g.nodes.size

/-- The steps of a node. -/
def stepsAt (g : CarryGraph Ty) (v : Nat) : List (GStep Ty) :=
  match g.nodes[v]? with
  | some n => n.steps
  | none => []

/-- The declared invariants of a node. -/
def declsAt (g : CarryGraph Ty) (v : Nat) : List GDecl :=
  match g.nodes[v]? with
  | some n => n.decls
  | none => []

/-- The number of steps. -/
def stepCount (g : CarryGraph Ty) : Nat := (g.nodes.toList.map fun n => n.steps.length).sum

/-- The number of declared invariants. -/
def declCount (g : CarryGraph Ty) : Nat := (g.nodes.toList.map fun n => n.decls.length).sum

end CarryGraph

/-- A list with each element replaced by a function of its index, counted
from `i`, and itself. -/
def mapFrom {α β : Type} (f : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | i, a :: l => f i a :: mapFrom f (i + 1) l

/-- The index of a type among those seen, which it joins at the end when it
is new. -/
def internC {Ty : Type} (same : Ty → Ty → Bool) (t : Ty) : List Ty → Counted (Nat × List Ty)
  | [] => pure (0, [t])
  | u :: us => do
    let _ ← tick .typeCompares 1
    if same t u then pure (0, u :: us)
    else do
      let r ← internC same t us
      pure (r.1 + 1, u :: r.2)

/-- The steps of a node from place `k` on, and the types seen after them. -/
def stepsC {Ty : Type} (same : Ty → Ty → Bool) :
    Nat → List (PartStep Ty) → List Ty → Counted (List (GStep Ty) × List Ty)
  | _, [], seen => pure ([], seen)
  | k, s :: ss, seen => do
    let _ ← tick .stepsBuilt 1
    let r ← internC same s.ty seen
    let q ← stepsC same (k + 1) ss r.2
    pure ({ place := k, step := s, cost := if s.isIndex then 1 else 0, to := r.1 } :: q.1, q.2)

/-- The declared invariants of a node. -/
def declsOf (is : List TypeInvariant) : List GDecl :=
  is.zipIdx.map fun i => { rank := i.2, inv := i.1, need := i.1.ownBinders }

/-- The nodes from index `i` on: the types seen are handled in turn, each
adding the new types its steps reach. -/
def nodesC {base : RelSetting} (inp : CarryInputs base) :
    Nat → Nat → List base.Ty → Counted (List (GNode base.Ty))
  | 0, _, _ => pure []
  | fuel + 1, i, seen => do
    let _ ← tick .nodesBuilt (i + 1)
    match seen[i]? with
    | none => pure []
    | some u => do
      let q ← stepsC base.sameTy 0 (inp.steps u) seen
      let _ ← tick .declsBuilt (inp.declares u).length
      let rest ← nodesC inp fuel (i + 1) q.2
      pure ({ ty := u, steps := q.1, decls := declsOf (inp.declares u) } :: rest)

/-- The graph of the types `T` reaches. -/
def carryGraphC {base : RelSetting} (inp : CarryInputs base) (T : base.Ty) :
    Counted (CarryGraph base.Ty) := do
  let ns ← nodesC inp inp.instances.length 0 [T]
  pure { nodes := ns.toArray }

/-- The graph of the types `T` reaches. -/
def carryGraph {base : RelSetting} (inp : CarryInputs base) (T : base.Ty) : CarryGraph base.Ty :=
  (carryGraphC inp T).val

/-- A graph is that of a root: its nodes are the types the root leads to,
each once and the root first, with their steps and declared invariants in
order. -/
structure Represents (base : RelSetting) (inp : CarryInputs base) (T : base.Ty)
    (g : CarryGraph base.Ty) : Prop where
  root : (g.nodes[0]?).map GNode.ty = some T
  distinct : (g.nodes.toList.map GNode.ty).Nodup
  nodes : ∀ U, U ∈ g.nodes.toList.map GNode.ty ↔ PartLeads base inp T U
  steps : ∀ n ∈ g.nodes.toList, n.steps.map (fun s => (s.step, s.place)) = (inp.steps n.ty).zipIdx
  costs : ∀ n ∈ g.nodes.toList, ∀ s ∈ n.steps, s.cost = if s.step.isIndex then 1 else 0
  targets : ∀ n ∈ g.nodes.toList, ∀ s ∈ n.steps, (g.nodes[s.to]?).map GNode.ty = some s.step.ty
  decls : ∀ n ∈ g.nodes.toList, n.decls = declsOf (inp.declares n.ty)

/-- The graph with only the declared invariants `keep` allows, by node and
place. -/
def restrict {Ty : Type} (g : CarryGraph Ty) (keep : Nat → Nat → Bool) : CarryGraph Ty where
  nodes := (mapFrom (fun v n => { n with decls := n.decls.filter fun d => keep v d.rank }) 0
    g.nodes.toList).toArray

/-- The graph with only the declared invariants of a list. -/
def restrictC {Ty : Type} (g : CarryGraph Ty) (keep : List (Nat × Nat)) : Counted (CarryGraph Ty) := do
  let _ ← tick .nodesBuilt g.size
  let _ ← tick .declsRead (g.declCount * keep.length)
  pure (restrict g fun v r => keep.contains (v, r))

/-! ## The search -/

/-- For each node and each number of subscripts still allowed, 0 to 2, the
length of the shortest walk to a declared invariant. -/
abbrev Table := Array (Option Nat)

/-- The length the table holds for a node and a number of subscripts. -/
def cell (t : Table) (v c : Nat) : Option Nat := t.getD (3 * v + c) none

/-- The nodes a walk may visit: those outside a prefix. -/
def openNodes (n : Nat) (blocked : List Nat) : Array Bool :=
  Array.ofFn (n := n) fun v => !blocked.contains v.val

/-- The walks of length 0: an open node declares an invariant whose own bound
variables fit. -/
def startTable {Ty : Type} (g : CarryGraph Ty) (opens : Array Bool) : Table :=
  Array.ofFn (n := 3 * g.size) fun i =>
    if opens.getD (i.val / 3) false &&
        (g.declsAt (i.val / 3)).any fun d => decide (d.need ≤ i.val % 3) then some 0 else none

/-- The walks of length `k + 1` added to those of length at most `k`. -/
def relax {Ty : Type} (g : CarryGraph Ty) (opens : Array Bool) (k : Nat) (t : Table) : Table :=
  Array.ofFn (n := 3 * g.size) fun i =>
    match cell t (i.val / 3) (i.val % 3) with
    | some n => some n
    | none =>
      if opens.getD (i.val / 3) false &&
          (g.stepsAt (i.val / 3)).any fun s =>
            decide (s.cost ≤ i.val % 3) && (cell t s.to (i.val % 3 - s.cost)).isSome
      then some (k + 1) else none

/-- `n` rounds of `relax`, from the walks of length at most `k`. -/
def relaxRounds {Ty : Type} (g : CarryGraph Ty) (opens : Array Bool) : Nat → Nat → Table → Table
  | 0, _, t => t
  | n + 1, k, t => relaxRounds g opens n (k + 1) (relax g opens k t)

/-- The shortest walks that avoid the nodes of a prefix. A shortest walk
repeats no node, so as many rounds as there are nodes outside the prefix find
every one. -/
def searchTable {Ty : Type} (g : CarryGraph Ty) (blocked : List Nat) : Table :=
  let opens := openNodes g.size blocked
  relaxRounds g opens (g.size - blocked.length) 0 (startTable g opens)

/-- `searchTable`, charged: a comparison of each node with each of the
prefix, then for the first table and for each round every state, with each
node's declarations or steps once for each of its three states. -/
def searchC {Ty : Type} (g : CarryGraph Ty) (blocked : List Nat) : Counted Table := do
  let _ ← tick .blockedChecks (g.size * blocked.length)
  let _ ← tick .searchStates (3 * g.size * (g.size - blocked.length + 1))
  let _ ← tick .declsRead (3 * g.declCount)
  let _ ← tick .searchSteps (3 * g.stepCount * (g.size - blocked.length))
  pure (searchTable g blocked)

/-! ## The paths -/

/-- A path being built: its steps, the last first, the nodes before its last
one, the last node, and the subscripts it may still take. -/
structure Prefix (Ty : Type) where
  rpath : List (Nat × PartStep Ty)
  before : List Nat
  last : Nat
  left : Nat

/-- The path with one step more. -/
def Prefix.take {Ty : Type} (p : Prefix Ty) (s : GStep Ty) : Prefix Ty where
  rpath := (s.place, s.step) :: p.rpath
  before := p.last :: p.before
  last := s.to
  left := p.left - s.cost

/-- The empty path. -/
def rootPrefix (Ty : Type) : Prefix Ty := { rpath := [], before := [], last := 0, left := 2 }

/-- A carried invariant found: its path, the last step first, and the
declaring node beside what `Lifted` holds. -/
structure Hit (Ty : Type) where
  rpath : List (Nat × PartStep Ty)
  node : Nat
  owner : Ty
  rank : Nat
  inv : TypeInvariant

/-- The carried invariant itself. -/
def Hit.lifted {Ty : Type} (h : Hit Ty) : Lifted Ty :=
  { path := h.rpath.reverse, owner := h.owner, rank := h.rank, inv := h.inv }

/-- The invariants the node a path reaches lifts to it. -/
def hitsOf {Ty : Type} (g : CarryGraph Ty) (p : Prefix Ty) : List (Hit Ty) :=
  match g.nodes[p.last]? with
  | none => []
  | some n => n.decls.filterMap fun d =>
    if d.need ≤ p.left then
      some { rpath := p.rpath, node := p.last, owner := n.ty, rank := d.rank, inv := d.inv }
    else none

/-- `hitsOf`, charged. -/
def hitsC {Ty : Type} (g : CarryGraph Ty) (p : Prefix Ty) : Counted (List (Hit Ty)) := do
  let _ ← tick .declsRead (g.declsAt p.last).length
  pure (hitsOf g p)

/-- The path with one step more, with its distance from the nearest
invariant, where the table says that it can still reach one. -/
def childOf {Ty : Type} (t : Table) (p : Prefix Ty) (s : GStep Ty) : Option (Nat × Prefix Ty) :=
  if s.cost ≤ p.left then (cell t s.to (p.left - s.cost)).map fun m => (m, p.take s) else none

/-- The paths one step longer that can still reach an invariant, in the order
of the steps. -/
def kidsC {Ty : Type} (g : CarryGraph Ty) (p : Prefix Ty) : Counted (List (Nat × Prefix Ty)) := do
  let t ← searchC g (p.last :: p.before)
  let _ ← tick .children (g.stepsAt p.last).length
  pure ((g.stepsAt p.last).filterMap (childOf t p))

/-- The first invariant at the end of a shortest walk from a path, taking at
each node the first step on one. -/
def followC {Ty : Type} (g : CarryGraph Ty) (t : Table) : Nat → Prefix Ty → Counted (Option (Hit Ty))
  | 0, p => do
    let hs ← hitsC g p
    pure hs.head?
  | m + 1, p => do
    let _ ← tick .children (g.stepsAt p.last).length
    match (g.stepsAt p.last).find? fun s =>
        decide (s.cost ≤ p.left) && cell t s.to (p.left - s.cost) == some m with
    | none => pure none
    | some s => followC g t m (p.take s)

/-- A nearest invariant below a path `m` steps away from one. One search
serves every step, because a shortest walk repeats no node. -/
def completeC {Ty : Type} (g : CarryGraph Ty) (m : Nat) (p : Prefix Ty) :
    Counted (Option (Hit Ty)) := do
  let t ← searchC g p.before
  followC g t m p

/-- The empty path, where it can reach an invariant. -/
def startC {Ty : Type} (g : CarryGraph Ty) : Counted (List (Nat × Prefix Ty)) := do
  let t ← searchC g []
  pure (match cell t 0 2 with
    | some m => [(m, rootPrefix Ty)]
    | none => [])

/-- The invariants on the paths of `n` lengths from a level on. -/
def levelsC {Ty : Type} (g : CarryGraph Ty) : Nat → List (Nat × Prefix Ty) → Counted (List (Hit Ty))
  | 0, _ => pure []
  | n + 1, ps => do
    let hs ← flatMapC .pathCells (fun p => hitsC g p.2) ps
    let qs ← flatMapC .pathCells (fun p => kidsC g p.2) ps
    let r ← levelsC g n qs
    let _ ← tick .pathCells hs.length
    pure (hs ++ r)

/-- The carried invariants of items, each with its path written out. -/
def liftC {Ty : Type} (hs : List (Hit Ty)) : Counted (List (Lifted Ty)) :=
  flatMapC .pathCells (fun h => do
    let _ ← tick .pathCells h.rpath.length
    pure [h.lifted]) hs

/-- The invariants the root of a graph carries, in the carried set's order.
`PrunedListSame` states that they are `carried`'s. -/
def carriedC {Ty : Type} (g : CarryGraph Ty) : Counted (List (Lifted Ty)) := do
  let ps ← startC g
  let hs ← levelsC g g.size ps
  liftC hs

/-! ## The decision -/

/-- `a + 1` items: those found, and one below each of as many of the prefixes
as are needed. -/
def witnessC {Ty : Type} (g : CarryGraph Ty) (a : Nat) (found : List (Hit Ty))
    (ps : List (Nat × Prefix Ty)) : Counted (List (Hit Ty)) := do
  let ws ← flatMapC .pathCells (fun p => do
    let h ← completeC g p.1 p.2
    pure h.toList) (ps.take (a + 1 - found.length))
  let _ ← tick .pathCells (a + 1)
  pure (found.take (a + 1) ++ ws)

/-- Whether the items found and those below a level's prefixes are more than
`a`, with `a + 1` of them when they are. Each prefix has an item below it and
two prefixes of a level have different ones, so the count of both decides as
soon as it exceeds `a`, and a level that is expanded has at most `a`
prefixes. -/
def overC {Ty : Type} (g : CarryGraph Ty) (a : Nat) :
    Nat → List (Hit Ty) → List (Nat × Prefix Ty) → Counted (Option (List (Hit Ty)))
  | 0, found, ps => do
    let _ ← tick .pathCells (found.length + ps.length)
    if a < found.length + ps.length then do
      let ws ← witnessC g a found ps
      pure (some ws)
    else pure none
  | n + 1, found, ps => do
    let _ ← tick .pathCells (found.length + ps.length)
    if a < found.length + ps.length then do
      let ws ← witnessC g a found ps
      pure (some ws)
    else do
      let hs ← flatMapC .pathCells (fun p => hitsC g p.2) ps
      let qs ← flatMapC .pathCells (fun p => kidsC g p.2) ps
      let _ ← tick .pathCells found.length
      overC g a n (found ++ hs) qs

/-- The graph for counting ways to one node: no step costs a subscript and
the node alone has a declaration, which always fits. -/
def plainGraph {Ty : Type} (g : CarryGraph Ty) (v : Nat) (d : GDecl) : CarryGraph Ty where
  nodes := (mapFrom (fun u n => { n with
    steps := n.steps.map fun s => { s with cost := 0 }
    decls := if u == v then [{ d with need := 0 }] else [] }) 0 g.nodes.toList).toArray

/-- The steps whose target the table gives a walk, each with its type. -/
def wayList {Ty : Type} (g : CarryGraph Ty) (t : Table) : List (Ty × Nat) :=
  g.nodes.toList.flatMap fun n =>
    (n.steps.filter fun s => (cell t s.to 0).isSome).map fun s => (n.ty, s.place)

/-- The number of distinct steps on a way to a node. -/
def waysC {Ty : Type} (g : CarryGraph Ty) (v : Nat) (d : GDecl) : Counted Nat := do
  let _ ← tick .waySteps (g.size + g.stepCount)
  let t ← searchC (plainGraph g v d) []
  let _ ← tick .waySteps (g.size + g.stepCount)
  pure (wayList g t).length

/-- A declared invariant over its allowance: its node and place, the steps on
a way to it, and one more item than its allowance. -/
structure Excess (Ty : Type) where
  node : Nat
  rank : Nat
  ways : Nat
  hits : List (Hit Ty)

/-- The declared invariants of every node but the root, whose own have only
the empty path. -/
def pairsOf {Ty : Type} (g : CarryGraph Ty) : List (Nat × GDecl) :=
  (mapFrom (fun v n => if v == 0 then [] else n.decls.map fun d => (v, d)) 0 g.nodes.toList).flatten

/-- The decision for one declared invariant. -/
def pairC {Ty : Type} (g : CarryGraph Ty) (v : Nat) (d : GDecl) : Counted (List (Excess Ty)) := do
  let w ← waysC g v d
  let g' ← restrictC g [(v, d.rank)]
  let ps ← startC g'
  let r ← overC g' (carryFactor * w) g'.size [] ps
  pure (match r with
    | none => []
    | some hs => [{ node := v, rank := d.rank, ways := w, hits := hs }])

/-- What a refusal reports: the item it names, the number of distinct steps
on a way to that item's invariant, and one more item of that invariant than
its allowance. -/
structure Refusal (Ty : Type) where
  item : Lifted Ty
  ways : Nat
  paths : List (Lifted Ty)

/-- The refusal that names an item, from the invariants over their
allowance. -/
def reportC {Ty : Type} (xs : List (Excess Ty)) (h : Hit Ty) : Counted (Option (Refusal Ty)) := do
  let _ ← tick .orderCompares xs.length
  match xs.find? fun x => x.node == h.node && x.rank == h.rank with
  | none => pure none
  | some x => do
    let ws ← liftC x.hits
    let _ ← tick .pathCells h.rpath.length
    pure (some { item := h.lifted, ways := x.ways, paths := ws })

/-- The item a refusal names: with only the declared invariants over their
allowance left in the graph, a nearest one, by the first step at each
node. -/
def firstC {Ty : Type} (g : CarryGraph Ty) (xs : List (Excess Ty)) : Counted (Option (Hit Ty)) := do
  let g' ← restrictC g (xs.map fun x => (x.node, x.rank))
  let ps ← startC g'
  match ps with
  | [] => pure none
  | p :: _ => completeC g' p.1 p.2

/-- The limit, decided on a graph: nothing where every declared invariant is
within its allowance, and otherwise what a refusal reports. -/
def carryLimitC {Ty : Type} (g : CarryGraph Ty) : Counted (Option (Refusal Ty)) := do
  let _ ← tick .declsRead (g.size + g.declCount)
  let xs ← flatMapC .pathCells (fun q => pairC g q.1 q.2) (pairsOf g)
  let _ ← tick .pathCells xs.length
  let r ← firstC g xs
  match r with
  | none => pure none
  | some h => reportC xs h

/-- The limit, decided for a type. -/
def decideCarryLimit {base : RelSetting} (inp : CarryInputs base) (T : base.Ty) :
    Counted (Option (Refusal base.Ty)) := do
  let g ← carryGraphC inp T
  carryLimitC g

/-! ## Bounds on the work

For a graph of `n` types, `e` steps and `d` declared invariants, each of
these bounds every counter of the function it names. An invariant's
allowance is at most `carryFactor * e`. -/

/-- Building the graph. -/
def buildBound (n e d : Nat) : Nat := (n + 1) * (n + 1) + e * (n + 1) + d

/-- One search. -/
def searchBound (n e d : Nat) : Nat := n * n + 3 * n * (n + 1) + 3 * (d + 1) + 3 * e * n

/-- The children of one prefix, with the cells of their list. -/
def kidsBound (n e d : Nat) : Nat := 1 + (searchBound n e d + e) + e

/-- One completion. -/
def completeBound (n e d : Nat) : Nat := searchBound n e d + (n * e + d)

/-- The decision for one invariant of allowance `a`. -/
def overBound (n e d a : Nat) : Nat :=
  n * ((a + a * d + (a * e + 1)) + (a * (1 + d + d) + (a * kidsBound n e d + (a + a * d)))) +
    ((a + a * d + (a * e + 1)) + ((a + 1) * (completeBound n e d + 2) + (a + 1)))

/-- The decision for one invariant, with its ways and its copy of the
graph. -/
def pairBound (n e d : Nat) : Nat :=
  ((n + e) + (searchBound n e d + (n + e))) + ((n + d) +
    (searchBound n e d + overBound n e d (carryFactor * e)))

/-- The decision for a root. -/
def decideBound (n e d : Nat) : Nat :=
  (n + d) + (d * (pairBound n e d + 2) + (d + ((n + d * d) + (searchBound n e d + completeBound n e d) +
    (d + ((carryFactor * e + 1) * (n + 2) + n)))))

/-- The list of a root's carried invariants when there are `l` of them. -/
def listBound (n e d l : Nat) : Nat :=
  searchBound n e d + (n * (l * (1 + d + d) + (l * kidsBound n e d + l)) + l * (n + 2))

end CarryLimit

end Kernel
