module

public import Whitefoot.ReadBodies.Body
public import Whitefoot.Interface.Constructs

/-!
# The releases the rows ask of a body (STOR-3, WIN-3, WIN-4)

The rows take three answers from chapter 7: the releases of an edge that
leaves scopes, what is left of an owner a part is moved out of, and whether an
assignment's target holds a value. Each is read off the node of the row's
point, with the scope and liveness the body's events give (`lifeOf`). In a
body that chapter 7 accepts these are the analysis's own (`analyzeBody_life`),
so they depend on no answer of the derivation.
-/

@[expose] public section


namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

/-- The body a point lies in, and the numbers of the point's nodes. -/
def ReadBodies.nodesOf (r : ReadBodies Ty) (pt : SourcePt) : Option (ReadBody Ty × List Nat) := do
  let (_, part) ← r.parts.find? (·.1 == pt.fn)
  let b ← part
  let n ← b.points.lookup (pt.pos, pt.phase)
  let next := ((b.points.map (·.2)).find? (n < ·)).getD b.body.nodes.length
  return (b, (List.range next).drop n)

/-- The nodes of the row that asks at a point. The second row of a statement
that moves a part asks at phase 0, as the statement's own row would
(`sourceRowWith`), and its nodes stand at `afterPartMove`. -/
def ReadBodies.askedNodes (r : ReadBodies Ty) (pt : SourcePt) : Option (ReadBody Ty × List Nat) :=
  if pt.phase = 0 then (r.nodesOf { pt with phase := afterPartMove }).or (r.nodesOf pt) else r.nodesOf pt

/-- An event of a point's nodes, the first that `pick` takes, with its body,
its node and the scope and liveness before it. -/
def ReadBodies.eventAt {α : Type} (r : ReadBodies Ty) (pt : SourcePt) (pick : Ev Ty → Option α) :
    Option (ReadBody Ty × Nat × Life × α) := do
  let (b, js) ← r.askedNodes pt
  js.findSome? fun j => do
    let node ← b.body.nodes[j]?
    let s ← (b.life.ins[j]?).bind id
    let a ← node.evs.findSome? pick
    return (b, j, (node.evs.takeWhile fun e => (pick e).isNone).foldl (Life.step b.body) s, a)

/-- The body and the state at the edge from a point that leaves the bindings
`gone`, for `releaseParam`. A scope exit may end bindings of the statement's
own before them, whose releases the row knows itself. A return at once has no
scope exit and owes nothing. -/
def ReadBodies.edge (r : ReadBodies Ty) (pt : SourcePt) (gone : List String) : Body Ty × AState Ty × List (List String) :=
  match r.askedNodes pt with
  | none => ({}, {}, [])
  | some (b, js) =>
    match (js.filterMap b.leaving).find? fun (_, scopes) => gone.isSuffixOf scopes.flatten with
    | some (s, _) => (b.body, s, gone.map ([·]))
    | none => (b.body, {}, [])

/-- The path of a place below its binding, where its steps select fields. -/
def fieldPath : List (StepR Ty) → Option (List Nat)
  | [] => some []
  | .field i :: rest | .payload _ i :: rest => (fieldPath rest).map (i :: ·)
  | _ => none

/-- What is left of the bindings a point moves parts out of, in the order it
is released [WIN-3]. -/
def ReadBodies.remaining (r : ReadBodies Ty) (tc : TypeCells Ty) (pt : SourcePt) (act : ActId) :
    Option (List (Place × (Owned → List ObjId))) := do
  let (b, js) ← r.nodesOf pt
  let left := js.flatMap fun j =>
    let c : Ctx Ty := { tc, pr := fun _ _ => false, body := b.body, node := j }
    (((b.body.nodes[j]?).map (·.evs)).getD []).flatMap fun
      | .init _ s => s.leaves.flatMap (leafSiblings c)
      | _ => []
  left.mapM fun (l, t) =>
    match l with
    | .path ⟨.binding x, steps⟩ => (fieldPath steps).map fun path => (⟨.binding act x, path⟩, releaseWalk tc t)
    | _ => none

/-- What the target of the assignment at a point holds [WIN-4]: nothing where
it is a complete dead binding [SET-1] or a reference variable, which the
assignment rebinds [REF-1], else a value of the place's type. -/
def ReadBodies.displaced (r : ReadBodies Ty) (tc : TypeCells Ty) (pt : SourcePt) : Option TargetValue := do
  let rebinds := (r.eventAt pt fun
    | .formRef .. | .formRange .. | .formEntries .. => some ()
    | _ => none).isSome
  let some (b, _, s, p, v) := r.eventAt pt fun
      | .assign p v => some (p, v)
      | _ => none
    | if rebinds then some .vacant else none
  let s := v.leaves.foldl (Life.use b.body) s
  if p.steps.isEmpty && (rootOf b.body p).any (!s.live.contains ·) then return .vacant
  return .held (releaseWalk tc (← b.body.placeTy tc p))

/-- How the point of an arm, an outcome or a destructuring takes its value: as
the event of its node that uses it does, by a read or not, with the fields it
covers, each with the temporary of that event [OWN-13, PROV-7]. -/
def ReadBodies.takenAs (r : ReadBodies Ty) (tc : TypeCells Ty) (pt : SourcePt) :
    Option (Bool × List (Nat × String × (Owned → List ObjId))) := do
  let pick : Ev Ty → Option (Leaf Ty × Option Nat × List Nat) := fun
    | .select l v _ cov => some (l, some v, cov)
    | .destructure l _ cov => some (l, none, cov)
    | .init _ (.op _ [l]) | .ret [.op _ [l]] _ => some (l, none, [])
    | _ => none
  let (b, j, _, l, v, cov) ← r.eventAt pt pick
  let node ← b.body.nodes[j]?
  let k := (node.evs.takeWhile fun e => (pick e).isNone).length
  let types := coveredTypes { tc, pr := fun _ _ => false, body := b.body, node := j } l v
  let covered ← if l.consumes then cov.mapM fun i => (types[i]?).map fun t =>
      (i, coverName k i, releaseWalk tc t)
    else some []
  return (!l.consumes, covered)

/-- The same in one activation, whose temporaries hold the covered fields. -/
def ReadBodies.taken (r : ReadBodies Ty) (tc : TypeCells Ty) (pt : SourcePt) (act : ActId) : Option TakenParts :=
  (r.takenAs tc pt).map fun (copy, covered) =>
    { copy, covered := covered.map fun (i, x, walk) => (i, Place.binding act x, walk) }

/-- The rows' parameters with the four that the bodies give. -/
def ReadBodies.params (r : ReadBodies Ty) (tc : TypeCells Ty) (prm : RowParams) : RowParams :=
  { prm with
    release := releaseParam tc r.edge
    parts := r.taken tc
    remaining := fun pt act _ => r.remaining tc pt act
    displaced := fun _ pt _ => r.displaced tc pt }

end Kernel.ReadBodies
