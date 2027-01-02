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

/-- Sibling paths and types in node, initialization and operand order. -/
def savingReleases (tc : TypeCells Ty) (b : ReadBody Ty) (js : List Nat) : List (Loc Ty × Ty) :=
  js.flatMap fun j =>
    let c : Ctx Ty := { tc, pr := fun _ _ => false, body := b.body, node := j }
    (((b.body.nodes[j]?).map (·.evs)).getD []).flatMap fun
      | .init _ s => s.leaves.flatMap (leafSiblings c)
      | _ => []

def savingWalk (tc : TypeCells Ty) (act : ActId) : Loc Ty × Ty → Option (Place × (Owned → List ObjId))
  | (.path ⟨.binding x, steps⟩, t) =>
    (fieldPath steps).map fun path => (⟨.binding act x, path⟩, releaseWalk tc t)
  | _ => none

/-- What is left of the bindings a point moves parts out of, in the order it
is released [WIN-3]. -/
def ReadBodies.remaining (r : ReadBodies Ty) (tc : TypeCells Ty) (pt : SourcePt) (act : ActId) :
    Option (List (Place × (Owned → List ObjId))) := do
  let (b, js) ← r.nodesOf pt
  (savingReleases tc b js).mapM (savingWalk tc act)

private theorem walks_ordered {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ k : Nat, ys[k]? = xs[k]?.bind f := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys = [] := by simpa using h.symm
    subst ys
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases first : f x with
    | none => rw [first] at h; cases h
    | some y =>
      cases rest : xs.mapM f with
      | none => rw [first, rest] at h; cases h
      | some tail =>
        rw [first, rest] at h
        have eq : y :: tail = ys := Option.some.inj h
        subst ys
        obtain ⟨len, atK⟩ := ih rest
        refine ⟨by simp only [List.length_cons, len], ?_⟩
        intro k
        cases k with
        | zero => exact first.symm
        | succ k => exact atK k

/-- The saving row requests one walk per release from its actual nodes.
The indexed equation fixes the path and the entire type-derived function,
including the owner's final walk after its siblings. -/
theorem ReadBodies.remaining_ordered {r : ReadBodies Ty} {tc : TypeCells Ty} {pt : SourcePt}
    {act : ActId} {ws : List (Place × (Owned → List ObjId))}
    (h : r.remaining tc pt act = some ws) :
    ∃ b js, r.nodesOf pt = some (b, js) ∧ ws.length = (savingReleases tc b js).length ∧
      ∀ k : Nat, ws[k]? = (savingReleases tc b js)[k]?.bind (savingWalk tc act) := by
  unfold ReadBodies.remaining at h
  cases nodes : r.nodesOf pt with
  | none => rw [nodes] at h; cases h
  | some pair =>
    obtain ⟨b, js⟩ := pair
    rw [nodes] at h
    exact ⟨b, js, rfl, walks_ordered (xs := savingReleases tc b js) (f := savingWalk tc act) h⟩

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

/-- The rows' parameters with the three that the bodies give. -/
def ReadBodies.params (r : ReadBodies Ty) (tc : TypeCells Ty) (prm : RowParams) : RowParams :=
  { prm with
    release := releaseParam tc r.edge
    remaining := fun pt act _ => r.remaining tc pt act
    displaced := fun _ pt _ => r.displaced tc pt }

end Kernel.ReadBodies
