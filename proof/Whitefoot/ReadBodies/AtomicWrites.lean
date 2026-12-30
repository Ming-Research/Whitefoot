import Whitefoot.ReadBodies.Body
import Whitefoot.Attempts

/-!
# Writes through an atomic binding

Read the same locations as `readOnlyStatesKept`, before applying any
permission. The function and node numbers are those of the ownership
program. The node and event index retain the operation for diagnostics.
-/

namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

structure BindingWrite (Ty : Type) where
  node : Nat
  event : Nat
  kind : AccessKind
  loc : Loc Ty

/-- A missing holder leaves a dereference in the path returned by
`resolve`. Neither that nor an empty target set establishes absence of writes. -/
private def resolvedWrites (kind : AccessKind) (ls : List (Loc Ty)) :
    Option (List (AccessKind × Loc Ty)) := do
  guard (!ls.isEmpty)
  guard (ls.all fun l => !l.known.hasDeref && match l with
    | .path _ => true
    | .cover _ _ suffix _ => !suffix.contains .deref)
  return ls.map (kind, ·)

/-- Direct accesses (including both destinations of an exchange), the
callee's substituted writes and the separate result of an update. A word
claim changes the cell, not the storage containing its handle. -/
def eventWrites (prog : OwnProgram Ty) (c : Ctx Ty) (st : AState Ty) (e : Ev Ty) :
    Option (List (AccessKind × Loc Ty)) := do
  let direct ← (evAccesses oneRead c st 0 e).mapM fun a =>
    if a.kind == .read || a.isWord then some [] else resolvedWrites a.kind a.locs
  let called ← match e.calledRow prog with
    | some (sub, _) => sub.mapM fun (_, k, p) =>
      if k == .writes then resolvedWrites .write (resolve st p) else some []
    | none => match e with
      | .call .. | .update .. => none
      | _ => some []
  let result ← match e with
    | .update p .. => resolvedWrites .write (resolve st p)
    | _ => some []
  return direct.flatten ++ called.flatten ++ result

/-- Follow the event states of `programEvsAll`. Require a state at every
node in the body, including nodes the execution being studied never visits. -/
def bodyWrites (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty)
    (fn : Nat) : Option (List (BindingWrite Ty)) := do
  let b ← prog[fn]?
  let ins := (analyzeBody tc (pr fn) b).pass.ins
  let nodes ← b.nodes.zipIdx.mapM fun (node, j) => do
    let initial ← (ins[j]?).bind id
    let c : Ctx Ty := { tc, pr := pr fn, body := b, node := j, counted := countedAt b j }
    let (_, writes) ← node.evs.zipIdx.foldlM (init := (initial, ([] : List (BindingWrite Ty))))
      fun (st, acc) (e, i) => do
        let ws ← eventWrites prog c st e
        return ((evStep c st e).1, acc ++ ws.map fun (kind, loc) => (⟨j, i, kind, loc⟩ : BindingWrite Ty))
    return writes
  return nodes.flatten

/-- The ordinal is in written order, even when the selected target is
later or two handles denote the same object. -/
def bindingAt (prog : OwnProgram Ty) (fn j ordinal : Nat) : Option String := do
  let b ← prog[fn]?
  let node ← b.nodes[j]?
  let [.atomicBegin x h g] := node.evs | none
  let named := g.named x h
  let (name, _) ← named[ordinal]?
  guard ((named.filter (·.1 == name)).length == 1)
  guard (b.isRef name)
  return name

def writesThrough (ws : List (BindingWrite Ty)) (name : String) : List (BindingWrite Ty) :=
  ws.filter fun w => w.loc.root == .state name

def bindingWrites (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty)
    (fn j ordinal : Nat) : Option (List (BindingWrite Ty)) := do
  let name ← bindingAt prog fn j ordinal
  return writesThrough (← bodyWrites tc pr prog fn) name

/-- The instantiated source function and position must identify the same
binding as the ownership event. An unread point is not an empty list. -/
def ReadBodies.atomicWrites (r : ReadBodies Ty) (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool)
    (src : Source) (fn : String) (pos : SPos) (ordinal : Nat) : Option (List (BindingWrite Ty)) := do
  let f ← src.fn? fn
  let t ← stmtAt f.body pos
  guard (t.stmt.prod == "atomic_stmt")
  let (x, _) ← (atomicTargets t.stmt)[ordinal]?
  let (i, j) ← r.nodeAt fn (pos, 0)
  let name ← bindingAt r.prog i j ordinal
  guard (name == binderName x (pos ++ [0]))
  return writesThrough (← bodyWrites tc pr r.prog i) name

omit [DecidableEq Ty] in
theorem writesThrough_iff {ws : List (BindingWrite Ty)} {name : String} {w : BindingWrite Ty} :
    w ∈ writesThrough ws name ↔ w ∈ ws ∧ w.loc.root = .state name := by
  simp [writesThrough]

omit [DecidableEq Ty] in
theorem noWriteThrough {ws : List (BindingWrite Ty)} {name : String}
    (empty : writesThrough ws name = []) (w : BindingWrite Ty) (mem : w ∈ ws) :
    w.loc.root ≠ .state name := by
  intro eq
  have bad : w ∈ writesThrough ws name := writesThrough_iff.mpr ⟨mem, eq⟩
  rw [empty] at bad
  cases bad

end Kernel.ReadBodies
