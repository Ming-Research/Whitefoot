module

public import Whitefoot.ReadBodies.Body
public import Whitefoot.Attempts

/-!
# Writes through an atomic binding

Read the same locations as `readOnlyStatesKept`, before applying any
permission. The function and node numbers are those of the ownership
program. The node and event index retain the operation for diagnostics.
-/

@[expose] public section


namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

/-- Zero-based non-read group within the event, before expanding aliases,
and the original argument position when the write is through an operand. -/
structure WriteAccess where
  kind : AccessKind
  ordinal : Nat
  argument : Option Nat

structure BindingWrite (Ty : Type) where
  node : Nat
  event : Nat
  access : WriteAccess
  loc : Loc Ty

/-- The kind is still available without unpacking the source identity. -/
def BindingWrite.kind {Ty : Type} (w : BindingWrite Ty) : AccessKind := w.access.kind

/-- A missing holder leaves a dereference in the path returned by
`resolve`. Neither that nor an empty target set establishes absence of writes. -/
def resolved (ls : List (Loc Ty)) : Bool :=
  !ls.isEmpty && ls.all fun l => !l.known.hasDeref && match l with
    | .path _ => true
    | .cover _ _ suffix _ => !suffix.contains .deref

/-- Direct consumptions of call operands follow the moved arguments.
The first operand of an update has been taken out of its argument list. -/
def movedArguments (args : List (Arg Ty)) (offset : Nat) : List Nat :=
  args.zipIdx.filterMap fun (arg, i) => match arg with
    | .own (.use _ .move) => some (i + offset)
    | _ => none

/-- Direct writes and consumptions, callee writes after substitution, and
the result destination. A word claim changes the cell, not the storage
containing its handle. It has no locations. -/
def writeGroups (prog : OwnProgram Ty) (c : Ctx Ty) (st : AState Ty) (e : Ev Ty) :
    List (WriteAccess × List (Loc Ty)) :=
  let operands := match e with
    | .swap .. => [0, 1]
    | .call _ args .. => movedArguments args 0
    | .update p _ args _ =>
      (if targetConsumed c p then [0] else []) ++ movedArguments args 1
    | _ => []
  let direct := (evAccesses oneRead c st 0 e).filter fun a =>
    a.kind != .read && !(a.isWord && a.locs.isEmpty)
  let groups := direct.zipIdx.map fun (a, i) => (a.kind, operands[i]?, a.locs)
  let called := ((e.calledRow prog).map (·.1)).getD []
  let offset := match e with | .update .. => 1 | _ => 0
  let effects := called.filterMap fun (i, k, p) =>
    if k == .writes then some (AccessKind.write, some (i + offset), resolve st p) else none
  let result : List (AccessKind × Option Nat × List (Loc Ty)) := match e with
    | .update p .. => [(AccessKind.write, none, resolve st p)]
    | _ => []
  (groups ++ effects ++ result).zipIdx.map fun ((kind, argument, locs), ordinal) =>
    ({ kind, ordinal, argument }, locs)

def eventWrites (prog : OwnProgram Ty) (c : Ctx Ty) (st : AState Ty) (e : Ev Ty) :
    Option (List (WriteAccess × Loc Ty)) := do
  let linked := match e with
    | .call .. | .update .. => (e.calledRow prog).isSome
    | _ => true
  let groups := writeGroups prog c st e
  if linked && groups.all (fun g => resolved g.2) then
    some (groups.flatMap fun g => g.2.map (g.1, ·))
  else none

/-- A successful projection records exactly the locations of the groups,
including every alternative in a joined reference. -/
theorem eventWrites_iff {prog : OwnProgram Ty} {c : Ctx Ty} {st : AState Ty} {e : Ev Ty}
    {ws : List (WriteAccess × Loc Ty)} (read : eventWrites prog c st e = some ws)
    (access : WriteAccess) (loc : Loc Ty) :
    (access, loc) ∈ ws ↔ ∃ g ∈ writeGroups prog c st e, g.1 = access ∧ loc ∈ g.2 := by
  have all : ws = (writeGroups prog c st e).flatMap fun g => g.2.map (g.1, ·) := by
    unfold eventWrites at read
    dsimp only at read
    repeat' split at read
    all_goals first | exact (Option.some.inj read).symm | cases read
  subst ws
  constructor
  · intro mem
    obtain ⟨g, hg, inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨l, hl, eq⟩ := List.mem_map.mp inside
    exact ⟨g, hg, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2 ▸ hl⟩
  · rintro ⟨g, hg, rfl, hl⟩
    exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨loc, hl, rfl⟩⟩

/-- Follow the event states of `programEvsAll`. Require a state at every
node in the body, including nodes the execution being studied never visits. -/
def bodyWrites (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty)
    (fn : Nat) : Option (List (BindingWrite Ty)) := do
  let b ← prog[fn]?
  guard (b.nodes.all fun node => node.evs.all (evTyped tc prog fn b))
  let ins := (analyzeBody tc (pr fn) b).pass.ins
  let nodes ← b.nodes.zipIdx.mapM fun (node, j) => do
    let initial ← (ins[j]?).bind id
    let c : Ctx Ty := { tc, pr := pr fn, body := b, node := j, counted := countedAt b j }
    let (_, writes) ← node.evs.zipIdx.foldlM (init := (initial, ([] : List (BindingWrite Ty))))
      fun (st, acc) (e, i) => do
        let ws ← eventWrites prog c st e
        return ((evStep c st e).1, acc ++ ws.map fun (access, loc) => (⟨j, i, access, loc⟩ : BindingWrite Ty))
    return writes
  return nodes.flatten

/-- The ordinal is in written order, even when the selected target is
later or two handles denote the same object. -/
def bindingAt (prog : OwnProgram Ty) (fn j ordinal : Nat) : Option String := do
  let b ← prog[fn]?
  let node ← b.nodes[j]?
  let [.atomicBegin x h g] := node.evs | none
  let named := g.named x h
  guard (g.before ≤ g.beside.length)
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

/-- `number` records the first node of each point in order. Later nodes
of the same draft, including separate assignment phases, keep that point. -/
def ReadBody.pointOf? (b : ReadBody Ty) (j : Nat) : Option BodyPt := do
  guard (j < b.body.nodes.length)
  let (p, _) ← b.points.reverse.find? fun item => decide (item.2 ≤ j)
  return p

def locateWrites {α : Type} (whereAt : α → Option SourcePt) (ws : List α) :
    Option (List (SourcePt × α)) :=
  ws.mapM fun w => do
    let pt ← whereAt w
    return (pt, w)

private theorem locateWrites_keeps {α : Type} {whereAt : α → Option SourcePt}
    {ws : List α} {located : List (SourcePt × α)} (read : locateWrites whereAt ws = some located) :
    located.map Prod.snd = ws := by
  unfold locateWrites at read
  induction ws generalizing located with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at read
    subst located
    rfl
  | cons w ws ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨_, ⟨pt, _, rfl⟩, tail, rest, rfl⟩ := read
    exact congrArg (w :: ·) (ih rest)

/-- Locate each write in the same numbered body that supplied its event.
Both plain and launched bodies record points after placement. -/
def ReadBodies.locatedAtomicWrites (r : ReadBodies Ty) (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool)
    (src : Source) (fn : String) (pos : SPos) (ordinal : Nat) :
    Option (List (SourcePt × BindingWrite Ty)) := do
  let ws ← r.atomicWrites tc pr src fn pos ordinal
  let (i, _) ← r.nodeAt fn (pos, 0)
  let b ← (r.parts[i]?).bind (·.2)
  let f ← src.fn? fn
  locateWrites (fun (w : BindingWrite Ty) => do
    let (q, phase) ← b.pointOf? w.node
    guard (stmtAt f.body q).isSome
    return { fn, pos := q, phase }) ws

/-- Adding source positions cannot discard a write, change its root, or
turn a missing projection into a successful empty list. -/
theorem ReadBodies.locatedAtomicWrites_keeps {r : ReadBodies Ty} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {src : Source} {fn : String} {pos : SPos} {ordinal : Nat}
    {located : List (SourcePt × BindingWrite Ty)}
    (read : r.locatedAtomicWrites tc pr src fn pos ordinal = some located) :
    r.atomicWrites tc pr src fn pos ordinal = some (located.map Prod.snd) := by
  unfold ReadBodies.locatedAtomicWrites at read
  obtain ⟨ws, written, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨i, j⟩, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨f, _, found⟩ := Option.bind_eq_some_iff.mp rest
  rw [locateWrites_keeps found]
  exact written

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

/-- An empty diagnostic list excludes writes through this particular
binding in the numbered body. Require the successful projection even
when the source view defaults missing keys to an empty list. -/
theorem ReadBodies.noWrite_of_emptySites {r : ReadBodies Ty} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {src : Source} {fn : String} {pos : SPos} {ordinal : Nat}
    {located : List (SourcePt × BindingWrite Ty)}
    (read : r.locatedAtomicWrites tc pr src fn pos ordinal = some located)
    (site : SourcePt × BindingWrite Ty → String) (empty : located.map site = []) :
    ∃ i j name ws, r.nodeAt fn (pos, 0) = some (i, j) ∧
      bindingAt r.prog i j ordinal = some name ∧ bodyWrites tc pr r.prog i = some ws ∧
      ∀ w ∈ ws, w.loc.root ≠ .state name := by
  have raw := ReadBodies.locatedAtomicWrites_keeps read
  rw [List.map_eq_nil_iff.mp empty, List.map_nil] at raw
  unfold ReadBodies.atomicWrites at raw
  obtain ⟨f, _, rest⟩ := Option.bind_eq_some_iff.mp raw
  obtain ⟨t, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨x, p⟩, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨i, j⟩, point, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨name, binding, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ws, writes, result⟩ := Option.bind_eq_some_iff.mp rest
  have absent : writesThrough ws name = [] := Option.some.inj result
  exact ⟨i, j, name, ws, point, binding, writes, noWriteThrough absent⟩

end Kernel.ReadBodies
