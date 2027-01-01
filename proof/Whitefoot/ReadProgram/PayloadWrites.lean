module

public import Whitefoot.ReadProgram.Functions
public import Whitefoot.ReadBodies.AtomicWrites

/-! A write between an arm selection and a new payload step [REF-1].
A tag derivable from an older version is insufficient. Keep the event
that ended the arm fact independently of the validity of the binder. -/

@[expose] public section

namespace Kernel.ReadProgram

local instance : DecidableEq Ty := Ty.decEq

structure ArmSelection where
  node : Nat
  variant : Nat
  target : Loc Ty
  binders : List String
  ended : Option (Nat × Nat) := none
  deriving DecidableEq

def ArmSelection.after (a : ArmSelection) (c : Ctx Ty) (i : Nat)
    (writes : List (ReadBodies.WriteAccess × Loc Ty)) : ArmSelection :=
  if a.ended.isNone && writes.any (fun w => overlapsLoc c.tc c.proves a.target w.2)
  then { a with ended := some (c.node, i) } else a

theorem ArmSelection.ended_by (a : ArmSelection) (c : Ctx Ty) (i : Nat)
    (ws : List (ReadBodies.WriteAccess × Loc Ty)) (live : a.ended = none) :
    (a.after c i ws).ended = some (c.node, i) ↔
      ∃ w ∈ ws, overlapsLoc c.tc c.proves a.target w.2 = true := by
  by_cases hit : ∃ w ∈ ws, overlapsLoc c.tc c.proves a.target w.2 = true
  · simp [after, live, List.any_eq_true, hit]
  · simp [after, live, List.any_eq_true, hit]

/-- Each loss of a live fact comes from an actual overlapping group of
the same event, including callee effects after substitution. -/
theorem ArmSelection.ended_group (a : ArmSelection) (prog : OwnProgram Ty)
    (c : Ctx Ty) (st : AState Ty) (e : Ev Ty) (i : Nat)
    {ws : List (ReadBodies.WriteAccess × Loc Ty)}
    (read : ReadBodies.eventWrites prog c st e = some ws) (live : a.ended = none)
    (ended : (a.after c i ws).ended = some (c.node, i)) :
    ∃ g ∈ ReadBodies.writeGroups prog c st e, ∃ loc ∈ g.2,
      overlapsLoc c.tc c.proves a.target loc = true := by
  obtain ⟨⟨access, loc⟩, member, hit⟩ := (a.ended_by c i ws live).mp ended
  obtain ⟨g, group, _, here⟩ := (ReadBodies.eventWrites_iff read access loc).mp member
  exact ⟨g, group, loc, here, hit⟩

/-- Inspect only steps in the spelling. Resolving the prefix first would
mistake a step inherited from an arm binder for a new selection. -/
def ArmSelection.selectedAgain (a : ArmSelection) (st : AState Ty) (p : RPlace Ty) : Bool :=
  p.steps.zipIdx.any fun (step, k) => match step with
    | .payload v _ => v == a.variant && resolve st (p.take k) == [a.target]
    | _ => false

structure PayloadWrite where
  arm : Nat
  write : Nat × Nat
  useAt : Nat × Nat

def PayloadWrite.rejection (w : PayloadWrite) : OwnRejection :=
  ⟨"REF-1", w.useAt.1, "an overlapping write ended the arm fact before this payload selection"⟩

/-- A substituted effect is a write, not a selection written by the caller. -/
def writtenUses (e : Ev Ty) : List (RPlace Ty) :=
  match e with
  | .call f args _ dests tail => (Ev.call f args [] dests tail).places
  | .update p f args _ => (Ev.update p f args []).places
  | _ => e.places

/-- Stop at the first witnessed reselection in body order. Subsequent
events can depend on a holder the rejected formation never created. At a join retain identical histories on
all incoming paths. A loop head starts afresh. Absence of a witness does not
establish the presence of a variant fact. -/
def FunctionInput.firstPayloadWrite {ps : Points} (a : FunctionInput ps) :
    Except String (Option PayloadWrite) := do
  let flow := a.points.flow
  let mut outs : Array (List ArmSelection) := #[]
  for (node, j) in flow.body.nodes.zipIdx do
    let mut arms : List ArmSelection := []
    if (backPreds flow.body j).isEmpty then
      if let first :: rest := preds flow.body j then
        let some prior := outs[first]? | throw s!"missing predecessor {first} of {j}"
        arms := prior.filter fun arm => rest.all fun k => outs[k]?.any (·.contains arm)
    let c : Ctx Ty :=
      { tc := flow.cells, pr := flow.answers, body := flow.body, node := j, counted := countedAt flow.body j }
    for (e, i) in node.evs.zipIdx do
      let some st := flow.atOccurrence j i | throw s!"missing state at {j}/{i}"
      for arm in arms do
        if let some atWrite := arm.ended then
          if (writtenUses e).any (arm.selectedAgain st) then
            return some (PayloadWrite.mk arm.node atWrite (j, i))
      if !arms.isEmpty then
        let some ws := ReadBodies.eventWrites ps.bodies.prog c st e |
          throw s!"unresolved write at {j}/{i}"
        arms := arms.map (·.after c i ws)
      if let .scopeExit scopes := e then
        arms := arms.filter fun arm => !arm.binders.any scopes.flatten.contains
      if let .selectRef p v bs := e then
        let locs := resolve st p
        arms := arms.filter fun arm => !locs.contains arm.target
        if let [.path q] := locs then
          arms := ⟨j, v, .path q, bs.map Prod.fst, none⟩ :: arms
    outs := outs.push arms
  return none

end Kernel.ReadProgram
