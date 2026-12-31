module

public import Whitefoot.DescribeProof.EntrySteps
public import Whitefoot.OwnProofs.CallCover
public import Whitefoot.CallProof.Climb
public import Whitefoot.SourceRowsRealize
public import Whitefoot.SuppliedSites

/-! # The incoming edge of a supplied call

Keep the written site for judgment. The caller's token selects the executed
instance. The same control that installs its arguments gives the destination
and the point where the caller continues. -/

@[expose] public section


namespace Kernel.CallProof.Incoming

open DescribeProof.EntryCalls

variable {T K P C : Type}

/-- The lookup belongs to the expression executed at this point, including
the phase of a result list. Its path may be qualified. -/
def Selected (prm : RowParams) (src : Source) (point : SourcePt) (entry : SourcePt)
    (t : CallTarget) : Prop :=
  ∃ offset path, AtToken prm src point offset path ∧
    prm.target point.fn offset = some t ∧ t.kind = .supplied entry

/-- FN-4 compares names only within a declaration. The common index is
also the position in the unchanged argument vector. -/
theorem ordinal {actual formal : Boundary T K} {args : List CallArg} {x : String} {arg : CallArg}
    (shape : actual.params.map (fun p => (p.mode, p.type)) = formal.params.map (fun p => (p.mode, p.type)))
    (names : (formal.params.map (·.name)).Nodup)
    (given : actual.argument args x = some arg) :
    ∃ (i : Nat) (a b : BoundaryParam T), actual.params[i]? = some a ∧ formal.params[i]? = some b ∧ a.name = x ∧
      (a.mode, a.type) = (b.mode, b.type) ∧ args[i]? = some arg ∧ formal.argument args b.name = some arg := by
  obtain ⟨i, pos, atArg⟩ := Option.bind_eq_some_iff.mp given
  obtain ⟨lt, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp pos
  have eq := congrArg (fun xs => xs[i]?) shape
  simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some] at eq
  obtain ⟨b, found, same⟩ := Option.map_eq_some_iff.mp eq.symm
  refine ⟨i, _, b, List.getElem?_eq_getElem lt, found, eq_of_beq hit, same.symm, atArg, ?_⟩
  have bound := (List.getElem?_eq_some_iff.mp found).1
  have first : formal.params.findIdx? (·.name == b.name) = some i := by
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨bound, ?_, ?_⟩
    · rw [(List.getElem?_eq_some_iff.mp found).2]
      exact beq_self_eq_true _
    · intro j earlier hitName
      have small := Nat.lt_trans earlier bound
      have both : (formal.params.map (·.name))[j]? = (formal.params.map (·.name))[i]? := by
        rw [List.getElem?_map, List.getElem?_map, found, List.getElem?_eq_getElem small]
        exact congrArg some (eq_of_beq hitName)
      exact Nat.ne_of_lt earlier ((List.Nodup.getElem?_inj (by simpa using small) names).mp both)
  simp [Boundary.argument, first, atArg]

variable [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId} {st : Strand P}
  {g : Frame P} {store : Store} {events : List RowEvent} {entry resume : P}
  {passed : List (String × Held)}

private theorem applied {ctl : Control P} (running : RunningFrame c env m s st g)
    (ran : execRow st.reach (Code.rowAt c g.point g.act) m.store [] = .ok store events ctl)
    (step : stepBy c env m s = some n) :
    ∃ callers m' e, st.frames = g :: callers ∧ n = commit m' e ∧
      applyControl env (m.afterRow s store events) { st with steps := st.steps + 1, frames := g :: callers }
        g callers ctl (RowEvent.accesses events)
        (((RowEvent.accesses events).filter Access.shared).map fun _ => Effect.shared) = .next m' e := by
  obtain ⟨_, live, found, pending, mode, callers, frames⟩ := running
  obtain ⟨m', e, raw⟩ := stepBy_next step
  have eq := ReplaySteps.commitOf step raw
  obtain ⟨_, ⟨y, look, active⟩, room⟩ := stepStrand_next_shape raw
  have same : y = st := Option.some.inj (look.symm.trans found)
  subst y
  rw [stepStrand_row live found active room pending mode] at raw
  unfold rowStep at raw
  have reach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [reach] at raw
  simp only [frames, ran] at raw
  refine ⟨callers, m', e, frames, eq, ?_⟩
  have id : st.id = s := by
    have look : m.strands.find? (·.id == s) = some st := found
    have hit := List.find?_some look
    simpa using hit
  rw [← id]
  exact raw

/-- Ordinary calls and updates use the same push. In particular there is
no search for a predecessor of the waiting point. -/
theorem push {dests : List Place} (running : RunningFrame c env m s st g)
    (ran : execRow st.reach (Code.rowAt c g.point g.act) m.store [] =
      .ok store events (.call entry passed dests resume))
    (step : stepBy c env m s = some n) :
    let act := (g.origin, (m.counts g.origin).acts)
    n.store = bindArgs store act passed ∧ ∃ callers, st.frames = g :: callers ∧
      n.strand? s = some { st with steps := st.steps + 1, frames :=
        { point := entry, act, dests, origin := g.origin } :: { g with point := resume } :: callers } := by
  obtain ⟨callers, m', e, frames, rfl, took⟩ := applied running ran step
  have stored := call_store took
  have stack := Strands.call_strands took
  rw [Machine.afterRow_store, Machine.afterRow_counts] at stored
  rw [Machine.afterRow_strands, Machine.afterRow_counts] at stack
  refine ⟨stored, callers, frames, ?_⟩
  show Strands.strandAt m'.strands s = _
  rw [stack]
  exact Strands.strandAt_setL_self running.2.2.1 rfl

/-- A start leaves the destination or release walk with the child and
continues the starter at once. -/
theorem spawn {dest : Option Place} {walk : Option (Owned → List ObjId)}
    (running : RunningFrame c env m s st g)
    (ran : execRow st.reach (Code.rowAt c g.point g.act) m.store [] =
      .ok store events (.start entry passed dest resume walk))
    (step : stepBy c env m s = some n) :
    let child := g.origin ++ [(m.counts g.origin).started]
    n.store = bindArgs store (child, 0) passed ∧ ∃ callers, st.frames = g :: callers ∧
      n.strands = Strands.setL (m.strands ++
        [{ id := child, frames := [{ point := entry, act := (child, 0), origin := child }],
           resultTo := dest, resultRelease := walk }])
        { st with steps := st.steps + 1, frames :=
          { g with point := resume, children := g.children ++ [child] } :: callers } := by
  obtain ⟨callers, m', e, frames, rfl, took⟩ := applied running ran step
  obtain ⟨stored, stack⟩ := DescribeProof.start_grown took
  rw [Machine.afterRow_store, Machine.afterRow_counts] at stored
  rw [Machine.afterRow_strands, Machine.afterRow_counts] at stack
  exact ⟨stored, callers, frames, stack⟩

/-- History at the successor, from the history through the caller alone. -/
theorem history {prog : Prog T K} {r : Realization T P} {target : P → CallSite → String}
    {ms : Nat → Machine P} {j k : Nat} {gn : String} {gf actual : Fn T K} {gb : BodyView T}
    {site : CallSite} {act : ActId} {t : CallTarget}
    (before : BeganWith target prog r c env ms j g.act gn)
    (begins : BeginsAt c env (ms j) s st g (ms (j+1)) act)
    (node : AtNode prog r g.point gn k gf gb) (reachable : k ∈ reachableVertices gb)
    (here : (gb.node k).callSite? = some site) (choice : target g.point site = t.name)
    (lookup : prog.fn? t.name = some actual) (body : actual.body = none) (host : actual.host = false)
    (marked : r.supplied entry = some t.name) (enteredAt : r.entry t.name = some entry) :
    BeganWith target prog r c env ms (j+1) act t.name ∧ At prog r entry t.name ∧
      r.entry (target g.point site) = some entry := by
  refine ⟨?_, .supplied lookup body host marked, choice.symm ▸ enteredAt⟩
  rw [← choice]
  exact .call before begins node reachable here (Nat.lt_succ_self _)

end Kernel.CallProof.Incoming
