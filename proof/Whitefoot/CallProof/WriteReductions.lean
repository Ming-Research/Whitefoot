module

public import Whitefoot.CallProof.AccessCauses
public import Whitefoot.OwnProofs.RowNext

/-! # The write of a joined part in the reduction trace [PAR-4, WAIT-2] -/

@[expose] public section


namespace Kernel.CallProof

variable {P : Type} {m n : Machine P} {s : StrandId} {r : StrandReach}
  {children : List ActId} {part : CellPart}

/-- Only a mark tests for the presence of a contribution. An operation
writes the folded value even when the copies hold its identity. -/
def reductionEvents (store : Store) (reach : StrandReach) (acts : List ActId)
    (x : CellPart) : List EvKind :=
  let copies := acts.map fun a => EvKind.access { kind := .read, place := x.copy a }
  let target := x.cell.redirectBy reach.redirect
  let write := EvKind.access { kind := .write, place := target }
  match x.family with
  | .op .. => (EvKind.access { kind := .read, place := target } :: copies) ++ [write]
  | .mark _ => if acts.any (fun a => (store.get? (x.copy a)).isSome)
    then copies ++ [write] else copies

private theorem write_after_reads {reads : List EvKind} {p : Place} {v : Owned} {hs : List ObjId}
    (record : m.record = true)
    (ok : lifecycleWrite (m.emit s reads) s hs p (.owned v) = .ok n) :
    StepUses.Lists m n (reads ++ [.access { kind := .write, place := p }]) := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i store _ _
    cases ok
    let u : Machine P := { (m.emit s reads) with store }
    have recs : u.record = true := (Machine.emit_record m s reads).trans record
    have events : EvKind.ofWrite { kind := .write, place := p } p (.owned v) =
        [.access { kind := .write, place := p }] := by
      unfold EvKind.ofWrite RowEvent.ofWrite
      cases p.path <;> rfl
    rw [events]
    exact (StepUses.Lists.emit m s reads record).trans (StepUses.Lists.emit u s _ recs)
  · cases ok

theorem reduction_events (record : m.record = true)
    (step : reduceCell m s r children part = .ok n) :
    StepUses.Lists m n (reductionEvents m.store r children part) := by
  unfold reduceCell at step
  unfold reductionEvents
  dsimp only at step ⊢
  cases family : part.family with
  | op identity combine =>
    rw [family] at step
    dsimp only at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    exact write_after_reads record step
  | mark constant =>
    rw [family] at step
    dsimp only at step
    split at step
    · rename_i marked
      rw [ite_eq_left marked]
      exact write_after_reads record step
    · rename_i empty
      rw [ite_eq_right empty]
      cases step
      exact StepUses.Lists.emit m s _ record

/-- Local ordinal within this part, after the target and each copy.
Other parts and family reads precede this segment in the full join. -/
theorem reduction_write_at {v : Owned} {combine : Owned → Owned → Owned}
    (record : m.record = true) (step : reduceCell m s r children part = .ok n)
    (op : part.family = .op v combine) :
    (stepAccesses m n)[children.length + 1]?.map Prod.snd =
      some { kind := .write, place := part.cell.redirectBy r.redirect } := by
  obtain ⟨es, trace, kinds⟩ := reduction_events record step
  have eq : accessesOf es = (es.map Event.kind).filterMap access? := by
    rw [List.filterMap_map]
    rfl
  rw [← List.getElem?_map, ← step_accesses trace, eq, kinds, reductionEvents, op]
  let reads := fun acts : List ActId =>
    acts.map fun a => EvKind.access { kind := .read, place := part.copy a }
  have count (acts : List ActId) : ((reads acts).filterMap access?).length = acts.length := by
    induction acts with
    | nil => rfl
    | cons a rest ih =>
      change ((reads rest).filterMap access?).length + 1 = rest.length + 1
      rw [ih]
  let prefixEvents := EvKind.access { kind := .read, place := part.cell.redirectBy r.redirect } ::
    reads children
  have size : (prefixEvents.filterMap access?).length = children.length + 1 :=
    congrArg Nat.succ (count children)
  change ((prefixEvents ++ [EvKind.access { kind := .write, place := part.cell.redirectBy r.redirect }]).filterMap
    access?)[children.length + 1]? = _
  rw [List.filterMap_append, List.getElem?_append_right (Nat.le_of_eq size), size, Nat.sub_self]
  rfl

private theorem reduction_record (step : reduceCell m s r children part = .ok n) :
    n.record = m.record := by
  unfold reduceCell at step
  dsimp only at step
  split at step
  · split at step <;> try contradiction
    split at step <;> try contradiction
    simp only [lifecycleWrite] at step
    split at step <;> try contradiction
    cases step
    rw [Machine.emit_record]
    exact Machine.emit_record _ _ _
  · split at step
    · simp only [lifecycleWrite] at step
      split at step <;> try contradiction
      cases step
      rw [Machine.emit_record]
      exact Machine.emit_record _ _ _
    · cases step
      exact Machine.emit_record _ _ _

private theorem parts_recorded {parts : List CellPart} (record : m.record = true)
    (step : reduceParts m s r children parts = .ok n) :
    n.record = true ∧ ∃ events, StepUses.Lists m n events := by
  refine reduceParts_keeps (R := fun u => u.record = true ∧ ∃ events, StepUses.Lists m u events)
    step ⟨record, [], [], by simp, rfl⟩ ?_
  rintro u v x _ ⟨recU, _, prefixLog⟩ one
  exact ⟨(reduction_record one).trans recU, _, prefixLog.trans (reduction_events recU one)⟩

private theorem parts_split {xs ys : List CellPart}
    (step : reduceParts m s r children (xs ++ ys) = .ok n) :
    ∃ u, reduceParts m s r children xs = .ok u ∧ reduceParts u s r children ys = .ok n := by
  induction xs generalizing m with
  | nil => exact ⟨m, rfl, step⟩
  | cons x xs ih =>
    rw [List.cons_append, reduceParts] at step
    split at step
    · rename_i u first
      obtain ⟨v, head, tail⟩ := ih step
      exact ⟨v, by rw [reduceParts, first]; exact head, tail⟩
    · cases step

private theorem accesses_of_lists {events : List EvKind} (log : StepUses.Lists m n events) :
    (stepAccesses m n).map Prod.snd = events.filterMap access? := by
  obtain ⟨_, trace, rfl⟩ := log
  rw [← step_accesses trace, List.filterMap_map]
  rfl

/-- The part index refers to the parts computed before any reduction.
The prefix includes the family reads and all earlier parts, even when
some of those parts emit no write. -/
theorem joined_write_at {v : Owned} {combine : Owned → Owned → Owned}
    {cells : List Cell} {idx : Nat}
    (record : m.record = true) (step : reduceCells m s r children 0 cells = .ok n)
    (atPart : (joinedParts m.store children 0 cells)[idx]? = some part)
    (op : part.family = .op v combine) :
    part.In cells ∧ ∃ before after prefixEvents,
      reduceParts (m.emit s (familyReads children 0 cells)) s r children
        ((joinedParts m.store children 0 cells).take idx) = .ok before ∧
      reduceCell before s r children part = .ok after ∧
      StepUses.Lists m before prefixEvents ∧
      (stepAccesses m n)[(prefixEvents.filterMap access?).length + (children.length + 1)]?.map Prod.snd =
        some { kind := .write, place := part.cell.redirectBy r.redirect } := by
  have listed := joinedParts_in (List.mem_of_getElem? atPart)
  let parts := joinedParts m.store children 0 cells
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atPart
  have cut : parts = parts.take idx ++ part :: parts.drop (idx+1) := by
    rw [← eq, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  unfold reduceCells at step
  unfold parts at cut
  rw [cut] at step
  obtain ⟨u, first, rest⟩ := parts_split step
  rw [reduceParts] at rest
  split at rest
  · rename_i z one
    have reads := StepUses.Lists.emit m s (familyReads children 0 cells) record
    obtain ⟨ru, _, prior⟩ := parts_recorded ((Machine.emit_record m s (familyReads children 0 cells)).trans record) first
    obtain ⟨_, _, tail⟩ := parts_recorded ((reduction_record one).trans ru) rest
    have pre := reads.trans prior
    have here := reduction_events ru one
    have atIndex := reduction_write_at ru one op
    rw [← List.getElem?_map, accesses_of_lists here] at atIndex
    refine ⟨listed, u, z, _, first, one, pre, ?_⟩
    rw [← List.getElem?_map, accesses_of_lists (pre.trans (here.trans tail)),
      List.filterMap_append, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.filterMap_append,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp atIndex).1]
    exact atIndex
  · cases rest

#print axioms joined_write_at
#print axioms reduction_events
#print axioms reduction_write_at

end Kernel.CallProof
