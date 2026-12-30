import Whitefoot.CallProof.AccessCauses
import Whitefoot.OwnProofs.RowNext

/-! # The write of a joined part in the reduction trace [PAR-4, WAIT-2] -/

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
      rw [if_pos marked]
      exact write_after_reads record step
    · rename_i empty
      rw [if_neg empty]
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

#print axioms reduction_events
#print axioms reduction_write_at

end Kernel.CallProof
