import Whitefoot.OwnProofs.SuppliedWaiting
import Whitefoot.OwnProofs.CountSteps
import Whitefoot.OwnProofs.StepSharesWaits

/-!
# Private results, release work and handoff

All the transitions here are machine transitions. No source node or
source row realization is needed for the private binding.
-/

namespace Kernel.SuppliedWaiting
open Prelude HandleCount HandleTypes

variable {P T : Type} [DecidableEq T] {m n : Machine P} {s : StrandId} {st : Strand P}
  {o : ObjId} {v : Owned} {pend : List Pending} {act : ActId}

/-- Consumption of a shared handle leaves exactly one delivery owed
when its count was one. The queue and the count refer to the same object. -/
theorem closeCount {ob : Obj} {d : Place} (obj : m.obj? o = some ob) (kind : ob.kind = .shared)
    (ended : endHandle m s o (some d) = .ok (n, pend)) :
    Ends m n [o] pend (some d) ∧
    pend = (if ob.handles = 1 then [.endOfLife o (some d)] else []) := by
  refine ⟨one_end ended, ?_⟩
  simp only [endHandle, obj, kind, beq_self_eq_true, ↓reduceIte] at ended
  split at ended
  · cases ended
  rename_i pos
  split at ended
  · rename_i zero
    have one : ob.handles = 1 := by simp at pos zero; omega
    cases ended
    simp [one]
  · rename_i more
    have ne : ob.handles ≠ 1 := by simp at more; omega
    cases ended
    simp [ne]

/-- Every occurrence in the walk costs one handle, including duplicates.
The owner is consumed and the pending work is precisely that of the ends. -/
theorem released {q : Place} {walk : Owned → List ObjId} (atPlace : m.store.get? q = some (.owned v))
    (step : release walk m s q = .ok (n, pend)) :
    n.store.get? q = none ∧ ∀ x, n.outstanding x + (walk v).count x = m.outstanding x := by
  cases put : m.store.put q none with
  | none => simp [release, atPlace, put] at step
  | some t =>
    simp only [release, atPlace, put] at step
    have ends := many_ends step
    constructor
    · rw [ends.store]
      split <;> simp only [Machine.emit_store] <;> exact StateProof.get?_put_self put
    · intro x
      rw [ends.balance]
      split <;> simp only [outstanding_emit] <;> rfl

/-- A received state retains the types and multiplicities of all handles.
The type comes from the creation trail, not the continuation's node. -/
theorem delivery {tc : TypeCells T} {H : List (ObjId × ObjKind × T)} {tx ty : T}
    {ob : Obj} (obj : m.obj? o = some ob) (kind : ob.kind = .shared)
    (value : m.store.get? ⟨.state o, []⟩ = some (.owned v))
    (good : HandleTypes.Good tc H m.store (.state o) ty) (result : closeResult tc tx ty = true)
    (step : endOfLife m s o (some (resultPlace act)) = .ok (n, pend)) :
    pend = [] ∧ n.store.root? (.state o) = none ∧
    n.store.get? (resultPlace act) = some (Held.owned v).received ∧
    GoodHeld tc H tx (Held.owned v).received ∧
    ∀ x, heldCount x (n.store.get? (resultPlace act)) = heldCount x (m.store.get? ⟨.state o, []⟩) := by
  obtain ⟨done, empty, got⟩ := deliver obj kind value step
  refine ⟨done, empty, got, CountSteps.received_good result (good.root value), ?_⟩
  intro x
  rw [got, value]
  exact CountSteps.received_count _ _

/-- The continuation takes precisely its own result, emptying the binding. -/
theorem take {r : StrandReach} {store out : Store} {es : List RowEvent} {ctl : Control P}
    (straight : (resultPlace act).redirectBy r.redirect = resultPlace act)
    (got : store.get? (resultPlace act) = some (.owned v))
    (ran : execRow r (takeResult act) store [] = .ok out es ctl) :
    ctl = .ret [v] ∧ out.get? (resultPlace act) = none := by
  cases put : store.put (resultPlace act) none with
  | none => simp [takeResult, execRow, straight, got, put] at ran
  | some t =>
    cases ok : ({ kind := .consume, place := resultPlace act } : Access).defined store r.writeHolding with
    | false => simp [takeResult, execRow, straight, got, put, ok] at ran
    | true =>
      simp only [takeResult, execRow, straight, got, put, ok, ret] at ran
      cases ran
      exact ⟨rfl, StateProof.get?_put_self put⟩

variable {env : Env} {f g : Frame P} {as : List Access} {eff e : List Effect} {d : Place}

/-- A normal return writes its one result after dropping the activation. -/
theorem returned {rest : List (Frame P)} (to : f.dests = [d])
    (step : applyControl env m st f (g :: rest) (.ret [v]) as eff = .next n e) :
    n.store.get? (st.reached d) = some (.owned v) ∧
    (m.store.held f.act (st.redirect.map (·.2))).any Held.releaseWork = false := by
  refine ⟨?_, CountControls.ret_clean step (by simp)⟩
  obtain ⟨y, writes, rfl, _⟩ := applyControl_ret_cons step
  simp [to, writePairs] at writes
  split at writes
  · rename_i u write
    cases writes
    simp only [lifecycleWrite] at write
    split at write
    · rename_i t _ put
      cases write
      simp only [Machine.setStrand, Machine.emit_store]
      exact StateProof.get?_put_self put
    · cases write
  · cases writes

/-- An observed child leaves the value on the completed strand. -/
theorem completed (child : st.id ≠ []) (to : st.resultTo = some d)
    (step : applyControl env m st f [] (.ret [v]) as eff = .next n e) :
    n = (m.lastReturn st.id f.act).setStrand
      { st with completed := true, frames := [], result := some (.owned v) } := by
  rcases CountControls.ret_done step child with ⟨res, eq, h⟩ | ⟨_, _, no, _⟩
  · rcases h with ⟨no, _⟩ | ⟨_, rfl, _⟩
    · simp [to] at no
    · exact eq
  · simp [to] at no

/-- A discarded child result with release work must go to the private
release slot and be released before the activation is dropped. -/
theorem discarded {vs : List Owned} (child : st.id ≠ []) (to : st.resultTo = none)
    (work : vs.any Owned.releaseWork = true)
    (step : applyControl env m st f [] (.ret vs) as eff = .next n e) :
    ∃ walk, st.resultRelease = some walk ∧
      n.store.get? (discardedResultPlace f.act) = some (.owned (packResults vs)) ∧
      ∃ y : Machine P, n = y.setStrand { st with
        frames := [], resultRelease := none, pending := [.release (discardedResultPlace f.act) walk, .drop f.act] } := by
  rcases CountControls.ret_done step child with ⟨_, _, h⟩ | ⟨walk, y, _, saved, _, write, rfl⟩
  · simp [to, work] at h
  · refine ⟨walk, saved, ?_, y, rfl⟩
    simp only [lifecycleWrite] at write
    split at write
    · rename_i t _ put
      cases write
      simp only [Machine.setStrand, Machine.emit_store]
      exact StateProof.get?_put_self put
    · cases write

/-- A binding join transfers that same value, including every handle. -/
theorem joined {r : StrandReach} {i : StrandId} {value : Held} (found : m.strand? i = some st)
    (to : st.resultTo = some d) (got : st.result = some value) (straight : d.redirectBy r.redirect = d)
    (step : joinResults m s r [i] = .ok n) :
    n.store.get? d = some value ∧ ∀ x, heldCount x (n.store.get? d) = heldCount x st.result := by
  have atDest := StateProof.get?_put_self (StepShares.joinResults_one step found to got straight).1
  exact ⟨atDest, fun x => by rw [atDest, got]⟩

end Kernel.SuppliedWaiting
