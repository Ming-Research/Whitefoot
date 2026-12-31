module

public import Whitefoot.ConcurrencyProof.HandleCounts
public import Whitefoot.OwnProofs.OwedDelivery
public import Whitefoot.OwnProofs.SuppliedCreation
public import Whitefoot.OwnProofs.SuppliedWaiting
public import Whitefoot.OwnProofs.CountSteps
public import Whitefoot.OwnProofs.StepSharesWaits

/-!
# Private results, release work and handoff

All the transitions here are machine transitions. No source node or
source row realization is needed for the private binding.
-/

@[expose] public section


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
  obtain ⟨value, read, put, _, control⟩ := SuppliedCreation.consume_result ran
  rw [straight] at read put
  obtain rfl := Held.owned.inj (Option.some.inj (got.symm.trans read))
  exact ⟨control, StateProof.get?_put_self put⟩

variable {env : Env} {f g : Frame P} {as : List Access} {eff e : List Effect} {d : Place}

private theorem installedObj (m : Machine P) (st : Strand P) (o : ObjId) :
    (m.setStrand st).obj? o = m.obj? o := rfl

private theorem installedStore (m : Machine P) (st : Strand P) :
    (m.setStrand st).store = m.store := rfl

/-- The close control consumes the private argument and advances the
frame. Only the final handle leaves work at the new point. -/
theorem closeControl {prior : Strand P} {ob : Obj} {x : String} {next : P} {rest : List (Frame P)}
    {tc : TypeCells Ty} {ty : Ty}
    (found : m.strand? st.id = some prior) (quiet : st.pending = [])
    (arg : st.reached (Place.binding f.act x) = Place.binding f.act x)
    (dst : st.reached (resultPlace f.act) = resultPlace f.act)
    (apart : resultName ≠ x)
    (handle : m.store.get? (Place.binding f.act x) = some (.owned (.handle o)))
    (empty : m.store.get? (resultPlace f.act) = some (.owned (.agg false 0 .nil)))
    (obj : m.obj? o = some ob) (kind : ob.kind = .shared) (live : ob.live = true)
    (value : m.store.get? ⟨.state o, []⟩ = some (.owned v)) (typed : fitsTy tc ty v = true)
    (step : applyControl env m st f rest (.close (Place.binding f.act x) (resultPlace f.act) next)
      as eff = .next n e) :
    let y := { st with
      frames := { f with point := next } :: rest,
      pending := if ob.handles = 1 then [.endOfLife o (some (resultPlace f.act))] else [] }
    n.strand? st.id = some y ∧ n.store.get? (Place.binding f.act x) = none ∧
    n.store.get? (resultPlace f.act) = some (.owned (.agg false 0 .nil)) ∧
    ob.handles ≠ 0 ∧ n.obj? o = some (HandleCounts.less ob) ∧
    (ob.handles = 1 → receiverFit tc ty n y = true) := by
  simp only [applyControl, arg, dst, handle] at step
  cases done : Kernel.close m st.id st.writes (Place.binding f.act x) (resultPlace f.act) with
  | error why => simp [done] at step
  | ok pair =>
    obtain ⟨u, ps⟩ := pair
    simp only [done, quiet, List.append_nil] at step
    cases step
    simp only [Kernel.close] at done
    split at done
    · rename_i key t _ _ got put
      rw [handle] at got
      cases got
      simp only [Place.binding, Store.put_root] at put
      cases put
      have base := done
      obtain ⟨ob', lookup, pos⟩ := HandleCounts.endHandle_pos base
      rw [HeldLive.obj?_emit] at lookup
      change m.obj? o = some ob' at lookup
      obtain rfl := Option.some.inj (lookup.symm.trans obj)
      rw [HandleCounts.endHandle_shape (by rw [HeldLive.obj?_emit]; exact obj) pos] at done
      cases done
      simp only [HandleCounts.lifeOf, kind, beq_self_eq_true, ↓reduceIte]
      refine ⟨FrameStep.strand?_setStrand_self (y := prior) _ rfl ?_, ?_, ?_, pos, ?_, ?_⟩
      · simp only [Machine.strand?, Machine.emit_strands, Machine.setObj]
        exact found
      · simp only [installedStore, Machine.emit_store, Machine.setObj]
        exact Store.root?_setRoot_self _ _ _
      · simp only [installedStore, Machine.emit_store, Machine.setObj]
        exact (Store.root?_setRoot_other _ _ (show Root.binding f.act resultName ≠
          Root.binding f.act x by simp [apart])).trans empty
      · rw [installedObj, HeldLive.obj?_emit, HeldLive.obj?_setObj_self, HeldLive.obj?_emit]
        change (m.obj? o).map _ = _
        rw [obj]
        rfl
      · intro one
        have state : (m.store.setRoot (.binding f.act x) none).get? ⟨.state o, []⟩ =
            some (.owned v) := (Store.root?_setRoot_other _ _ (by simp)).trans value
        have kept : (m.store.setRoot (.binding f.act x) none).get? (resultPlace f.act) =
            some (.owned (.agg false 0 .nil)) :=
          (Store.root?_setRoot_other _ _ (show Root.binding f.act resultName ≠
            Root.binding f.act x by simp [apart])).trans empty
        have lookup' : ({ m with store := m.store.setRoot (.binding f.act x) none } : Machine P).obj? o =
            some ob' := obj
        simp only [receiverFit, one, ↓reduceIte, installedStore, installedObj, HeldLive.obj?_emit,
          HeldLive.obj?_setObj_self, Machine.emit_store, lookup', Option.map_some]
        simpa [Machine.setObj, Machine.emit_store, kept, HandleCounts.less, kind, live, one, holdsFitExcept,
          exemptUnder, state, fitsTyExcept, fitsTy] using typed
    · cases done
    · cases done

/-- A pending handoff supplies the entire result shape to the consuming
continuation, including the tag and the state payload. -/
theorem pendingTake [DecidableEq Ty] {tc : TypeCells Ty} {tx ty : Ty} {fs : List (Frame P)}
    {out : Store} {events : List RowEvent} {ctl : Control P}
    (frames : st.frames = f :: fs) (queue : st.pending = [.endOfLife o (some (resultPlace f.act))])
    (fit : receiverFit tc ty m st = true)
    (value : m.store.get? ⟨.state o, []⟩ = some (.owned v))
    (step : pendingStep m { st with steps := st.steps + 1, pending := [] }
      (.endOfLife o (some (resultPlace f.act))) = .next n e)
    (result : closeResult tc tx ty = true)
    (straight : (resultPlace f.act).redirectBy st.reach.redirect = resultPlace f.act)
    (ran : execRow st.reach (takeResult f.act) n.store [] = .ok out events ctl) :
    n.store.get? (resultPlace f.act) = some (.owned (Delivery.some_ v)) ∧
    fitsTy tc tx (Delivery.some_ v) = true ∧ ctl = .ret [Delivery.some_ v] ∧
    out.get? (resultPlace f.act) = none := by
  obtain ⟨_, shape, _, got⟩ := pending frames queue fit value step
  have typed : fitsTy tc ty v = true := by
    simp only [holdsFitExcept, value, exemptUnder, List.filterMap_nil] at shape
    exact shape
  exact ⟨got, Delivery.some_fits result typed, take straight (v := Delivery.some_ v) got ran⟩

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

/-- A resumed private call delivers the value present at the start
of this turn, after any pending work. Use the caller below this frame
and the destination recorded on the returning frame. -/
theorem resume_delivery {C : Type} [Code C P] {c : C} {rest : List (Frame P)}
    (frames : st.frames = f :: g :: rest) (to : f.dests = [d])
    (resume : Code.rowAt c f.point f.act = takeResult f.act)
    (step : rowStep c env m st = .next n e) :
    ∃ value, m.store.get? ((resultPlace f.act).redirectBy st.reach.redirect) = some (.owned value) ∧
      n.store.get? (st.reached d) = some (.owned value) := by
  unfold rowStep at step
  simp only [frames, resume] at step
  cases ran : execRow st.reach (takeResult f.act : Row P) m.store [] with
  | stuck => rw [ran] at step; cases step
  | ok out events ctl =>
    simp only [ran] at step
    obtain ⟨value, got, _, _, rfl⟩ := SuppliedCreation.consume_result ran
    exact ⟨value, got, (returned to step).1⟩

/-- When the scheduler accepts this return, the commit updates
counters only. The value at the destination is the one held at the
start of this step, including changes made by earlier pending work. -/
theorem resume_step {C : Type} [Code C P] {c : C} {rest : List (Frame P)}
    (found : m.strand? s = some st) (pending : st.pending = []) (mode : st.mode = .run)
    (frames : st.frames = f :: g :: rest) (to : f.dests = [d])
    (resume : Code.rowAt c f.point f.act = takeResult f.act)
    (got : m.store.get? ((resultPlace f.act).redirectBy st.reach.redirect) = some (.owned v))
    (step : stepBy c env m s = some n) :
    n.store.get? (st.reached d) = some (.owned v) := by
  obtain ⟨out, effects, ss⟩ := stepBy_next step
  unfold stepBy at step
  simp only [ss] at step
  split at step
  · cases step
    obtain ⟨live, ⟨_, atStrand, going⟩, fuel⟩ := stepStrand_next_shape ss
    rw [Option.some.inj (atStrand.symm.trans found)] at going
    rw [stepStrand_row live found going fuel pending mode] at ss
    obtain ⟨value, read, delivered⟩ :=
      resume_delivery (st := { st with steps := st.steps + 1 }) frames to resume ss
    obtain rfl := Held.owned.inj (Option.some.inj (got.symm.trans read))
    exact delivered
  · cases step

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
