module

public import Whitefoot.ConcurrencyProof.SerialMemberCalls

public import Whitefoot.ConcurrencyProof.CellPrefixValues
public import Whitefoot.ConcurrencyProof.ReplayEffects
public import Whitefoot.DescribeProof.Since

/-! # The result that reaches a copy, and later pending actions [FN-1, WAIT-2] -/

@[expose] public section


namespace Kernel.CellWriteValues

open FrameStep ReplaySteps

variable {P C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
  {y : StrandId} {st : Strand P} {f g : Frame P} {fs : List (Frame P)}
  {store : Store} {events : List RowEvent} {results : List Owned} {q : Place}

/-- Each actual put belongs to the list of pairs being executed.
Composition follows the order of the puts, including repeated places. -/
private theorem pairs {holding : List ObjId} {xs : List (Place × Held)}
    (ok : writePairs m y holding xs = .ok n) (root : Root) :
    Edits (fun p w => ∃ h, (p, h) ∈ xs ∧ w = some h) root m.store n.store := by
  induction xs generalizing m with
  | nil =>
    rw [writePairs] at ok
    cases ok
    exact .refl
  | cons x xs ih =>
    obtain ⟨p, h⟩ := x
    rw [writePairs] at ok
    split at ok
    · rename_i u put
      refine (Edits.of_put (StoreSame.lifecycleWrite_put put) ⟨h, List.mem_cons_self, rfl⟩ root).trans ?_
      apply (ih ok).mono
      rintro _ _ ⟨v, mem, eq⟩
      exact ⟨v, List.mem_cons_of_mem _ mem, eq⟩
    · cases ok

/-- One pair at a common ordinal. This projection alone cannot tell how
many pairs were written or in which order. Keep ReturnOrder for that. -/
def Returned (st : Strand P) (f : Frame P) (results : List Owned)
    (p : Place) (w : Option Held) : Prop :=
  ∃ i : Nat, ∃ d v, f.dests[i]? = some d ∧ results[i]? = some v ∧
    p = st.reached d ∧ w = some (.owned v)

/-- The list is fixed before any result is put. Even equal destinations
retain separate positions. The first put follows activation removal. -/
def ReturnOrder (st : Strand P) (f : Frame P) (results : List Owned)
    (s : Store) (writes : List (Place × Held)) (t : Store) : Prop :=
  writes = (f.dests.map st.reached).zip (results.map Held.owned) ∧
  (!f.dests.isEmpty && results.length != f.dests.length) = false ∧
  SerialMemberCalls.Puts (s.dropActivation f.act) writes t

/-- From the row's final store through the drop and result delivery.
The caller is still on the stack. A live copy cannot be the dropped frame. -/
theorem returnPuts (step : stepBy c env m y = some n) (look : m.strand? y = some st)
    (idle : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: g :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events (.ret results))
    (live : ∀ a name, q.root = .binding a name → a ∈ n.store.acts) :
    ReturnOrder st f results store ((f.dests.map st.reached).zip (results.map Held.owned)) n.store ∧
    Edits (Returned st f results) q.root store n.store := by
  obtain ⟨stamp, windows, next, effects, act, rfl⟩ := rowNextOfWith step look idle mode frames row
  have apart : ∀ name, q.root ≠ .binding f.act name := by
    intro name eq
    exact ((ReplayEffects.ret_cons act rfl).2.2.2 f.act |>.mp (live _ _ eq)).2 rfl
  let base := m.afterStampedRow st.id store events stamp
  have drop : Edits (Returned st f results) q.root store
      ((base.emit st.id (activationEnd base f.act)).dropActivation f.act).store := by
    rw [Machine.dropActivation_store, Machine.emit_store, show base.store = store from stamped_store _ _ _ _ _]
    exact .same .refl (root?_drop_other _ _ apart)
  simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at act
  split at act <;> try contradiction
  have arity : (!f.dests.isEmpty && results.length != f.dests.length) = false := by
    cases bad : (!f.dests.isEmpty && results.length != f.dests.length)
    · rfl
    simp only [bad, ↓reduceIte] at act
    cases act
  split at act <;> try contradiction
  split at act <;> try contradiction
  split at act <;> try contradiction
  split at act <;> try contradiction
  rename_i out done
  cases act
  constructor
  · refine ⟨rfl, arity, ?_⟩
    have ordered := SerialMemberCalls.puts_writes _ done
    rw [Machine.dropActivation_store, Machine.emit_store, stamped_store] at ordered
    cases hd : f.dests with
    | nil => simp [hd] at ordered; exact ordered
    | cons => simp only [hd, List.isEmpty_cons, Bool.not_false, ↓reduceIte] at ordered; exact ordered
  refine drop.trans ((pairs done q.root).mono ?_)
  rintro p w ⟨h, mem, rfl⟩
  split at mem
  · obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    rw [List.getElem?_zip_eq_some, List.getElem?_map, List.getElem?_map] at at_
    obtain ⟨d, dest, rfl⟩ := Option.map_eq_some_iff.mp at_.1
    obtain ⟨v, result, rfl⟩ := Option.map_eq_some_iff.mp at_.2
    exact ⟨i, d, v, dest, result, rfl, rfl⟩
  · cases mem

theorem returnValue {T : Owned → Prop} (ed : Edits (Returned st f results) q.root store n.store)
    (dest : ∀ i : Nat, ∀ d v, f.dests[i]? = some d → results[i]? = some v →
      (st.reached d).overlaps q = true → st.reached d = q ∧ T v) :
    n.store.get? q = store.get? q ∨ ∃ v, n.store.get? q = some (.owned v) ∧ T v := by
  apply kept ed
  rintro p w ⟨i, d, v, atD, atV, rfl, rfl⟩ hit
  obtain ⟨eq, typed⟩ := dest i d v atD atV hit
  exact ⟨eq, v, rfl, typed⟩

/-- Compose the instruction puts with the result puts in execution order.
The two indices count different things: row events and result positions.
A return with no destinations can still have written during its row. -/
theorem returnStep {F : Family} {T : Owned → Prop}
    (step : stepBy c env m y = some n) (look : m.strand? y = some st)
    (idle : st.pending = []) (mode : st.mode = .run) (frames : st.frames = f :: g :: fs)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events (.ret results))
    (live : ∀ a name, q.root = .binding a name → a ∈ n.store.acts)
    (law : F.Lawful T) (mark : ∀ v, F = .mark v → T v)
    (first : F.Holds T (m.store.get? q))
    (source : Classifies st.reach (Code.rowAt c f.point f.act) m.store q F T)
    (dest : ∀ i : Nat, ∀ d v, f.dests[i]? = some d → results[i]? = some v →
      (st.reached d).overlaps q = true → st.reached d = q ∧ T v) :
    ReturnOrder st f results store ((f.dests.map st.reached).zip (results.map Held.owned)) n.store ∧
    (∀ i p w, At st.reach (Code.rowAt c f.point f.act) m.store store events (.ret results) i p w →
      p.overlaps q = true → p = q ∧ ∃ v, w = some (.owned v) ∧ T v) ∧
    Edits (fun p w =>
      ((∃ i, At st.reach (Code.rowAt c f.point f.act) m.store store events (.ret results) i p w) ∨
        Returned st f results p w) ∧
      (p.overlaps q = true → p = q ∧ ∃ v, w = some (.owned v) ∧ T v))
      q.root m.store n.store := by
  obtain ⟨order, projection⟩ := returnPuts step look idle mode frames row live
  refine ⟨order, fun _ _ _ edit => edit.overlap law mark first source, ?_⟩
  refine Edits.trans (t := store) ((edits row q.root).mono ?_)
    (projection.mono ?_)
  · rintro p w ⟨i, edit⟩
    exact ⟨.inl ⟨i, edit⟩, edit.overlap law mark first source⟩
  · intro p w ret
    refine ⟨.inr ret, ?_⟩
    rintro hit
    obtain ⟨i, d, v, atD, atV, rfl, rfl⟩ := ret
    obtain ⟨eq, typed⟩ := dest i d v atD atV hit
    exact ⟨eq, v, rfl, typed⟩

/-- A queued release clears its actual operand. A state receiver can
write a binding, whereas the object's own root is never a binding.
A drop cannot end a binding still live after the step. -/
theorem pendingKept {action : Pending} {rest : List Pending} {a : ActId} {name : String}
    (step : stepBy c env m y = some n) (look : m.strand? y = some st)
    (owed : st.pending = action :: rest) (binding : q.root = .binding a name)
    (live : a ∈ n.store.acts)
    (apart : match action with
      | .release p _ => p.overlaps q = false
      | .endOfLife _ recv => ∀ d, recv = some d → d.root ≠ q.root
      | .drop _ => True) :
    n.store.get? q = m.store.get? q := by
  obtain ⟨u, effects, ran, rfl⟩ := pendingNext step look owed
  cases action with
  | release p walk =>
    simp only [pendingStep] at ran
    split at ran
    · rename_i after _ done
      cases ran
      change after.store.get? q = m.store.get? q
      exact get?_put_apart (StackOrder.release_put done) apart
    · cases ran
  | endOfLife o recv =>
    simp only [pendingStep] at ran
    split at ran
    · rename_i after _ done
      cases ran
      change after.store.get? q = m.store.get? q
      apply get?_of_root
      rw [binding]
      exact StoreSame.endOfLife_binding done (fun d eq => by rw [← binding]; exact apart d eq)
    · cases ran
  | drop dead =>
    simp only [pendingStep] at ran
    split at ran
    · cases ran
    · cases ran
      have ne : a ≠ dead := (mem_drop (t := (m.emit st.id (activationEnd m dead)).store)
        (act := dead) (act' := a) |>.mp live).2
      apply get?_of_root
      change ((m.emit st.id (activationEnd m dead)).store.dropActivation dead).root? q.root = _
      rw [Machine.emit_store]
      exact root?_drop_other _ _ (fun _ eq => ne (Root.binding.inj (binding.symm.trans eq)).1)

/-- For a release the step's first record supplies the consumption.
Non-consumption at the target therefore proves separation without
assuming the queued place was already known to be disjoint. -/
theorem releaseKept {p : Place} {walk : Owned → List ObjId} {rest : List Pending}
    (reach : Reaches c env (Machine.start c) m)
    (step : stepBy c env m y = some n) (look : m.strand? y = some st)
    (owed : st.pending = .release p walk :: rest)
    (exactPart : ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.overlaps q = true → a.place = q ∧ a.kind ≠ .consume) :
    n.store.get? q = m.store.get? q := by
  obtain ⟨u, effects, ran, rfl⟩ := pendingNext step look owed
  simp only [pendingStep] at ran
  split at ran
  · rename_i v ps done
    cases ran
    obtain ⟨e, more, log, kind, _⟩ := DescribeProof.release_events done
      (inv_reaches reach (inv_start c)).record
    have mem : e ∈ v.trace.toList.drop m.trace.size := by
      rw [log, trace_toList_append, ← Array.length_toList, List.drop_left]
      exact List.mem_cons_self
    apply get?_put_apart (StackOrder.release_put done)
    exact Bool.eq_false_iff.mpr fun hit => (exactPart e mem _ kind rfl hit).2 rfl
  · cases ran

#print axioms releaseKept
#print axioms returnPuts
#print axioms returnValue
#print axioms returnStep
#print axioms pendingKept

end Kernel.CellWriteValues
