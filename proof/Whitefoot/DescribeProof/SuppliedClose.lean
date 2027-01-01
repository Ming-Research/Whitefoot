module

public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.Prelude.LinkedSites
public import Whitefoot.Reachability
public import Whitefoot.SuppliedConditions

/-!
# The machine that hands back the state of a shared object

The lifetime step consumes the state before the supplied continuation
consumes the result. The two stores can be separated by steps of other
strands. Only the receiver has to keep its value across that interval.
-/

@[expose] public section


namespace Kernel.DescribeProof.SuppliedClose

variable {C : Type} [Code C SourcePt] {c : C} {env : Env}
  {m n : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}
  {o : ObjId} {dest : Place} {rest : List Pending}

/-- The last handle has gone before the queued step. A strand that
held the state would still count as a handle, even with tracing off. -/
theorem free_of_pending (reach : Reaches c env (Machine.start c) m)
    (counted : HandlesCountedIn m) (member : st ∈ m.strands)
    (owed : Pending.endOfLife o (some dest) ∈ st.pending) :
    ∀ y ∈ m.strands, o ∉ y.holding := by
  have pos : 0 < Reachability.due st.pending o := by
    unfold Reachability.due
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨owed, by simp⟩)
  obtain ⟨ob, found, zero, live⟩ := (Reachability.reached reach).owed
    (Nat.lt_of_lt_of_le pos (Reachability.due_le member o))
  have count := counted o ob found live
  unfold handlesHeld at count
  intro y present held
  have positive := List.length_pos_of_mem (List.mem_filter.mpr ⟨present, by simp [held]⟩ :
    y ∈ m.strands.filter fun t => t.holding.contains o || t.mode.begun o)
  omega

/-- Recover the successful end of life from the actual scheduled
strand. Committing this step leaves the receiver store unchanged. -/
theorem receiver_step (found : m.strand? s = some st)
    (queue : st.pending = .endOfLife o (some dest) :: rest)
    (step : stepAt c env m (.strand s) = some n) :
    ∃ u pend, endOfLife m st.id o (some dest) = .ok (u, pend) ∧ n.store = u.store := by
  change stepBy c env m s = some n at step
  unfold stepBy at step
  split at step
  · rename_i u es raw
    split at step
    · cases Option.some.inj step
      unfold stepStrand at raw
      split at raw
      · cases raw
      simp only [found] at raw
      split at raw
      · cases raw
      split at raw
      · cases raw
      simp only [queue, pendingStep] at raw
      split at raw
      · rename_i after pend life
        cases raw
        exact ⟨after, pend, life, rfl⟩
      · cases raw
    · cases step
  · cases step

/-- A direct call and a started call have the same obligation once
their entry, lifetime step and return are located on one history.
The state witness is the machine immediately before that step. -/
theorem handback {σ : RelSetting} {args : List (RootEntry σ)} {ty state : σ.Ty}
    {first prior later : List (Machine SourcePt)} {last : Machine SourcePt}
    {reach : StrandReach} {a : ActId} {out : Store} {events : List RowEvent} {rs : List Owned}
    {vs : List String}
    (history : Execution c env (last :: later))
    (since : first <:+ (m :: prior)) (through : (n :: m :: prior) <:+ (last :: later))
    (handle : ∃ e ∈ args, e.held = .owned (.handle o))
    (found : m.strand? s = some st) (queue : st.pending = .endOfLife o (some dest) :: rest)
    (step : stepAt c env m (.strand s) = some n)
    (counted : HandlesCountedIn m) (shared : ∀ ob, m.obj? o = some ob → ob.kind = .shared)
    (kept : last.store.get? ((Prelude.resultPlace a).redirectBy reach.redirect) = n.store.get? dest)
    (ran : execRow reach (Prelude.takeResult a) last.store [] = .ok out events (Control.ret (P := SourcePt) rs))
    (variants : σ.variants ty = some vs) (index : indexIn "Some" vs = some 1)
    (field : σ.payloadField ty "Some" "value" = some (0, state)) :
    HandedBack σ args first (last :: later) (packResults rs) ty o m prior := by
  have within := (List.suffix_cons n (m :: prior)).trans through
  have reached := newest_reached (execution_suffix _ _ _ history within)
  have free := free_of_pending reached counted (List.mem_of_find?_eq_some found)
    (show Pending.endOfLife o (some dest) ∈ st.pending by rw [queue]; exact List.mem_cons_self)
  obtain ⟨u, pend, life, store⟩ := receiver_step found queue step
  rw [store] at kept
  obtain ⟨v, held, rfl⟩ := Prelude.close_result_value life shared kept ran
  refine ⟨handle, since, within, free, v, ?_, held⟩
  simp only [closedState?, packResults, variants, Owned.tag?, field, index] <;> rfl

end Kernel.DescribeProof.SuppliedClose
