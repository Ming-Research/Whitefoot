module

public import Whitefoot.SafetyProof.MemberFirst
public import Whitefoot.CallProof.AccessCauses
public import Whitefoot.ConcurrencyProof.FrameRows
public import Whitefoot.ConcurrencyProof.HolderSteps
public import Whitefoot.ConcurrencyProof.SerialRowStore
public import Whitefoot.ConcurrencyProof.ReplayChildWrites
public import Whitefoot.OwnProofs.RowNext

@[expose] public section


namespace Kernel.MemberEntry
open StepUses SerialMemberCalls SerialRowStore SerialRowShared CallProof

variable {P : Type} {m n : Machine P} {y : StrandId} {hs : List ObjId}
  {ps : List (Place × Held)} {st : Strand P} {f : Frame P} {ctl : Control P}
  {accs : List Access} {eff es : List Effect} {env : Env}

private theorem projectWrite (p : Place) (v : Held) :
    (FrameReads.written p v).filterMap access? = [writeAt p] :=
  (accesses_plain _).trans (ChildWrites.accesses_ofWrite _ _ _)

private theorem projectPairs (ps : List (Place × Held)) :
    (ps.flatMap fun x => FrameReads.written x.1 x.2).filterMap access? =
      ps.map fun x => writeAt x.1 := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filterMap_append, projectWrite, ih]
    rfl

theorem pairEvents (record : m.record = true) (ok : writePairs m y hs ps = .ok n) :
    Lists m n (ps.flatMap fun x => FrameReads.written x.1 x.2) := by
  obtain ⟨t, _, rfl, _⟩ := FrameReads.writesAlike (n := m) ps (fun _ _ => FrameRows.reads_refl _ _) ok
  exact Lists.emit { m with store := t } y _ record

/-- Keep the entire list until the control has emitted its last event.
A binding event counts towards the trace index but not the write number. -/
theorem controlOrder {k : P} {rel : List (Place × (Owned → List ObjId))} {fs : List (Frame P)}
    (goes : goesOn ctl = some (k, rel)) (record : m.record = true)
    (ok : applyControl env m st f fs ctl accs eff = .next n es) :
    ∃ ks, Lists m n ks ∧ ks.filterMap access? =
      (writes env st.reached f.origin (m.counts f.origin) ctl).map fun x => writeAt x.1 := by
  cases ctl
  case goto =>
    simp only [applyControl] at ok
    cases ok
    exact ⟨[], ⟨[], (List.append_nil _).symm, rfl⟩, rfl⟩
  case scopeExit ends rel' next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      let gone := ends.map (Root.binding f.act)
      by_cases empty : gone.isEmpty = true
      · simp only [show (ends.map (Root.binding f.act)).isEmpty = true from empty, ↓reduceIte]
        exact ⟨[], ⟨[], (List.append_nil _).symm, rfl⟩, rfl⟩
      · simp only [show ¬ (ends.map (Root.binding f.act)).isEmpty = true from empty]
        exact ⟨_, (Lists.emit m st.id [.scopeEnd gone] record).same rfl, rfl⟩
    · cases ok
  case create kind walk v d next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i u made
      cases ok
      obtain ⟨_, _, _, _, events⟩ := HolderOrder.created record made
      refine ⟨_, events.same rfl, ?_⟩
      rw [List.filterMap_append, EvKind.ofWrite, accesses_plain, ChildWrites.accesses_ofWrite]
      rfl
    · cases ok
  case share x d next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i u made
      cases ok
      unfold Kernel.share at made
      split at made
      · rename_i ob _
        split at made
        · let a := m.setObj x { ob with handles := ob.handles + 1 }
          have first : Lists m (a.emit st.id [.share x]) [.share x] := Lists.emit a _ _ record
          have hr : (a.emit st.id [.share x]).record = true := (Machine.emit_record ..).trans record
          refine ⟨_, (first.trans (HolderOrder.written hr made).2.2).same rfl, ?_⟩
          rw [List.filterMap_append, EvKind.ofWrite, accesses_plain, ChildWrites.accesses_ofWrite]
          rfl
        · cases made
      · cases made
    · cases ok
  case input =>
    simp only [applyControl] at ok
    split at ok
    · rename_i u write
      cases ok
      exact ⟨_, (HolderOrder.written record write).2.2.same rfl, projectWrite _ _⟩
    · cases ok
  case host fn args waits d ds next =>
    cases waits
    · simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at ok
      split at ok
      · cases ok
      · rename_i u pairs
        split at ok
        · rename_i v write
          cases ok
          let o := f.origin
          let i := (m.counts o).hostCalls
          let a := m.setCounts o { m.counts o with hostCalls := i + 1 }
          let ws := (ds.map st.reached).zip (env.inputs.hostWrites o i)
          let call := EvKind.hostNow fn args i (env.inputs.hostOutcome o i) (ws.map Prod.snd) accs
          have first : Lists m (a.emit st.id [call]) [call] := Lists.emit a _ _ record
          have hr : (a.emit st.id [call]).record = true := (Machine.emit_record ..).trans record
          have last := (HolderOrder.written (FrameRows.writes_record hr pairs) write).2.2
          refine ⟨_, ((first.trans (pairEvents hr pairs)).trans last).same rfl, ?_⟩
          rw [List.filterMap_append, List.filterMap_append, projectPairs, EvKind.ofWrite,
            accesses_plain, ChildWrites.accesses_ofWrite, SerialRowStore.writes, List.map_append]
          rfl
        · cases ok
    · cases goes
  all_goals cases goes

end Kernel.MemberEntry
