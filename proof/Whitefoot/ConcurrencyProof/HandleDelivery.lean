module

public import Whitefoot.ConcurrencyProof.HandleRows
public import Whitefoot.ConcurrencyProof.ChildQueue
public import Whitefoot.OwnProofs.HostCalls

/-! # A delayed delivery uses the inputs of the original call -/

@[expose] public section


namespace Kernel.HandleRows

variable {C P : Type} [Code C P] {c : C} {env : Env} {last m n : Machine P} {s : StrandId}

/-- Only an unproduced call can take a production step. -/
def Waiting (env : Env) (x : Strand P) : Prop :=
  ∀ k d ws next, x.mode = .host k d ws next none →
    (env.inputs.hostOutcome x.origin k).handleList = [] ∧
      ∀ w ∈ ws.zip (env.inputs.hostWrites x.origin k), w.2.handleList = []

private theorem own (facts : ActualRowHandleFacts c env last) (reach : Reaches c env (Machine.start c) m)
    (step : stepBy c env m s = some n) (rest : Reaches c env n last)
    {x X : Strand P} (hs : m.strand? s = some x) (hX : n.strand? s = some X)
    (old : Waiting env x) : Waiting env X := by
  intro k d ws next mode
  obtain ⟨v, es, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw] at hX
  replace hX : v.strand? s = some X := hX
  obtain ⟨hend, ⟨y, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = y := Option.some.inj (hs.symm.trans look)
  have hid : x.id = s := ReplaySteps.foundId look
  have pick : ∀ {L : List (Strand P)} {Y : Strand P}, v.strands = Strands.setL L Y → Y.id = s → X = Y := by
    intro L Y eq id
    apply ChildEvents.strand?_setStrand (m := { v with strands := L }) id
    show Strands.strandAt (Strands.setL L Y) s = some X
    rw [← eq]
    exact hX
  cases hp : x.pending with
  | cons p ps =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩
    all_goals
      obtain rfl := pick eq hid
      exact old k d ws next mode
  | nil =>
    cases hm : x.mode with
    | joining =>
      rw [pick (ReplaySteps.joining_strands hend look active room hp hm raw)
        ((StepWalk.goto_id _ _).trans hid), HeldLive.goto_mode] at mode
      cases mode
    | host =>
      rw [pick (ReplaySteps.resume_strands hend look active room hp hm raw)
        ((StepWalk.goto_id _ _).trans hid), HeldLive.goto_mode] at mode
      cases mode
    | atomic =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      simp only [atomicStep] at raw
      repeat' split at raw
      all_goals first
        | contradiction
        | (cases raw; rw [ChildEvents.strand?_setStrand (by exact hid) hX] at mode; cases mode)
        | (cases raw; rw [ChildEvents.strand?_setStrand (by exact (StepWalk.goto_id _ _).trans hid) hX,
            HeldLive.goto_mode] at mode; cases mode)
    | run =>
      have idle : x.mode ≠ .host k d ws next none := by rw [hm]; simp
      have put : ∀ {M : Machine P} {Y : Strand P}, (M.setStrand Y).strand? s = some X → Y.id = s →
          Y.mode ≠ .host k d ws next none → False := fun found id ne =>
        ne ((ChildEvents.strand?_setStrand id found) ▸ mode)
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      rename_i f fs frames
      split at raw
      · cases raw
      rename_i store evs ctl row
      have taken : StepTaken c env last m x.id := ⟨reach, n, by rw [hid]; exact step, rest⟩
      have bare := (facts m x f fs store evs ctl taken (List.mem_of_find?_eq_some look) hm hp frames row).2
      obtain ⟨M, accs, eff, pendingWindows, strands, counts, raw⟩ : ∃ (M : Machine P) (accs : List Access) (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)),
          M.strands = m.strands ∧ (∀ o, M.counts o = m.counts o) ∧
          applyControl env M { x with steps := x.steps + 1, windows := pendingWindows } f fs ctl accs eff = .next v es :=
        ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
          fun _ => by (rw [Strands.noteClaims_counts, StepWalk.counts_emit]) <;> rfl, raw⟩
      have stay : ∀ {L : List (Strand P)}, L = M.strands → Strands.strandAt L s = some X → False := by
        intro L eq found
        rw [eq, strands] at found
        obtain rfl : x = X := Option.some.inj (look.symm.trans found)
        exact idle mode
      cases ctl with
      | host name args waits dest writes pt =>
        cases waits with
        | false =>
          obtain rfl := pick (ReplaySteps.hostNow_strands rfl raw) hid
          exact absurd mode idle
        | true =>
          simp only [applyControl, ↓reduceIte] at raw
          split at raw
          · cases raw
          · cases raw
            obtain rfl := ChildEvents.strand?_setStrand (by exact hid) hX
            change Mode.host (M.counts f.origin).hostCalls dest writes pt none = .host k d ws next none at mode
            rw [counts] at mode
            cases mode
            exact host_values bare
      | _ =>
        exfalso
        simp only [applyControl] at raw
        repeat' split at raw
        all_goals first
          | contradiction
          | (cases raw; exact put hX hid idle)
          | (cases raw; exact put hX hid fun e => by cases e)
          | (cases raw; exact stay (by rw [Machine.emit_strands]) hX)
          | (cases raw; exact stay (by rw [Strands.setCounts_strands, Machine.emit_strands]) hX)

theorem waiting (facts : ActualRowHandleFacts c env last) (reach : Reaches c env (Machine.start c) m)
    (rest : Reaches c env m last) : ∀ x ∈ m.strands, Waiting env x := by
  refine SerialJoins.along (last := last) (I := fun a => ∀ x ∈ a.strands, Waiting env x)
    ?_ reach (.refl _) ?_ rest
  · intro a b src before step after ih y hy
    rcases HeldLive.stepRecords step with ⟨x, X, here, _, now, _, all⟩ | same
    · rcases all y hy with was | rfl | born
      · exact ih y was
      · cases src with
        | strand => exact own facts before step after here now (ih x (List.mem_of_find?_eq_some here))
        | host =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, strands⟩ := HostCalls.produced_strands step
          rw [strands] at hy
          rcases HostCalls.mem_setL hy with rfl | ⟨was, _⟩
          · intro i p ps n eq
            cases eq
          · exact ih _ was
        | terminate => exact ih _ (HeldLive.terminateStrands step ▸ hy)
      · intro k d ws n eq
        rw [born.mode] at eq
        cases eq
    · exact ih y (same ▸ hy)
  · intro x hx k d ws next eq
    rw [List.mem_singleton.mp hx] at eq
    cases eq

theorem handlesNotMade (facts : ActualRowHandleFacts c env last) (safe : RowCellsSafe c env last) :
    HandlesNotMade c env last where
  rows := by
    intro m st f fs u evs ctl taken mem run idle frames row
    obtain ⟨perm, bare⟩ := facts m st f fs u evs ctl taken mem run idle frames row
    exact ⟨Control.count_le_of_perm perm, immediate bare, safe m st f fs u evs ctl taken mem run idle frames row⟩
  produced := by
    intro m n st k d ws next reach step rest look mode
    exact waiting facts reach (.step _ _ _ _ step rest) st (List.mem_of_find?_eq_some look) k d ws next mode
  joined := by
    intro m st ids cells next taken mem mode
    obtain ⟨reach, n, step, rest⟩ := taken
    exact joining safe reach (.step _ _ _ (.strand st.id) step rest) st.id st
      (strand?_of_nodup (strandIds_nodup reach) mem) ids cells next mode

end Kernel.HandleRows
