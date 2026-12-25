import Whitefoot.ConcurrencyProof.MemberObjects

/-!
# Where an owed end of life puts an object's state (#1958)

Of the steps only a close owes an end of life that gives the object's state to
a place, and the closing strand's own writes admit that place. A strand that
owes something takes only the steps it owes, which change nothing it reaches.
So at every reached machine the strand reaches each object whose state such a
place lies in (`receives_reached`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

namespace Kernel
namespace OwedReceivers

open HeldLive MemberObjects
open Strands (setL)

variable {C P : Type} [Code C P] {c : C} {env : Env} {u v n : Machine P} {s : StrandId} {x y st X : Strand P}
  {L : List (Strand P)} {ps : List Pending} {hs : List ObjId} {i o : ObjId} {p : Place} {r : Option Place}

theorem nothing (owes : ps = []) : ChildEvents.NoRecvQ ps := by
  intro _ _ mem
  rw [owes] at mem
  cases mem

/-- Each place an end of life among these gives a state to is one that `hs`
admits a write of. -/
def Admitted (hs : List ObjId) (ps : List Pending) : Prop :=
  ∀ i p, Pending.endOfLife i (some p) ∈ ps → ({ kind := .write, place := p } : Access).admitted hs = true

theorem fromSet (set : n.strands = setL L X) (mem : y ∈ n.strands) : y = X ∨ y ∈ L := by
  rw [set] at mem
  obtain ⟨z, hz, eq⟩ := List.mem_map.mp mem
  split at eq
  · exact .inl eq.symm
  · exact .inr (eq ▸ hz)

/-! ## The operations that owe an end of life -/

theorem handleReceiver (ok : endHandle v s o r = .ok (n, ps)) (mem : Pending.endOfLife i (some p) ∈ ps) :
    r = some p := by
  unfold endHandle at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · dsimp only at ok
      split at ok
      · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨_, rfl⟩ := ok
        have eq := List.mem_singleton.mp mem
        injection eq with _ eq
        split at eq
        · exact eq.symm
        · cases eq
      · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨_, rfl⟩ := ok
        cases mem

theorem closeReceiver {handle dest : Place} (ok : Kernel.close v s hs handle dest = .ok (n, ps)) :
    Admitted hs ps := by
  intro i p mem
  unfold Kernel.close at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i admitted _ _
  cases handleReceiver ok mem
  exact admitted

theorem completeReceiver {os : List ObjId} (ok : completeStatement v s os = .ok (n, ps)) : ChildEvents.NoRecvQ ps := by
  induction os generalizing v n ps with
  | nil =>
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at ok
    exact nothing ok.2.symm
  | cons o os ih =>
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i first
      split at ok
      · cases ok
      · rename_i rest
        cases ok
        intro i p mem
        rcases List.mem_append.mp mem with new | new
        · cases handleReceiver first new
        · exact ih rest i p new

theorem lifeReceiver (ok : Kernel.endOfLife v s o r = .ok (n, ps)) : ChildEvents.NoRecvQ ps := by
  intro i p mem
  simp only [Kernel.endOfLife] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at ok
       obtain ⟨_, rfl⟩ := ok
       simp at mem)

/-! ## The strands after a step -/

/-- An owed step adds no such end of life and leaves what its strand reaches. -/
theorem owedStep {q : Pending} {es : List Effect} (ok : pendingStep v st q = .next n es) (mem : y ∈ n.strands) :
    y ∈ v.strands ∨ y.reach = st.reach ∧
      ∀ i p, Pending.endOfLife i (some p) ∈ y.pending → Pending.endOfLife i (some p) ∈ st.pending := by
  cases q with
  | release place walk =>
    cases rel : Kernel.release walk v st.id place with
    | error why => simp [pendingStep, rel] at ok
    | ok res =>
      obtain ⟨w, more⟩ := res
      simp only [pendingStep, rel] at ok
      cases ok
      rcases StepWalk.setStrand_mem mem with rfl | old
      · refine .inr ⟨rfl, fun i p mem => ?_⟩
        rcases List.mem_append.mp mem with new | old
        · obtain ⟨_, eq⟩ := (JoinWrites.releaseLog (W := fun _ => True) rel trivial).2.2 _ new
          cases eq
        · exact old
      · exact .inl (by rw [← release_strands rel]; exact old)
  | endOfLife o r =>
    cases life : Kernel.endOfLife v st.id o r with
    | error why => simp [pendingStep, life] at ok
    | ok res =>
      obtain ⟨w, more⟩ := res
      simp only [pendingStep, life] at ok
      cases ok
      rcases StepWalk.setStrand_mem mem with rfl | old
      · refine .inr ⟨rfl, fun i p mem => ?_⟩
        rcases List.mem_append.mp mem with new | old
        · exact (lifeReceiver life i p new).elim
        · exact old
      · exact .inl (by rw [← endOfLife_strands life]; exact old)
  | drop act =>
    simp only [pendingStep] at ok
    split at ok
    · cases ok
    · cases ok
      rcases StepWalk.setStrand_mem mem with rfl | old
      · exact .inr ⟨rfl, fun _ _ mem => mem⟩
      · rw [Machine.dropActivation_strands, Machine.emit_strands] at old
        exact .inl old

/-- After the control of a row, only a close's strand owes such an end of
life, at a place its writes admit. -/
theorem controlStep {f : Frame P} {callers : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff es : List Effect} (ok : applyControl env v st f callers ctl accs eff = .next n es)
    (owes : st.pending = []) (mem : y ∈ n.strands) :
    y ∈ v.strands ∨ ChildEvents.NoRecvQ y.pending ∨ y.reach = st.reach ∧ Admitted st.writes y.pending := by
  have idle : ChildEvents.NoRecvQ st.pending := nothing owes
  have set {X : Strand P} (hs : n.strands = setL v.strands X) (none : ChildEvents.NoRecvQ X.pending) :
      y ∈ v.strands ∨ ChildEvents.NoRecvQ y.pending ∨ y.reach = st.reach ∧ Admitted st.writes y.pending := by
    rcases fromSet hs mem with eq | old
    · exact .inr (.inl (by rw [eq]; exact none))
    · exact .inl old
  cases ctl with
  | goto next => exact set (Strands.goto_strands ok) idle
  | call entry args dests resume => exact set (Strands.call_strands ok) idle
  | ret results =>
    rcases Strands.ret_strands ok with same | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩
    · exact .inl (by rw [← same]; exact mem)
    · exact set hs idle
    · exact set hs fun i p mem => by simp at mem
    · exact set hs idle
  | tail entry args rel => exact set (ReplaySteps.tail_strands ok) fun i p mem => by simp [owes] at mem
  | start entry args dest next walk =>
    simp only [applyControl] at ok
    cases ok
    rcases StepWalk.setStrand_mem mem with rfl | old
    · exact .inr (.inl idle)
    · rw [Machine.emit_strands] at old
      change y ∈ v.strands ++ _ at old
      rcases List.mem_append.mp old with old | new
      · exact .inl old
      · cases List.mem_singleton.mp new
        exact .inr (.inl (nothing rfl))
  | join next => exact set (Strands.join_strands ok) idle
  | joinOne dest next =>
    obtain ⟨_, _, _, _, _, hs⟩ := Strands.joinOne_strands ok
    exact set hs idle
  | overlap members cells next =>
    by_cases taken : env.overlap f.origin (v.counts f.origin).sites = true
    · simp only [applyControl] at ok
      split at ok
      · cases ok
        rcases fromSet (Strands.setStrand_strands _ _) mem with eq | old
        · exact .inr (.inl (by rw [eq]; exact idle))
        · rcases launch_born _ _ _ _ _ _ _ _ y old with old | ⟨_, _, _, none, _⟩
          · exact .inl old
          · exact .inr (.inl (nothing none))
      · contradiction
    · exact set (ReplaySteps.inOrder_strands (Bool.eq_false_iff.mpr taken) ok) idle
  | create kind walk value dest next => exact set (Strands.ctlCreate_strands ok) idle
  | share o dest next => exact set (Strands.ctlShare_strands ok) idle
  | close handle dest next =>
    obtain ⟨_, more, closed, hs⟩ := ReplaySteps.close_strands ok
    rcases fromSet hs mem with rfl | old
    · refine .inr (.inr ⟨rfl, fun i p mem => ?_⟩)
      rcases List.mem_append.mp mem with new | old
      · exact closeReceiver closed i p new
      · exact (idle i p old).elim
    · exact .inl old
  | scopeExit ends rel next => exact set (ReplaySteps.scopeExit_exact ok) fun i p mem => by simp [owes] at mem
  | atomicBegin o hd next =>
    obtain ⟨_, hs⟩ := Strands.ctlAtomicBegin_strands ok
    exact set hs idle
  | atomicEnd next =>
    obtain ⟨_, more, done, hs⟩ := ReplaySteps.atomicEnd_pend ok
    refine set hs fun i p mem => ?_
    rcases List.mem_append.mp mem with new | old
    · exact completeReceiver done i p new
    · exact idle i p old
  | host fn args waits dest writes next =>
    cases waits with
    | false => exact set (ReplaySteps.hostNow_strands rfl ok) idle
    | true =>
      obtain ⟨X, hs, none⟩ : ∃ X : Strand P, n.strands = setL v.strands X ∧ ChildEvents.NoRecvQ X.pending := by
        simp only [applyControl] at ok
        repeat' split at ok
        all_goals first
          | (cases ok; done)
          | contradiction
          | (cases ok
             exact Strands.pick (Q := fun X => ChildEvents.NoRecvQ X.pending)
               (by rw [Machine.emit_strands, OwnStep.setCounts_strands]) idle)
      exact set hs none
  | input dest next => exact set (ReplaySteps.input_strands ok) idle
  | endExecution fn args status =>
    have same : n.strands = v.strands := by
      simp only [applyControl] at ok
      split at ok
      · cases ok
      · cases ok
        simp only [OwnStep.setCounts_strands, Machine.emit_strands]
    exact .inl (by rw [← same]; exact mem)

/-- A begun statement's step owes nothing. -/
theorem atomicStrands {es : List Effect} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (going : u.ended = none) (look : u.strand? s = some x) (active : x.completed = false)
    (room : u.exhausted env = false) (owes : x.pending = []) (mode : x.mode = .atomic o hd seen next)
    (raw : stepStrand c env u s = .next n es) :
    ∃ X : Strand P, n.strands = setL u.strands X ∧ ChildEvents.NoRecvQ X.pending := by
  have idle : ChildEvents.NoRecvQ x.pending := nothing owes
  simp only [stepStrand, going, look, active, room, owes, mode, Bool.false_eq_true, ↓reduceIte] at raw
  simp only [atomicStep] at raw
  split at raw
  · split at raw
    · cases raw
      exact Strands.pick (Q := fun X => ChildEvents.NoRecvQ X.pending) (Machine.emit_strands _ _ _)
        (by first | exact nothing rfl | exact idle)
    · cases raw
  · split at raw
    · cases raw
    · split at raw
      · cases raw
      · cases raw
        exact Strands.pick (Q := fun X => ChildEvents.NoRecvQ X.pending) (Machine.emit_strands _ _ _)
          (nothing (by rw [StepWalk.goto_pending] <;> first | rfl | exact owes))
      · split at raw
        · cases raw
          exact Strands.pick (Q := fun X => ChildEvents.NoRecvQ X.pending) rfl
            (by first | exact nothing rfl | exact idle)
        · cases raw

/-- A strand's step keeps `Receives`. -/
theorem ownStep (good : Receives u) (step : stepBy c env u s = some n) : Receives n := by
  obtain ⟨w, es, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw]
  suffices after : Receives w from fun y mem => after y mem
  obtain ⟨going, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  have here := good x (List.mem_of_find?_eq_some look)
  have set {X : Strand P} (hs : w.strands = setL u.strands X) (none : ChildEvents.NoRecvQ X.pending) : Receives w := by
    intro y mem i p owes
    rcases fromSet hs mem with rfl | old
    · exact (none i p owes).elim
    · exact good y old i p owes
  cases owes : x.pending with
  | cons q rest =>
    rw [stepStrand_pending going look active room owes] at raw
    intro y mem i p owed
    rcases owedStep raw mem with old | ⟨reach, kept⟩
    · exact good y old i p owed
    · rw [reach]
      exact here i p (by rw [owes]; exact List.mem_cons_of_mem _ (kept i p owed))
  | nil =>
    cases mode : x.mode with
    | joining ids cells next =>
      exact set (ReplaySteps.joining_strands going look active room owes mode raw)
        (nothing (by rw [StepWalk.goto_pending]; exact owes))
    | host k dest writes next produced =>
      exact set (ReplaySteps.resume_strands going look active room owes mode raw)
        (nothing (by rw [StepWalk.goto_pending]; exact owes))
    | atomic o hd seen next =>
      obtain ⟨X, hs, none⟩ := atomicStrands going look active room owes mode raw
      exact set hs none
    | run =>
      rw [stepStrand_row going look active room owes mode] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · split at raw
        · cases raw
        · intro y mem i p owed o root
          rcases controlStep raw owes mem with old | none | ⟨reach, admitted⟩
          · simp only [Machine.noteClaims_strands, Machine.emit_strands] at old
            exact good y old i p owed o root
          · exact (none i p owed).elim
          · rw [reach]
            exact ChildWrites.writeHolding_sub (ObjectPlaces.admittedState (admitted i p owed) root)

/-- The host's step keeps `Receives`. -/
theorem hostStep (good : Receives u) (step : stepAt c env u (.host s) = some n) : Receives n := by
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold produceStep at step
  split at step <;> try contradiction
  rename_i a found
  split at step <;> try contradiction
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok w =>
    change (Except.ok (w.markHost u.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases step
    have same : (w.markHost u.trace.size).strands = u.strands := by
      show w.strands = u.strands
      rw [writePairs_strands hpairs, Machine.emit_strands]
    intro y mem
    rcases StepWalk.setStrand_mem mem with rfl | old
    · exact good a (List.mem_of_find?_eq_some found)
    · exact good y (by rw [← same]; exact old)

/-- At every reached machine each place an owed end of life gives a state to
is one the owing strand reaches. -/
theorem receives_reached (reach : Reaches c env (Machine.start c) u) : Receives u := by
  refine reaches_invariant (fun m : Machine P => Receives m) ?_ (fun a b src _ good step => ?_) reach
  · intro t mem i p owes
    cases List.mem_singleton.mp mem
    cases owes
  · cases src with
    | strand s => exact ownStep good step
    | host s => exact hostStep good step
    | terminate =>
      intro y mem
      exact good y (by rw [← terminateStrands step]; exact mem)

end OwedReceivers
end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

abbrev Kernel.OwedReceivers.Unreceived := @Kernel.ChildEvents.NoRecvQ
