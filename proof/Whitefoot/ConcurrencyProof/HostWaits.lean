module

public import Whitefoot.ConcurrencyProof.CleanupReached
public import Whitefoot.ConcurrencyProof.StepQueue

/-!
# A strand at a host call owes nothing

A row runs only where its strand owes no step, and none that begins a host
call queues one. So a strand whose mode is a host call has an empty queue in
every machine an execution reaches (`waits_reaches`).
-/

@[expose] public section


namespace Kernel
namespace HostWaits

open CleanupReached

variable {C P : Type} {a m n : Machine P} {s : StrandId}

/-- Whether a strand's mode is a host call. -/
def Hosting : Mode P → Prop
  | .host .. => True
  | _ => False

/-- Every strand at a host call owes nothing. -/
def Waits (m : Machine P) : Prop := ∀ t ∈ m.strands, Hosting t.mode → t.pending = []

/-- Strand `s` owes nothing if it is at a host call. -/
def One (s : StrandId) (m : Machine P) : Prop := ∀ t ∈ m.strands, t.id = s → Hosting t.mode → t.pending = []

theorem one_set (m : Machine P) {X : Strand P} (id : X.id = s) (h : Hosting X.mode → X.pending = []) :
    One s (m.setStrand X) := by
  intro t ht e
  rcases mem_set ht with rfl | ⟨_, ne⟩
  · exact h
  · exact absurd (e.trans id.symm) ne

theorem One.same (h : One s m) (strands : n.strands = m.strands) : One s n := by
  intro t ht
  rw [strands] at ht
  exact h t ht

theorem controls_one {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff es : List Effect} (base : One st.id m) (calm : ¬ Hosting st.mode)
    (empty : st.pending = []) (ok : applyControl env m st f fs ctl accs eff = .next n es) : One st.id n := by
  cases ctl <;> simp only [applyControl] at ok <;> repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact one_set _ rfl fun _ => empty)
    | (cases ok; exact one_set _ rfl fun host => (calm host).elim)
    | (cases ok; exact one_set _ (StepWalk.goto_id _ _) fun _ => (StepWalk.goto_pending _ _).trans empty)
    | (cases ok; exact base.same (Machine.emit_strands _ _ _))

theorem strandStep_one [Code C P] {c : C} {env : Env} {x : Strand P} {es : List Effect}
    (nd : (a.strands.map (·.id)).Nodup) (waits : Waits a) (here : a.strand? s = some x)
    (ok : stepStrand c env a s = .next n es) : One s n := by
  obtain ⟨going, ⟨x', here', live⟩, room⟩ := stepStrand_next_shape ok
  obtain rfl := Option.some.inj (here.symm.trans here')
  have id : x.id = s := StepWalk.found_id here
  subst id
  have mem : x ∈ a.strands := List.mem_of_find?_eq_some here
  have base : One x.id a := by
    intro t ht e
    have same : t = x := Option.some.inj ((strand?_of_nodup nd ht).symm.trans (by rw [e]; exact here))
    subst same
    exact waits t ht
  unfold stepStrand at ok
  simp only [going, here, room, live, Bool.false_eq_true, ↓reduceIte] at ok
  split at ok
  · next p rest owes =>
    have calm : ¬ Hosting x.mode := by
      intro host
      have none_ : x.pending = [] := waits x mem host
      have owes : x.pending = p :: rest := owes
      rw [none_] at owes
      cases owes
    cases p with
    | release q walk =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
        exact one_set _ rfl fun host => (calm host).elim
      · contradiction
    | endOfLife o r =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
        exact one_set _ rfl fun host => (calm host).elim
      · contradiction
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · contradiction
      · cases ok
        exact one_set _ rfl fun host => (calm host).elim
  · next empty =>
    have empty : x.pending = [] := empty
    split at ok
    · rename_i mode
      have mode : x.mode = .run := mode
      have calm : ¬ Hosting x.mode := by
        rw [mode]
        exact fun host => host
      unfold rowStep at ok
      split at ok
      · contradiction
      · split at ok
        · contradiction
        · obtain ⟨_, windows, ok⟩ := Machine.stamped ok
          refine controls_one (st := { x with steps := x.steps + 1, completed := false, windows }) (base.same ?_)
            calm empty ok
          rw [Machine.afterStampedRow_eq, Machine.noteClaims_strands, Machine.emit_strands]
    · split at ok
      · contradiction
      · split at ok
        · split at ok
          · cases ok
            exact one_set _ (StepWalk.goto_id _ _) fun _ => (StepWalk.goto_pending _ _).trans empty
          · contradiction
        · contradiction
    · split at ok
      · contradiction
      · split at ok
        · cases ok
          exact one_set _ (StepWalk.goto_id _ _) fun _ => (StepWalk.goto_pending _ _).trans empty
        · contradiction
    · simp only [atomicStep] at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact one_set _ rfl fun _ => empty)
        | (cases ok; exact one_set _ (StepWalk.goto_id _ _) fun _ => (StepWalk.goto_pending _ _).trans empty)

theorem Waits.strand [Code C P] {c : C} {env : Env} (h : Waits a) (inv : CleanupReached.Inv a)
    (nd : (a.strands.map (·.id)).Nodup) (rec : a.record = true) (step : stepAt c env a (.strand s) = some n) :
    Waits n := by
  have kept : Kept s a n := (keptWalk c env s).step (.refl s a) step
  obtain ⟨u, eff, raw⟩ := stepBy_next step
  obtain ⟨going, ⟨x, here, live⟩, room⟩ := stepStrand_next_shape raw
  have eqn : n = commit u eff := by
    simp only [stepAt, stepBy, raw] at step
    split at step
    · cases step
      rfl
    · cases step
  have mem : x ∈ a.strands := List.mem_of_find?_eq_some here
  have id : x.id = s := StepWalk.found_id here
  have one : One s n := by
    rw [eqn]
    exact (strandStep_one nd h here raw).same rfl
  intro t ht
  cases owes : x.pending with
  | nil =>
    have empty : ∀ t ∈ a.strands, t.id = s → t.pending = [] := fun t ht e => by
      have same : t = x := Option.some.inj ((strand?_of_nodup nd ht).symm.trans (by rw [e]; exact here))
      rw [same]
      exact owes
    rcases kept empty t ht with ⟨old, _⟩ | ⟨e, _⟩ | none_
    · exact h t old
    · exact one t ht e
    · exact fun _ => none_
  | cons p rest =>
    rw [stepStrand_pending going here live room owes] at raw
    obtain ⟨X, idX, _, strands⟩ := owed_step rec (inv.roots x mem) owes rfl raw
    have ht' : t ∈ u.strands := by
      rw [eqn] at ht
      exact ht
    rcases strands t ht' with rfl | ⟨old, _⟩
    · exact one t ht (idX.trans id)
    · exact h t old

theorem Waits.host [Code C P] {c : C} {env : Env} (h : Waits a) (step : stepAt c env a (.host s) = some n) :
    Waits n := by
  obtain ⟨x, md, _, _, _, _, _, _, here, _, strands, _, _, _, _, _, _, mode⟩ := StepQueue.host_shape step
  intro t ht
  rw [strands] at ht
  rcases mem_set ht with rfl | ⟨old, _⟩
  · exact fun _ => h x (List.mem_of_find?_eq_some here) (by rw [mode]; exact True.intro)
  · exact h t old

theorem waits_reaches [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m) : Waits m := by
  refine reaches_invariant Waits ?_ ?_ reach
  · intro t ht
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at ht
    rw [ht]
    exact fun _ => rfl
  · intro m n src reached h step
    cases src with
    | strand s =>
      exact h.strand (inv_reaches reached) (strandIds_nodup reached)
        (FrameStep.inv_reaches reached (FrameStep.inv_start c)).record step
    | host s => exact h.host step
    | terminate =>
      simp only [stepAt] at step
      split at step <;> try contradiction
      unfold terminateStep at step
      split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      exact h

end HostWaits
end Kernel
