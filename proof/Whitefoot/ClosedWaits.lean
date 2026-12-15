import Whitefoot.Statements

/-!
# Closed waits

A set of strands waits closed at a machine when each of them is in a begun
wait of its own, an atomic statement or a join, and stays in it at every
machine any continuation reaches: no member ever leaves its wait. This is the
local deadlock that `research/investigations/places-and-progress/PROGRESS.md`
calls B, read on L1's machine. Strands outside the set do not count, so one
that keeps running hides no closed set; a strand that reads its guard again
without taking effect stays in its atomic statement (`atomicStep`), so a
recheck is no way out; and a strand left in its wait when the execution ends
never left it, so the end is no way out either. A host call's wait is for the
host, outside the program, and is no member's wait.

- `noClosedWait_iff_leavable`: no reachable machine has a closed set exactly
  when, at every reachable machine, each strand in a wait can leave it;
- `closedWaits_of_final` and `closedWaits_of_stall`: at a machine where no
  strand steps, the strands in a wait form a closed set, so a stall where
  every strand waits is a closed set;
- `noClosedWait_iff_finals`: where every reachable machine reaches one at
  which no strand steps, no closed set is reachable exactly when no such
  final machine holds a strand in a wait. A strand that never stops breaks
  the premise: a closed set can then wait beside it while the execution
  never reaches a final machine.

Nothing here formalizes a sentence of the specification, which promises no
freedom from deadlock in general: it is proof machinery over L1's machine,
which part L14's first case uses for its progress.
-/

namespace Kernel

variable {C P : Type}

/-- Whether a mode is a begun wait of the strand's own: an atomic statement
or a join. -/
def Mode.inWait : Mode P → Bool
  | .atomic .. => true
  | .joining .. => true
  | _ => false

/-- Strand `s` of the machine has not completed and is in a begun atomic
statement or join. -/
def InWait (m : Machine P) (s : StrandId) : Prop :=
  ∃ st : Strand P, m.strand? s = some st ∧ st.completed = false ∧ st.mode.inWait = true

/-- The strands `S`, at least one, wait closed at `m`: at every machine an
execution reaches from `m`, `m` included, each of them is in a begun wait.
No member has to be stopped at `m`; none ever leaves its wait. -/
def ClosedWaits [Code C P] (c : C) (env : Env) (m : Machine P) (S : List StrandId) : Prop :=
  S ≠ [] ∧ ∀ n, Reaches c env m n → ∀ s ∈ S, InWait n s

/-- No machine an execution of the code reaches holds a set of strands that
waits closed (B). No premise of fairness, of a stop or of an end restricts
the machines read. -/
def NoClosedWait [Code C P] (c : C) (env : Env) : Prop :=
  ∀ (m : Machine P) (S : List StrandId), Reaches c env (Machine.start c) m → ¬ ClosedWaits c env m S

/-! ## Where a step waits -/

/-- A step that is no legal wait. -/
def StrandStep.NotWaiting : StrandStep P → Prop
  | .stop (.waits _) => False
  | _ => True

theorem applyControl_notWaiting (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (ctl : Control P) (accs : List Access) (eff : List Effect) :
    (applyControl env m st f callers ctl accs eff).NotWaiting := by
  cases ctl <;> simp only [applyControl] <;> (repeat' split) <;> exact True.intro

theorem pendingStep_notWaiting (m : Machine P) (st : Strand P) (p : Pending) :
    (pendingStep m st p).NotWaiting := by
  cases p <;> simp only [pendingStep] <;> (repeat' split) <;> exact True.intro

theorem rowStep_notWaiting [Code C P] (c : C) (env : Env) (m : Machine P) (st : Strand P) :
    (rowStep c env m st).NotWaiting := by
  unfold rowStep
  split
  · exact True.intro
  · split
    · exact True.intro
    · exact applyControl_notWaiting ..

theorem pendingStep_ne_waits (m : Machine P) (st : Strand P) (p : Pending) (w : Wait) :
    pendingStep m st p ≠ .stop (.waits w) := by
  intro h
  have hn := pendingStep_notWaiting m st p
  rw [h] at hn
  exact hn

theorem rowStep_ne_waits [Code C P] (c : C) (env : Env) (m : Machine P) (st : Strand P)
    (w : Wait) : rowStep c env m st ≠ .stop (.waits w) := by
  intro h
  have hn := rowStep_notWaiting c env m st
  rw [h] at hn
  exact hn

/-- A strand whose step waits legally is in a begun wait of its own: the
only steps that wait are an atomic statement's (`atomicStep`) and a join's. -/
theorem inWait_of_waits [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId}
    {w : Wait} (h : stepStrand c env m s = .stop (.waits w)) : InWait m s := by
  cases hend : m.ended with
  | some v => simp [stepStrand, hend] at h
  | none =>
    cases hs : m.strand? s with
    | none => simp [stepStrand, hend, hs] at h
    | some st =>
      cases hc : st.completed with
      | true => simp [stepStrand, hend, hs, hc] at h
      | false =>
        cases hx : m.exhausted env with
        | true => simp [stepStrand, hend, hs, hc, hx] at h
        | false =>
          unfold InWait
          refine ⟨st, hs, hc, ?_⟩
          cases hmode : st.mode with
          | atomic o hd seen next => rfl
          | joining ids cells next => rfl
          | run =>
            exfalso
            cases hp : st.pending with
            | cons p rest =>
              simp [stepStrand, hend, hs, hc, hx, hp] at h
              exact pendingStep_ne_waits _ _ _ _ h
            | nil =>
              simp [stepStrand, hend, hs, hc, hx, hp, hmode] at h
              exact rowStep_ne_waits _ _ _ _ _ h
          | host dest next =>
            exfalso
            cases hp : st.pending with
            | cons p rest =>
              simp [stepStrand, hend, hs, hc, hx, hp] at h
              exact pendingStep_ne_waits _ _ _ _ h
            | nil =>
              simp [stepStrand, hend, hs, hc, hx, hp, hmode] at h
              split at h <;> cases h

/-! ## Closed sets -/

theorem Reaches.trans [Code C P] {c : C} {env : Env} {m₁ m₂ m₃ : Machine P}
    (r : Reaches c env m₁ m₂) : Reaches c env m₂ m₃ → Reaches c env m₁ m₃ := by
  induction r with
  | refl m => exact id
  | step m m' m'' s h _ ih => exact fun r' => Reaches.step m m' m₃ s h (ih r')

/-- From a machine at which no strand steps an execution reaches only it. -/
theorem reaches_final_eq [Code C P] {c : C} {env : Env} {m n : Machine P}
    (hF : Final c env m) (r : Reaches c env m n) : n = m := by
  cases r with
  | refl => rfl
  | step _ m' _ s h _ =>
    rw [hF s] at h
    cases h

/-- No exclusion of a closed set is needed beyond its members' leaving: no
reachable machine holds a closed set exactly when each strand in a wait at a
reachable machine is out of it at some machine reached from there. -/
theorem noClosedWait_iff_leavable [Code C P] (c : C) (env : Env) :
    NoClosedWait c env ↔
      ∀ (m : Machine P) (s : StrandId), Reaches c env (Machine.start c) m → InWait m s →
        ∃ n, Reaches c env m n ∧ ¬ InWait n s := by
  constructor
  · intro h m s hm _
    apply Classical.byContradiction
    intro hno
    apply h m [s] hm
    unfold ClosedWaits
    refine ⟨by simp, fun n hn s' hs' => ?_⟩
    rw [List.mem_singleton.mp hs']
    exact Classical.byContradiction fun hw => hno ⟨n, hn, hw⟩
  · intro h m S hm hcw
    obtain ⟨hS, hall⟩ := hcw
    cases S with
    | nil => exact hS rfl
    | cons s rest =>
      obtain ⟨n, hn, hnw⟩ := h m s hm (hall m (Reaches.refl m) s (by simp))
      exact hnw (hall n hn s (by simp))

/-- At a machine where no strand steps, any strands in a wait, at least one,
wait closed: no continuation leaves that machine. -/
theorem closedWaits_of_final [Code C P] {c : C} {env : Env} {m : Machine P}
    {S : List StrandId} (hF : Final c env m) (hS : S ≠ []) (hW : ∀ s ∈ S, InWait m s) :
    ClosedWaits c env m S := by
  unfold ClosedWaits
  refine ⟨hS, fun n r s hs => ?_⟩
  rw [reaches_final_eq hF r]
  exact hW s hs

/-- A stall, a machine where no strand steps and the strands `S` each wait
legally, is a closed set: the stall of every strand that has not completed
is its special case. -/
theorem closedWaits_of_stall [Code C P] {c : C} {env : Env} {m : Machine P}
    {S : List StrandId} (hF : Final c env m) (hS : S ≠ [])
    (hW : ∀ s ∈ S, ∃ w, stepStrand c env m s = .stop (.waits w)) : ClosedWaits c env m S :=
  closedWaits_of_final hF hS fun s hs => by
    obtain ⟨w, h⟩ := hW s hs
    exact inWait_of_waits h

/-- Where every reachable machine reaches a machine at which no strand
steps, no closed set is reachable exactly when no such final machine holds a
strand in a wait. Without the premise the two differ: a closed set can wait
beside a strand that runs forever, and the execution reaches no final
machine. -/
theorem noClosedWait_iff_finals [Code C P] (c : C) (env : Env)
    (hEnd : ∀ m : Machine P, Reaches c env (Machine.start c) m →
      ∃ n, Reaches c env m n ∧ Final c env n) :
    NoClosedWait c env ↔
      ∀ n : Machine P, Reaches c env (Machine.start c) n → Final c env n → ∀ s, ¬ InWait n s := by
  constructor
  · intro h n hn hF s hw
    apply h n [s] hn
    exact closedWaits_of_final hF (by simp) fun s' hs' => by
      rw [List.mem_singleton.mp hs']
      exact hw
  · intro h m S hm hcw
    obtain ⟨hS, hall⟩ := hcw
    obtain ⟨n, hmn, hF⟩ := hEnd m hm
    cases S with
    | nil => exact hS rfl
    | cons s rest => exact h n (hm.trans hmn) hF s (hall n hmn s (by simp))

end Kernel
