import Whitefoot.OwnProofs.MemberMachines
import Whitefoot.ConcurrencyProof.StrandSteps

/-!
# Numbering the steps of an in-order execution

A strand's launch takes one step to reach the first node, one to record
the launch, one per member to install its bindings and one to enter the
first origin. A member's empty return retires it and enters the next
origin. Intermediate steps have no corresponding scheduling decision.
Each finite execution path has one numbering for all its strands. Another
path reaching the same machine need not have used the same numbering.
-/

namespace Kernel.InOrder

variable {C P : Type}

namespace Numbering

/-- Extra steps after the first step of a strand at its current count. -/
abbrev Extra := StrandId → Nat → Nat

def boundary (extra : Extra) (s : StrandId) : Nat → Nat
  | 0 => 0
  | i + 1 => boundary extra s i + 1 + extra s i

/-- Count the boundaries reached, testing only the next one. -/
def indexAt (extra : Extra) (s : StrandId) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let i := indexAt extra s k
    if boundary extra s (i + 1) ≤ k + 1 then i + 1 else i

theorem between (extra : Extra) (s : StrandId) (k : Nat) :
    boundary extra s (indexAt extra s k) ≤ k ∧ k < boundary extra s (indexAt extra s k + 1) := by
  induction k with
  | zero => simp [indexAt, boundary]; omega
  | succ k ih =>
    simp only [indexAt]
    split
    · rename_i reached
      refine ⟨reached, ?_⟩
      rw [boundary]
      omega
    · omega

theorem mono (extra : Extra) (s : StrandId) {i j : Nat} (h : i ≤ j) :
    boundary extra s i ≤ boundary extra s j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with lt | rfl
    · have := ih (Nat.le_of_lt_succ lt)
      rw [boundary]
      omega
    · exact Nat.le_refl _

theorem index_of_between (extra : Extra) (s : StrandId) {k i : Nat}
    (lo : boundary extra s i ≤ k) (hi : k < boundary extra s (i + 1)) :
    indexAt extra s k = i := by
  have bounds := between extra s k
  by_cases left : indexAt extra s k < i
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (mono extra s (Nat.succ_le_of_lt left)) lo) bounds.2)
  by_cases right : i < indexAt extra s k
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (mono extra s (Nat.succ_le_of_lt right)) bounds.1) hi)
  omega

def ofExtra (extra : Extra) : Numbering where
  number := boundary extra
  recover := indexAt extra
  start _ := rfl
  back s i := index_of_between extra s (Nat.le_refl _) (by rw [boundary]; omega)

theorem exhaust_between (extra : Extra) (env : Env) (s : StrandId) {i k : Nat}
    (lo : boundary extra s i < k) (hi : k < boundary extra s (i + 1)) :
    (environment (ofExtra extra) env).exhaust s k = true := by
  have idx := index_of_between extra s (Nat.le_of_lt lo) hi
  simp [environment, ofExtra, idx, Nat.ne_of_lt lo]

end Numbering

open Numbering

variable [Code C P] {c : C} {env : Env} {m n : Machine P}

/-- The number of extra steps depends on the actual row, including the
length of the list of members. Pending work and host steps do not run it. -/
def extraSteps [PointReading P] (c : C) (m : Machine P) (st : Strand P) : Nat :=
  match st.pending, st.mode, st.frames with
  | [], .run, f :: _ =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | .ok _ _ (.overlap ms _ _) => ms.length + 2
    | .ok _ _ (.ret []) => if f.act == f.readAct then 0 else 1
    | _ => 0
  | _, _, _ => 0

variable [PointReading P]

/-- The sizes assigned to steps must agree with the row of the stepping
strand. A host production can precede a step at the very same count. -/
def Timed (c : C) (env : Env) (extra : Extra) (m : Machine P) (src : StepSource) (n : Machine P) : Prop :=
  stepAt c env m src = some n ∧
    ∀ s, src = .strand s → ∀ st, m.strand? s = some st → extra s st.steps = extraSteps c m st

private theorem extend {extra : Extra} (reach : Reaches c env (Machine.start c) m)
    (path : StepPath (Timed c env extra) m n) (s : StrandId) (i value : Nat)
    (past : m.ended.isSome = true ∨ ∃ st, m.strand? s = some st ∧ i < st.steps) :
    StepPath (Timed c env (fun t k => if t = s ∧ k = i then value else extra t k)) m n := by
  induction path with
  | refl => exact .refl _
  | step u v w src step _ ih =>
    have now : u.ended = none := by
      have h := step.1
      cases src with
      | strand t =>
        cases eq : u.ended with
        | none => rfl
        | some status => simp [stepAt, stepBy, stepStrand, eq] at h
      | host | terminate =>
        cases eq : u.ended with
        | none => rfl
        | some status => simp [stepAt, Machine.hostMay, eq] at h
    obtain ⟨st, found, earlier⟩ := past.resolve_left (by simp [now])
    obtain ⟨st', found', le⟩ := StrandSteps.stepCount reach step.1 found
    refine .step u v w src ⟨step.1, ?_⟩
      (ih (reach.tail step.1) (.inr ⟨st', found', Nat.lt_of_lt_of_le earlier le⟩))
    intro t source x atX
    have ne : ¬ (t = s ∧ x.steps = i) := by
      rintro ⟨rfl, eq⟩
      have same := Option.some.inj (atX.symm.trans found)
      subst x
      omega
    simp only [ite_eq_right ne]
    exact step.2 t source x atX

/-- Choose the sizes from the end of the path backwards. An earlier step
of the same strand has a strictly smaller count. -/
theorem timedPath (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n) :
    ∃ extra, StepPath (Timed c env extra) m n := by
  induction path with
  | refl => exact ⟨fun _ _ => 0, .refl _⟩
  | step u v w src step _ ih =>
    obtain ⟨extra, tail⟩ := ih (reach.tail step)
    cases src with
    | host t => exact ⟨extra, .step u v w (.host t) ⟨step, by intro s eq; cases eq⟩ tail⟩
    | terminate => exact ⟨extra, .step u v w .terminate ⟨step, by intro s eq; cases eq⟩ tail⟩
    | strand s =>
      cases found : u.strand? s with
      | none =>
        refine ⟨extra, .step u v w (.strand s) ⟨step, ?_⟩ tail⟩
        intro t eq st h
        cases eq
        rw [found] at h
        cases h
      | some st =>
        have past : v.ended.isSome = true ∨ ∃ x, v.strand? s = some x ∧ st.steps < x.steps := by
          rcases StrandSteps.ownCount (s := s) reach step found with done | ⟨x, look, inc⟩
          · exact .inl done
          · exact .inr ⟨x, look, by omega⟩
        have later := extend (reach.tail step) tail s st.steps (extraSteps c u st) past
        refine ⟨_, .step u v w (.strand s) ⟨step, ?_⟩ later⟩
        intro t eq x look
        cases eq
        rw [found] at look
        cases look
        simp

section

variable {Ty : Type} (R : Realized C P Ty) (ord : ActOrder)
  (goes : Machine (Point P) → StepSource → Machine (Point P) → Prop)

omit [Code C P] in
/-- A real stack never starts at an intermediate point. An empty return
is idle but still a real point of the execution. -/
theorem calm_project (clock : Numbering) (u : Machine P) :
    (run R clock ord goes).Calm (project clock R.nodeOf u) := by
  intro st mem f rest top
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  change stack R.nodeOf x.frames = f :: rest at top
  change moving R f.point = false
  cases fs : x.frames with
  | nil => rw [fs] at top; cases top
  | cons g gs =>
    rw [fs] at top
    change push R.nodeOf g (stack R.nodeOf gs) = f :: rest at top
    cases tail : stack R.nodeOf gs with
    | nil => rw [tail] at top; cases top; rfl
    | cons y ys =>
      rw [tail, push] at top
      split at top
      · cases top
        unfold represent
        split <;> rfl
      · cases top
        rfl

/-- Only the strand being advanced can have changed its record since
the boundary. It has no running row, and its count is strictly between
two boundaries, so the machine cannot take a scheduled step here. -/
theorem between_steps (extra : Extra) (u : Machine P) (v : Machine (Point P))
    (path : (run R (ofExtra extra) ord goes).Passes (Machine.start (Program.mk R.code))
      (project (ofExtra extra) R.nodeOf u))
    (live : u.ended = none) (s : StrandId) (st : Strand (Point P)) (f : Frame (Point P))
    (rest : List (Frame (Point P))) (found : v.strand? s = some st) (active : st.completed = false)
    (top : st.frames = f :: rest) (waits : idle R f.point = true)
    (i : Nat) (lo : boundary extra s i < st.steps) (hi : st.steps < boundary extra s (i + 1))
    (others : ∀ t, t ≠ s → v.strand? t = (project (ofExtra extra) R.nodeOf u).strand? t) :
    (run R (ofExtra extra) ord goes).Between v := by
  constructor
  · refine List.any_eq_true.mpr ⟨st, List.mem_of_find?_eq_some found, ?_⟩
    have id : st.id = s := by simpa using List.find?_some found
    change (!st.completed && (environment (ofExtra extra) R.env).exhaust st.id st.steps) = true
    rw [active, id, exhaust_between extra R.env s lo hi] <;> rfl
  · intro t x look g gs frames busy
    by_cases eq : t = s
    · subst t
      have same := Option.some.inj (look.symm.trans found)
      subst x
      have head := (List.cons.inj (frames.symm.trans top)).1
      subst g
      exact False.elim (Bool.false_ne_true (busy.symm.trans waits))
    · exact ⟨_, path, calm_project R ord goes _ _, live, (others t eq).symm.trans look⟩

end

end Kernel.InOrder
