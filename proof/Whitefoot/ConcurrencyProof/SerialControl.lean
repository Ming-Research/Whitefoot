import Whitefoot.ConcurrencyProof.SerialShared
import Whitefoot.ConcurrencyProof.ReplayEffects
import Whitefoot.ConcurrencyProof.StepActs

/-!
# The kind of a control, read from its result

Two runs of a member that leave the same record and the same counts took
controls of one kind (`kind_read`): an overlap site raises the count of sites,
a call or a tail transfer the count of activations, a start the count of
starts, a return leaves fewer frames, and a join leaves the strand joining.
-/

namespace Kernel.SerialControl

variable {P : Type}

open Strands (setL strandAt)
open ReplayEffects

/-- Whether a strand in this mode is at a join. -/
def joins : Mode P → Bool
  | .joining _ _ _ => true
  | _ => false

/-- The kind of a control applied at `m` for a strand with `was` frames of
origin `o`, read from the machine `m'` and the record `y` it left. -/
def kindOf (m m' : Machine P) (o : StrandId) (was : Nat) (y : Strand P) : SerialKind :=
  if (m'.counts o).sites ≠ (m.counts o).sites then .launch
  else if (m'.counts o).acts ≠ (m.counts o).acts ∨ y.frames.length < was then .calls
  else if (m'.counts o).started ≠ (m.counts o).started ∨ joins y.mode = true then .others
  else .rows

section
variable {m m' : Machine P} {o : StrandId} {was : Nat} {y : Strand P}

theorem kind_launch (sites : (m'.counts o).sites ≠ (m.counts o).sites) : kindOf m m' o was y = .launch := by
  unfold kindOf
  rw [ite_eq_left sites]

theorem kind_calls (sites : (m'.counts o).sites = (m.counts o).sites)
    (h : (m'.counts o).acts ≠ (m.counts o).acts ∨ y.frames.length < was) : kindOf m m' o was y = .calls := by
  unfold kindOf
  rw [ite_eq_right (fun ne => ne sites), ite_eq_left h]

theorem kind_others (sites : (m'.counts o).sites = (m.counts o).sites)
    (acts : (m'.counts o).acts = (m.counts o).acts) (len : was ≤ y.frames.length)
    (h : (m'.counts o).started ≠ (m.counts o).started ∨ joins y.mode = true) :
    kindOf m m' o was y = .others := by
  unfold kindOf
  rw [ite_eq_right (fun ne => ne sites),
    ite_eq_right (fun h => h.elim (fun ne => ne acts) (fun lt => Nat.not_lt.mpr len lt)), ite_eq_left h]

theorem kind_rows (sites : (m'.counts o).sites = (m.counts o).sites)
    (acts : (m'.counts o).acts = (m.counts o).acts) (started : (m'.counts o).started = (m.counts o).started)
    (len : was ≤ y.frames.length) (mode : joins y.mode = false) : kindOf m m' o was y = .rows := by
  unfold kindOf
  rw [ite_eq_right (fun ne => ne sites),
    ite_eq_right (fun h => h.elim (fun ne => ne acts) (fun lt => Nat.not_lt.mpr len lt)),
    ite_eq_right (fun h => h.elim (fun ne => ne started) (fun yes => by rw [mode] at yes; cases yes))]

/-- What the kind is read from is the same in two pairs of machines. -/
theorem kind_same {a a' : Machine P} (before : (m.counts o) = (a.counts o))
    (after : (m'.counts o) = (a'.counts o)) : kindOf m m' o was y = kindOf a a' o was y := by
  unfold kindOf
  rw [before, after]

end

/-- A member's control, where every overlap site runs in order, is of the kind
its result shows. -/
theorem kind_read {env : Env} {m₁ m₂ : Machine P} {old st y : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Kernel.Effect}
    (order : ∀ o i, env.overlap o i = false) (here : m₁.strand? st.id = some old)
    (member : st.member = true) (named : st.id.isEmpty = false) (run : st.mode = .run)
    (frames : st.frames = f :: fs) (h : applyControl env m₁ st f fs ctl accs eff = .next m₂ e)
    (now : m₂.strand? st.id = some y) :
    ctl.serialKind = kindOf m₁ m₂ f.origin (fs.length + 1) y := by
  have oldAt : strandAt m₁.strands st.id = some old := here
  have oldId : old.id = st.id := (Strands.strandAt_some oldAt).2
  have found : ∀ Z : Strand P, m₂.strands = setL m₁.strands Z → Z.id = st.id → y = Z := by
    intro Z eq id
    have at' : strandAt m₂.strands st.id = some y := now
    rw [eq, Strands.strandAt_setL_self oldAt (oldId.trans id.symm)] at at'
    exact (Option.some.inj at').symm
  have quiet : joins st.mode = false := by rw [run]; rfl
  have effect : ∀ E, controlEffect f (m₁.counts f.origin) ctl = some E →
      y.frames = E.top ++ fs ∧ joins y.mode = false ∧ m₂.counts f.origin = E.counts := by
    intro E shape
    obtain ⟨strands, counts, _⟩ := local_moves order shape h
    have eq := found _ strands rfl
    refine ⟨congrArg Strand.frames eq, ?_, ?_⟩
    · rw [congrArg Strand.mode eq]
      exact quiet
    · rw [counts, ite_eq_left rfl]
  have one : ∀ g : Frame P, y.frames = [g] ++ fs → fs.length + 1 ≤ y.frames.length := by
    intro g eq
    rw [eq]
    exact Nat.le_refl _
  have up : ∀ k : Nat, k + 1 ≠ k := fun k => Nat.succ_ne_self k
  have same : m₂.counts f.origin = m₁.counts f.origin →
      (m₂.counts f.origin).sites = (m₁.counts f.origin).sites ∧
      (m₂.counts f.origin).acts = (m₁.counts f.origin).acts ∧
      (m₂.counts f.origin).started = (m₁.counts f.origin).started :=
    fun eq => ⟨congrArg Counts.sites eq, congrArg Counts.acts eq, congrArg Counts.started eq⟩
  cases ctl
  case goto next =>
    obtain ⟨fr, mo, co⟩ := effect _ rfl
    exact (kind_rows (congrArg Counts.sites co) (congrArg Counts.acts co) (congrArg Counts.started co)
      (one _ fr) mo).symm
  case create kind walk value dest next =>
    obtain ⟨fr, mo, co⟩ := effect _ rfl
    exact (kind_rows (congrArg Counts.sites co) (congrArg Counts.acts co) (congrArg Counts.started co)
      (one _ fr) mo).symm
  case share x dest next =>
    obtain ⟨fr, mo, co⟩ := effect _ rfl
    exact (kind_rows (congrArg Counts.sites co) (congrArg Counts.acts co) (congrArg Counts.started co)
      (one _ fr) mo).symm
  case scopeExit ends rel next =>
    obtain ⟨fr, mo, co⟩ := effect _ rfl
    exact (kind_rows (congrArg Counts.sites co) (congrArg Counts.acts co) (congrArg Counts.started co)
      (one _ fr) mo).symm
  case input dest next =>
    obtain ⟨fr, mo, co⟩ := effect _ rfl
    exact (kind_rows (congrArg Counts.sites co) (congrArg Counts.acts co) (congrArg Counts.started co)
      (one _ fr) mo).symm
  case host fn args waits dest writes next =>
    cases waits
    · obtain ⟨fr, mo, co⟩ := effect _ rfl
      exact (kind_rows (congrArg Counts.sites co) (congrArg Counts.acts co) (congrArg Counts.started co)
        (one _ fr) mo).symm
    · simp [applyControl, member] at h
  case endExecution fn args status => simp [applyControl, member] at h
  case call entry args dests resume =>
    obtain ⟨_, _, co⟩ := effect _ rfl
    exact (kind_calls (congrArg Counts.sites co)
      (.inl fun eq => up _ ((congrArg Counts.acts co).symm.trans eq))).symm
  case tail entry args rel =>
    obtain ⟨_, _, co⟩ := effect _ rfl
    exact (kind_calls (congrArg Counts.sites co)
      (.inl fun eq => up _ ((congrArg Counts.acts co).symm.trans eq))).symm
  case overlap members cells next =>
    obtain ⟨_, _, co⟩ := effect _ rfl
    exact (kind_launch fun eq => up _ ((congrArg Counts.sites co).symm.trans eq)).symm
  case ret results =>
    cases fs with
    | nil =>
      obtain ⟨⟨res, strands⟩, counts, _⟩ := ReplayEffects.ret_last h member named
      have fr : y.frames = [] := congrArg Strand.frames (found _ strands rfl)
      exact (kind_calls (same (counts _)).1 (.inr (by rw [fr]; exact Nat.succ_pos _))).symm
    | cons g gs =>
      obtain ⟨_, strands, counts, _⟩ := ReplayEffects.ret_cons h rfl
      have fr : y.frames = g :: gs := congrArg Strand.frames (found _ strands rfl)
      exact (kind_calls (same (counts _)).1 (.inr (by rw [fr]; exact Nat.lt_succ_self _))).symm
  case start entry args dest next walk =>
    obtain ⟨S, strands, _⟩ := Strands.start_strands h
    have at' : strandAt m₂.strands st.id = some y := now
    rw [strands, Strands.strandAt_setL_self (Strands.strandAt_append_some oldAt) oldId] at at'
    have eq := (Option.some.inj at').symm
    have co : m₂.counts f.origin =
        { m₁.counts f.origin with started := (m₁.counts f.origin).started + 1 } := by
      simp only [applyControl] at h
      cases h
      rw [setStrand_counts, StepWalk.counts_emit, StepWalk.counts_setCounts]
    exact (kind_others (congrArg Counts.sites co) (congrArg Counts.acts co)
      (one _ (congrArg Strand.frames eq))
      (.inl fun eq => up _ ((congrArg Counts.started co).symm.trans eq))).symm
  case join next =>
    have eq := found _ (Strands.join_strands h) rfl
    have co : m₂.counts f.origin = m₁.counts f.origin := by
      simp only [applyControl] at h
      cases h
      rfl
    exact (kind_others (same co).1 (same co).2.1 (one _ (congrArg Strand.frames eq))
      (.inr (by rw [congrArg Strand.mode eq]; rfl))).symm
  case joinOne dest next =>
    obtain ⟨i, _, _, _, _, strands⟩ := Strands.joinOne_strands h
    have eq := found _ strands rfl
    have co : m₂.counts f.origin = m₁.counts f.origin := by
      simp only [applyControl] at h
      split at h
      · cases h
        rfl
      · cases h
    exact (kind_others (same co).1 (same co).2.1 (one _ (congrArg Strand.frames eq))
      (.inr (by rw [congrArg Strand.mode eq]; rfl))).symm
  case close handle dest next =>
    obtain ⟨m', pend, closed, strands⟩ := ReplaySteps.close_strands h
    have eq := found _ strands rfl
    have co : m₂.counts f.origin = m₁.counts f.origin := by
      simp only [applyControl] at h
      split at h
      · rename_i closed
        cases h
        exact (StepActs.even_close closed).counts _
      · cases h
    exact (kind_rows (same co).1 (same co).2.1 (same co).2.2 (one _ (congrArg Strand.frames eq))
      (by rw [congrArg Strand.mode eq]; exact quiet)).symm
  case atomicBegin x header next =>
    obtain ⟨_, strands⟩ := Strands.ctlAtomicBegin_strands h
    have eq := found _ strands rfl
    have co : m₂.counts f.origin = m₁.counts f.origin := by
      simp only [applyControl] at h
      split at h
      · cases h
      · split at h
        · rename_i begun
          cases h
          exact (StepActs.even_begin begun).counts _
        · cases h
    exact (kind_rows (same co).1 (same co).2.1 (same co).2.2
      (one _ ((congrArg Strand.frames eq).trans frames)) (by rw [congrArg Strand.mode eq]; rfl)).symm
  case atomicEnd next =>
    obtain ⟨m', pend, done, strands⟩ := ReplaySteps.atomicEnd_pend h
    have eq := found _ strands rfl
    have co : m₂.counts f.origin = m₁.counts f.origin := by
      simp only [applyControl] at h
      split at h
      · rename_i done
        cases h
        exact (StepActs.even_complete done).counts _
      · cases h
    exact (kind_rows (same co).1 (same co).2.1 (same co).2.2 (one _ (congrArg Strand.frames eq))
      (by rw [congrArg Strand.mode eq]; exact quiet)).symm

end Kernel.SerialControl
