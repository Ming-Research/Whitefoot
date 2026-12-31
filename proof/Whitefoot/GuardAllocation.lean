module

public import Whitefoot.ConcurrencyProof.StepWalk

/-! # Allocation by one origin during a guard attempt

The starting and ending counts are those visible to ordinary rows. Only
allocation may advance in this interval. The checks here concern counters
alone. An unchanged host count does not prove the absence of host events.
-/

@[expose] public section


namespace Kernel

structure GuardAllocation where
  base : Counts
  used : Counts
  advances : base.acts ≤ used.acts ∧ base.started ≤ used.started ∧
    base.creations ≤ used.creations ∧ base.sites ≤ used.sites
  streams : base.inputs = used.inputs ∧ base.hostCalls = used.hostCalls

namespace GuardAllocation

def between? (base used : Counts) : Option GuardAllocation :=
  if h : base.acts ≤ used.acts ∧ base.started ≤ used.started ∧
      base.creations ≤ used.creations ∧ base.sites ≤ used.sites then
    if k : base.inputs = used.inputs ∧ base.hostCalls = used.hostCalls then
      some ⟨base, used, h, k⟩
    else none
  else none

theorem endpoints {b u : Counts} {a : GuardAllocation} (found : between? b u = some a) :
    a.base = b ∧ a.used = u := by
  unfold between? at found
  split at found
  · split at found
    · cases found
      exact ⟨rfl, rfl⟩
    · cases found
  · cases found

/-- Compose adjacent cuts. The middle counts must match in every field. -/
def append (a b : GuardAllocation) (mid : a.used = b.base) : GuardAllocation where
  base := a.base
  used := b.used
  advances := by
    obtain ⟨f, g, h, i⟩ := a.advances
    rw [mid] at f g h i
    obtain ⟨j, k, l, n⟩ := b.advances
    exact ⟨Nat.le_trans f j, Nat.le_trans g k, Nat.le_trans h l, Nat.le_trans i n⟩
  streams := by
    have eq := a.streams
    rw [mid] at eq
    exact ⟨eq.1.trans b.streams.1, eq.2.trans b.streams.2⟩

variable {P : Type} {m n : Machine P} {o : StrandId} {a : GuardAllocation}

def sameCounts (x y : Counts) : Bool :=
  x.acts == y.acts && x.started == y.started && x.creations == y.creations &&
    x.sites == y.sites && x.inputs == y.inputs && x.hostCalls == y.hostCalls

private theorem sameCounts_iff (x y : Counts) : sameCounts x y = true ↔ x = y := by
  cases x
  cases y
  simp [sameCounts, and_assoc, and_left_comm, and_comm]

/-- Install the final allocation ordinals at effect. In particular a
retired helper's ordinal is still counted. No earlier snapshot of the
other origins or of the trace is installed. -/
def publish? (a : GuardAllocation) (m : Machine P) (o : StrandId) : Option (Machine P) :=
  if sameCounts (m.counts o) a.base then some (m.setCounts o a.used) else none

theorem publish_iff : a.publish? m o = some n ↔ m.counts o = a.base ∧ m.setCounts o a.used = n := by
  simp [publish?, sameCounts_iff]

theorem published (h : a.publish? m o = some n) :
    n.counts o = a.used ∧ (∀ y, y ≠ o → n.counts y = m.counts y) ∧
    (n.counts o).inputs = (m.counts o).inputs ∧
    (n.counts o).hostCalls = (m.counts o).hostCalls ∧
    n.hostDone = m.hostDone ∧ n.trace = m.trace ∧ n.objects = m.objects ∧
    n.strands = m.strands ∧ n.store = m.store := by
  obtain ⟨base, rfl⟩ := publish_iff.mp h
  rw [StepWalk.counts_setCounts, base]
  exact ⟨rfl, fun _ ne => StepWalk.counts_setCounts_other _ _ ne,
    a.streams.1.symm, a.streams.2.symm, rfl, rfl, rfl, rfl, rfl⟩

theorem cannot_repeat (h : a.publish? m o = some n) (changed : a.used ≠ a.base) :
    a.publish? n o = none := by
  simp [publish?, sameCounts_iff, (published h).1, changed]

end GuardAllocation
end Kernel
