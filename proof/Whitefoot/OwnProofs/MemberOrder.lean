import Whitefoot.OwnProofs.MemberMachines
import Whitefoot.ConcurrencyProof.StrandTrace

/-!
# Ordering the activations of one finite execution

An in-order member has its own origin, but the longest strand prefix of
that origin is still the launching strand. Once reserved, an origin
cannot acquire a different owner. Thus ownership at the last machine gives
one assignment of origins to strands for the whole path. Within an origin
activation numbers rise, and descending into a child origin puts every
activation above the numbers its parent has used along this path.
-/

namespace Kernel.InOrder

open Lineage

variable {C P : Type} {m last : Machine P} {s o : StrandId}

private def Longest (m : Machine P) (o s : StrandId) : Prop :=
  Present m s ∧ s <+: o ∧ ∀ t, Present m t → t <+: o → t <+: s

private noncomputable def home (m : Machine P) (o : StrandId) : StrandId := by
  classical
  exact if h : ∃ s, Longest m o s then Classical.choose h else o

private theorem home_eq (h : Longest m o s) : home m o = s := by
  have some_ : ∃ t, Longest m o t := ⟨s, h⟩
  have chosen := Classical.choose_spec some_
  unfold home
  rw [dite_eq_left some_]
  exact Lineage.equal (h.2.2 _ chosen.1 chosen.2.1) (lengthLe (chosen.2.2 _ h.1 h.2.1))

private def capacity (m : Machine P) : Nat :=
  (m.origins.map fun x => x.2.acts).sum + 1

private theorem capacity_ge (m : Machine P) (o : StrandId) : (m.counts o).acts ≤ capacity m := by
  unfold Machine.counts capacity
  cases h : m.origins.find? (·.1 == o) with
  | none =>
    change 1 ≤ _ + 1
    omega
  | some x =>
    have mem := List.mem_of_find?_eq_some h
    obtain ⟨xs, ys, eq⟩ := List.append_of_mem mem
    change x.2.acts ≤ _
    rw [eq, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega

noncomputable def order (last : Machine P) : ActOrder where
  home := home last
  rank a := a.1.length * capacity last + a.2
  first _ := by simp

theorem lawful (last : Machine P) : (order last).Lawful := by
  constructor
  intro o j k lt
  change o.length * capacity last + j < o.length * capacity last + k
  omega

theorem home_present (growth : Growth m last) (here : Present m s) : (order last).home s = s :=
  home_eq ⟨growth.present s here, Lineage.self s, fun _ _ pre => pre⟩

theorem home_owner (growth : Growth m last) (here : Present m s) (owner : Owner m s o) :
    (order last).home o = s :=
  home_eq ⟨growth.present s here, owner.under, (growth.owner owner).longest⟩

/-- In particular, the order chosen at the end works for callees run by
an earlier member, even after that member has returned. -/
theorem home_frame [Code C P] {c : C} {env : Env} {st : Strand P} {f : Frame P}
    (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m last)
    (found : m.strand? s = some st) (mem : f ∈ st.frames) : (order last).home f.origin = s :=
  home_owner (StrandTrace.growth reach path) ⟨st, found⟩ (StrandOrigins.frameOwner reach found mem)

/-- The first activation of a newly installed member is above every
earlier activation of the launching origin or one of its ancestors. -/
theorem rank_child (growth : Growth m last) {a : ActId} (under : a.1 <+: o)
    (used : a.2 < (m.counts a.1).acts) (i : Nat) :
    (order last).rank a < (order last).rank (o ++ [i], 0) := by
  have bound := Nat.lt_of_lt_of_le used (Nat.le_trans (growth.numbers _) (capacity_ge last _))
  have le := Nat.mul_le_mul_right (capacity last) (lengthLe under)
  change a.1.length * capacity last + a.2 < (o ++ [i]).length * capacity last + 0
  rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
  omega

/-- A turn can also return to the launching origin itself. The next
activation there has a strictly greater number than the starter. -/
theorem rank_next (growth : Growth m last) {a : ActId} (under : a.1 <+: o)
    (used : a.2 < (m.counts a.1).acts) :
    (order last).rank a < (order last).rank (o, (m.counts o).acts) := by
  by_cases le : o.length ≤ a.1.length
  · have eq := Lineage.equal under le
    change a.1.length * capacity last + a.2 < o.length * capacity last + (m.counts o).acts
    rw [← eq]
    omega
  · have bound := Nat.lt_of_lt_of_le used (Nat.le_trans (growth.numbers _) (capacity_ge last _))
    have lt := Nat.mul_le_mul_right (capacity last) (Nat.succ_le_of_lt (Nat.lt_of_not_ge le))
    rw [Nat.succ_mul] at lt
    change a.1.length * capacity last + a.2 < o.length * capacity last + (m.counts o).acts
    omega

/-- Every activation of a longer origin is above those of a shorter one. -/
theorem rank_under (growth : Growth m last) {a : ActId} (lt : a.1.length < o.length)
    (used : a.2 < (m.counts a.1).acts) (k : Nat) :
    (order last).rank a < (order last).rank (o, k) := by
  have bound := Nat.lt_of_lt_of_le used (Nat.le_trans (growth.numbers _) (capacity_ge last _))
  have le := Nat.mul_le_mul_right (capacity last) (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at le
  change a.1.length * capacity last + a.2 < o.length * capacity last + k
  omega

/-- The next activation of an origin is above one of an origin as long, where
that one is of the same origin or the first of its own. -/
theorem rank_level {a : ActId} (eq : a.1.length = o.length)
    (same : (a.1 = o ∧ a.2 < (m.counts o).acts) ∨ a.2 = 0) (some_ : 0 < (m.counts o).acts) :
    (order last).rank a < (order last).rank (o, (m.counts o).acts) := by
  change a.1.length * capacity last + a.2 < o.length * capacity last + (m.counts o).acts
  rw [eq]
  rcases same with ⟨_, lt⟩ | zero <;> omega

end Kernel.InOrder
