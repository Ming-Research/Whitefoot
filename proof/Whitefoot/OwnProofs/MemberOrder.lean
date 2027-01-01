module

public import Whitefoot.OwnProofs.MemberMachines
public import Whitefoot.ConcurrencyProof.StrandTrace

/-!
# Ordering the activations of one finite execution

An in-order member has its own origin, but the longest strand prefix of
that origin is still the launching strand. Once reserved, an origin
cannot acquire a different owner. Thus ownership at the last machine gives
one assignment of origins to strands for the whole path. Within an origin
activation numbers rise, and descending into a child origin puts every
activation above the numbers its parent has used along this path.
-/

@[expose] public section


namespace Kernel.InOrder

open Lineage

variable {C P : Type} {m last : Machine P} {s o : StrandId}

def Longest (m : Machine P) (o s : StrandId) : Prop :=
  Present m s ∧ s <+: o ∧ ∀ t, Present m t → t <+: o → t <+: s

noncomputable def home (m : Machine P) (o : StrandId) : StrandId := by
  classical
  exact if h : ∃ s, Longest m o s then Classical.choose h else o

private theorem home_eq (h : Longest m o s) : home m o = s := by
  have some_ : ∃ t, Longest m o t := ⟨s, h⟩
  have chosen := Classical.choose_spec some_
  unfold home
  rw [dite_eq_left some_]
  exact Lineage.equal (h.2.2 _ chosen.1 chosen.2.1) (lengthLe (chosen.2.2 _ h.1 h.2.1))

def capacity (m : Machine P) : Nat :=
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

private theorem home_nil (m : Machine P) : home m [] = [] := by
  unfold home
  split
  · rename_i some_
    exact List.prefix_nil.mp (Classical.choose_spec some_).2.1
  · rfl

private theorem member_le {xs : List StrandId} {x : StrandId} (mem : x ∈ xs) : x.length ≤ (xs.map (·.length)).sum := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem mem
  rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- More than the length of each origin a stack of the execution runs in. -/
def depth (m : Machine P) : Nat :=
  ((m.origins.map (·.1)).map (·.length)).sum + ((m.strands.map (·.id)).map (·.length)).sum + 1

def level (m : Machine P) (a : ActId) : Nat := a.1.length * capacity m + a.2

/-- The first activation of an origin that another strand runs is an in-order
member's. No frame of the run runs it, so it is put above every activation that
one does: nothing a frame names is then a binding of it. -/
noncomputable def order (last : Machine P) : ActOrder where
  home := home last
  rank a := if a.2 = 0 ∧ home last a.1 ≠ a.1 then depth last * capacity last + level last a else level last a
  first a := by
    dsimp only
    rw [ite_eq_right fun h : (0 = 0 ∧ home last [] ≠ []) => h.2 (home_nil last)]
    simp [level]

theorem order_home_root (m : Machine P) : (order m).home [] = [] :=
  home_nil m

private theorem rank_eq (a : ActId) : (order last).rank a =
    if a.2 = 0 ∧ home last a.1 ≠ a.1 then depth last * capacity last + level last a else level last a := rfl

private theorem rank_plain {a : ActId} (plain : a.2 = 0 → (order last).home a.1 = a.1) :
    (order last).rank a = level last a := by
  have off : ¬ (a.2 = 0 ∧ home last a.1 ≠ a.1) := fun h => h.2 (plain h.1)
  rw [rank_eq, ite_eq_right off]

private theorem level_le (a : ActId) : level last a ≤ (order last).rank a := by
  rw [rank_eq]
  split <;> omega

theorem lawful (last : Machine P) : (order last).Lawful := by
  constructor
  intro o j k lt why
  rw [rank_plain (a := (o, j)) fun zero => why.resolve_left (by rw [show j = 0 from zero]; exact Nat.lt_irrefl 0)]
  refine Nat.lt_of_lt_of_le ?_ (level_le _)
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

/-- Every activation of a longer origin is above those of a shorter one. -/
theorem rank_under (growth : Growth m last) {a : ActId} (plain : a.2 = 0 → (order last).home a.1 = a.1)
    (lt : a.1.length < o.length) (used : a.2 < (m.counts a.1).acts) (k : Nat) :
    (order last).rank a < (order last).rank (o, k) := by
  have bound := Nat.lt_of_lt_of_le used (Nat.le_trans (growth.numbers _) (capacity_ge last _))
  have le := Nat.mul_le_mul_right (capacity last) (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at le
  rw [rank_plain plain]
  refine Nat.lt_of_lt_of_le ?_ (level_le _)
  change a.1.length * capacity last + a.2 < o.length * capacity last + k
  omega

/-- The next activation of an origin is above one of an origin as long, where
that one is of the same origin or the first of its own. -/
theorem rank_level {a : ActId} (plain : a.2 = 0 → (order last).home a.1 = a.1) (eq : a.1.length = o.length)
    (same : (a.1 = o ∧ a.2 < (m.counts o).acts) ∨ a.2 = 0) (some_ : 0 < (m.counts o).acts) :
    (order last).rank a < (order last).rank (o, (m.counts o).acts) := by
  rw [rank_plain plain]
  refine Nat.lt_of_lt_of_le ?_ (level_le _)
  change a.1.length * capacity last + a.2 < o.length * capacity last + (m.counts o).acts
  rw [eq]
  rcases same with ⟨_, lt⟩ | zero <;> omega

/-- A member's first activation is above each one a frame of the run runs. -/
theorem rank_top (growth : Growth m last) {a b : ActId} (plain : a.2 = 0 → (order last).home a.1 = a.1 ∧ Present m a.1)
    (used : a.2 < (m.counts a.1).acts) (zero : b.2 = 0) (other : (order last).home b.1 ≠ b.1) :
    (order last).rank a < (order last).rank b := by
  have bound := Nat.lt_of_lt_of_le used (Nat.le_trans (growth.numbers _) (capacity_ge last _))
  have short : a.1.length < depth last := by
    unfold depth
    by_cases first : a.2 = 0
    · obtain ⟨y, found⟩ := growth.present _ (plain first).2
      have id : y.id = a.1 := by simpa using List.find?_some found
      have le : y.id.length ≤ ((last.strands.map (·.id)).map (·.length)).sum :=
        member_le (List.mem_map_of_mem (f := (·.id)) (List.mem_of_find?_eq_some found))
      rw [id] at le
      omega
    · have more := Nat.lt_of_lt_of_le used (growth.numbers a.1)
      unfold Machine.counts at more
      cases found : last.origins.find? (·.1 == a.1) with
      | none =>
        rw [found] at more
        change a.2 < 1 at more
        omega
      | some x =>
        have id : x.1 = a.1 := by simpa using List.find?_some found
        have le : x.1.length ≤ ((last.origins.map (·.1)).map (·.length)).sum :=
          member_le (List.mem_map_of_mem (f := (·.1)) (List.mem_of_find?_eq_some found))
        rw [id] at le
        omega
  have le := Nat.mul_le_mul_right (capacity last) (Nat.succ_le_of_lt short)
  rw [Nat.succ_mul] at le
  rw [rank_plain fun first => (plain first).1]
  have both : b.2 = 0 ∧ home last b.1 ≠ b.1 := ⟨zero, other⟩
  rw [rank_eq, ite_eq_left both]
  change a.1.length * capacity last + a.2 < _
  omega

end Kernel.InOrder
