module

public import Whitefoot.DescribeProof.CallPath

/-! # The bottom activation of a started strand

A child can return only if its stack stayed nonempty since birth. Record
each change of the bottom activation at its position in the execution.
Nested calls and their replacements preserve the bottom activation.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open FrameReach

variable {C P : Type} [Code C P] {c : C} {env : Env}
  {first launch m n : Machine P} {s : StrandId}
  {earlier later : List (Machine P)} {a b : ActId}

private theorem deep_before (ex : Execution c env (n :: later))
    (last : Deep n s 0) (sub : (m :: earlier) <:+ (n :: later)) : Deep m s 0 := by
  induction later generalizing n with
  | nil =>
    rcases List.suffix_cons_iff.mp sub with eq | short
    · cases eq
      exact last
    exact absurd (List.suffix_nil.mp short) (List.cons_ne_nil _ _)
  | cons u prior ih =>
    rcases List.suffix_cons_iff.mp sub with eq | short
    · cases eq
      exact last
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    refine ih older ?_ short
    intro x look
    rcases FrameReach.record (newest_reached older) step look with same | ⟨y, _, _, _, found, moved⟩
    · exact last x same
    have live : FrameReach.keys y ≠ [] := by
      have len := last y found
      intro eq
      rw [List.map_eq_nil_iff.mp eq] at len
      exact Nat.lt_irrefl _ len
    apply Nat.pos_of_ne_zero
    intro zero
    have empty : FrameReach.keys x = [] := by simp [FrameReach.keys, List.eq_nil_of_length_eq_zero zero]
    cases moved.turn with
    | same hk | drop hk | joined _ hk => exact live (hk.trans empty)
    | push _ _ hk | pop _ _ hk | discard _ _ hk | tail _ _ hk | link _ _ hk =>
      cases empty.symm.trans hk

theorem child_interval (ex : Execution c env (n :: later))
    (born : (first :: launch :: earlier) <:+ (n :: later))
    {under : Strand P} {h : Frame P} (found : n.strand? s = some under)
    (alone : under.frames = [h]) : AboveIn s 0 first launch earlier (n :: later) := by
  refine ⟨born, fun u l sub _ => deep_before ex ?_ sub⟩
  intro y look
  cases found.symm.trans look
  simp [alone]

/-- A change at depth zero installs a fresh activation and owes the old
one's drop. Keep both records even when a later step drops the old one. -/
def ReplacedBottom (m n : Machine P) (s : StrandId) (a b : ActId) : Prop :=
  ∃ x y, m.strand? s = some x ∧ n.strand? s = some y ∧
    FrameReach.keys x = [(a, [])] ∧ FrameReach.keys y = [(b, [])] ∧ b.1 = a.1 ∧
    ¬ FrameStep.Allocated m b ∧ drops y.pending = [a]

def BottomAt (m : Machine P) (s : StrandId) (a : ActId) : Prop :=
  ∃ x ks, m.strand? s = some x ∧ [(a, ks)] <:+ FrameReach.keys x

inductive ChildLine (c : C) (env : Env) (s : StrandId) (birth : List (Machine P))
    (initial : ActId) : List (Machine P) → ActId → Prop
  | born {first prior} : birth = first :: prior → BottomAt first s initial →
      ChildLine c env s birth initial birth initial
  | kept {m n prior a src} : ChildLine c env s birth initial (m :: prior) a →
      stepAt c env m src = some n → BottomAt n s a → ChildLine c env s birth initial (n :: m :: prior) a
  | replaced {m n prior a b src} : ChildLine c env s birth initial (m :: prior) a →
      stepAt c env m src = some n → ReplacedBottom m n s a b →
      ChildLine c env s birth initial (n :: m :: prior) b

private theorem bottom_step {x : Strand P} {ks : List StrandId} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (look : m.strand? s = some x) (bottom : [(a, ks)] <:+ FrameReach.keys x) (deep : Deep n s 0) :
    ∃ y b js, n.strand? s = some y ∧ [(b, js)] <:+ FrameReach.keys y ∧
      (b = a ∨ ReplacedBottom m n s a b) := by
  rcases FrameReach.record reach step look with same | ⟨y, _, _, _, found, moved⟩
  · exact ⟨_, _, _, same, bottom, .inl rfl⟩
  by_cases lt : [(a, ks)].length < (FrameReach.keys x).length
  · exact ⟨_, _, _, found, moved.turn.below bottom lt, .inl rfl⟩
  have top := bottom.eq_of_length (Nat.le_antisymm bottom.length_le (Nat.le_of_not_gt lt))
  have live : FrameReach.keys y ≠ [] := by
    intro eq
    have len := congrArg List.length eq
    simp only [FrameReach.keys, List.length_map, List.length_nil] at len
    exact (Nat.ne_of_gt (deep y found)) len
  cases moved.turn with
  | same hk | drop hk | joined _ hk =>
    exact ⟨_, a, ks, found, by rw [hk]; exact bottom, .inl rfl⟩
  | push _ _ hk hK =>
    exact ⟨_, a, ks, found, by rw [hK, ← hk, ← top]; exact List.suffix_append _ _, .inl rfl⟩
  | discard _ _ _ hK => exact (live hK).elim
  | pop _ _ hk hK =>
    have rest := (List.cons.inj (top.trans hk)).2
    exact (live (hK.trans rest.symm)).elim
  | @link old _ js _ _ _ _ hk hK =>
    obtain ⟨pair, rfl⟩ := List.cons.inj (top.trans hk)
    have id : a = old := congrArg Prod.fst pair
    rw [← id] at hK
    exact ⟨_, a, js, found, by rw [hK]; exact List.suffix_refl _, .inl rfl⟩
  | @tail old b _ _ _ hk hK home fresh due _ =>
    obtain ⟨pair, rfl⟩ := List.cons.inj (top.trans hk)
    have id : a = old := congrArg Prod.fst pair
    subst old
    exact ⟨_, b, [], found, by rw [hK]; exact List.suffix_refl _,
      .inr ⟨_, _, look, found, hk, hK, home, fresh, due⟩⟩

private theorem follow_child (ex : Execution c env (n :: later))
    (path : AboveIn s 0 first launch earlier (n :: later))
    {x : Strand P} {f : Frame P} (look : first.strand? s = some x) (stack : x.frames = [f]) :
    ∃ y b js, n.strand? s = some y ∧ [(b, js)] <:+ FrameReach.keys y ∧
      ChildLine c env s (first :: launch :: earlier) f.act (n :: later) b := by
  induction later generalizing n with
  | nil =>
    have len := path.starts.length_le
    simp only [List.length_cons, List.length_nil] at len
    omega
  | cons u prior ih =>
    rcases List.suffix_cons_iff.mp path.starts with eq | shorter
    · obtain ⟨rfl, rest⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      have start : [(f.act, f.children)] <:+ FrameReach.keys x := by
        rw [FrameReach.keys, stack]
        exact List.suffix_refl _
      exact ⟨x, f.act, f.children, look, start, .born rfl ⟨_, _, look, start⟩⟩
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    have prev : AboveIn s 0 first launch earlier (u :: prior) :=
      ⟨shorter, fun k l sub => path.deep k l (sub.trans (List.suffix_cons _ _))⟩
    obtain ⟨_, _, _, found, bottom, line⟩ := ih older prev
    obtain ⟨y, b, js, now, last, change⟩ := bottom_step (newest_reached older) step found bottom
      (path.deep n _ (List.suffix_refl _) shorter.length_le)
    refine ⟨y, b, js, now, last, ?_⟩
    rcases change with rfl | replaced
    · exact .kept line step ⟨_, _, now, last⟩
    · exact .replaced line step replaced

theorem child_line (ex : Execution c env (n :: later))
    (born : (first :: launch :: earlier) <:+ (n :: later))
    {x under : Strand P} {f h : Frame P} (look : first.strand? s = some x) (stack : x.frames = [f])
    (found : n.strand? s = some under) (alone : under.frames = [h]) :
    ChildLine c env s (first :: launch :: earlier) f.act (n :: later) h.act := by
  obtain ⟨y, b, js, now, last, line⟩ := follow_child ex (child_interval ex born found alone) look stack
  obtain rfl := Option.some.inj (now.symm.trans found)
  rw [FrameReach.keys, alone, List.map_cons, List.map_nil] at last
  have eq : b = h.act := congrArg Prod.fst (List.cons.inj (last.eq_of_length rfl)).1
  rwa [← eq]

theorem ChildLine.origin {birth whole : List (Machine P)}
    (line : ChildLine c env s birth a whole b) : b.1 = a.1 := by
  induction line with
  | born => rfl
  | kept _ _ _ ih => exact ih
  | replaced _ _ moved ih =>
    obtain ⟨_, _, _, _, _, _, home, _⟩ := moved
    exact home.trans ih

/-- Recover the last installation of the returning activation together
with the shorter execution that led to its predecessor. -/
theorem ChildLine.installation {birth whole : List (Machine P)}
    (line : ChildLine c env s birth a whole b) :
    birth <:+ whole ∧ (b = a ∨ ∃ m n prior src i,
      (n :: m :: prior) <:+ whole ∧ birth <:+ (m :: prior) ∧
      ChildLine c env s birth a (m :: prior) i ∧
      stepAt c env m src = some n ∧ ReplacedBottom m n s i b) := by
  induction line with
  | born => exact ⟨List.suffix_refl _, .inl rfl⟩
  | kept _ _ _ ih =>
    refine ⟨ih.1.trans (List.suffix_cons _ _), ?_⟩
    rcases ih.2 with same | ⟨m, n, prior, src, i, sub, rest⟩
    · exact .inl same
    exact .inr ⟨m, n, prior, src, i, sub.trans (List.suffix_cons _ _), rest⟩
  | replaced prev step moved ih =>
    exact ⟨ih.1.trans (List.suffix_cons _ _),
      .inr ⟨_, _, _, _, _, List.suffix_refl _, ih.1, prev, step, moved⟩⟩

/-- Only a replacement at the bottom of this child can change its identity. -/
theorem ChildLine.direct {birth whole : List (Machine P)}
    (line : ChildLine c env s birth a whole b)
    (quiet : ∀ m n prior, (n :: m :: prior) <:+ whole → birth <:+ (m :: prior) →
      ∀ i j, ¬ ReplacedBottom m n s i j) : b = a := by
  rcases line.installation.2 with same | ⟨_, _, _, _, _, sub, before, _, _, moved⟩
  · exact same
  exact (quiet _ _ _ sub before _ _ moved).elim

end Kernel.DescribeProof.CalleeEnds
