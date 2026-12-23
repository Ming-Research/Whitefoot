/-!
# Accesses judged where both are made (PAR-1, PAR-2)

[PAR-1] judges two accesses of two members under what each member
establishes itself on the way to its access, the conditions of its branches
included. This file checks, apart from the machine, that such a judgment
gives no conflict. A member is a deterministic step over a store. `Alone` is
its execution from the store before the first member, `Together` any
interleaving of all the members from that store. The two premises are the
rule's: each member run alone is defined up to its end (`Defined`, its
obligations), and an access some member makes alone is apart from each access
another makes alone where one of them writes (`ApartWhereMade`). A pair one of
whose accesses is behind a branch its member does not take is not asked for.
Then each member takes its own steps in every interleaving
(`alone_of_together`), no two accesses of an interleaving conflict
(`no_conflict`) and no member is stuck (`never_stuck`). The part `L12` states
the same of the machine.
-/

namespace Kernel.SoloMembers

/-- One access of a step. -/
structure Touch (L : Type) where
  loc : L
  write : Bool

/-- A member: whether it has ended, and its next step from its own state and
the store, with the accesses the step makes; `none` where it is not defined. -/
structure Member (L V S : Type) where
  done : S → Bool
  step : S → (L → V) → Option (S × List (Touch L) × (L → V))

variable {I L V S : Type} [DecidableEq I]

def Writes (as : List (Touch L)) (l : L) : Prop := ∃ a ∈ as, a.loc = l ∧ a.write = true

/-- A step changes only what it writes, and depends only on what it accesses. -/
structure Framed (M : Member L V S) : Prop where
  outside : ∀ s h s' as h', M.step s h = some (s', as, h') → ∀ l, ¬ Writes as l → h' l = h l
  reads : ∀ s h g s' as h', M.step s h = some (s', as, h') → (∀ a ∈ as, g a.loc = h a.loc) →
    ∃ g', M.step s g = some (s', as, g') ∧ ∀ a ∈ as, g' a.loc = h' a.loc

/-- A member run alone, with the accesses it has made. -/
inductive Alone (M : Member L V S) (s₀ : S) (h₀ : L → V) : S → (L → V) → List (Touch L) → Prop where
  | start : Alone M s₀ h₀ s₀ h₀ []
  | step {s : S} {h : L → V} {t : List (Touch L)} {s' : S} {as : List (Touch L)} {h' : L → V} :
      Alone M s₀ h₀ s h t → M.done s = false → M.step s h = some (s', as, h') →
      Alone M s₀ h₀ s' h' (t ++ as)

def update {A : Type} (f : I → A) (i : I) (x : A) : I → A := fun j => if j = i then x else f j

/-- All the members, one step of one of them at a time. -/
inductive Together (M : I → Member L V S) (s₀ : I → S) (h₀ : L → V) :
    (I → S) → (L → V) → (I → List (Touch L)) → Prop where
  | start : Together M s₀ h₀ s₀ h₀ (fun _ => [])
  | step {s : I → S} {h : L → V} {t : I → List (Touch L)} (i : I) {s' : S} {as : List (Touch L)}
      {h' : L → V} :
      Together M s₀ h₀ s h t → (M i).done (s i) = false → (M i).step (s i) h = some (s', as, h') →
      Together M s₀ h₀ (update s i s') h' (update t i (t i ++ as))

/-- Each member's obligations, derived with no fact of another member. -/
def Defined (M : I → Member L V S) (s₀ : I → S) (h₀ : L → V) : Prop :=
  ∀ i s h t, Alone (M i) (s₀ i) h₀ s h t → (M i).done s = false → ∃ r, (M i).step s h = some r

/-- Two accesses of two members are apart whenever both are made. -/
def ApartWhereMade (M : I → Member L V S) (s₀ : I → S) (h₀ : L → V) : Prop :=
  ∀ i j, i ≠ j → ∀ s h t s' h' t', Alone (M i) (s₀ i) h₀ s h t → Alone (M j) (s₀ j) h₀ s' h' t' →
    ∀ a ∈ t, ∀ b ∈ t', (a.write || b.write) = true → a.loc ≠ b.loc

variable {M : I → Member L V S} {s₀ : I → S} {h₀ : L → V}

omit [DecidableEq I] in
/-- The next step of a member in an interleaving is its next step alone. -/
theorem nextAlone (framed : ∀ i, Framed (M i)) (defined : Defined M s₀ h₀)
    (apart : ApartWhereMade M s₀ h₀) {s : I → S} {h : L → V} {t : I → List (Touch L)}
    (ih : ∀ i, ∃ g, Alone (M i) (s₀ i) h₀ (s i) g (t i) ∧
      ∀ l, (∀ j, j ≠ i → ¬ Writes (t j) l) → h l = g l)
    (i : I) (running : (M i).done (s i) = false) :
    ∃ g s' as g' h', Alone (M i) (s₀ i) h₀ (s i) g (t i) ∧
      (∀ l, (∀ j, j ≠ i → ¬ Writes (t j) l) → h l = g l) ∧
      (M i).step (s i) g = some (s', as, g') ∧ (M i).step (s i) h = some (s', as, h') ∧
      ∀ a ∈ as, h' a.loc = g' a.loc := by
  obtain ⟨g, alone, agree⟩ := ih i
  obtain ⟨⟨s', as, g'⟩, solo⟩ := defined i _ _ _ alone running
  have further := Alone.step alone running solo
  have same : ∀ a ∈ as, h a.loc = g a.loc := by
    intro a ha
    apply agree
    rintro j hj ⟨b, hb, hl, hw⟩
    obtain ⟨gj, other, _⟩ := ih j
    exact apart i j (Ne.symm hj) _ _ _ _ _ _ further other a (List.mem_append_right _ ha) b hb
      (by simp [hw]) hl.symm
  obtain ⟨h', actual, result⟩ := (framed i).reads _ _ h _ _ _ solo same
  exact ⟨g, s', as, g', h', alone, agree, solo, actual, result⟩

theorem alone_of_together (framed : ∀ i, Framed (M i)) (defined : Defined M s₀ h₀)
    (apart : ApartWhereMade M s₀ h₀) {s : I → S} {h : L → V} {t : I → List (Touch L)}
    (run : Together M s₀ h₀ s h t) :
    ∀ i, ∃ g, Alone (M i) (s₀ i) h₀ (s i) g (t i) ∧
      ∀ l, (∀ j, j ≠ i → ¬ Writes (t j) l) → h l = g l := by
  induction run with
  | start => intro i; exact ⟨h₀, .start, fun _ _ => rfl⟩
  | @step s h t i s' as h' _ running taken ih =>
    obtain ⟨g, s₁, as₁, g', h₁, alone, agree, solo, actual, result⟩ :=
      nextAlone framed defined apart ih i running
    rw [taken] at actual
    simp only [Option.some.injEq, Prod.mk.injEq] at actual
    obtain ⟨rfl, rfl, rfl⟩ := actual
    intro k
    by_cases eq : k = i
    · subst eq
      refine ⟨g', by simpa [update] using Alone.step alone running solo, ?_⟩
      intro l free
      by_cases touched : ∃ a ∈ as, a.loc = l
      · obtain ⟨a, ha, rfl⟩ := touched
        exact result a ha
      · have quiet : ¬ Writes as l := fun ⟨a, ha, hl, _⟩ => touched ⟨a, ha, hl⟩
        rw [(framed k).outside _ _ _ _ _ taken l quiet, (framed k).outside _ _ _ _ _ solo l quiet]
        apply agree
        intro j hj
        simpa [update, hj] using free j hj
    · obtain ⟨gk, other, agreeK⟩ := ih k
      refine ⟨gk, by simpa [update, eq] using other, ?_⟩
      intro l free
      have atI : ¬ Writes (t i ++ as) l := by simpa [update] using free i (Ne.symm eq)
      have quiet : ¬ Writes as l := fun ⟨a, ha, hl, hw⟩ => atI ⟨a, List.mem_append_right _ ha, hl, hw⟩
      rw [(framed i).outside _ _ _ _ _ taken l quiet]
      apply agreeK
      intro j hj
      by_cases ji : j = i
      · subst ji
        exact fun ⟨a, ha, hl, hw⟩ => atI ⟨a, List.mem_append_left _ ha, hl, hw⟩
      · simpa [update, ji] using free j hj

/-- No two accesses of an interleaving conflict. -/
theorem no_conflict (framed : ∀ i, Framed (M i)) (defined : Defined M s₀ h₀)
    (apart : ApartWhereMade M s₀ h₀) {s : I → S} {h : L → V} {t : I → List (Touch L)}
    (run : Together M s₀ h₀ s h t) (i j : I) (ne : i ≠ j) :
    ∀ a ∈ t i, ∀ b ∈ t j, (a.write || b.write) = true → a.loc ≠ b.loc := by
  obtain ⟨_, left, _⟩ := alone_of_together framed defined apart run i
  obtain ⟨_, right, _⟩ := alone_of_together framed defined apart run j
  exact apart i j ne _ _ _ _ _ _ left right

/-- No member is stuck, whatever the others have done. -/
theorem never_stuck (framed : ∀ i, Framed (M i)) (defined : Defined M s₀ h₀)
    (apart : ApartWhereMade M s₀ h₀) {s : I → S} {h : L → V} {t : I → List (Touch L)}
    (run : Together M s₀ h₀ s h t) (i : I) (running : (M i).done (s i) = false) :
    ∃ r, (M i).step (s i) h = some r := by
  obtain ⟨_, s', as, _, h', _, _, _, actual, _⟩ :=
    nextAlone framed defined apart (alone_of_together framed defined apart run) i running
  exact ⟨_, actual⟩

/-! ## The guarded scatter

Iteration `k` writes `out[order k]` only where `order k < n`. The
requirement gives `pos (order k) = k` only there, so the places are apart
where both writes are made and not otherwise. -/

section Scatter

variable (order pos : Nat → Nat) (n : Nat)

def scatter (k : Nat) : Member Nat Nat Bool where
  done s := s
  step _ h := if order k < n then
      some (true, [⟨order k, true⟩], fun l => if l = order k then k else h l)
    else some (true, [], h)

theorem scatter_touches {k : Nat} {h₀ : Nat → Nat} {s : Bool} {h : Nat → Nat} {t : List (Touch Nat)}
    (run : Alone (scatter order n k) false h₀ s h t) :
    ∀ a ∈ t, a.loc = order k ∧ order k < n := by
  induction run with
  | start => intro a ha; cases ha
  | step _ _ taken ih =>
    intro a ha
    rcases List.mem_append.mp ha with old | new
    · exact ih a old
    · by_cases bound : order k < n
      · simp [scatter, bound] at taken
        obtain ⟨_, rfl, _⟩ := taken
        simp only [List.mem_singleton] at new
        subst new
        exact ⟨rfl, bound⟩
      · simp [scatter, bound] at taken
        obtain ⟨_, rfl, _⟩ := taken
        cases new

theorem scatter_apart (inverse : ∀ k, order k < n → pos (order k) = k) (h₀ : Nat → Nat) :
    ApartWhereMade (scatter order n) (fun _ => false) h₀ := by
  intro i j ne _ _ _ _ _ _ left right a ha b hb _ same
  obtain ⟨la, ba⟩ := scatter_touches order n left a ha
  obtain ⟨lb, bb⟩ := scatter_touches order n right b hb
  apply ne
  exact (inverse i ba).symm.trans
    ((congrArg pos (la.symm.trans (same.trans lb))).trans (inverse j bb))

end Scatter

end Kernel.SoloMembers

#print axioms Kernel.SoloMembers.no_conflict
#print axioms Kernel.SoloMembers.never_stuck
#print axioms Kernel.SoloMembers.scatter_apart
