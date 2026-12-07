/-!
# Trial: the core of the determinism proof, apart from the machine

A step function with one step per label, an equivalence that steps respect,
and one local property: from a good state, two steps of different labels can
be taken in either order and give equivalent states. From these, two paths
from one state can each be continued by what the other took and it did not
(`residual`), and two paths that end where no label has a step have taken
each label equally often and end in equivalent states (`finalsAgree`).

`README.md` beside this file says how part L1 would instantiate this: a state
is a machine, a label a strand, and a step a step of that strand that the
inputs allow and that does not end the execution.
-/

namespace Trial

variable {M L : Type}

/-- A sequence of steps, one for each label of the list, in order. -/
inductive Path (step : M → L → Option M) : M → List L → M → Prop where
  | nil (m : M) : Path step m [] m
  | cons (m m' m'' : M) (a : L) (w : List L) :
      step m a = some m' → Path step m' w m'' → Path step m (a :: w) m''

/-- What the argument needs of the steps. -/
structure Commuting (step : M → L → Option M) (eqv : M → M → Prop) (good : M → Prop) : Prop where
  refl : ∀ m, eqv m m
  symm : ∀ m n, eqv m n → eqv n m
  trans : ∀ m n k, eqv m n → eqv n k → eqv m k
  bisim : ∀ m m' n a, eqv m m' → step m a = some n → ∃ n', step m' a = some n' ∧ eqv n n'
  goodStep : ∀ m n a, good m → step m a = some n → good n
  diamond : ∀ m ma mb a b, good m → a ≠ b → step m a = some ma → step m b = some mb →
    ∃ mab mba, step ma b = some mab ∧ step mb a = some mba ∧ eqv mab mba

variable [DecidableEq L]

/-- How often a label occurs in a list. -/
def occ (a : L) : List L → Nat
  | [] => 0
  | b :: l => (if b = a then 1 else 0) + occ a l

theorem occ_append (a : L) (u v : List L) : occ a (u ++ v) = occ a u + occ a v := by
  induction u with
  | nil => simp only [List.nil_append, occ] <;> omega
  | cons b u ih => simp only [List.cons_append, occ, ih] <;> omega

theorem occ_zero {a : L} {w : List L} (h : a ∉ w) : occ a w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hb : b ≠ a := by intro e; exact h (by simp [e])
    have hw : a ∉ w := by intro hm; exact h (by simp [hm])
    have hI : (if b = a then 1 else 0 : Nat) = 0 := by simp [hb]
    have hO := ih hw
    simp only [occ]
    omega

/-- The first occurrence of a label in a list. -/
theorem firstSplit {a : L} : ∀ (w : List L), a ∈ w → ∃ s t, w = s ++ a :: t ∧ a ∉ s
  | [], h => by cases h
  | b :: w, h => by
    by_cases e : b = a
    · exact ⟨[], w, by simp [e], by simp⟩
    · have h' : a ∈ w := by
        rcases List.mem_cons.mp h with h1 | h1
        · exact absurd h1.symm e
        · exact h1
      obtain ⟨s, t, hw, hs⟩ := firstSplit w h'
      refine ⟨b :: s, t, by simp [hw], ?_⟩
      intro hm
      rcases List.mem_cons.mp hm with h1 | h1
      · exact e h1.symm
      · exact hs h1

variable {step : M → L → Option M} {eqv : M → M → Prop} {good : M → Prop}

theorem Path.append {m n : M} {u : List L} (hu : Path step m u n) :
    ∀ {v : List L} {k : M}, Path step n v k → Path step m (u ++ v) k := by
  induction hu with
  | nil m => intro v k hv; exact hv
  | cons m m' m'' a w ha _ ih => intro v k hv; exact Path.cons m m' k a (w ++ v) ha (ih hv)

theorem Path.uncons {m k : M} {a : L} {w : List L} (h : Path step m (a :: w) k) :
    ∃ m', step m a = some m' ∧ Path step m' w k := by
  cases h with
  | cons _ m' _ _ _ ha hp => exact ⟨m', ha, hp⟩

theorem Path.split : ∀ (u : List L) (m k : M) (v : List L),
    Path step m (u ++ v) k → ∃ n, Path step m u n ∧ Path step n v k
  | [], m, _, _, h => ⟨m, Path.nil m, h⟩
  | a :: u, m, k, v, h => by
    have h' : Path step m (a :: (u ++ v)) k := h
    obtain ⟨m', ha, hp⟩ := Path.uncons h'
    obtain ⟨n, h1, h2⟩ := Path.split u m' k v hp
    exact ⟨n, Path.cons m m' n a u ha h1, h2⟩

/-- A path from a state has an equivalent path from an equivalent state. -/
theorem bisimPath (h : Commuting step eqv good) {m n : M} {w : List L} (hp : Path step m w n) :
    ∀ m', eqv m m' → ∃ n', Path step m' w n' ∧ eqv n n' := by
  induction hp with
  | nil m => intro m' e; exact ⟨m', Path.nil m', e⟩
  | cons m m1 n a w ha _ ih =>
    intro m' e
    obtain ⟨m1', ha', e1⟩ := h.bisim m m' m1 a e ha
    obtain ⟨n', hp', e'⟩ := ih m1' e1
    exact ⟨n', Path.cons m' m1' n' a w ha' hp', e'⟩

/-- A step of a label stays possible along a path that takes none of that
label, and may be taken before the path instead of after it. -/
theorem strip (h : Commuting step eqv good) {a : L} {m n : M} {u : List L}
    (hp : Path step m u n) :
    ∀ ma, good m → step m a = some ma → a ∉ u →
      ∃ na n', step n a = some na ∧ Path step ma u n' ∧ eqv na n' := by
  induction hp with
  | nil m => intro ma _ ha _; exact ⟨ma, ma, ha, Path.nil ma, h.refl ma⟩
  | cons m mb n b u hb _ ih =>
    intro ma hg ha hnot
    have hab : a ≠ b := by intro e; exact hnot (by simp [e])
    have hnot' : a ∉ u := by intro hm; exact hnot (by simp [hm])
    obtain ⟨mab, mba, h1, h2, e⟩ := h.diamond m ma mb a b hg hab ha hb
    obtain ⟨na, n2, hna, hp2, e2⟩ := ih mba (h.goodStep m mb b hg hb) h2 hnot'
    obtain ⟨n3, hp3, e3⟩ := bisimPath h hp2 mab (h.symm mab mba e)
    exact ⟨na, n3, hna, Path.cons ma mab n3 b u h1 hp3, h.trans na n2 n3 e2 e3⟩

/-- Two paths from one good state: each can be continued by the steps the
other took and it did not, to equivalent states. -/
theorem residual (h : Commuting step eqv good) {m p : M} {u : List L} (hu : Path step m u p) :
    ∀ (w : List L) (q : M), good m → Path step m w q →
      ∃ x y r r', Path step p x r ∧ Path step q y r' ∧ eqv r r' ∧
        (∀ c, occ c x = occ c w - occ c u) ∧ (∀ c, occ c y = occ c u - occ c w) := by
  induction hu with
  | nil m =>
    intro w q _ hw
    exact ⟨w, [], q, q, hw, Path.nil q, h.refl q, fun c => by simp [occ], fun c => by simp [occ]⟩
  | cons m ma p a u ha _ ih =>
    intro w q hg hw
    by_cases hmem : a ∈ w
    · obtain ⟨s, t, hst, hs⟩ := firstSplit w hmem
      subst hst
      obtain ⟨n, hsn, htq⟩ := Path.split s m q (a :: t) hw
      obtain ⟨na, hna, htq'⟩ := Path.uncons htq
      obtain ⟨na', n2, hna', hp2, e2⟩ := strip h hsn ma hg ha hs
      have hEq : na' = na := Option.some.inj (hna'.symm.trans hna)
      subst hEq
      obtain ⟨q2, hq2, eq2⟩ := bisimPath h htq' n2 e2
      obtain ⟨x, y, r, r', hx, hy, e, cx, cy⟩ :=
        ih (s ++ t) q2 (h.goodStep m ma a hg ha) (hp2.append hq2)
      obtain ⟨r2, hy', e3⟩ := bisimPath h hy q (h.symm q q2 eq2)
      refine ⟨x, y, r, r2, hx, hy', h.trans r r' r2 e e3, ?_, ?_⟩
      · intro c
        have h1 := cx c
        simp only [occ_append, occ] at h1 ⊢
        omega
      · intro c
        have h2 := cy c
        simp only [occ_append, occ] at h2 ⊢
        omega
    · obtain ⟨qa, q2, hqa, hp2, e2⟩ := strip h hw ma hg ha hmem
      obtain ⟨x, y, r, r', hx, hy, e, cx, cy⟩ := ih w q2 (h.goodStep m ma a hg ha) hp2
      obtain ⟨r2, hy', e3⟩ := bisimPath h hy qa (h.symm qa q2 e2)
      refine ⟨x, a :: y, r, r2, hx, Path.cons q qa r2 a y hqa hy', h.trans r r' r2 e e3, ?_, ?_⟩
      · intro c
        have h1 := cx c
        simp only [occ]
        by_cases hc : a = c
        · have hW : occ c w = 0 := by rw [← hc]; exact occ_zero hmem
          have hI : (if a = c then 1 else 0 : Nat) = 1 := by simp [hc]
          omega
        · have hI : (if a = c then 1 else 0 : Nat) = 0 := by simp [hc]
          omega
      · intro c
        have h2 := cy c
        simp only [occ]
        by_cases hc : a = c
        · have hW : occ c w = 0 := by rw [← hc]; exact occ_zero hmem
          have hI : (if a = c then 1 else 0 : Nat) = 1 := by simp [hc]
          omega
        · have hI : (if a = c then 1 else 0 : Nat) = 0 := by simp [hc]
          omega

/-- Two paths from one good state that both end where no label has a step
take each label equally often and end in equivalent states. -/
theorem finalsAgree (h : Commuting step eqv good) {m m1 m2 : M} {w1 w2 : List L}
    (hg : good m) (h1 : Path step m w1 m1) (h2 : Path step m w2 m2)
    (f1 : ∀ a, step m1 a = none) (f2 : ∀ a, step m2 a = none) :
    eqv m1 m2 ∧ ∀ c, occ c w1 = occ c w2 := by
  obtain ⟨x, y, r, r', hx, hy, e, cx, cy⟩ := residual h h1 w2 m2 hg h2
  cases hx with
  | cons _ m' _ a _ ha _ => cases (f1 a).symm.trans ha
  | nil =>
    cases hy with
    | cons _ m' _ a _ ha _ => cases (f2 a).symm.trans ha
    | nil =>
      refine ⟨e, fun c => ?_⟩
      have a1 := cx c
      have a2 := cy c
      simp only [occ] at a1 a2
      omega

end Trial
