module

/-!
# Determinism from local properties of the steps, apart from the machine

A step function with one step per label, an equivalence that steps from good
states respect, and one local property: from a good state, two steps of
different labels can be taken in either order and give equivalent states.
From these, two paths from one state can each be continued by what the other
took and it did not (`residual`), and two paths that end where no label has a
step have taken each label equally often and end in equivalent states
(`finalsAgree`).

A second kind of step ends an execution (`Ending`). Two executions from one
good state, each a path and then an end or a state where no label has a step,
show the same, and each label's events in one are the start of its events in
the other (`executionsAgree`).

Nothing here formalizes a sentence of the specification: it knows nothing of
the machine. `Determinism.lean` instantiates it for part L1: a state is a
machine, a label a strand, a step a step of that strand that the inputs allow
and that does not end the execution, and the fields of `Commuting` and
`Ending` the statements on the machine that `InputsDetermineContexts` rests
on.
-/

@[expose] public section


namespace Kernel.Confluence

variable {M L : Type}

/-- A sequence of steps, one for each label of the list, in order. -/
inductive Path (step : M → L → Option M) : M → List L → M → Prop where
  | nil (m : M) : Path step m [] m
  | cons (m m' m'' : M) (a : L) (w : List L) :
      step m a = some m' → Path step m' w m'' → Path step m (a :: w) m''

/-- What the argument needs of the steps. A step from a good state gives a
good state, and only steps between good states need respect the
equivalence. -/
structure Commuting (step : M → L → Option M) (eqv : M → M → Prop) (good : M → Prop) : Prop where
  refl : ∀ m, eqv m m
  symm : ∀ m n, eqv m n → eqv n m
  trans : ∀ m n k, eqv m n → eqv n k → eqv m k
  bisim : ∀ m m' n a, good m → good m' → eqv m m' → step m a = some n →
    ∃ n', step m' a = some n' ∧ eqv n n'
  goodStep : ∀ m n a, good m → step m a = some n → good n
  diamond : ∀ m ma mb a b, good m → a ≠ b → step m a = some ma → step m b = some mb →
    ∃ mab mba, step ma b = some mab ∧ step mb a = some mba ∧ eqv mab mba

/-- One list is the start of another. -/
def Pre {E : Type} (u v : List E) : Prop := ∃ t, u ++ t = v

theorem Pre.refl {E : Type} (u : List E) : Pre u u := ⟨[], List.append_nil u⟩

theorem Pre.trans {E : Type} {u v w : List E} (h1 : Pre u v) (h2 : Pre v w) : Pre u w := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  refine ⟨s ++ t, ?_⟩
  rw [← List.append_assoc, hs, ht]

/-- What the argument needs of the steps that end an execution (`halt`), of
the events of each label (`ev`), of what an execution shows (`out`) and of the
labels that have completed (`comp`): a label's next step is of one kind; one
label at most can end the execution from a good state; a step of another
label keeps a step that ends the execution and what that end shows; and a
step adds events to its own label only. -/
structure Ending {E R : Type} (step halt : M → L → Option M) (eqv : M → M → Prop)
    (good : M → Prop) (ev : M → L → List E) (out : M → R) (comp : M → L → Prop) : Prop where
  exclusive : ∀ m a n, halt m a = some n → step m a = none
  oneEnd : ∀ m a b na nb, good m → halt m a = some na → halt m b = some nb → a = b
  kept : ∀ m a b n mb, good m → a ≠ b → halt m a = some n → step m b = some mb →
    ∃ n', halt mb a = some n' ∧ out n' = out n ∧ ev n' a = ev n a
  haltEqv : ∀ m m' a n, good m → good m' → eqv m m' → halt m a = some n →
    ∃ n', halt m' a = some n' ∧ out n' = out n ∧ ev n' a = ev n a
  evEqv : ∀ m m' a, eqv m m' → ev m a = ev m' a
  outEqv : ∀ m m', eqv m m' → out m = out m'
  evStep : ∀ m a n b, step m a = some n → Pre (ev m b) (ev n b) ∧ (b ≠ a → ev n b = ev m b)
  evHalt : ∀ m a n b, halt m a = some n → b ≠ a → ev n b = ev m b
  compStops : ∀ m a, comp m a → step m a = none ∧ halt m a = none
  compStep : ∀ m a n b, step m a = some n → comp m b → comp n b
  compHalt : ∀ m a n b, halt m a = some n → comp n b → comp m b

/-- How an execution finishes in `m` from the state `p` its steps reach: by a
step that ends it, or where no label has a step of either kind. -/
def Finish (step halt : M → L → Option M) (p m : M) : Prop :=
  (∃ a, halt p a = some m) ∨ ((∀ a, step p a = none) ∧ (∀ a, halt p a = none) ∧ m = p)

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

/-- A path from a good state ends in a good state. -/
theorem goodPath (h : Commuting step eqv good) {m n : M} {w : List L} (hp : Path step m w n) :
    good m → good n := by
  induction hp with
  | nil m => intro hg; exact hg
  | cons m m' m'' a w ha _ ih => intro hg; exact ih (h.goodStep m m' a hg ha)

/-- A path from a good state has an equivalent path from an equivalent good
state. -/
theorem bisimPath (h : Commuting step eqv good) {m n : M} {w : List L} (hp : Path step m w n) :
    ∀ m', good m → good m' → eqv m m' → ∃ n', Path step m' w n' ∧ eqv n n' := by
  induction hp with
  | nil m => intro m' _ _ e; exact ⟨m', Path.nil m', e⟩
  | cons m m1 n a w ha _ ih =>
    intro m' g g' e
    obtain ⟨m1', ha', e1⟩ := h.bisim m m' m1 a g g' e ha
    obtain ⟨n', hp', e'⟩ := ih m1' (h.goodStep m m1 a g ha) (h.goodStep m' m1' a g' ha') e1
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
    have gb : good mb := h.goodStep m mb b hg hb
    obtain ⟨na, n2, hna, hp2, e2⟩ := ih mba gb h2 hnot'
    obtain ⟨n3, hp3, e3⟩ := bisimPath h hp2 mab (h.goodStep mb mba a gb h2)
      (h.goodStep ma mab b (h.goodStep m ma a hg ha) h1) (h.symm mab mba e)
    exact ⟨na, n3, hna, Path.cons ma mab n3 b u h1 hp3, h.trans na n2 n3 e2 e3⟩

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
      have gma : good ma := h.goodStep m ma a hg ha
      have gn2 : good n2 := goodPath h hp2 gma
      obtain ⟨q2, hq2, eq2⟩ :=
        bisimPath h htq' n2 (h.goodStep _ _ a (goodPath h hsn hg) hna) gn2 e2
      obtain ⟨x, y, r, r', hx, hy, e, cx, cy⟩ := ih (s ++ t) q2 gma (hp2.append hq2)
      obtain ⟨r2, hy', e3⟩ :=
        bisimPath h hy q (goodPath h hq2 gn2) (goodPath h hw hg) (h.symm q q2 eq2)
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
      have gma : good ma := h.goodStep m ma a hg ha
      obtain ⟨x, y, r, r', hx, hy, e, cx, cy⟩ := ih w q2 gma hp2
      obtain ⟨r2, hy', e3⟩ := bisimPath h hy qa (goodPath h hp2 gma)
        (h.goodStep q qa a (goodPath h hw hg) hqa) (h.symm qa q2 e2)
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

/-! ## Executions that an end cuts short -/

variable {E R : Type} {halt : M → L → Option M} {ev : M → L → List E} {out : M → R}
  {comp : M → L → Prop}

/-- Along a path a label's events grow, and they stay as they were when the
path takes no step of the label. -/
theorem evPath (k : Ending step halt eqv good ev out comp) {m n : M} {w : List L}
    (hp : Path step m w n) (c : L) :
    Pre (ev m c) (ev n c) ∧ (occ c w = 0 → ev n c = ev m c) := by
  induction hp with
  | nil m => exact ⟨Pre.refl _, fun _ => rfl⟩
  | cons m m' m'' a w ha _ ih =>
    obtain ⟨p1, e1⟩ := k.evStep m a m' c ha
    obtain ⟨p2, e2⟩ := ih
    refine ⟨Pre.trans p1 p2, ?_⟩
    intro h0
    simp only [occ] at h0
    by_cases hac : a = c
    · have hI : (if a = c then 1 else 0 : Nat) = 1 := by simp [hac]
      exfalso
      omega
    · have hI : (if a = c then 1 else 0 : Nat) = 0 := by simp [hac]
      have hw : occ c w = 0 := by omega
      have hca : c ≠ a := fun q => hac q.symm
      rw [e2 hw, e1 hca]

/-- A label that has completed takes no step of a path, and has completed at
its end. -/
theorem compPath (k : Ending step halt eqv good ev out comp) {m n : M} {w : List L}
    (hp : Path step m w n) (c : L) : comp m c → occ c w = 0 ∧ comp n c := by
  induction hp with
  | nil m => intro hc; exact ⟨rfl, hc⟩
  | cons m m' m'' a w ha _ ih =>
    intro hc
    have hac : a ≠ c := by
      intro q
      have hn : step m a = none := by rw [q]; exact (k.compStops m c hc).1
      cases hn.symm.trans ha
    obtain ⟨h0, hc'⟩ := ih (k.compStep m a m' c ha hc)
    have hI : (if a = c then 1 else 0 : Nat) = 0 := by simp [hac]
    refine ⟨?_, hc'⟩
    simp only [occ]
    omega

/-- A step that ends the execution stays one along a path from a good state:
the path takes no step of its label, and the end shows the same after it. -/
theorem haltPath (h : Commuting step eqv good) (k : Ending step halt eqv good ev out comp)
    {m r : M} {x : List L} (hp : Path step m x r) (e : L) :
    ∀ n, good m → halt m e = some n →
      occ e x = 0 ∧ ∃ n', halt r e = some n' ∧ out n' = out n ∧ ev n' e = ev n e := by
  induction hp with
  | nil m => intro n _ hn; exact ⟨rfl, n, hn, rfl, rfl⟩
  | cons m m' m'' a w ha _ ih =>
    intro n hg hn
    have hae : a ≠ e := by
      intro q
      have hx : step m a = none := by rw [q]; exact k.exclusive m e n hn
      cases hx.symm.trans ha
    have hea : e ≠ a := fun q => hae q.symm
    obtain ⟨n1, hn1, o1, v1⟩ := k.kept m e a n m' hg hea hn ha
    obtain ⟨h0, n2, hn2, o2, v2⟩ := ih n1 (h.goodStep m m' a hg ha) hn1
    have hI : (if a = e then 1 else 0 : Nat) = 0 := by simp [hae]
    refine ⟨?_, n2, hn2, o2.trans o1, v2.trans v1⟩
    simp only [occ]
    omega

/-- Two executions from one good state, each a path and the way it finishes,
show the same, and of each label's events those of one are the start of those
of the other, and the same where the label completed in both. Either both
are ended, by a step of the same label, or neither is. -/
theorem executionsAgree (h : Commuting step eqv good) (k : Ending step halt eqv good ev out comp)
    {m p1 p2 m1 m2 : M} {w1 w2 : List L} (hg : good m)
    (h1 : Path step m w1 p1) (h2 : Path step m w2 p2)
    (f1 : Finish step halt p1 m1) (f2 : Finish step halt p2 m2) :
    out m1 = out m2 ∧
      ∀ c, (Pre (ev m1 c) (ev m2 c) ∨ Pre (ev m2 c) (ev m1 c)) ∧
        (comp m1 c → comp m2 c → ev m1 c = ev m2 c) := by
  obtain ⟨x, y, r, r', hx, hy, e, cx, cy⟩ := residual h h1 w2 p2 hg h2
  have g1 : good p1 := goodPath h h1 hg
  have g2 : good p2 := goodPath h h2 hg
  unfold Finish at f1 f2
  rcases f1 with ⟨a, hn⟩ | ⟨s1, t1, hm1⟩
  · obtain ⟨_, n1, hn1, o1, v1⟩ := haltPath h k hx a m1 g1 hn
    rcases f2 with ⟨b, hn'⟩ | ⟨s2, t2, hm2⟩
    · obtain ⟨_, n2, hn2, o2, v2⟩ := haltPath h k hy b m2 g2 hn'
      obtain ⟨n3, hn3, o3, v3⟩ :=
        k.haltEqv _ _ b n2 (goodPath h hy g2) (goodPath h hx g1) (h.symm _ _ e) hn2
      have hab : a = b := k.oneEnd _ a b n1 n3 (goodPath h hx g1) hn1 hn3
      have hn3' : halt r a = some n3 := by rw [hab]; exact hn3
      have hk : n1 = n3 := Option.some.inj (hn1.symm.trans hn3')
      have v3' : ev n3 a = ev n2 a := by rw [hab]; exact v3
      have v2' : ev n2 a = ev m2 a := by rw [hab]; exact v2
      have v1' : ev n3 a = ev m1 a := by rw [← hk]; exact v1
      have o1' : out n3 = out m1 := by rw [← hk]; exact o1
      have q : ev m1 a = ev m2 a := v1'.symm.trans (v3'.trans v2')
      refine ⟨o1'.symm.trans (o3.trans o2), fun c => ?_⟩
      by_cases hca : c = a
      · rw [hca]
        exact ⟨Or.inl (by rw [q]; exact Pre.refl _), fun _ _ => q⟩
      · have hcb : c ≠ b := by rw [← hab]; exact hca
        have e1 : ev m1 c = ev p1 c := k.evHalt p1 a m1 c hn hca
        have e2 : ev m2 c = ev p2 c := k.evHalt p2 b m2 c hn' hcb
        obtain ⟨pp1, z1⟩ := evPath k hx c
        obtain ⟨pp2, z2⟩ := evPath k hy c
        have qq : ev r c = ev r' c := k.evEqv r r' c e
        have a1 := cx c
        have a2 := cy c
        constructor
        · by_cases hz : occ c x = 0
          · right
            rw [e1, e2, ← z1 hz, qq]
            exact pp2
          · have hy0 : occ c y = 0 := by omega
            left
            rw [e1, e2, ← z2 hy0, ← qq]
            exact pp1
        · intro c1 c2
          have w1' := (compPath k hx c (k.compHalt p1 a m1 c hn c1)).1
          have w2' := (compPath k hy c (k.compHalt p2 b m2 c hn' c2)).1
          rw [e1, e2, ← z1 w1', ← z2 w2']
          exact qq
    · cases hy with
      | cons _ m' _ b _ hb _ => cases (s2 b).symm.trans hb
      | nil =>
        obtain ⟨n3, hn3, _, _⟩ := k.haltEqv _ _ a n1 (goodPath h hx g1) g2 e hn1
        cases (t2 a).symm.trans hn3
  · cases hx with
    | cons _ m' _ a _ ha _ => cases (s1 a).symm.trans ha
    | nil =>
      rcases f2 with ⟨b, hn'⟩ | ⟨s2, t2, hm2⟩
      · obtain ⟨_, n2, hn2, _, _⟩ := haltPath h k hy b m2 g2 hn'
        obtain ⟨n3, hn3, _, _⟩ := k.haltEqv _ _ b n2 (goodPath h hy g2) g1 (h.symm _ _ e) hn2
        cases (t1 b).symm.trans hn3
      · cases hy with
        | cons _ m' _ a _ ha _ => cases (s2 a).symm.trans ha
        | nil =>
          rw [hm1, hm2]
          refine ⟨k.outEqv _ _ e, fun c => ?_⟩
          have q := k.evEqv _ _ c e
          exact ⟨Or.inl (by rw [q]; exact Pre.refl _), fun _ _ => q⟩

end Kernel.Confluence
