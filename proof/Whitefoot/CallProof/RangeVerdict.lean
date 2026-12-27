import Whitefoot.OwnProofs.RowCuts

/-!
# A verdict on a range is one on each element of it [OWN-7]

`judgeLoc_ended`: where the judgment separates two locations of which one ends
in a range, it separates them too when that range is replaced by one of its
elements, the element's index being a value no step of the two locations
captured. `Keeps` is what the answers for the new pair keep of those for the
old one, and `Within` what they say of the new index.
-/

namespace Kernel
namespace CallProof

variable {T : Type} {tc : TypeCells T} {pr pr' : Query T → Bool} {k lo hi : Sym} {t : T}

/-! ## Values no step captured -/

/-- No step of the list captured `k`. -/
def Fresh (k : Sym) (ss : List (StepR T)) : Prop := ∀ i ∈ ss.flatMap StepR.syms, i ≠ k

theorem Fresh.cons {a : StepR T} {ss : List (StepR T)} (h : Fresh k (a :: ss)) :
    (∀ i ∈ a.syms, i ≠ k) ∧ Fresh k ss :=
  ⟨fun i m => h i (List.mem_flatMap.mpr ⟨a, List.mem_cons_self, m⟩), fun i m => by
    obtain ⟨b, hb, m⟩ := List.mem_flatMap.mp m
    exact h i (List.mem_flatMap.mpr ⟨b, List.mem_cons_of_mem _ hb, m⟩)⟩

theorem Fresh.snoc {a : StepR T} {ss : List (StepR T)} (h : Fresh k ss) (ha : ∀ i ∈ a.syms, i ≠ k) :
    Fresh k (ss ++ [a]) := by
  intro i m
  obtain ⟨b, hb, m⟩ := List.mem_flatMap.mp m
  rcases List.mem_append.mp hb with hb | hb
  · exact h i (List.mem_flatMap.mpr ⟨b, hb, m⟩)
  · rw [List.mem_singleton.mp hb] at m
    exact ha i m

theorem Fresh.take {ss : List (StepR T)} (h : Fresh k ss) (n : Nat) : Fresh k (ss.take n) := by
  intro i m
  obtain ⟨b, hb, m⟩ := List.mem_flatMap.mp m
  exact h i (List.mem_flatMap.mpr ⟨b, List.mem_of_mem_take hb, m⟩)

/-- Some source occurrence's value is none of a list's. -/
theorem fresh_exists (l : List Sym) : ∃ k : Sym, ∀ i ∈ l, i ≠ k := by
  have bound : ∃ n : Nat, ∀ m, n ≤ m → ∀ i ∈ l, i ≠ Sym.at m := by
    induction l with
    | nil => exact ⟨0, fun _ _ _ h => by cases h⟩
    | cons a l ih =>
      obtain ⟨n, rest⟩ := ih
      cases a with
      | «at» j =>
        refine ⟨max n (j + 1), fun m le i mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · intro e
          have : j = m := Sym.at.inj e
          omega
        · exact rest m (by omega) i mem
      | header g x r p e =>
        refine ⟨n, fun m le i mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · intro e
          cases e
        · exact rest m le i mem
  obtain ⟨n, h⟩ := bound
  exact ⟨.at n, h n (Nat.le_refl _)⟩

/-! ## The answers -/

/-- What `pr` answers of values and storage without `k`, `pr'` answers too. -/
structure Keeps (pr pr' : Query T → Bool) (k : Sym) : Prop where
  ne : ∀ i j, i ≠ k → j ≠ k → pr (.ne i j) = true → pr' (.ne i j) = true
  lt : ∀ i j, i ≠ k → j ≠ k → pr (.lt i j) = true → pr' (.lt i j) = true
  le : ∀ i j, i ≠ k → j ≠ k → pr (.le i j) = true → pr' (.le i j) = true
  ltLen : ∀ i (b : RPlace T), i ≠ k → Fresh k b.steps → pr (.ltLen i b) = true → pr' (.ltLen i b) = true
  leLen : ∀ i (b : RPlace T), i ≠ k → Fresh k b.steps → pr (.leLen i b) = true → pr' (.leLen i b) = true

/-- `pr'` places `k` from `lo` up to `hi`, as far as `pr` compares either end
with another value or with a length. -/
structure Within (pr pr' : Query T → Bool) (k lo hi : Sym) : Prop where
  order : pr (.le hi lo) = false
  above : ∀ i, i ≠ k → pr (.le hi i) = true → pr' (.lt k i) = true
  start : ∀ i, i ≠ k → pr (.le i lo) = true → pr' (.le i k) = true
  under : ∀ i, i ≠ k → pr (.lt i lo) = true → pr' (.lt i k) = true
  inside : ∀ b : RPlace T, Fresh k b.steps → pr (.leLen hi b) = true → pr' (.ltLen k b) = true

theorem provedNe_keeps (K : Keeps pr pr' k) {i j : Sym} (hi : i ≠ k) (hj : j ≠ k) (h : provedNe pr i j = true) :
    provedNe pr' i j = true := by
  unfold provedNe at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with ((h | h) | h) | h
  · exact .inl (.inl (.inl (K.ne i j hi hj h)))
  · exact .inl (.inl (.inr (K.ne j i hj hi h)))
  · exact .inl (.inr (K.lt i j hi hj h))
  · exact .inr (K.lt j i hj hi h)

theorem rangesApart_keeps (K : Keeps pr pr' k) {a b c d : Sym} (ha : a ≠ k) (hb : b ≠ k) (hc : c ≠ k) (hd : d ≠ k)
    (h : rangesApart pr a b c d = true) : rangesApart pr' a b c d = true := by
  unfold rangesApart at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with ((h | h) | h) | h
  · exact .inl (.inl (.inl (K.le _ _ hb hc h)))
  · exact .inl (.inl (.inr (K.le _ _ hd ha h)))
  · exact .inl (.inr (K.le _ _ hb ha h))
  · exact .inr (K.le _ _ hd hc h)

theorem indexApart_keeps (K : Keeps pr pr' k) {i a b : Sym} (hi : i ≠ k) (ha : a ≠ k) (hb : b ≠ k)
    (h : indexApart pr i a b = true) : indexApart pr' i a b = true := by
  unfold indexApart at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · exact .inl (.inl (K.lt _ _ hi ha h))
  · exact .inl (.inr (K.le _ _ hb hi h))
  · exact .inr (K.le _ _ hb ha h)

/-- An index the range is apart from is another index than the element's. -/
theorem index_within (W : Within pr pr' k lo hi) {i : Sym} (hi' : i ≠ k) (h : indexApart pr i lo hi = true) :
    pr' (.lt i k) = true ∨ pr' (.lt k i) = true := by
  unfold indexApart at h
  rw [W.order, Bool.or_false, Bool.or_eq_true] at h
  exact h.imp (W.under i hi') (W.above i hi')

/-- A range the first range is apart from does not hold the element. -/
theorem range_within (K : Keeps pr pr' k) (W : Within pr pr' k lo hi) {a b : Sym} (ha : a ≠ k) (hb : b ≠ k)
    (h : pr (.le hi a) = true ∨ pr (.le b lo) = true ∨ pr (.le b a) = true) : indexApart pr' k a b = true := by
  unfold indexApart
  simp only [Bool.or_eq_true]
  rcases h with h | h | h
  · exact .inl (.inl (W.above a ha h))
  · exact .inl (.inr (W.start b hb h))
  · exact .inr (K.le _ _ hb ha h)

/-! ## One position -/

/-- The second verdict on a position separates where the first does, and says
no less where it does not overlap. -/
def Stronger (u v : PosV) : Prop := u = .overlaps ∨ v = u ∨ (u = .transparent ∧ v = .separates)

theorem stronger_if {c c' : Bool} (h : c = true → c' = true) :
    Stronger (if c = true then .separates else .overlaps) (if c' = true then .separates else .overlaps) := by
  by_cases yes : c = true
  · rw [ite_eq_left yes, ite_eq_left (h yes)]
    exact .inr (.inl rfl)
  · rw [ite_eq_right yes]
    exact .inl rfl

theorem separates_if {c : Bool} (h : (if c = true then PosV.separates else .overlaps) = .separates) : c = true := by
  cases c with
  | true => rfl
  | false => cases h

theorem indexPair_keeps (K : Keeps pr pr' k) {i j : Sym} (hi : i ≠ k) (hj : j ≠ k) :
    Stronger (indexPair tc pr t i j) (indexPair tc pr' t i j) := by
  unfold indexPair
  by_cases inj : (tc.subscript t).injective = true
  · rw [ite_eq_left inj, ite_eq_left inj]
    by_cases ne : provedNe pr i j = true
    · rw [ite_eq_left ne, ite_eq_left (provedNe_keeps K hi hj ne)]
      exact .inr (.inl rfl)
    · rw [ite_eq_right ne]
      by_cases ne' : provedNe pr' i j = true
      · rw [ite_eq_left ne']
        exact .inr (.inr ⟨rfl, rfl⟩)
      · rw [ite_eq_right ne']
        exact .inr (.inl rfl)
  · rw [ite_eq_right inj]
    exact .inl rfl

theorem partIndex_keeps (K : Keeps pr pr' k) {base : RPlace T} (w : WinPart) {i : Sym} (hi : i ≠ k)
    (fresh : Fresh k base.steps) : Stronger (partIndex pr base w i) (partIndex pr' base w i) := by
  cases w with
  | next => exact stronger_if (K.ltLen i base hi fresh)
  | free => exact stronger_if (K.ltLen i base hi fresh)
  | last => exact .inl rfl
  | filled => exact .inl rfl

theorem partRange_keeps (K : Keeps pr pr' k) {base : RPlace T} (w : WinPart) {a b : Sym} (ha : a ≠ k) (hb : b ≠ k)
    (fresh : Fresh k base.steps) : Stronger (partRange pr base w a b) (partRange pr' base w a b) := by
  have says : (pr (.leLen b base) || pr (.le b a)) = true → (pr' (.leLen b base) || pr' (.le b a)) = true := by
    simp only [Bool.or_eq_true]
    exact Or.imp (K.leLen b base hb fresh) (K.le b a hb ha)
  cases w with
  | next => exact stronger_if says
  | free => exact stronger_if says
  | last => exact .inl rfl
  | filled => exact .inl rfl

variable [DecidableEq T]

/-- Two steps the element's index is in neither of. -/
theorem stepJudge_keeps (K : Keeps pr pr' k) {base : RPlace T} {a b : StepR T} (fa : ∀ i ∈ a.syms, i ≠ k)
    (fb : ∀ i ∈ b.syms, i ≠ k) (fresh : Fresh k base.steps) :
    Stronger (stepJudge tc pr base a b) (stepJudge tc pr' base a b) := by
  unfold stepJudge
  by_cases e : (a == b) = true
  · rw [ite_eq_left e, ite_eq_left e]
    exact .inr (.inl rfl)
  rw [ite_eq_right e, ite_eq_right e]
  by_cases d : typesDiffer a b = true
  · rw [ite_eq_left d]
    exact .inl rfl
  rw [ite_eq_right d, ite_eq_right d]
  by_cases s : (a.isSlot && b.isSlot && !(a.injectiveIn tc && base.elemsDistinct tc)) = true
  · rw [ite_eq_left s]
    exact .inl rfl
  rw [ite_eq_right s, ite_eq_right s]
  clear e d s
  cases a with
  | index u i =>
    have hi := fa i (by simp [StepR.syms])
    cases b with
    | index u' j => exact indexPair_keeps K hi (fb j (by simp [StepR.syms]))
    | range u' a b =>
      exact stronger_if (indexApart_keeps K hi (fb a (by simp [StepR.syms])) (fb b (by simp [StepR.syms])))
    | part u' w => exact partIndex_keeps K w hi fresh
    | _ => first | exact .inl rfl | exact .inr (.inl rfl)
  | segment u i =>
    cases b with
    | segment u' j => exact indexPair_keeps K (fa i (by simp [StepR.syms])) (fb j (by simp [StepR.syms]))
    | _ => first | exact .inl rfl | exact .inr (.inl rfl)
  | page u i =>
    cases b with
    | page u' j =>
      exact stronger_if (provedNe_keeps K (fa i (by simp [StepR.syms])) (fb j (by simp [StepR.syms])))
    | _ => first | exact .inl rfl | exact .inr (.inl rfl)
  | range u a b' =>
    have ha := fa a (by simp [StepR.syms])
    have hb := fa b' (by simp [StepR.syms])
    cases b with
    | index u' i => exact stronger_if (indexApart_keeps K (fb i (by simp [StepR.syms])) ha hb)
    | range u' c d =>
      exact stronger_if (rangesApart_keeps K ha hb (fb c (by simp [StepR.syms])) (fb d (by simp [StepR.syms])))
    | part u' w => exact partRange_keeps K w ha hb fresh
    | _ => first | exact .inl rfl | exact .inr (.inl rfl)
  | part u w =>
    cases b with
    | index u' i => exact partIndex_keeps K w (fb i (by simp [StepR.syms])) fresh
    | range u' a b => exact partRange_keeps K w (fb a (by simp [StepR.syms])) (fb b (by simp [StepR.syms])) fresh
    | _ => first | exact .inl rfl | exact .inr (.inl rfl)
  | _ => cases b <;> first | exact .inl rfl | exact .inr (.inl rfl)

omit [DecidableEq T] in
theorem provedNe_lt {i j : Sym} (h : pr' (.lt i j) = true ∨ pr' (.lt j i) = true) : provedNe pr' i j = true := by
  unfold provedNe
  simp only [Bool.or_eq_true]
  exact h.elim (fun h => .inl (.inr h)) .inr

omit [DecidableEq T] in
theorem partRange_within (W : Within pr pr' k lo hi) {base : RPlace T} {w : WinPart} (fresh : Fresh k base.steps)
    (h : partRange pr base w lo hi = .separates) : partIndex pr' base w k = .separates := by
  have says : (pr (.leLen hi base) || pr (.le hi lo)) = true → pr' (.ltLen k base) = true := by
    rw [W.order, Bool.or_false]
    exact W.inside base fresh
  cases w with
  | next => exact ite_eq_left (says (separates_if h))
  | free => exact ite_eq_left (says (separates_if h))
  | last => cases (show PosV.overlaps = .separates from h)
  | filled => cases (show PosV.overlaps = .separates from h)

/-- A step the range is separate from, the element is too. -/
theorem stepJudge_left (K : Keeps pr pr' k) (W : Within pr pr' k lo hi) {base : RPlace T} {b : StepR T}
    (fb : ∀ i ∈ b.syms, i ≠ k) (fresh : Fresh k base.steps)
    (h : stepJudge tc pr base (.range t lo hi) b = .separates) :
    stepJudge tc pr' base (.index t k) b = .separates := by
  unfold stepJudge at h ⊢
  by_cases e : (StepR.range t lo hi == b) = true
  · rw [ite_eq_left e] at h
    cases h
  rw [ite_eq_right e] at h
  have e' : ¬ (StepR.index t k == b) = true := by
    intro x
    have x := beq_iff_eq.mp x
    subst x
    exact fb k (by simp [StepR.syms]) rfl
  rw [ite_eq_right e']
  by_cases d : typesDiffer (.range t lo hi) b = true
  · rw [ite_eq_left d] at h
    cases h
  rw [ite_eq_right d] at h
  have d' : ¬ typesDiffer (.index t k) b = true := d
  rw [ite_eq_right d']
  by_cases s : ((StepR.range t lo hi).isSlot && b.isSlot &&
      !((StepR.range t lo hi).injectiveIn tc && base.elemsDistinct tc)) = true
  · rw [ite_eq_left s] at h
    cases h
  rw [ite_eq_right s] at h
  have s' : ¬ ((StepR.index t k).isSlot && b.isSlot &&
      !((StepR.index t k).injectiveIn tc && base.elemsDistinct tc)) = true := s
  rw [ite_eq_right s']
  clear e e' d d' s'
  cases b with
  | index u i =>
    have ne := provedNe_lt (index_within W (fb i (by simp [StepR.syms])) (separates_if h)).symm
    have inj : (tc.subscript t).injective = true := by
      cases c : (tc.subscript t).injective with
      | true => rfl
      | false => exact absurd (by simp [StepR.isSlot, StepR.injectiveIn, StepR.baseTy?, c]) s
    show indexPair tc pr' t k i = .separates
    unfold indexPair
    rw [ite_eq_left inj, ite_eq_left ne]
  | range u a b =>
    have says := separates_if h
    unfold rangesApart at says
    rw [W.order, Bool.or_false] at says
    simp only [Bool.or_eq_true] at says
    exact ite_eq_left (range_within K W (fb a (by simp [StepR.syms])) (fb b (by simp [StepR.syms]))
      (or_assoc.mp says))
  | part u w => exact partRange_within W fresh h
  | measure m => exact h
  | _ => cases (show PosV.overlaps = .separates from h)

/-- The same with the range second. -/
theorem stepJudge_right (K : Keeps pr pr' k) (W : Within pr pr' k lo hi) {base : RPlace T} {b : StepR T}
    (fb : ∀ i ∈ b.syms, i ≠ k) (fresh : Fresh k base.steps)
    (h : stepJudge tc pr base b (.range t lo hi) = .separates) :
    stepJudge tc pr' base b (.index t k) = .separates := by
  unfold stepJudge at h ⊢
  by_cases e : (b == StepR.range t lo hi) = true
  · rw [ite_eq_left e] at h
    cases h
  rw [ite_eq_right e] at h
  have e' : ¬ (b == StepR.index t k) = true := by
    intro x
    have x := beq_iff_eq.mp x
    subst x
    exact fb k (by simp [StepR.syms]) rfl
  rw [ite_eq_right e']
  by_cases d : typesDiffer b (.range t lo hi) = true
  · rw [ite_eq_left d] at h
    cases h
  rw [ite_eq_right d] at h
  have d' : ¬ typesDiffer b (.index t k) = true := d
  rw [ite_eq_right d']
  by_cases s : (b.isSlot && (StepR.range t lo hi).isSlot && !(b.injectiveIn tc && base.elemsDistinct tc)) = true
  · rw [ite_eq_left s] at h
    cases h
  rw [ite_eq_right s] at h
  have s' : ¬ (b.isSlot && (StepR.index t k).isSlot && !(b.injectiveIn tc && base.elemsDistinct tc)) = true := s
  rw [ite_eq_right s']
  clear e e' d d' s'
  cases b with
  | index u i =>
    have ne := provedNe_lt (index_within W (fb i (by simp [StepR.syms])) (separates_if h))
    have inj : (tc.subscript u).injective = true := by
      cases c : (tc.subscript u).injective with
      | true => rfl
      | false => exact absurd (by simp [StepR.isSlot, StepR.injectiveIn, StepR.baseTy?, c]) s
    show indexPair tc pr' u i k = .separates
    unfold indexPair
    rw [ite_eq_left inj, ite_eq_left ne]
  | range u a b =>
    have says := separates_if h
    unfold rangesApart at says
    simp only [Bool.or_eq_true, W.order, Bool.false_eq_true, or_false] at says
    refine ite_eq_left (range_within K W (fb a (by simp [StepR.syms])) (fb b (by simp [StepR.syms])) ?_)
    rcases says with (says | says) | says
    · exact .inr (.inl says)
    · exact .inl says
    · exact .inr (.inr says)
  | part u w => exact partRange_within W fresh h
  | measure m => exact h
  | _ => cases (show PosV.overlaps = .separates from h)

/-! ## A path with its last range replaced -/

/-- The second list of steps is the first, or the first with the range it ends
in replaced by an index. -/
inductive Ended (t : T) (lo hi k : Sym) : List (StepR T) → List (StepR T) → Prop
  | refl (ss : List (StepR T)) : Ended t lo hi k ss ss
  | last : Ended t lo hi k [.range t lo hi] [.index t k]
  | cons (a : StepR T) {ss us : List (StepR T)} : Ended t lo hi k ss us → Ended t lo hi k (a :: ss) (a :: us)

omit [DecidableEq T] in
theorem Ended.append (front : List (StepR T)) :
    Ended t lo hi k (front ++ [.range t lo hi]) (front ++ [.index t k]) := by
  induction front with
  | nil => exact .last
  | cons a front ih => exact .cons a ih

omit [DecidableEq T] in
theorem Ended.take {ss us : List (StepR T)} (h : Ended t lo hi k ss us) (n : Nat) :
    Ended t lo hi k (ss.take n) (us.take n) := by
  induction h generalizing n with
  | refl ss => exact .refl _
  | last =>
    cases n with
    | zero => exact .refl _
    | succ n =>
      simp only [List.take_succ_cons, List.take_nil]
      exact .last
  | cons a _ ih =>
    cases n with
    | zero => exact .refl _
    | succ n =>
      simp only [List.take_succ_cons]
      exact .cons a (ih n)

omit [DecidableEq T] in
theorem Ended.length {ss us : List (StepR T)} (h : Ended t lo hi k ss us) : us.length = ss.length := by
  induction h with
  | refl => rfl
  | last => rfl
  | cons a _ ih => simp only [List.length_cons, ih]

omit [DecidableEq T] in
theorem Ended.deref {ss us : List (StepR T)} (h : Ended t lo hi k ss us) : .deref ∈ us ↔ .deref ∈ ss := by
  induction h with
  | refl => exact Iff.rfl
  | last => simp
  | cons a _ ih => simp only [List.mem_cons, ih]

omit [DecidableEq T] in
theorem Ended.head {a : StepR T} {ss us : List (StepR T)} (h : Ended t lo hi k (a :: ss) us) :
    (∃ us', us = a :: us' ∧ Ended t lo hi k ss us') ∨ (a = .range t lo hi ∧ ss = [] ∧ us = [.index t k]) := by
  cases h with
  | refl => exact .inl ⟨ss, rfl, .refl _⟩
  | last => exact .inr ⟨rfl, rfl, rfl⟩
  | cons _ h => exact .inl ⟨_, rfl, h⟩

theorem nil_left {bs : List (StepR T)} {base : RPlace T} {same : Bool}
    (h : judgeSteps tc pr base [] bs same = .disjoint) : False := by
  cases bs <;> cases same <;> simp [judgeSteps] at h

theorem nil_right {as : List (StepR T)} {base : RPlace T} {same : Bool}
    (h : judgeSteps tc pr base as [] same = .disjoint) : False := by
  cases as <;> cases same <;> simp [judgeSteps] at h

/-- Two lists of steps the judgment separates, it separates with the range one
of them ends in replaced. -/
theorem judgeSteps_ended (K : Keeps pr pr' k) (W : Within pr pr' k lo hi) :
    ∀ (as bs as' bs' : List (StepR T)) (base : RPlace T) (same same' : Bool), Ended t lo hi k as as' →
      Ended t lo hi k bs bs' → (as' = as ∨ bs' = bs) → Fresh k as → Fresh k bs → Fresh k base.steps →
      judgeSteps tc pr base as bs same = .disjoint → judgeSteps tc pr' base as' bs' same' = .disjoint
  | [], _, _, _, _, _, _, _, _, _, _, _, _, h => (nil_left h).elim
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h => (nil_right h).elim
  | a :: as, b :: bs, as', bs', base, same, same', ea, eb, one, fa, fb, fresh, h => by
    simp only [judgeSteps] at h
    obtain ⟨ha, fas⟩ := fa.cons
    obtain ⟨hb, fbs⟩ := fb.cons
    rcases ea.head with ⟨as₁, rfl, ea'⟩ | ⟨rfl, rfl, rfl⟩
    · rcases eb.head with ⟨bs₁, rfl, eb'⟩ | ⟨rfl, rfl, rfl⟩
      · have rest : ∀ same same', judgeSteps tc pr (base.extend [a]) as bs same = .disjoint →
            judgeSteps tc pr' (base.extend [a]) as₁ bs₁ same' = .disjoint := fun same same' =>
          judgeSteps_ended K W as bs as₁ bs₁ (base.extend [a]) same same' ea' eb'
            (one.imp (fun e => (List.cons.inj e).2) fun e => (List.cons.inj e).2) fas fbs (fresh.snoc ha)
        have strong := stepJudge_keeps (tc := tc) K ha hb fresh
        simp only [judgeSteps]
        cases e : stepJudge tc pr base a b with
        | identical =>
          rw [e] at h strong
          rcases strong with s | s | ⟨s, _⟩
          · cases s
          · simp only [s]
            exact rest _ _ h
          · cases s
        | transparent =>
          rw [e] at h strong
          rcases strong with s | s | ⟨_, s⟩
          · cases s
          · simp only [s]
            exact rest _ _ h
          · simp only [s]
        | separates =>
          rw [e] at strong
          rcases strong with s | s | ⟨s, _⟩
          · cases s
          · simp only [s]
          · cases s
        | overlaps =>
          rw [e] at h
          cases h
      · cases e : stepJudge tc pr base a (.range t lo hi) with
        | identical =>
          rw [e] at h
          exact (nil_right h).elim
        | transparent =>
          rw [e] at h
          exact (nil_right h).elim
        | separates =>
          simp only [judgeSteps, stepJudge_right K W ha fresh e]
        | overlaps =>
          rw [e] at h
          cases h
    · have eq : bs' = b :: bs := one.resolve_left (by simp)
      subst eq
      cases e : stepJudge tc pr base (.range t lo hi) b with
      | identical =>
        rw [e] at h
        exact (nil_left h).elim
      | transparent =>
        rw [e] at h
        exact (nil_left h).elim
      | separates =>
        simp only [judgeSteps, stepJudge_left K W hb fresh e]
      | overlaps =>
        rw [e] at h
        cases h

theorem hasDeref_ended {p p' : RPlace T} (h : Ended t lo hi k p.steps p'.steps) :
    p'.hasDeref = p.hasDeref := by
  unfold RPlace.hasDeref
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact h.deref

/-- The judgment of two places, of answers that say nothing of whether two
places are apart. -/
theorem judge_ended (K : Keeps pr pr' k) (W : Within pr pr' k lo hi) (silent : ∀ p q, pr (.apart p q) = false)
    {p p' q q' : RPlace T} (rp : p'.root = p.root) (rq : q'.root = q.root) (ep : Ended t lo hi k p.steps p'.steps)
    (eq : Ended t lo hi k q.steps q'.steps) (one : p'.steps = p.steps ∨ q'.steps = q.steps) (fp : Fresh k p.steps)
    (fq : Fresh k q.steps) (h : judge tc pr p q = .disjoint) : judge tc pr' p' q' = .disjoint := by
  unfold judge at h ⊢
  rw [rp, rq]
  by_cases root : (p.root == q.root) = true
  · rw [ite_eq_left root] at h ⊢
    exact judgeSteps_ended K W _ _ _ _ _ _ _ ep eq one fp fq (fun i m => by cases m) h
  · rw [ite_eq_right root] at h ⊢
    have roots : rootsApartFor p' q' = rootsApartFor p q := by
      unfold rootsApartFor
      rw [rp, rq, hasDeref_ended ep, hasDeref_ended eq]
    rw [roots]
    by_cases apart : rootsApartFor p q = true
    · rw [ite_eq_left apart]
    · rw [ite_eq_right apart, silent] at h
      cases h

theorem separatedBefore_ended (K : Keeps pr pr' k) (W : Within pr pr' k lo hi)
    (silent : ∀ p q, pr (.apart p q) = false) {p p' q q' : RPlace T} (rp : p'.root = p.root) (rq : q'.root = q.root)
    (ep : Ended t lo hi k p.steps p'.steps) (eq : Ended t lo hi k q.steps q'.steps)
    (one : p'.steps = p.steps ∨ q'.steps = q.steps) (fp : Fresh k p.steps) (fq : Fresh k q.steps)
    (h : separatedBefore tc pr p q = true) : separatedBefore tc pr' p' q' = true := by
  unfold separatedBefore at h ⊢
  dsimp only at h ⊢
  rw [ep.length, eq.length, rp, rq, hasDeref_ended ep, hasDeref_ended eq]
  obtain ⟨roots, judged⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨roots, beq_iff_eq.mpr ?_⟩
  exact judge_ended (p := p.take _) (q := q.take _) K W silent rp rq (ep.take _) (eq.take _)
    (one.imp (congrArg (List.take _)) (congrArg (List.take _))) (fp.take _) (fq.take _) (beq_iff_eq.mp judged)

/-- The second location is the first with the range it ends in replaced by an
index, or the first itself. -/
def LocEnded (t : T) (lo hi k : Sym) : Loc T → Loc T → Prop
  | .path p, .path p' => p'.root = p.root ∧ Ended t lo hi k p.steps p'.steps
  | .cover a u s _, .cover a' u' s' _ => a' = a ∧ u' = u ∧ Ended t lo hi k s s'
  | _, _ => False

omit [DecidableEq T] in
theorem LocEnded.refl (l : Loc T) : LocEnded t lo hi k l l := by
  cases l with
  | path p => exact ⟨rfl, .refl _⟩
  | cover a u s m => exact ⟨rfl, rfl, .refl _⟩

omit [DecidableEq T] in
theorem LocEnded.extend (l : Loc T) :
    LocEnded t lo hi k (l.extend [.range t lo hi]) (l.extend [.index t k]) := by
  cases l with
  | path p => exact ⟨rfl, .append _⟩
  | cover a u s m => exact ⟨rfl, rfl, .append _⟩

omit [DecidableEq T] in
/-- No step of the location captured `k`. -/
theorem loc_fresh {l : Loc T} (h : ∀ i ∈ l.syms, i ≠ k) :
    Fresh k l.known.steps ∧ ∀ a u s m, l = .cover a u s m → Fresh k s := by
  cases l with
  | path p => exact ⟨h, fun _ _ _ _ e => by cases e⟩
  | cover a u s m =>
    refine ⟨fun i mem => h i (List.mem_append_left _ mem), fun _ _ _ _ e => ?_⟩
    cases e
    exact fun i mem => h i (List.mem_append_right _ mem)

omit [DecidableEq T] in
theorem before_verdict {c : Bool} (h : (if c = true then PathVerdict.disjoint else .overlap) = .disjoint) :
    c = true := by
  cases c with
  | true => rfl
  | false => cases h

/-- Two locations the judgment separates, it separates with the range one of
them ends in replaced by an element of it. -/
theorem judgeLoc_ended (K : Keeps pr pr' k) (W : Within pr pr' k lo hi) (silent : ∀ p q, pr (.apart p q) = false)
    {l l' r r' : Loc T} (el : LocEnded t lo hi k l l') (er : LocEnded t lo hi k r r') (one : l' = l ∨ r' = r)
    (fl : ∀ i ∈ l.syms, i ≠ k) (fr : ∀ i ∈ r.syms, i ≠ k) (h : judgeLoc tc pr l r = .disjoint) :
    judgeLoc tc pr' l' r' = .disjoint := by
  obtain ⟨kl, sl⟩ := loc_fresh fl
  obtain ⟨kr, sr⟩ := loc_fresh fr
  cases l with
  | path p =>
    cases l' with
    | cover => exact el.elim
    | path p' =>
      cases r with
      | path q =>
        cases r' with
        | cover => exact er.elim
        | path q' =>
          refine judge_ended K W silent el.1 er.1 el.2 er.2 ?_ kl kr h
          exact one.imp (fun e => by cases e; rfl) fun e => by cases e; rfl
      | cover b u s m =>
        cases r' with
        | path => exact er.elim
        | cover b' u' s' m' =>
          obtain ⟨rfl, _, _⟩ := er
          exact ite_eq_left (separatedBefore_ended K W silent rfl el.1 (.refl _) el.2 (.inl rfl) kr kl
            (before_verdict h))
  | cover a v s m =>
    cases l' with
    | path => exact el.elim
    | cover a' v' s' m' =>
      obtain ⟨rfl, rfl, es⟩ := el
      cases r with
      | path q =>
        cases r' with
        | cover => exact er.elim
        | path q' =>
          exact ite_eq_left (separatedBefore_ended K W silent rfl er.1 (.refl _) er.2 (.inl rfl) kl kr
            (before_verdict h))
      | cover b u z n =>
        cases r' with
        | path => exact er.elim
        | cover b' u' z' n' =>
          obtain ⟨rfl, rfl, ez⟩ := er
          simp only [judgeLoc] at h ⊢
          by_cases eq : (v' == u') = true
          · rw [ite_eq_left eq] at h ⊢
            refine judgeSteps_ended K W _ _ _ _ _ _ _ es ez ?_ (sl _ _ _ _ rfl) (sr _ _ _ _ rfl) kl h
            exact one.imp (fun e => by cases e; rfl) fun e => by cases e; rfl
          · rw [ite_eq_right eq] at h ⊢
            exact ite_eq_left (separatedBefore_ended (t := t) K W silent rfl rfl (.refl _) (.refl _) (.inl rfl) kl kr
              (before_verdict h))

end CallProof
end Kernel
