module

public import Whitefoot.OwnProofs.RowComparison

/-!
# A path that ends before the comparison does [OWN-7, REF-1]

Two paths judged disjoint select places apart. A path that ends sooner than
one of the two, as the path a failed lookup was made in does, selects storage
that may lie around the places of neither or of both. What the second selects
never covers it (`Sel.clears`): either the shorter path is judged disjoint from
the second too, or the two agree up to its end and the second goes on below
(`cut_depth`).

The state's answers here are those of the store the paths were judged in,
except its answer whether two places of different roots are apart, which the
rows give for the store of each access (`RowFacts`, `RowsClear`).
-/

@[expose] public section


namespace Kernel
namespace RowComparison

open Joins

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}
  {entry now : Store} {act : ActId} {pr : Query Ty → Bool} {x y z : Sel} {p q : RPlace Ty}

/-! ## The judgment below one root asks nothing of two roots -/

/-- The answers with the one about two places left out. -/
def noApart (pr : Query Ty → Bool) (q : Query Ty) : Bool := !q.isApart && pr q

omit [DecidableEq Ty] in
theorem noApart_partIndex : partIndex (noApart pr) = partIndex pr := by
  funext base w i
  cases w <;> rfl

omit [DecidableEq Ty] in
theorem noApart_partRange : partRange (noApart pr) = partRange pr := by
  funext base w lo hi
  cases w <;> rfl

theorem noApart_step (base : RPlace Ty) (a b : StepR Ty) :
    stepJudge tc (noApart pr) base a b = stepJudge tc pr base a b := by
  cases a <;> cases b <;> first
    | rfl
    | simp only [stepJudge, noApart_partIndex, noApart_partRange]

theorem noApart_steps : ∀ (as bs : List (StepR Ty)) (base : RPlace Ty) (same : Bool),
    judgeSteps tc (noApart pr) base as bs same = judgeSteps tc pr base as bs same
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: as, b :: bs, base, same => by
    simp only [judgeSteps, noApart_step, noApart_steps as bs]

/-! ## The depth where a cut path ends -/

/-- Whether a walk that starts at elements, or not, ends at elements. -/
def endsAtElems : Bool → List (StepR Ty) → Bool
  | e, [] => e
  | _, s :: ss => endsAtElems s.selectsElems ss

omit [DecidableEq Ty] in
/-- One step goes down by a depth of its own, whatever follows it. -/
theorem suffixDepth_cons (e : Bool) (a : StepR Ty) :
    (∃ c, (e = false → 0 < c) ∧ ∀ ss, suffixDepth e (a :: ss) = (suffixDepth a.selectsElems ss).map (c + ·)) ∨
      ∀ ss, suffixDepth e (a :: ss) = none := by
  have zero : ∀ o : Option Nat, o = o.map (0 + ·) := by
    intro o
    cases o <;> simp
  cases e with
  | true =>
    cases a with
    | index t i => exact .inl ⟨0, fun h => (by cases h), fun ss => zero (suffixDepth false ss)⟩
    | range t lo hi => exact .inl ⟨0, fun h => (by cases h), fun ss => zero (suffixDepth true ss)⟩
    | measure m => exact .inl ⟨0, fun h => (by cases h), fun ss => zero (suffixDepth false ss)⟩
    | _ => exact .inr fun _ => rfl
  | false =>
    cases a with
    | deref => exact .inr fun _ => rfl
    | content => exact .inl ⟨1, fun _ => Nat.one_pos, fun _ => rfl⟩
    | field f => exact .inl ⟨1, fun _ => Nat.one_pos, fun _ => rfl⟩
    | payload v f => exact .inl ⟨1, fun _ => Nat.one_pos, fun _ => rfl⟩
    | measure m => exact .inl ⟨1, fun _ => Nat.one_pos, fun _ => rfl⟩
    | _ => exact .inl ⟨2, fun _ => Nat.succ_pos 1, fun _ => rfl⟩

omit [DecidableEq Ty] in
theorem depth_below {e : Bool} {b : StepR Ty} {bs : List (StepR Ty)} {n : Nat}
    (h : suffixDepth e (b :: bs) = some n) (one : e = false) : 0 < n := by
  rcases suffixDepth_cons e b with ⟨c, pos, eq⟩ | none_
  · rw [eq] at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Nat.lt_of_lt_of_le (pos one) (Nat.le_add_right _ _)
  · rw [none_] at h
    cases h

/-- The cut of `as` ends no deeper than `bs`, and, where it ends at one place,
less deep. -/
def EndsAbove (e : Bool) (as bs : List (StepR Ty)) : Prop :=
  ∀ m n, suffixDepth e as = some m → suffixDepth e bs = some n →
    m ≤ n ∧ (endsAtElems e as = false → m < n)

omit [DecidableEq Ty] in
theorem EndsAbove.cons {e : Bool} {a b : StepR Ty} {as bs : List (StepR Ty)}
    (same : ∀ ss, suffixDepth e (b :: ss) = suffixDepth e (a :: ss))
    (h : ∀ e, EndsAbove e as bs) : EndsAbove e (a :: as) (b :: bs) := by
  intro m n hm hn
  rw [same] at hn
  rcases suffixDepth_cons e a with ⟨c, _, eq⟩ | none_
  · rw [eq] at hm hn
    obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨le, lt⟩ := h _ m' n' hm' hn'
    exact ⟨Nat.add_le_add_left le c, fun k => Nat.add_lt_add_left (lt k) c⟩
  · rw [none_] at hm
    cases hm

omit [DecidableEq Ty] in
theorem EndsAbove.nil {e : Bool} {b : StepR Ty} {bs : List (StepR Ty)} : EndsAbove e [] (b :: bs) := by
  intro m n hm hn
  cases hm
  exact ⟨Nat.zero_le _, fun one => depth_below hn one⟩

/-- A path cut from the first of two that are disjoint is disjoint from the
second, or ends above it. -/
theorem cut_depth : ∀ (as bs : List (StepR Ty)) (base : RPlace Ty) (same : Bool) (k : Nat),
    judgeSteps tc pr base as bs same = .disjoint →
    judgeSteps tc pr base (as.take k) bs same = .disjoint ∨ ∀ e, EndsAbove e (as.take k) bs
  | [], bs, _, same, _, h => by cases bs <;> cases same <;> simp [judgeSteps] at h
  | _ :: _, [], _, _, _, h => by simp [judgeSteps] at h
  | _ :: _, _ :: _, _, _, 0, _ => .inr fun _ => EndsAbove.nil
  | a :: as, b :: bs, base, same, k + 1, h => by
    rw [List.take_succ_cons]
    cases hj : stepJudge tc pr base a b with
    | identical =>
      simp only [judgeSteps, hj] at h ⊢
      have eq := ov_identical hj
      subst eq
      exact (cut_depth as bs _ same k h).imp id fun r e => .cons (fun _ => rfl) r
    | transparent =>
      simp only [judgeSteps, hj] at h ⊢
      obtain ⟨t, i, j, shape, _, _⟩ := ov_transparent hj
      refine (cut_depth as bs _ false k h).imp id fun r e => ?_
      rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .cons (fun _ => by cases e <;> rfl) r
    | separates => exact .inl (by simp only [judgeSteps, hj])
    | overlaps => simp [judgeSteps, hj] at h

/-- The same of a path cut from the second. -/
theorem cut_depth' : ∀ (as bs : List (StepR Ty)) (base : RPlace Ty) (same : Bool) (k : Nat),
    judgeSteps tc pr base bs as same = .disjoint →
    judgeSteps tc pr base bs (as.take k) same = .disjoint ∨ ∀ e, EndsAbove e (as.take k) bs
  | [], bs, _, same, _, h => by cases bs <;> cases same <;> simp [judgeSteps] at h
  | _ :: _, [], _, _, _, h => by simp [judgeSteps] at h
  | _ :: _, _ :: _, _, _, 0, _ => .inr fun _ => EndsAbove.nil
  | a :: as, b :: bs, base, same, k + 1, h => by
    rw [List.take_succ_cons]
    cases hj : stepJudge tc pr base b a with
    | identical =>
      simp only [judgeSteps, hj] at h ⊢
      have eq := ov_identical hj
      subst eq
      exact (cut_depth' as bs _ same k h).imp id fun r e => .cons (fun _ => rfl) r
    | transparent =>
      simp only [judgeSteps, hj] at h ⊢
      obtain ⟨t, i, j, shape, _, _⟩ := ov_transparent hj
      refine (cut_depth' as bs _ false k h).imp id fun r e => ?_
      rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .cons (fun _ => by cases e <;> rfl) r
    | separates => exact .inl (by simp only [judgeSteps, hj])
    | overlaps => simp [judgeSteps, hj] at h

/-! ## What clears a selection's storage -/

theorem walk_kind {s : List (StepR Ty)} (hd : .deref ∉ s)
    (he : s.foldl (ovStep tc val now) (some x) = some y) : y.base?.isSome = endsAtElems x.base?.isSome s := by
  induction s generalizing x with
  | nil => cases he; rfl
  | cons a s ih =>
    rw [List.foldl_cons] at he
    cases step : ovStep tc val now (some x) a with
    | none => rw [step, ov_none] at he; cases he
    | some w =>
      rw [step] at he
      rw [ov_step_some] at step
      have kind := ov_step_kind (fun e => hd (by simp [e])) step
      rw [ih (fun h => hd (List.mem_cons_of_mem _ h)) he, kind]
      rfl

theorem clears_iff : x.clears y ↔ ∀ w, ovCell (some x) w → w.strikes y.storage = false := by
  constructor
  · intro h w hw
    refine ov_outside_of fun nf => ?_
    cases c : w.covers y.storage with
    | false => rfl
    | true => exact (ov_holds_iff.mpr ⟨w, hw, c⟩).symm.trans (h ((ov_frozen_covers c).trans nf))
  · intro h nf
    cases c : x.holds y.storage with
    | false => rfl
    | true =>
      obtain ⟨w, hw, cov⟩ := ov_holds_iff.mp c
      have out := (ov_frozen_covers cov).symm.trans nf
      exact cov.symm.trans (ov_unfrozen out (h w hw))

theorem clears_places (h : x.clears y) : ∀ w ∈ x.places, w.strikes y.storage = false :=
  fun w hw => clears_iff.mp h w (.inl hw)

theorem clears_of_apart (h : x.Apart y) : x.clears y := by
  refine clears_iff.mpr fun w hw => ?_
  obtain ⟨a, ha, haw⟩ := ov_cell_reach hw
  refine ov_strikes_under ?_ haw
  cases y with
  | one p => exact ov_clear_strikes (h.1 a ha p List.mem_cons_self)
  | elems b es => exact h.2.1 a ha b rfl

theorem clears_of_depth (hx : SibsO (some x)) (h : y.storage.path.length < x.pathDepth) : x.clears y := by
  refine clears_iff.mpr fun w hw => ov_outside_of fun _ => ?_
  apply ov_no_cover
  rw [ov_cell_depth hx hw]
  exact h

theorem clears_frozen (hx : SibsO (some x)) (fx : x.inFrozen = true) : x.clears y := by
  refine clears_iff.mpr fun w hw => ?_
  simp [Place.strikes, ov_cell_frozen hx hw, fx]

/-- What lies under an enclosed selection lies under the outer one, the number
of selected entries included. -/
theorem cell_under {u : Sel} (enc : Encloses (some u) x.places x.base?) {w : Place}
    (hw : ovCell (some x) w) (nf : w.root.isFrozen = false) : Under (some u) w := by
  cases x with
  | one p =>
    rw [ov_cell_one.mp hw] at nf ⊢
    exact enc.1 p List.mem_cons_self nf
  | elems b es =>
    rcases ov_cell_elems.mp hw with hw | ⟨map, n, rfl⟩
    · exact enc.1 w hw nf
    · rcases enc.2 b rfl nf with ⟨a, ha, cov⟩ | ⟨z, es', eq, hp, hk⟩
      · exact ⟨a, ha, ov_covers_trans cov (ov_covers_below b.toPlace _)⟩
      · cases eq
        rw [← hp]
        exact ⟨_, ov_cell_elems.mpr (.inr ⟨hk.trans map, n, rfl⟩), ov_covers_refl _⟩

theorem clears_under {u : Sel} (h : u.clears y) (enc : Encloses (some u) x.places x.base?) :
    x.clears y := by
  refine clears_iff.mpr fun w hw => ov_outside_of fun nf => ?_
  obtain ⟨a, ha, haw⟩ := cell_under enc hw nf
  exact ov_unfrozen nf (ov_strikes_under (clears_iff.mp h a ha) haw)

/-- Places below a selection reach below its storage. -/
theorem clears_below (hy : SibsO (some y)) (hx : SibsO (some x)) (hz : SibsO (some z))
    (enc : Encloses (some z) y.places y.base?) (nf : y.inFrozen = false) (deep : y.storage.path.length < x.pathDepth) : x.clears z := by
  refine clears_of_depth hx (Nat.lt_of_le_of_lt ?_ deep)
  have under : ∀ {w : Place}, Under (some z) w → z.storage.path.length ≤ w.path.length := by
    rintro w ⟨a, ha, haw⟩
    refine Nat.le_trans ?_ (ov_covers_iff.mp haw).2.length_le
    rw [ov_cell_depth hz ha]
    cases z with
    | one => exact Nat.le_refl _
    | elems b es => exact Nat.le_add_right _ _
  cases y with
  | one q => exact under (enc.1 q List.mem_cons_self nf)
  | elems b es =>
    rcases enc.2 b rfl nf with h | ⟨_, _, e, hp, _⟩
    · exact under h
    · cases e
      simp only [Sel.storage, hp, Nat.le_refl]

/-- Two walks from one selection, the first ending above the second. -/
theorem clears_of_ends {s t : List (StepR Ty)} {u : Sel} (hwf : rangesWellFormed now = true)
    (hu : SibsO (some u)) (hs : .deref ∉ s) (ht : .deref ∉ t)
    (hz : s.foldl (ovStep tc val now) (some u) = some z) (hy : t.foldl (ovStep tc val now) (some u) = some y)
    (h : EndsAbove u.base?.isSome s t) : y.clears z := by
  intro nz
  by_cases ny : y.inFrozen = true
  ·
    have sy := ov_sibs_fold (tc := tc) (val := val) hwf t hu
    rw [hy] at sy
    exact clears_frozen (y := z) sy ny nz
  have ny := Bool.eq_false_iff.mpr ny
  obtain ⟨_, m, hm, lz⟩ := ov_suffixDepth hwf hu hs hz nz
  obtain ⟨sy, n, hn, ly⟩ := ov_suffixDepth hwf hu ht hy ny
  obtain ⟨le, lt⟩ := h m n hm hn
  have kind := walk_kind hs hz
  refine clears_of_depth (y := z) sy ?_ nz
  rw [ly]
  cases z with
  | one q =>
    have less := lt kind.symm
    change q.path.length = _ at lz
    change q.path.length < _
    omega
  | elems b es =>
    change b.path.length + 2 = _ at lz
    change b.path.length < _
    omega

/-! ## The comparison with the rows' answers -/

/-- What a comparison at an access takes: the state's answers in the store they
were given in, and the rows' answer whether two places of different roots are
apart in the store of the access. -/
structure RowFacts (tc : TypeCells Ty) (pr : Query Ty → Bool) (val : Valuation) (entry now : Store)
    (act : ActId) : Prop where
  cells : LawfulCells tc
  held : heldWellFormed now act = true
  answers : ∀ q, q.isApart = false → pr q = true → q.holds tc val entry act = true
  apart : ∀ p q x y, pr (.apart p q) = true → Cut tc val now act p x → Cut tc val now act q y → x.Apart y

/-- The rows' answer of a path that ends sooner than one of the two: what the
other selects clears the storage it selects. The longer path need select
nothing. -/
def RowsClear (tc : TypeCells Ty) (pr : Query Ty → Bool) (val : Valuation) (now : Store) (act : ActId) : Prop :=
  ∀ p q k z y, pr (.apart p q) = true ∨ pr (.apart q p) = true →
    concretize tc val now act (p.take k) = some z → Cut tc val now act (p.take k) z → Cut tc val now act q y →
    y.clears z

omit [DecidableEq Ty] in
theorem Facts.rows (f : Facts tc pr val entry now act) : RowFacts tc pr val entry now act :=
  ⟨f.cells, f.held, fun q no yes => (Query.answer_nonapart no).symm.trans (f.answers q yes), f.apart⟩

omit [DecidableEq Ty] in
theorem RowFacts.ranges (f : RowFacts tc pr val entry now act) : rangesWellFormed now = true :=
  (Bool.and_eq_true_iff.mp f.held).2

omit [DecidableEq Ty] in
theorem RowFacts.below (f : RowFacts tc pr val entry now act) : Facts tc (noApart pr) val entry now act := by
  refine ⟨f.cells, f.held, fun q hq => ?_, fun p q x y h => ?_⟩
  · obtain ⟨no, yes⟩ := Bool.and_eq_true_iff.mp hq
    exact Query.answer_of_holds (f.answers q (by simpa using no) yes)
  · exact absurd (Bool.and_eq_true_iff.mp h).1 (by simp [Query.isApart])

/-- A disjoint pair is one below one root or of roots that are apart, or the
rows say it. -/
theorem judge_noApart (h : judge tc pr p q = .disjoint) :
    judge tc (noApart pr) p q = .disjoint ∨ pr (.apart p q) = true := by
  unfold judge at h ⊢
  split at h
  · rename_i root
    rw [ite_eq_left root, noApart_steps]
    exact .inl h
  · rename_i root
    rw [ite_eq_right root]
    split at h
    · rename_i apart
      rw [ite_eq_left apart]
      exact .inl rfl
    · split at h
      · rename_i says
        exact .inr says
      · cases h

theorem RowFacts.disjoint (f : RowFacts tc pr val entry now act) (hx : Cut tc val now act p x)
    (hy : Cut tc val now act q y) (hj : judge tc pr p q = .disjoint) : x.Apart y := by
  rcases judge_noApart hj with h | h
  · exact f.below.separate hx hy h
  · exact f.apart p q x y h hx hy

theorem RowFacts.either (f : RowFacts tc pr val entry now act) (hx : Cut tc val now act p x)
    (hy : Cut tc val now act q y) (hj : judge tc pr p q = .disjoint ∨ judge tc pr q p = .disjoint) :
    x.Apart y := by
  rcases hj with h | h
  · exact f.disjoint hx hy h
  · exact (f.disjoint hy hx h).swap

theorem hasDeref_take (h : ∀ s ∈ p.steps, s ≠ .deref) (k : Nat) : (p.take k).hasDeref = false := by
  cases e : (p.take k).hasDeref with
  | false => rfl
  | true =>
    have mem : StepR.deref ∈ p.steps.take k := List.contains_iff_mem.mp e
    exact absurd rfl (h _ (List.mem_of_mem_take mem))

/-- What a path selects never covers the storage a cut of a path disjoint from
it selects. -/
theorem RowFacts.cut_clears (f : RowFacts tc pr val entry now act) (g : RowsClear tc pr val now act) {k : Nat}
    (hz : concretize tc val now act (p.take k) = some z) (cz : Cut tc val now act (p.take k) z)
    (hy : Cut tc val now act q y) (hj : judge tc pr p q = .disjoint ∨ judge tc pr q p = .disjoint) :
    y.clears z := by
  obtain ⟨dz, _, _⟩ := cz.facts
  obtain ⟨dy, ey, _⟩ := hy.facts
  by_cases roots : p.root = q.root
  · have down : judge tc pr (p.take k) q = .disjoint ∨ judge tc pr q (p.take k) = .disjoint ∨
        ∀ e, EndsAbove e (p.steps.take k) q.steps := by
      rcases hj with h | h
      · have r : (p.root == q.root) = true := beq_iff_eq.mpr roots
        unfold judge at h
        rw [ite_eq_left r] at h
        rcases cut_depth p.steps q.steps _ true k h with h | h
        · refine .inl ?_
          unfold judge
          exact (ite_eq_left r).trans h
        · exact .inr (.inr h)
      · have r : (q.root == p.root) = true := beq_iff_eq.mpr roots.symm
        unfold judge at h
        rw [ite_eq_left r] at h
        rcases cut_depth' p.steps q.steps _ true k h with h | h
        · refine .inr (.inl ?_)
          unfold judge
          exact (ite_eq_left r).trans h
        · exact .inr (.inr h)
    rcases down with h | h | h
    · exact clears_of_apart (f.either cz hy (.inl h)).swap
    · exact clears_of_apart (f.either cz hy (.inr h)).swap
    · obtain ⟨v, hv⟩ := present ey
      rw [hv] at ey
      rw [ov_conc_fold] at hz hv
      cases hu : rootSel now act p.root with
      | none =>
        rw [show (p.take k).root = p.root from rfl, hu, ov_none] at hz
        cases hz
      | some u =>
        rw [show (p.take k).root = p.root from rfl, hu] at hz
        rw [← roots, hu] at hv
        have start := (ov_root_sibs (act := act) f.ranges p.root).1
        rw [hu] at start
        have hs : StepR.deref ∉ (p.take k).steps := fun m => dz _ m rfl
        have ht : StepR.deref ∉ q.steps := fun m => dy _ m rfl
        exact clears_under (clears_of_ends f.ranges start hs ht hz hv (h _)) ey.outside
  · rcases hj with h | h
    · rcases judge_noApart h with h | h
      · unfold judge at h
        rw [ite_eq_right (fun e => roots (beq_iff_eq.mp e))] at h
        split at h
        · rename_i apart
          have apart' : rootsApartFor (p.take k) q = true := by
            obtain ⟨r, dp, dq⟩ := ov_rootsApartFor apart
            have hq : q.hasDeref = false := by
              have := hasDeref_take (p := q) dq q.steps.length
              simpa [RPlace.take] using this
            unfold rootsApartFor
            rw [hasDeref_take dp, hq]
            simpa [RPlace.take] using r
          refine clears_of_apart (f.either cz hy (.inl ?_)).swap
          unfold judge
          have roots' : ¬ ((p.take k).root == q.root) = true := fun e => roots (beq_iff_eq.mp e)
          rw [ite_eq_right roots', ite_eq_left apart']
        · rename_i no
          split at h
          · rename_i says
            exact absurd (Bool.and_eq_true_iff.mp says).1 (by simp [Query.isApart])
          · cases h
      · exact g p q k z y (.inl h) hz cz hy
    · rcases judge_noApart h with h | h
      · unfold judge at h
        rw [ite_eq_right (fun e => roots (beq_iff_eq.mp e).symm)] at h
        split at h
        · rename_i apart
          have apart' : rootsApartFor q (p.take k) = true := by
            obtain ⟨r, dq, dp⟩ := ov_rootsApartFor apart
            have hq : q.hasDeref = false := by
              have := hasDeref_take (p := q) dq q.steps.length
              simpa [RPlace.take] using this
            unfold rootsApartFor
            rw [hasDeref_take dp, hq]
            simpa [RPlace.take] using r
          refine clears_of_apart (f.either cz hy (.inr ?_)).swap
          unfold judge
          have roots' : ¬ (q.root == (p.take k).root) = true := fun e => roots (beq_iff_eq.mp e).symm
          rw [ite_eq_right roots', ite_eq_left apart']
        · rename_i no
          split at h
          · rename_i says
            exact absurd (Bool.and_eq_true_iff.mp says).1 (by simp [Query.isApart])
          · cases h
      · exact g p q k z y (.inr h) hz cz hy

end RowComparison
end Kernel
