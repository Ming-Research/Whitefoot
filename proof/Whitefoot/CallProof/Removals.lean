module

public import Whitefoot.CallProof.Walks
public import Whitefoot.ViewsProof.Overlap

/-!
# What a write of a window's last elements is judged apart from [WIN-2, EFF-5]

A row that takes elements from a window names its last or its filled part,
and [WIN-2]'s fixed answers separate those parts from no element, range or
page of the window. So where a call judged a path that ends in one of them
apart from another, what a reference formed along the other selects lies
nowhere below the window and is no range of its elements, an empty range
included (`removed_outside`). The judgment gives it, and not the places the
part selects: an element past the last and an empty range share none of them.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Joins RowComparison

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation} {st entry : Store} {act : ActId}
  {pr : Query T → Bool} {targets : Nat × String → Option Sel}

/-! ## The judgment of the steps -/

/-- A part that holds the last element overlaps every step that is no part and
no measure. -/
theorem part_meets {base : RPlace T} {a : StepR T} {t : T} {p : WinPart} (ha : a.isNamed = false)
    (hp : p.holdsLast = true) :
    stepJudge tc pr base a (.part t p) = .overlaps ∧ stepJudge tc pr base (.part t p) a = .overlaps := by
  have ne : a ≠ .part t p := by
    rintro rfl
    cases ha
  constructor
  · unfold stepJudge
    rw [ite_eq_right (fun e => ne (beq_iff_eq.mp e))]
    by_cases one : typesDiffer a (.part t p) = true
    · rw [ite_eq_left one]
    · rw [ite_eq_right one]
      split
      · rfl
      · cases a <;> cases p <;> first
          | rfl
          | (cases ha; done)
          | (cases hp; done)
  · unfold stepJudge
    rw [ite_eq_right (fun e => ne (beq_iff_eq.mp e).symm)]
    by_cases one : typesDiffer (.part t p) a = true
    · rw [ite_eq_left one]
    · rw [ite_eq_right one]
      split
      · rfl
      · cases a <;> cases p <;> first
          | rfl
          | (cases ha; done)
          | (cases hp; done)

/-- The first steps end no deeper in storage than the second. -/
def NoDeeper (e : Bool) (as bs : List (StepR T)) : Prop :=
  ∀ m n, suffixDepth e as = some m → suffixDepth e bs = some n → m ≤ n

omit [DecidableEq T] in
theorem NoDeeper.nil {e : Bool} {bs : List (StepR T)} : NoDeeper e [] bs := by
  intro m n hm _
  cases hm
  exact Nat.zero_le _

omit [DecidableEq T] in
theorem NoDeeper.cons {e : Bool} {a b : StepR T} {as bs : List (StepR T)}
    (same : ∀ ss, suffixDepth e (b :: ss) = suffixDepth e (a :: ss)) (h : ∀ e, NoDeeper e as bs) :
    NoDeeper e (a :: as) (b :: bs) := by
  intro m n hm hn
  rw [same] at hn
  rcases suffixDepth_cons e a with ⟨c, _, eq⟩ | none_
  · rw [eq] at hm hn
    obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.mp hn
    exact Nat.add_le_add_left (h _ m' n' hm' hn') c
  · rw [none_] at hm
    cases hm

omit [DecidableEq T] in
theorem plain_tail {a : StepR T} {as : List (StepR T)} (h : PlainSteps (a :: as)) : PlainSteps as :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Steps judged disjoint from a path to a window's last elements are disjoint
from the path to the window, or their plain beginning ends no deeper than it. -/
theorem part_depth {t : T} {p : WinPart} (hp : p.holdsLast = true) :
    ∀ (as bs : List (StepR T)) (base : RPlace T) (same : Bool) (k : Nat), PlainSteps (as.take k) →
      judgeSteps tc pr base as (bs ++ [.part t p]) same = .disjoint →
      judgeSteps tc pr base as bs same = .disjoint ∨
        (k ≤ bs.length ∧ k < as.length ∧ ∀ e, NoDeeper e (as.take k) bs)
  | [], bs, _, same, _, _, h => by cases bs <;> simp [judgeSteps] at h
  | _ :: _, bs, _, _, 0, _, _ => .inr ⟨Nat.zero_le _, by simp, fun _ => NoDeeper.nil⟩
  | a :: as, [], base, same, k + 1, plain, h => by
    have meets := (part_meets (tc := tc) (pr := pr) (base := base) (t := t)
      (plain a (by simp)) hp).1
    simp [judgeSteps, meets] at h
  | a :: as, b :: bs, base, same, k + 1, plain, h => by
    rw [List.cons_append] at h
    rw [List.take_succ_cons] at plain ⊢
    have rest := plain_tail plain
    cases hj : stepJudge tc pr base a b with
    | identical =>
      simp only [judgeSteps, hj] at h ⊢
      have eq := ov_identical hj
      subst eq
      exact (part_depth hp as bs _ same k rest h).imp id fun ⟨l, l', r⟩ =>
        ⟨Nat.succ_le_succ l, Nat.succ_lt_succ l', fun e => .cons (fun _ => rfl) r⟩
    | transparent =>
      simp only [judgeSteps, hj] at h ⊢
      obtain ⟨u, i, j, shape, _, _⟩ := ov_transparent hj
      refine (part_depth hp as bs _ false k rest h).imp id fun ⟨l, l', r⟩ =>
        ⟨Nat.succ_le_succ l, Nat.succ_lt_succ l', fun e => ?_⟩
      rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .cons (fun _ => by cases e <;> rfl) r
    | separates => exact .inl (by simp only [judgeSteps, hj])
    | overlaps => simp [judgeSteps, hj] at h

/-- `part_depth` with the two paths in the other order. -/
theorem part_depth' {t : T} {p : WinPart} (hp : p.holdsLast = true) :
    ∀ (as bs : List (StepR T)) (base : RPlace T) (same : Bool) (k : Nat), PlainSteps (as.take k) →
      judgeSteps tc pr base (bs ++ [.part t p]) as same = .disjoint →
      judgeSteps tc pr base bs as same = .disjoint ∨
        (k ≤ bs.length ∧ k < as.length ∧ ∀ e, NoDeeper e (as.take k) bs)
  | [], bs, _, same, _, _, h => by cases bs <;> simp [judgeSteps] at h
  | _ :: _, bs, _, _, 0, _, _ => .inr ⟨Nat.zero_le _, by simp, fun _ => NoDeeper.nil⟩
  | a :: as, [], base, same, k + 1, plain, h => by
    have meets := (part_meets (tc := tc) (pr := pr) (base := base) (t := t)
      (plain a (by simp)) hp).2
    simp [judgeSteps, meets] at h
  | a :: as, b :: bs, base, same, k + 1, plain, h => by
    rw [List.cons_append] at h
    rw [List.take_succ_cons] at plain ⊢
    have rest := plain_tail plain
    cases hj : stepJudge tc pr base b a with
    | identical =>
      simp only [judgeSteps, hj] at h ⊢
      have eq := ov_identical hj
      subst eq
      exact (part_depth' hp as bs _ same k rest h).imp id fun ⟨l, l', r⟩ =>
        ⟨Nat.succ_le_succ l, Nat.succ_lt_succ l', fun e => .cons (fun _ => rfl) r⟩
    | transparent =>
      simp only [judgeSteps, hj] at h ⊢
      obtain ⟨u, i, j, shape, _, _⟩ := ov_transparent hj
      refine (part_depth' hp as bs _ false k rest h).imp id fun ⟨l, l', r⟩ =>
        ⟨Nat.succ_le_succ l, Nat.succ_lt_succ l', fun e => ?_⟩
      rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .cons (fun _ => by cases e <;> rfl) r
    | separates => exact .inl (by simp only [judgeSteps, hj])
    | overlaps => simp [judgeSteps, hj] at h

/-! ## Selections outside a storage -/

theorem outside_of_clears {z : Sel} {w : Place} (nf : w.root.isFrozen = false) (h : (Sel.one w).clears z) :
    z.Outside w := by
  have c : w.covers z.storage = false := ov_unfrozen nf (clears_iff.mp h w (ov_cell_one.mpr rfl))
  refine ⟨fun yes => ?_, fun b hb e => ?_⟩
  · rw [c] at yes
    cases yes
  · cases z with
    | one => cases hb
    | elems b' es =>
      cases hb
      rw [show (Sel.elems b es).storage = w from e, ov_covers_refl] at c
      cases c

theorem outside_of_apart {z : Sel} {w : Place} (nf : w.root.isFrozen = false) (h : z.Apart (.one w)) : z.Outside w :=
  outside_of_clears nf (clears_of_apart h.swap)

theorem outside_of_le {z : Sel} {w : Place} (h : z.pathDepth ≤ w.path.length) : z.Outside w := by
  cases z with
  | one q =>
    refine ⟨fun yes => ?_, fun _ hb => by cases hb⟩
    obtain ⟨root, pre⟩ := ov_covers_iff.mp yes
    have eq : w.path = q.path := pre.eq_of_length (Nat.le_antisymm pre.length_le h)
    show q = w
    cases q
    cases w
    cases root
    cases eq
    rfl
  | elems b es =>
    have lt : b.path.length < w.path.length := Nat.lt_of_lt_of_le (by simp [Sel.pathDepth]) h
    refine ⟨fun yes => ?_, fun b' hb e => ?_⟩
    · rw [show (Sel.elems b es).storage = b.toPlace from rfl, ov_no_cover lt] at yes
      cases yes
    · cases hb
      rw [e] at lt
      exact absurd lt (Nat.lt_irrefl _)

/-- Two walks from one selection, the first no deeper than the second, which
ends at one place. -/
theorem outside_of_depth {s t : List (StepR T)} {u z : Sel} {w : Place} (hwf : rangesWellFormed st = true)
    (hu : SibsO (some u)) (hs : .deref ∉ s) (ht : .deref ∉ t)
    (hz : s.foldl (ovStep tc val st) (some u) = some z)
    (hy : t.foldl (ovStep tc val st) (some u) = some (.one w)) (nf : w.root.isFrozen = false)
    (h : NoDeeper u.base?.isSome s t) : z.Outside w := by
  by_cases nz : z.inFrozen = true
  · have other : w.root ≠ z.storage.root := by
      intro e
      rw [e, show z.storage.root.isFrozen = true from nz] at nf
      cases nf
    refine ⟨fun yes => absurd (ov_covers_iff.mp yes).1.symm other, fun b hb e => other ?_⟩
    cases z with
    | one => cases hb
    | elems b' es =>
      cases hb
      exact congrArg Place.root e.symm
  obtain ⟨_, m, hm, lz⟩ := ov_suffixDepth hwf hu hs hz (Bool.eq_false_iff.mpr nz)
  obtain ⟨_, n, hn, lw⟩ := ov_suffixDepth hwf hu ht hy nf
  have le := h m n hm hn
  have lw : w.path.length = u.pathDepth + n := lw
  exact outside_of_le (by omega)

/-! ## A path that goes on from the window's storage -/

theorem one_holds (w : Place) : (Sel.one w).holds w = true :=
  ov_holds_iff.mpr ⟨w, ov_cell_one.mpr rfl, ov_covers_refl w⟩

theorem clears_self {w : Place} (nf : w.root.isFrozen = false) (h : (Sel.one w).clears (.one w)) : False := by
  have no : (Sel.one w).holds w = false := h nf
  rw [one_holds] at no
  cases no

omit [DecidableEq T] in
/-- A step from one place ends deeper than the place. -/
theorem depth_snoc {a : StepR T} (ha : a ≠ .deref) : ∀ (as : List (StepR T)) (e : Bool) (m : Nat),
    endsAtElems e as = false → suffixDepth e as = some m → ∃ c, 0 < c ∧ suffixDepth e (as ++ [a]) = some (m + c)
  | [], e, m, single, h => by
    have single : e = false := single
    subst single
    cases h
    cases a <;> first
      | exact absurd rfl ha
      | exact ⟨1, Nat.one_pos, rfl⟩
      | exact ⟨2, Nat.succ_pos 1, rfl⟩
  | b :: as, e, m, single, h => by
    rcases suffixDepth_cons e b with ⟨c, _, eq⟩ | none_
    · rw [eq] at h
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨d, pos, deep⟩ := depth_snoc ha as b.selectsElems n single hn
      refine ⟨d, pos, ?_⟩
      rw [List.cons_append, eq, deep]
      exact congrArg some (Nat.add_assoc c n d).symm
    · rw [none_] at h
      cases h

/-- Two walks from one selection to one place: a step that goes on from the
first ends deeper than the second. -/
theorem crossing_deeper {s t : List (StepR T)} {a : StepR T} {u : Sel} {w : Place} (hwf : rangesWellFormed st = true)
    (hu : SibsO (some u)) (hs : .deref ∉ s) (ht : .deref ∉ t) (ha : a ≠ .deref)
    (hz : s.foldl (ovStep tc val st) (some u) = some (.one w))
    (hy : t.foldl (ovStep tc val st) (some u) = some (.one w)) (nf : w.root.isFrozen = false)
    (h : NoDeeper u.base?.isSome (s ++ [a]) t) : False := by
  obtain ⟨_, m, hm, lz⟩ := ov_suffixDepth hwf hu hs hz nf
  obtain ⟨_, n, hn, lw⟩ := ov_suffixDepth hwf hu ht hy nf
  obtain ⟨c, pos, deep⟩ := depth_snoc ha s _ m (walk_kind hs hz).symm hm
  have le := h _ n deep hn
  have same : u.pathDepth + m = u.pathDepth + n := lz.symm.trans lw
  omega

/-! ## The rows' answers -/

/-- What the rows' answer that a path is apart from one to a window's last
elements says of a store, of a window outside frozen values, whose elements no
step removes: a plain beginning of the path selects outside the window, the
whole of a plain path selects apart from it, and no plain step of the path goes
on from the window's storage, whatever that holds. -/
def RowsRemoved (tc : TypeCells T) (pr : Query T → Bool) (val : Valuation) (now : Store) (act : ActId) : Prop :=
  ∀ (p q : RPlace T) (t : T) (a : WinPart) (w : Place), a.holdsLast = true →
    (pr (.apart p (q.extend [.part t a])) = true ∨ pr (.apart (q.extend [.part t a]) p) = true) →
    w.root.isFrozen = false → concretize tc val now act q = some (.one w) → Cut tc val now act q (.one w) →
    (∀ k z, PlainSteps (p.steps.take k) → concretize tc val now act (p.take k) = some z →
      Cut tc val now act (p.take k) z → z.Outside w) ∧
    (∀ x, PlainSteps p.steps → Cut tc val now act p x → x.Apart (.one w)) ∧
      ∀ k, k < p.steps.length → PlainSteps (p.steps.take (k + 1)) →
        concretize tc val now act (p.take k) = some (.one w) → ¬ Cut tc val now act (p.take k) (.one w)

/-! ## Two paths -/

theorem extend_deref {q : RPlace T} {t : T} {a : WinPart} (h : (q.extend [.part t a]).hasDeref = false) :
    q.hasDeref = false :=
  deref_of.mpr fun mem => deref_of.mp h (List.mem_append_left _ mem)

/-- A path judged disjoint from one to a window's last elements is judged
disjoint from the window's, or a plain beginning of it ends no deeper on the
same root, or the rows say it. -/
theorem part_judge {p q : RPlace T} {t : T} {a : WinPart} {k : Nat} (ha : a.holdsLast = true)
    (plain : PlainSteps (p.steps.take k))
    (hj : judge tc pr p (q.extend [.part t a]) = .disjoint ∨ judge tc pr (q.extend [.part t a]) p = .disjoint) :
    (judge tc pr p q = .disjoint ∨ judge tc pr q p = .disjoint) ∨
      (p.root = q.root ∧ k ≤ q.steps.length ∧ k < p.steps.length ∧ ∀ e, NoDeeper e (p.steps.take k) q.steps) ∨
      (pr (.apart p (q.extend [.part t a])) = true ∨ pr (.apart (q.extend [.part t a]) p) = true) := by
  have root' : (q.extend [.part t a]).root = q.root := rfl
  have steps' : (q.extend [.part t a]).steps = q.steps ++ [.part t a] := rfl
  rcases hj with h | h
  · unfold judge at h
    by_cases roots : (p.root == q.root) = true
    · rw [root', ite_eq_left roots, steps'] at h
      rcases part_depth ha _ _ _ _ k plain h with h | h
      · refine .inl (.inl ?_)
        unfold judge
        rw [ite_eq_left roots]
        exact h
      · exact .inr (.inl ⟨beq_iff_eq.mp roots, h⟩)
    · rw [root', ite_eq_right roots] at h
      split at h
      · rename_i apart
        refine .inl (.inl ?_)
        unfold judge
        have apart' : rootsApartFor p q = true := by
          unfold rootsApartFor at apart ⊢
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at apart ⊢
          exact ⟨apart.1, extend_deref apart.2⟩
        rw [ite_eq_right roots, ite_eq_left apart']
      · split at h
        · rename_i says
          exact .inr (.inr (.inl says))
        · cases h
  · unfold judge at h
    by_cases roots : (q.root == p.root) = true
    · rw [root', ite_eq_left roots, steps'] at h
      rcases part_depth' ha _ _ _ _ k plain h with h | h
      · refine .inl (.inr ?_)
        unfold judge
        rw [ite_eq_left roots]
        exact h
      · exact .inr (.inl ⟨(beq_iff_eq.mp roots).symm, h⟩)
    · rw [root', ite_eq_right roots] at h
      split at h
      · rename_i apart
        refine .inl (.inr ?_)
        unfold judge
        have apart' : rootsApartFor q p = true := by
          unfold rootsApartFor at apart ⊢
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at apart ⊢
          exact ⟨⟨apart.1.1, extend_deref apart.1.2⟩, apart.2⟩
        rw [ite_eq_right roots, ite_eq_left apart']
      · split at h
        · rename_i says
          exact .inr (.inr (.inr says))
        · cases h

/-- What a place that meets its conditions selects from its root. -/
theorem rooted_walk {p : RPlace T} {x : Sel} (hx : concretize tc val st act p = some x) :
    ∃ u, rootSel st act p.root = some u ∧ p.steps.foldl (ovStep tc val st) (some u) = some x := by
  rw [ov_conc_fold] at hx
  cases hu : rootSel st act p.root with
  | none =>
    rw [hu, ov_none] at hx
    cases hx
  | some u =>
    rw [hu] at hx
    exact ⟨u, rfl, hx⟩

/-- Two paths of one root, a beginning of the first no deeper than the second. -/
theorem outside_of_root {p q : RPlace T} {k : Nat} {z : Sel} {w : Place} (hwf : rangesWellFormed st = true)
    (roots : p.root = q.root) (hz : concretize tc val st act (p.take k) = some z)
    (cz : Cut tc val st act (p.take k) z) (hw : concretize tc val st act q = some (.one w))
    (cw : Cut tc val st act q (.one w)) (nf : w.root.isFrozen = false)
    (h : ∀ e, NoDeeper e (p.steps.take k) q.steps) : z.Outside w := by
  obtain ⟨u, hu, wz⟩ := rooted_walk hz
  obtain ⟨u', hu', ww⟩ := rooted_walk hw
  have same : u = u' := by
    rw [show (p.take k).root = p.root from rfl, roots] at hu
    exact Option.some.inj (hu.symm.trans hu')
  subst same
  have sibs := (ov_root_sibs (act := act) hwf q.root).1
  rw [hu'] at sibs
  exact outside_of_depth hwf sibs (fun m => cz.facts.1 _ m rfl) (fun m => cw.facts.1 _ m rfl) wz ww nf (h _)

/-- A path the judgment separates from one to a window's last elements takes no
step from the window's storage. -/
theorem place_crossing (facts : RowFacts tc pr val entry st act) (rows : RowsClear tc pr val st act)
    (gone : RowsRemoved tc pr val st act) {p q : RPlace T} {k : Nat} {t : T} {a : WinPart} {w : Place}
    (ha : a.holdsLast = true) (lt : k < p.steps.length) (nd : .deref ∉ p.steps) (plain : PlainSteps (p.steps.take (k + 1)))
    (hj : judge tc pr p (q.extend [.part t a]) = .disjoint ∨ judge tc pr (q.extend [.part t a]) p = .disjoint)
    (hz : concretize tc val st act (p.take k) = some (.one w)) (cz : Cut tc val st act (p.take k) (.one w))
    (hw : concretize tc val st act q = some (.one w)) (cw : Cut tc val st act q (.one w))
    (nf : w.root.isFrozen = false) : False := by
  rcases part_judge ha plain hj with h | ⟨roots, _, _, h⟩ | h
  · exact clears_self nf (facts.cut_clears rows hz cz cw h)
  · obtain ⟨u, hu, wz⟩ := rooted_walk hz
    obtain ⟨u', hu', ww⟩ := rooted_walk hw
    have same : u = u' := by
      rw [show (p.take k).root = p.root from rfl, roots] at hu
      exact Option.some.inj (hu.symm.trans hu')
    subst same
    have sibs := (ov_root_sibs (act := act) facts.ranges q.root).1
    rw [hu'] at sibs
    have next : p.steps.take (k + 1) = p.steps.take k ++ [p.steps[k]] := List.take_succ_eq_append_getElem lt
    have deeper := h u.base?.isSome
    rw [next] at deeper
    exact crossing_deeper (s := p.steps.take k) facts.ranges sibs (fun m => cz.facts.1 _ m rfl)
      (fun m => cw.facts.1 _ m rfl) (fun e => nd (e ▸ List.getElem_mem lt)) wz ww nf deeper
  · exact (gone p q t a w ha h nf hw cw).2.2 k lt plain hz cz

/-- The whole of a plain path the judgment separates from one to a window's
last elements selects apart from the window. -/
theorem place_apart (facts : RowFacts tc pr val entry st act) (gone : RowsRemoved tc pr val st act) {p q : RPlace T}
    {t : T} {a : WinPart} {x : Sel} {w : Place} (ha : a.holdsLast = true) (plain : PlainSteps p.steps)
    (hj : judge tc pr p (q.extend [.part t a]) = .disjoint ∨ judge tc pr (q.extend [.part t a]) p = .disjoint)
    (cx : Cut tc val st act p x) (hw : concretize tc val st act q = some (.one w)) (cw : Cut tc val st act q (.one w))
    (nf : w.root.isFrozen = false) : x.Apart (.one w) := by
  have plain' : PlainSteps (p.steps.take p.steps.length) := by
    rw [List.take_length]
    exact plain
  rcases part_judge ha plain' hj with h | ⟨_, _, lt, _⟩ | h
  · exact facts.either cx cw h
  · exact absurd lt (Nat.lt_irrefl _)
  · exact (gone p q t a w ha h nf hw cw).2.1 x plain cx

/-! ## Two locations -/

/-- What a location selects is outside a window, where the judgment separates
the location, or one that goes on from it, from the window's last elements. -/
theorem removed_outside (facts : RowFacts tc pr val entry st act) (rows : RowsClear tc pr val st act)
    (gone : RowsRemoved tc pr val st act) {c r : Loc T} {us : List (StepR T)} {t : T} {a : WinPart}
    (ha : a.holdsLast = true)
    (hj : judgeLoc tc pr (c.extend us) (r.extend [.part t a]) = .disjoint ∨
      judgeLoc tc pr (r.extend [.part t a]) (c.extend us) = .disjoint)
    (plain : PlainSteps c.allSteps) (resolved : (c.extend us).known.hasDeref = false)
    (hc : c.heldAt tc val st act targets = true) (tc' : c.targetHeld tc val st act targets = true)
    (hr : r.heldAt tc val st act targets = true) (tr : r.targetHeld tc val st act targets = true)
    {z : Sel} {w : Place} (hz : c.select tc val st act targets = some z)
    (hw : r.select tc val st act targets = some (.one w)) (nf : w.root.isFrozen = false) : z.Outside w := by
  have cz := ViewsProof.cut_of_held hc tc' hz
  have cw := ViewsProof.cut_of_held hr tr hw
  have cut : c.CutOf (c.extend us) := by
    cases c with
    | path p => exact ⟨rfl, List.prefix_append _ _⟩
    | cover b u s m => exact ⟨rfl, rfl, List.prefix_append _ _⟩
  have tl : (c.extend us).targetHeld tc val st act targets = true := by
    cases c with
    | path p => rfl
    | cover b u s m => exact tc'
  -- The window's own location is judged apart.
  have direct : (judgeLoc tc pr (c.extend us) r = .disjoint ∨ judgeLoc tc pr r (c.extend us) = .disjoint) →
      z.Outside w := fun h =>
    outside_of_clears nf (ViewsProof.cutClears facts rows h cut resolved tl hc tc' hr tr hz hw)
  cases c with
  | path p =>
    have cz' : Cut tc val st act p z := by
      have := cz p.steps.length
      rwa [show (Loc.path p).known.take p.steps.length = p from ViewsProof.take_whole p] at this
    cases r with
    | cover b u s m => exact direct hj
    | path q =>
      have cw' : Cut tc val st act q (.one w) := by
        have := cw q.steps.length
        rwa [show (Loc.path q).known.take q.steps.length = q from ViewsProof.take_whole q] at this
      have back : (p.extend us).take p.steps.length = p := by
        cases p
        simp [RPlace.extend, RPlace.take]
      have steps : (p.extend us).steps.take p.steps.length = p.steps := by
        simp [RPlace.extend]
      have plain' : PlainSteps ((p.extend us).steps.take p.steps.length) := by
        rw [steps]
        exact plain
      rcases part_judge ha plain' hj with h | ⟨roots, _, _, h⟩ | h
      · exact direct h
      · refine outside_of_root facts.ranges roots ?_ ?_ hw cw' nf h
        · rw [back]
          exact hz
        · rw [back]
          exact cz'
      · refine (gone _ q t a w ha h nf hw cw').1 p.steps.length z plain' ?_ ?_
        · rw [back]
          exact hz
        · rw [back]
          exact cz'
  | cover b u s m =>
    have known : PlainSteps b.steps := fun x hx => plain x (List.mem_append_left _ hx)
    have suffix : PlainSteps s := fun x hx => plain x (List.mem_append_right _ hx)
    cases r with
    | path q =>
      have cw' : Cut tc val st act q (.one w) := by
        have := cw q.steps.length
        rwa [show (Loc.path q).known.take q.steps.length = q from ViewsProof.take_whole q] at this
      have sep : separatedBefore tc pr b (q.extend [.part t a]) = true :=
        hj.elim (ViewsProof.separated_of (by simp)) (ViewsProof.separated_of (by simp))
      have sep := beq_iff_eq.mp (Bool.and_eq_true_iff.mp sep).2
      have cz' : ∀ n, Cut tc val st act (b.take n) z := cz
      have len : (q.extend [.part t a]).steps.length = q.steps.length + 1 := by simp [RPlace.extend]
      rw [len] at sep
      rcases Nat.lt_or_ge q.steps.length b.steps.length with lt | le
      · have n : min b.steps.length (q.steps.length + 1) = q.steps.length + 1 := Nat.min_eq_right lt
        have whole : (q.extend [.part t a]).take (q.steps.length + 1) = q.extend [.part t a] := by
          rw [← len]
          exact ViewsProof.take_whole _
        rw [n, whole] at sep
        have plain' : PlainSteps ((b.take (q.steps.length + 1)).steps.take (q.steps.length + 1)) :=
          fun x hx => known x (List.mem_of_mem_take (List.mem_of_mem_take hx))
        rcases part_judge ha plain' (.inl sep) with h | ⟨_, le, _⟩ | h
        · exact outside_of_apart nf (facts.either (cz' _) cw' h)
        · omega
        · refine outside_of_apart nf ((gone _ q t a w ha h nf hw cw').2.1 z ?_ (cz' _))
          exact fun x hx => known x (List.mem_of_mem_take hx)
      · have n : min b.steps.length (q.steps.length + 1) = b.steps.length := Nat.min_eq_left (Nat.le_succ_of_le le)
        have short : (q.extend [.part t a]).take b.steps.length = q.take b.steps.length := by
          simp [RPlace.extend, RPlace.take, List.take_append_of_le_length le]
        rw [n, short] at sep
        exact outside_of_apart nf (facts.disjoint (cz' _) (cw _) sep)
    | cover b' u' s' m' =>
      by_cases eq : u = u'
      · subst eq
        have hj : judgeSteps tc pr b (s ++ us) (s' ++ [.part t a]) true = .disjoint ∨
            judgeSteps tc pr b' (s' ++ [.part t a]) (s ++ us) true = .disjoint := by
          simpa [judgeLoc, Loc.extend] using hj
        have plain' : PlainSteps ((s ++ us).take s.length) := by
          rw [List.take_left]
          exact suffix
        have next : (judgeSteps tc pr b (s ++ us) s' true = .disjoint ∨
              judgeSteps tc pr b' s' (s ++ us) true = .disjoint) ∨ ∀ e, NoDeeper e s s' := by
          rcases hj with h | h
          · rcases part_depth ha _ _ _ _ s.length plain' h with h | ⟨_, _, h⟩
            · exact .inl (.inl h)
            · rw [List.take_left] at h
              exact .inr h
          · rcases part_depth' ha _ _ _ _ s.length plain' h with h | ⟨_, _, h⟩
            · exact .inl (.inr h)
            · rw [List.take_left] at h
              exact .inr h
        rcases next with h | h
        · refine direct ?_
          simpa [judgeLoc, Loc.extend] using h
        · obtain ⟨sel, fz⟩ := ViewsProof.fromTarget hc tc' hz
          obtain ⟨sel', fw⟩ := ViewsProof.fromTarget hr tr hw
          obtain rfl := Option.some.inj (fz.target.symm.trans fw.target)
          exact outside_of_depth facts.ranges (ViewsProof.formed_sibs fz.formed).1 fz.noDeref fw.noDeref fz.walk
            fw.walk nf (h _)
      · refine direct ?_
        have ne : ¬ u' = u := fun e => eq e.symm
        simpa [judgeLoc, Loc.extend, eq, ne] using hj

/-- The whole of a plain location the judgment separates from a window's last
elements selects apart from the window. -/
theorem removed_apart (facts : RowFacts tc pr val entry st act)
    (gone : RowsRemoved tc pr val st act) {l r : Loc T} {t : T} {a : WinPart}
    (ha : a.holdsLast = true)
    (hj : judgeLoc tc pr l (r.extend [.part t a]) = .disjoint ∨
      judgeLoc tc pr (r.extend [.part t a]) l = .disjoint)
    (plain : PlainSteps l.allSteps)
    (hl : l.heldAt tc val st act targets = true) (tl : l.targetHeld tc val st act targets = true)
    (hr : r.heldAt tc val st act targets = true) (tr : r.targetHeld tc val st act targets = true)
    {x : Sel} {w : Place} (hx : l.select tc val st act targets = some x)
    (hw : r.select tc val st act targets = some (.one w)) (nf : w.root.isFrozen = false) : x.Apart (.one w) := by
  have cx := ViewsProof.cut_of_held hl tl hx
  have cw := ViewsProof.cut_of_held hr tr hw
  have direct : (judgeLoc tc pr l r = .disjoint ∨ judgeLoc tc pr r l = .disjoint) → x.Apart (.one w) := by
    rintro (h | h)
    · exact ViewsProof.locationsApart facts h hl hr tl tr hx hw
    · exact (ViewsProof.locationsApart facts h hr hl tr tl hw hx).swap
  cases l with
  | path p =>
    cases r with
    | cover b u s m => exact direct hj
    | path q =>
      have cw' : Cut tc val st act q (.one w) := by
        have := cw q.steps.length
        rwa [show (Loc.path q).known.take q.steps.length = q from ViewsProof.take_whole q] at this
      have cx' : Cut tc val st act p x := by
        have := cx p.steps.length
        rwa [show (Loc.path p).known.take p.steps.length = p from ViewsProof.take_whole p] at this
      exact place_apart facts gone ha plain hj cx' hw cw' nf
  | cover b u s m =>
    have known : PlainSteps b.steps := fun x hx => plain x (List.mem_append_left _ hx)
    have suffix : PlainSteps s := fun x hx => plain x (List.mem_append_right _ hx)
    cases r with
    | path q =>
      have cw' : Cut tc val st act q (.one w) := by
        have := cw q.steps.length
        rwa [show (Loc.path q).known.take q.steps.length = q from ViewsProof.take_whole q] at this
      have sep : separatedBefore tc pr b (q.extend [.part t a]) = true :=
        hj.elim (ViewsProof.separated_of (by simp)) (ViewsProof.separated_of (by simp))
      have sep := beq_iff_eq.mp (Bool.and_eq_true_iff.mp sep).2
      have cx' : ∀ n, Cut tc val st act (b.take n) x := cx
      have len : (q.extend [.part t a]).steps.length = q.steps.length + 1 := by simp [RPlace.extend]
      rw [len] at sep
      rcases Nat.lt_or_ge q.steps.length b.steps.length with lt | le
      · have n : min b.steps.length (q.steps.length + 1) = q.steps.length + 1 := Nat.min_eq_right lt
        have whole : (q.extend [.part t a]).take (q.steps.length + 1) = q.extend [.part t a] := by
          rw [← len]
          exact ViewsProof.take_whole _
        rw [n, whole] at sep
        exact place_apart facts gone ha (fun x hx => known x (List.mem_of_mem_take hx)) (.inl sep) (cx' _) hw cw' nf
      · have n : min b.steps.length (q.steps.length + 1) = b.steps.length := Nat.min_eq_left (Nat.le_succ_of_le le)
        have short : (q.extend [.part t a]).take b.steps.length = q.take b.steps.length := by
          simp [RPlace.extend, RPlace.take, List.take_append_of_le_length le]
        rw [n, short] at sep
        exact facts.disjoint (cx' _) (cw _) sep
    | cover b' u' s' m' =>
      by_cases eq : u = u'
      · subst eq
        have hj : judgeSteps tc pr b s (s' ++ [.part t a]) true = .disjoint ∨
            judgeSteps tc pr b' (s' ++ [.part t a]) s true = .disjoint := by
          simpa [judgeLoc, Loc.extend] using hj
        have plain' : PlainSteps (s.take s.length) := by
          rw [List.take_length]
          exact suffix
        refine direct ?_
        rcases hj with h | h
        · rcases part_depth ha _ _ _ _ s.length plain' h with h | ⟨_, lt, _⟩
          · exact .inl (by simpa [judgeLoc] using h)
          · exact absurd lt (Nat.lt_irrefl _)
        · rcases part_depth' ha _ _ _ _ s.length plain' h with h | ⟨_, lt, _⟩
          · exact .inr (by simpa [judgeLoc] using h)
          · exact absurd lt (Nat.lt_irrefl _)
      · refine direct ?_
        have ne : ¬ u' = u := fun e => eq e.symm
        simpa [judgeLoc, Loc.extend, eq, ne] using hj

/-- A location the judgment separates from a window's last elements takes no
step from the window's storage. -/
theorem removed_crossing (facts : RowFacts tc pr val entry st act) (rows : RowsClear tc pr val st act)
    (gone : RowsRemoved tc pr val st act) {c r : Loc T} {b : StepR T} {us : List (StepR T)} {t : T} {a : WinPart}
    (ha : a.holdsLast = true)
    (hj : judgeLoc tc pr (c.extend (b :: us)) (r.extend [.part t a]) = .disjoint ∨
      judgeLoc tc pr (r.extend [.part t a]) (c.extend (b :: us)) = .disjoint)
    (plain : PlainSteps (c.allSteps ++ [b])) (nd : b ≠ .deref) (resolved : (c.extend (b :: us)).known.hasDeref = false)
    (hc : c.heldAt tc val st act targets = true) (tc' : c.targetHeld tc val st act targets = true)
    (hr : r.heldAt tc val st act targets = true) (tr : r.targetHeld tc val st act targets = true)
    {w : Place} (hz : c.select tc val st act targets = some (.one w))
    (hw : r.select tc val st act targets = some (.one w)) (nf : w.root.isFrozen = false) : False := by
  have cz := ViewsProof.cut_of_held hc tc' hz
  have cw := ViewsProof.cut_of_held hr tr hw
  have cut : c.CutOf (c.extend (b :: us)) := by
    cases c with
    | path p => exact ⟨rfl, List.prefix_append _ _⟩
    | cover b u s m => exact ⟨rfl, rfl, List.prefix_append _ _⟩
  have tl : (c.extend (b :: us)).targetHeld tc val st act targets = true := by
    cases c with
    | path p => rfl
    | cover b u s m => exact tc'
  have direct : (judgeLoc tc pr (c.extend (b :: us)) r = .disjoint ∨
      judgeLoc tc pr r (c.extend (b :: us)) = .disjoint) → False := fun h =>
    clears_self nf (ViewsProof.cutClears facts rows h cut resolved tl hc tc' hr tr hz hw)
  have next : ∀ ss : List (StepR T), (ss ++ b :: us).take (ss.length + 1) = ss ++ [b] := by
    intro ss
    rw [List.append_cons]
    exact List.take_left' (by simp)
  cases c with
  | path p =>
    cases r with
    | cover d u s m => exact direct hj
    | path q =>
      have back : (p.extend (b :: us)).take p.steps.length = p := by
        cases p
        simp [RPlace.extend, RPlace.take]
      have cz' : Cut tc val st act p (.one w) := by
        have := cz p.steps.length
        rwa [show (Loc.path p).known.take p.steps.length = p from ViewsProof.take_whole p] at this
      have cw' : Cut tc val st act q (.one w) := by
        have := cw q.steps.length
        rwa [show (Loc.path q).known.take q.steps.length = q from ViewsProof.take_whole q] at this
      refine place_crossing (k := p.steps.length) facts rows gone ha ?_ (deref_of.mp resolved) ?_ hj ?_ ?_ hw cw' nf
      · show p.steps.length < (p.steps ++ b :: us).length
        simp
      · rw [show (p.extend (b :: us)).steps = p.steps ++ b :: us from rfl, next]
        exact plain
      · rw [back]
        exact hz
      · rw [back]
        exact cz'
  | cover d u s m =>
    have before : PlainSteps (Loc.cover d u s m).allSteps := fun x hx => plain x (List.mem_append_left _ hx)
    cases r with
    | path q =>
      exact clears_self nf (clears_of_apart
        (removed_apart (l := .cover d u s m) (r := .path q) facts gone ha hj before hc tc' hr tr hz hw nf))
    | cover d' u' s' m' =>
      by_cases eq : u = u'
      · subst eq
        have hj : judgeSteps tc pr d (s ++ b :: us) (s' ++ [.part t a]) true = .disjoint ∨
            judgeSteps tc pr d' (s' ++ [.part t a]) (s ++ b :: us) true = .disjoint := by
          simpa [judgeLoc, Loc.extend] using hj
        have plain' : PlainSteps ((s ++ b :: us).take (s.length + 1)) := by
          rw [next]
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact before x (List.mem_append_right _ hx)
          · exact plain x (List.mem_append_right _ hx)
        have next' : (judgeSteps tc pr d (s ++ b :: us) s' true = .disjoint ∨
              judgeSteps tc pr d' s' (s ++ b :: us) true = .disjoint) ∨ ∀ e, NoDeeper e (s ++ [b]) s' := by
          rcases hj with h | h
          · rcases part_depth ha _ _ _ _ (s.length + 1) plain' h with h | ⟨_, _, h⟩
            · exact .inl (.inl h)
            · rw [next] at h
              exact .inr h
          · rcases part_depth' ha _ _ _ _ (s.length + 1) plain' h with h | ⟨_, _, h⟩
            · exact .inl (.inr h)
            · rw [next] at h
              exact .inr h
        rcases next' with h | h
        · refine direct ?_
          simpa [judgeLoc, Loc.extend] using h
        · obtain ⟨sel, fz⟩ := ViewsProof.fromTarget hc tc' hz
          obtain ⟨sel', fw⟩ := ViewsProof.fromTarget hr tr hw
          obtain rfl := Option.some.inj (fz.target.symm.trans fw.target)
          exact crossing_deeper facts.ranges (ViewsProof.formed_sibs fz.formed).1 fz.noDeref fw.noDeref nd fz.walk
            fw.walk nf (h _)
      · refine direct ?_
        have ne : ¬ u' = u := fun e => eq e.symm
        simpa [judgeLoc, Loc.extend, eq, ne] using hj

end CallProof
end Kernel
