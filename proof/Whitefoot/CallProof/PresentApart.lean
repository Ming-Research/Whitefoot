module

public import Whitefoot.PresentWalks
public import Whitefoot.CallProof.RangeElements
public import Whitefoot.ViewsProof.DuringCall

/-!
# What two compared paths select now lies apart [OWN-7, WIN-2, EFF-5]

A verdict that two paths of one root are disjoint was given at a call. It still
separates what the two select in a later store (`WalkNow`), whatever the
lengths of the windows on the way are then (`walks_apart`). At each position
the two steps are one step, or two subscripts of one storage, or separate. A
range cut at the length is a range whose upper end is a fresh symbol, which
the verdict separates from whatever it separates the whole range from
(`stepJudge_left`). A slot below a path's `last` is a slot of `filled`, which
it separates from whatever it separates `last` from
(`ViewsProof.stepJudge_left`). Two walks that go on below one `last` go on in
one slot, or in two slots, which lie apart.

One path may end sooner, as a lookup on the way does. What the other selects
then clears the storage the shorter one ends at (`walk_clears`).
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Joins RowComparison

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {val w : Valuation} {entry st : Store} {act : ActId}
  {pr : Query T → Bool} {base : RPlace T} {a b : StepR T} {x y z u v : Sel} {more ma mb : Bool}

/-! ## One step -/

omit [DecidableEq T] in
theorem now_plain (range : ∀ t lo hi, a ≠ .range t lo hi) (part : ∀ t p, a ≠ .part t p) :
    StepNow tc val st more x a y ↔ formationStep tc val st x a = some y := by
  cases a with
  | range t lo hi => exact absurd rfl (range t lo hi)
  | part t p => exact absurd rfl (part t p)
  | _ => exact Iff.rfl

omit [DecidableEq T] in
theorem now_same (same : ∀ i ∈ a.syms, w i = val i) (h : StepNow tc val st more x a y) :
    StepNow tc w st more x a y := by
  cases a with
  | range t lo hi =>
    show x.rangeBelow tc st t (w lo) (w hi) = some y
    rw [same lo (by simp [StepR.syms]), same hi (by simp [StepR.syms])]
    exact h
  | part t p =>
    have like (p : WinPart) : formationStep tc w st x (.part t p) = formationStep tc val st x (.part t p) :=
      TargetIdentities.formation_congr x (.part t p) fun i m => by simp [StepR.syms] at m
    show if (more && p.oneSlot) = true then
        ∃ z, formationStep tc w st x (.part t p.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
      else formationStep tc w st x (.part t p) = some y
    rw [like, like]
    exact h
  | _ =>
    refine (now_plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e)).mpr ?_
    rw [TargetIdentities.formation_congr x _ same]
    exact (now_plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e)).mp h

/-- A selection is the whole of another, or one of its places. -/
def PartOf (y z : Sel) : Prop := y = z ∨ ∃ e ∈ z.places, y = .one e

omit [DecidableEq T] in
theorem PartOf.reach (h : PartOf y z) {p : Place} (hp : p ∈ ovReach (some y)) : p ∈ ovReach (some z) := by
  rcases h with rfl | ⟨e, he, rfl⟩
  · exact hp
  · rw [ov_reach_one.mp hp]
    exact Sel.places_reach he

/-- What a step selects now, an ordinary step selects under a valuation that
differs at most at a symbol neither side reads, or it is one place of that.
What the judgment separates from the step it separates from that step too. -/
theorem now_formed (yes : ∀ q, pr q = true → q.isApart = false ∧ q.holds tc val entry act = true)
    (h : StepNow tc val st more x a y) (b : StepR T) (base : RPlace T) :
    ∃ (w : Valuation) (a' : StepR T) (z : Sel) (pr' : Query T → Bool),
      (∀ i ∈ b.syms, w i = val i) ∧
      (∀ q, pr' q = true → q.isApart = false ∧ q.holds tc w entry act = true) ∧
      formationStep tc w st x a' = some z ∧ (a ≠ .deref → a' ≠ .deref) ∧ PartOf y z ∧
      ((a.selectsElems = true → a.injectiveIn tc = true) → a'.selectsElems = true → a'.injectiveIn tc = true) ∧
      (stepJudge tc pr base a b = .separates → stepJudge tc pr' base a' b = .separates) ∧
      (stepJudge tc pr base b a = .separates → stepJudge tc pr' base b a' = .separates) := by
  cases a with
  | range t lo hi =>
    have cut : x.rangeBelow tc st t (val lo) (val hi) = some y := h
    obtain ⟨j, le, formed⟩ := range_clip cut
    obtain ⟨k, new⟩ := fresh_exists (lo :: hi :: (b.syms ++ base.steps.flatMap StepR.syms))
    have newLo : lo ≠ k := new lo List.mem_cons_self
    have newHi : hi ≠ k := new hi (List.mem_cons_of_mem _ List.mem_cons_self)
    have newB : ∀ i ∈ b.syms, i ≠ k := fun i m =>
      new i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
    have fresh : Fresh k base.steps := fun i m =>
      new i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ m)))
    have newA : ∀ i ∈ (StepR.range t lo hi).syms, i ≠ k := by
      intro i m
      have m : i ∈ [lo, hi] := m
      rcases List.mem_cons.mp m with rfl | m
      · exact newLo
      · rw [List.mem_singleton.mp m]
        exact newHi
    let w : Valuation := fun i => if i = k then j else val i
    have off : ∀ i, i ≠ k → w i = val i := fun i ne => ite_eq_right ne
    have at_ : w k = j := ite_eq_left rfl
    let low := if val lo ≤ j then lo else k
    have lowVal : w low = min (val lo) j := by
      unfold low
      split
      · rename_i le
        rw [off lo newLo, Nat.min_eq_left le]
      · rw [at_, Nat.min_eq_right (by omega)]
    have yes' : ∀ q, q.isApart = false → pr q = true → q.holds tc val entry act = true := fun q _ hq => (yes q hq).2
    have K := truth_keeps yes' off
    have W : Within pr (truth tc w entry act) k lo hi low := by
      apply truth_within yes' off (by rw [at_]; exact le)
      unfold low
      split
      · exact .inl ⟨rfl, by rw [at_]; assumption⟩
      · exact .inr rfl
    refine ⟨w, .range t low k, y, truth tc w entry act, fun i m => off i (newB i m), fun q hq => ?_,
      formed w low k lowVal at_, fun _ e => by cases e, .inl rfl, fun inj _ => inj rfl,
      fun s => stepJudge_left K W newA newB fresh s, fun s => stepJudge_right K W newA newB fresh s⟩
    obtain ⟨no, holds⟩ := Bool.and_eq_true_iff.mp hq
    exact ⟨by simpa using no, holds⟩
  | part t p =>
    have h : if (more && p.oneSlot) = true then
        ∃ z, formationStep tc val st x (.part t p.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
      else formationStep tc val st x (.part t p) = some y := h
    split at h
    · obtain ⟨z, hz, e, he, eq⟩ := h
      exact ⟨val, .part t p.duringCall, z, pr, fun _ _ => rfl, yes, hz, fun _ e => by cases e, .inr ⟨e, he, eq⟩,
        fun inj _ => inj rfl, fun s => ViewsProof.stepJudge_left s, fun s => ViewsProof.stepJudge_right s⟩
    · exact ⟨val, .part t p, y, pr, fun _ _ => rfl, yes, h, id, .inl rfl, id, id, id⟩
  | _ =>
    exact ⟨val, _, y, pr, fun _ _ => rfl, yes,
      (now_plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e)).mp h, id, .inl rfl, id, id, id⟩

/-- What a step selects now, without a judgment. -/
theorem now_step (h : StepNow tc val st more x a y) :
    ∃ (w : Valuation) (a' : StepR T) (z : Sel), formationStep tc w st x a' = some z ∧
      (a ≠ .deref → a' ≠ .deref) ∧ PartOf y z ∧
      ((a.selectsElems = true → a.injectiveIn tc = true) → a'.selectsElems = true → a'.injectiveIn tc = true) := by
  obtain ⟨w, a', z, _, _, _, formed, nd, part, inj, _, _⟩ :=
    now_formed (pr := fun _ => false) (entry := st) (act := ([], 0)) (fun _ q => (Bool.false_ne_true q).elim) h .deref
      ⟨.binding "", []⟩
  exact ⟨w, a', z, formed, nd, part, inj⟩

theorem now_sibs (ranges : rangesWellFormed st = true) (sib : SibsO (some x)) (h : StepNow tc val st more x a y) :
    SibsO (some y) := by
  obtain ⟨w, a', z, formed, _, part, _⟩ := now_step h
  rcases part with rfl | ⟨_, _, rfl⟩
  · rw [← (formation_ok formed).1]
    exact ov_sibs_step ranges sib a'
  · trivial

theorem now_distinct (cells : LawfulCells tc) (ranges : rangesWellFormed st = true)
    (nd : base.elemsDistinct tc = true → NodupO (some x)) (h : StepNow tc val st more x a y)
    (distinct : (base.extend [a]).elemsDistinct tc = true) : NodupO (some y) := by
  obtain ⟨before, inj⟩ := ov_elemsDistinct_snoc (r := base.root) (pa := base.steps) (a := a) distinct
  obtain ⟨w, a', z, formed, _, part, keeps⟩ := now_step h
  rcases part with rfl | ⟨_, _, rfl⟩
  · obtain ⟨eq, ok⟩ := formation_ok formed
    rw [← eq]
    exact ov_nodup_step cells ranges (nd before) (keeps inj) ok
  · trivial

theorem now_encloses (na : a ≠ .deref) (h : StepNow tc val st more x a y) {o : Option Sel}
    (hx : Encloses o x.places x.base?) : Encloses o y.places y.base? := by
  obtain ⟨w, a', z, formed, nd, part, _⟩ := now_step h
  have enc := encloses_step (nd na) formed hx
  rcases part with rfl | ⟨e, he, rfl⟩
  · exact enc
  · refine ⟨fun q hq => ?_, fun _ e => by cases e⟩
    rw [List.mem_singleton.mp hq]
    exact enc.1 e he

/-- A step lands below the storage it is taken from. -/
theorem now_deep (sib : SibsO (some x)) (na : a ≠ .deref) (h : StepNow tc val st more x a y) {p : Place}
    (hp : p ∈ ovReach (some y)) : p.covers x.storage = false := by
  obtain ⟨w, a', z, formed, nd, part, _⟩ := now_step h
  have mem := part.reach hp
  rw [← (formation_ok formed).1] at mem
  obtain ⟨k, rest, eq⟩ := ov_below_step sib (nd na) p mem
  refine ov_no_cover ?_
  rw [eq]
  simp [Place.below]

/-- The base of a range a step selects is the storage it is taken from. -/
theorem now_base (na : a ≠ .deref) (h : StepNow tc val st more x a y) {r : RunBase} (hr : r ∈ y.base?) :
    r.toPlace = x.storage := by
  obtain ⟨w, a', z, formed, nd, part, _⟩ := now_step h
  rcases part with eq | ⟨_, _, rfl⟩
  · rw [eq] at hr
    cases z with
    | one q => cases hr
    | elems c es =>
      cases hr
      exact ov_step_base (.inl (nd na)) (formation_ok formed).1
  · cases hr

/-! ## A path within its bounds -/

omit [DecidableEq T] in
/-- A step within its bounds and shape selects now what it selects, where no
path goes on below it at a window's end. -/
theorem now_of_formed (alone : ∀ t p, a = .part t p → (more && p.oneSlot) = false)
    (h : formationStep tc val st x a = some y) : StepNow tc val st more x a y := by
  cases a with
  | part t p =>
    show if (more && p.oneSlot) = true then
        ∃ z, formationStep tc val st x (.part t p.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
      else formationStep tc val st x (.part t p) = some y
    rw [alone t p rfl, ite_eq_right Bool.false_ne_true]
    exact h
  | range t lo hi =>
    show x.rangeBelow tc st t (val lo) (val hi) = some y
    unfold formationStep at h
    split at h
    · rename_i ok
      obtain ⟨bound, shaped⟩ := Bool.and_eq_true_iff.mp ok
      cases x with
      | elems => exact h
      | one q =>
        have shape : (Sel.one q).lenShaped tc st t = true :=
          (Bool.and_eq_true_iff.mp
            (show ((Sel.one q).lenShaped tc st t && decide (val lo ≤ val hi)) = true from shaped)).1
        cases hd : descriptor st q with
        | none => simp [selStep, hd] at h
        | some d =>
          obtain ⟨n, head, c⟩ := d
          have top : val hi ≤ n := by
            have ok : (wordAt st q Layout.len).any (fun n => decide (val hi ≤ n)) = true := bound
            rw [(ov_desc_words hd).1] at ok
            exact of_decide_eq_true ok
          have valid : (!tc.segmented t && decide (n ≤ c)) = true := by
            simpa only [Sel.lenShaped, hd, Option.any_some] using shape
          simp only [Sel.rangeBelow, hd, Option.bind_some, valid, ↓reduceIte, Nat.min_eq_left top]
          simpa only [selStep, hd, Option.map_some] using h
    · cases h
  | _ => exact (now_plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e)).mpr h

omit [DecidableEq T] in
/-- Steps within their bounds and shapes select now what they select, where
none goes on below a window's `last` or `next`. -/
theorem walk_of_steps {ts : List (StepR T)}
    (alone : ∀ front t p rest, ts = front ++ .part t p :: rest → (more || !rest.isEmpty) = true → p.oneSlot = false)
    (h : stepsFrom tc val st x ts = some y) : WalkNow tc val st more x ts y := by
  induction ts generalizing x with
  | nil => exact (Option.some.inj h).symm
  | cons a ts ih =>
    obtain ⟨z, hz, rest⟩ := from_cons h
    refine ⟨z, now_of_formed (fun t p eq => ?_) hz, ih (fun front t p rest eq => ?_) rest⟩
    · subst eq
      cases goes : (more || !ts.isEmpty) with
      | false => rfl
      | true => exact alone [] t p ts rfl goes
    · exact alone (a :: front) t p rest (by rw [eq]; rfl)

/-! ## Two steps of one selection -/

/-- Two first steps that reach nothing in common lie apart, the bases of their
ranges included. -/
theorem first_apart (sib : SibsO (some x)) (na : a ≠ .deref) (nb : b ≠ .deref) (hu : StepNow tc val st ma x a u)
    (hv : StepNow tc val st mb x b v) (apart : ApartO (some u) (some v)) : u.Apart v := by
  refine ⟨fun p hp q hq => apart p hp q hq, fun p hp r hr => ?_, fun p hp r hr => ?_⟩
  · have at_ := now_base nb hv hr
    rw [at_]
    exact now_deep sib na hu hp
  · have at_ := now_base na hu hr
    rw [at_]
    exact now_deep sib nb hv hp

theorem now_separate (cells : LawfulCells tc)
    (yes : ∀ q, pr q = true → q.isApart = false ∧ q.holds tc val entry act = true) (sib : SibsO (some x))
    (nd : base.elemsDistinct tc = true → NodupO (some x)) (judged : stepJudge tc pr base a b = .separates)
    (hu : StepNow tc val st ma x a u) (hv : StepNow tc val st mb x b v) : ApartO (some u) (some v) := by
  obtain ⟨w, a', z, pr', same, yes', formed, _, part, _, left, _⟩ := now_formed yes hu b base
  obtain ⟨w', b', z', pr'', same', yes'', formed', _, part', _, _, right⟩ :=
    now_formed yes' (now_same same hv) a' base
  obtain ⟨eq, ok⟩ := formation_ok ((TargetIdentities.formation_congr x a' same').trans formed)
  obtain ⟨eq', ok'⟩ := formation_ok formed'
  have apart := ov_sep cells (fun q hq => Query.answer_of_holds (yes'' q hq).2) sib nd ok ok' (right (left judged))
  rw [eq, eq'] at apart
  exact fun p hp q hq => apart p (part.reach hp) q (part'.reach hq)

/-- Two walks go on alike below one step, or in two slots of it. -/
theorem now_same_step (ranges : rangesWellFormed st = true) (sib : SibsO (some x))
    (hu : StepNow tc val st true x a u) (hv : StepNow tc val st true x a v) :
    u = v ∨ ApartO (some u) (some v) := by
  cases a with
  | range t lo hi =>
    have hu : x.rangeBelow tc st t (val lo) (val hi) = some u := hu
    have hv : x.rangeBelow tc st t (val lo) (val hi) = some v := hv
    exact .inl (Option.some.inj (hu.symm.trans hv))
  | part t p =>
    have hu : if (true && p.oneSlot) = true then
        ∃ z, formationStep tc val st x (.part t p.duringCall) = some z ∧ ∃ e ∈ z.places, u = .one e
      else formationStep tc val st x (.part t p) = some u := hu
    have hv : if (true && p.oneSlot) = true then
        ∃ z, formationStep tc val st x (.part t p.duringCall) = some z ∧ ∃ e ∈ z.places, v = .one e
      else formationStep tc val st x (.part t p) = some v := hv
    by_cases slot : (true && p.oneSlot) = true
    · rw [ite_eq_left slot] at hu hv
      obtain ⟨z, hz, e, he, rfl⟩ := hu
      obtain ⟨z', hz', e', he', rfl⟩ := hv
      rw [← Option.some.inj (hz.symm.trans hz')] at he'
      have slots : SibsO (some z) := by
        rw [← (formation_ok hz).1]
        exact ov_sibs_step ranges sib _
      have either : e = e' ∨ e.overlaps e' = false := by
        cases z with
        | one q => exact .inl ((List.mem_singleton.mp he).trans (List.mem_singleton.mp he').symm)
        | elems c es =>
          have slots : SlotsOf c es := slots
          obtain ⟨i, rfl⟩ := slots e he
          obtain ⟨j, rfl⟩ := slots e' he'
          exact ov_slots_eq_or_apart c.toPlace i j
      refine either.imp (fun eq => by rw [eq]) fun apart p hp q hq => ?_
      rw [ov_reach_one.mp hp, ov_reach_one.mp hq]
      exact apart
    · rw [ite_eq_right slot] at hu hv
      exact .inl (Option.some.inj (hu.symm.trans hv))
  | _ =>
    have hu := (now_plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e)).mp hu
    have hv := (now_plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e)).mp hv
    exact .inl (Option.some.inj (hu.symm.trans hv))

theorem now_transparent (cells : LawfulCells tc) (sib : SibsO (some x))
    (nd : base.elemsDistinct tc = true → NodupO (some x)) (judged : stepJudge tc pr base a b = .transparent)
    (hu : StepNow tc val st ma x a u) (hv : StepNow tc val st mb x b v) :
    u = v ∨ ApartO (some u) (some v) := by
  obtain ⟨t, i, j, shape, inj, distinct⟩ := ov_transparent judged
  rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨eq, ok⟩ := formation_ok (show formationStep tc val st x (.index t i) = some u from hu)
    obtain ⟨eq', ok'⟩ := formation_ok (show formationStep tc val st x (.index t j) = some v from hv)
    by_cases same : val i = val j
    · have one := ov_step_index_val (tc := tc) (st := st) same (some x) t
      rw [eq, eq'] at one
      exact .inl (Option.some.inj one)
    · have apart := ov_apart_ii cells.1 ok ok' inj same sib (nd distinct)
      rw [eq, eq'] at apart
      exact .inr apart
  · obtain ⟨eq, ok⟩ := formation_ok (show formationStep tc val st x (.segment t i) = some u from hu)
    obtain ⟨eq', ok'⟩ := formation_ok (show formationStep tc val st x (.segment t j) = some v from hv)
    by_cases same : val i = val j
    · have one := ov_step_segment_val (tc := tc) (st := st) same (some x) t
      rw [eq, eq'] at one
      exact .inl (Option.some.inj one)
    · have apart := ov_apart_segments cells ok ok' same
      rw [eq, eq'] at apart
      exact .inr apart

/-! ## Walks -/

theorem walk_encloses {as : List (StepR T)} (na : .deref ∉ as) (h : WalkNow tc val st more x as y) {o : Option Sel}
    (hx : Encloses o x.places x.base?) : Encloses o y.places y.base? := by
  induction as generalizing x with
  | nil =>
    have eq : y = x := h
    rw [eq]
    exact hx
  | cons a as ih =>
    obtain ⟨z, hz, rest⟩ := h
    exact ih (fun m => na (List.mem_cons_of_mem _ m)) rest
      (now_encloses (fun e => na (by rw [e]; exact List.mem_cons_self)) hz hx)

theorem walk_sibs (ranges : rangesWellFormed st = true) {as : List (StepR T)} (sib : SibsO (some x))
    (h : WalkNow tc val st more x as y) : SibsO (some y) := by
  induction as generalizing x with
  | nil =>
    have eq : y = x := h
    rw [eq]
    exact sib
  | cons a as ih =>
    obtain ⟨z, hz, rest⟩ := h
    exact ih (now_sibs ranges sib hz) rest

/-- What a path that goes on selects clears the storage it goes on from. -/
theorem walk_below {as : List (StepR T)} (some_ : as ≠ []) (sib : SibsO (some x)) (na : .deref ∉ as)
    (h : WalkNow tc val st more x as y) : y.clears x := by
  cases as with
  | nil => exact absurd rfl some_
  | cons a as =>
    obtain ⟨z, hz, rest⟩ := h
    have notRef : a ≠ .deref := fun e => na (by rw [e]; exact List.mem_cons_self)
    refine clears_under (u := z) (clears_iff.mpr fun p hp => ?_)
      (walk_encloses (fun m => na (List.mem_cons_of_mem _ m)) rest (encloses_self z))
    obtain ⟨q, hq, cov⟩ := ov_cell_reach hp
    cases c : p.covers x.storage with
    | false => rfl
    | true => exact (ov_covers_trans cov c).symm.trans (now_deep sib notRef hz hq)

theorem judged_some {as bs : List (StepR T)} {same : Bool} (h : judgeSteps tc pr base as bs same = .disjoint) :
    as ≠ [] ∧ bs ≠ [] := by
  cases as with
  | nil => cases bs <;> cases same <;> simp [judgeSteps] at h
  | cons a as =>
    cases bs with
    | nil => simp [judgeSteps] at h
    | cons b bs => exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

/-- Two lists of steps judged disjoint, the second cut short by `tail`. What
the whole of the first selects lies apart from what the cut selects, or is
reached from it by further steps. -/
theorem walks_part (cells : LawfulCells tc)
    (yes : ∀ q, pr q = true → q.isApart = false ∧ q.holds tc val entry act = true)
    (ranges : rangesWellFormed st = true) (as : List (StepR T)) :
    ∀ (bs tail : List (StepR T)) (base : RPlace T) (same : Bool) (x y z : Sel),
      (judgeSteps tc pr base as (bs ++ tail) same = .disjoint ∨
        judgeSteps tc pr base (bs ++ tail) as same = .disjoint) →
      .deref ∉ as → .deref ∉ bs → SibsO (some x) → (base.elemsDistinct tc = true → NodupO (some x)) →
      WalkNow tc val st false x as y → WalkNow tc val st (!tail.isEmpty) x bs z →
      y.Apart z ∨ (tail ≠ [] ∧ y.clears z) := by
  induction as with
  | nil =>
    intro bs tail base same x y z judged
    rcases judged with h | h
    · exact absurd rfl (judged_some h).1
    · exact absurd rfl (judged_some h).2
  | cons a as ih =>
    intro bs tail base same x y z judged na nb sib nd ha hb
    cases bs with
    | nil =>
      have eq : z = x := hb
      rw [eq]
      have more : tail ≠ [] := by
        rcases judged with h | h
        · exact (judged_some h).2
        · exact (judged_some h).1
      exact .inr ⟨more, walk_below (List.cons_ne_nil _ _) sib na ha⟩
    | cons b bs =>
      obtain ⟨u, hu, restA⟩ := ha
      obtain ⟨v, hv, restB⟩ := hb
      have na₀ : a ≠ .deref := fun e => na (by rw [e]; exact List.mem_cons_self)
      have nb₀ : b ≠ .deref := fun e => nb (by rw [e]; exact List.mem_cons_self)
      have nas : .deref ∉ as := fun m => na (List.mem_cons_of_mem _ m)
      have nbs : .deref ∉ bs := fun m => nb (List.mem_cons_of_mem _ m)
      have away (h : ApartO (some u) (some v)) : y.Apart z :=
        apart_under (first_apart sib na₀ nb₀ hu hv h) (walk_encloses nas restA (encloses_self u))
          (walk_encloses nbs restB (encloses_self v))
      have goOn (eq : u = v) (base' : RPlace T) (same' : Bool)
          (rest : judgeSteps tc pr base' as (bs ++ tail) same' = .disjoint ∨
            judgeSteps tc pr base' (bs ++ tail) as same' = .disjoint)
          (distinct : base'.elemsDistinct tc = true → NodupO (some u)) :
          y.Apart z ∨ (tail ≠ [] ∧ y.clears z) :=
        ih bs tail base' same' u y z rest nas nbs (now_sibs ranges sib hu) distinct restA (by rw [eq]; exact restB)
      have moreA (ne : as ≠ []) : StepNow tc val st true x a u := by
        cases as with
        | nil => exact absurd rfl ne
        | cons => exact hu
      have moreB (ne : bs ++ tail ≠ []) : StepNow tc val st true x b v := by
        have flag : (!tail.isEmpty || !bs.isEmpty) = true := by
          cases bs with
          | nil =>
            cases tail with
            | nil => exact absurd rfl ne
            | cons => rfl
          | cons => cases tail <;> rfl
        rw [← flag]
        exact hv
      rcases judged with judged | judged
      · have judged : judgeSteps tc pr base (a :: as) (b :: (bs ++ tail)) same = .disjoint := judged
        cases step : stepJudge tc pr base a b with
        | identical =>
          simp only [judgeSteps, step] at judged
          obtain ⟨neA, neB⟩ := judged_some judged
          have hv' := moreB neB
          rw [← ov_identical step] at hv'
          rcases now_same_step ranges sib (moreA neA) hv' with eq | apart
          · exact goOn eq _ _ (.inl judged) (now_distinct cells ranges nd hu)
          · exact .inl (away apart)
        | transparent =>
          simp only [judgeSteps, step] at judged
          rcases now_transparent cells sib nd step hu hv with eq | apart
          · exact goOn eq _ _ (.inl judged) (now_distinct cells ranges nd hu)
          · exact .inl (away apart)
        | separates => exact .inl (away (now_separate cells yes sib nd step hu hv))
        | overlaps => simp [judgeSteps, step] at judged
      · have judged : judgeSteps tc pr base (b :: (bs ++ tail)) (a :: as) same = .disjoint := judged
        have turn (h : ApartO (some v) (some u)) : ApartO (some u) (some v) := by
          intro p hp q hq
          obtain ⟨one, two⟩ := Bool.or_eq_false_iff.mp (h q hq p hp)
          exact Bool.or_eq_false_iff.mpr ⟨two, one⟩
        cases step : stepJudge tc pr base b a with
        | identical =>
          simp only [judgeSteps, step] at judged
          obtain ⟨neB, neA⟩ := judged_some judged
          have hv' := moreB neB
          rw [ov_identical step] at hv'
          rcases now_same_step ranges sib (moreA neA) hv' with eq | apart
          · refine goOn eq _ _ (.inr judged) fun d => ?_
            rw [eq]
            exact now_distinct cells ranges nd hv d
          · exact .inl (away apart)
        | transparent =>
          simp only [judgeSteps, step] at judged
          rcases now_transparent cells sib nd step hv hu with eq | apart
          · refine goOn eq.symm _ _ (.inr judged) fun d => ?_
            rw [← eq]
            exact now_distinct cells ranges nd hv d
          · exact .inl (away (turn apart))
        | separates => exact .inl (away (turn (now_separate cells yes sib nd step hv hu)))
        | overlaps => simp [judgeSteps, step] at judged

/-- What two lists of steps judged disjoint select now from one selection lies
apart. -/
theorem walks_apart (cells : LawfulCells tc)
    (yes : ∀ q, q.isApart = false → pr q = true → q.holds tc val entry act = true)
    (ranges : rangesWellFormed st = true) {as bs : List (StepR T)} {same : Bool}
    (judged : judgeSteps tc pr base as bs same = .disjoint ∨ judgeSteps tc pr base bs as same = .disjoint)
    (na : .deref ∉ as) (nb : .deref ∉ bs) (sib : SibsO (some x))
    (nd : base.elemsDistinct tc = true → NodupO (some x)) (ha : WalkNow tc val st false x as y)
    (hb : WalkNow tc val st false x bs z) : y.Apart z := by
  have yes' : ∀ q, noApart pr q = true → q.isApart = false ∧ q.holds tc val entry act = true := by
    intro q hq
    obtain ⟨no, holds⟩ := Bool.and_eq_true_iff.mp hq
    have no : q.isApart = false := by simpa using no
    exact ⟨no, yes q no holds⟩
  rcases walks_part cells yes' ranges as bs [] base same x y z
    (by rw [List.append_nil, noApart_steps, noApart_steps]; exact judged) na nb sib nd ha hb with h | ⟨h, _⟩
  · exact h
  · exact absurd rfl h

/-- What the whole of one path selects now clears the storage where a cut of
the other ends. -/
theorem walk_clears (cells : LawfulCells tc)
    (yes : ∀ q, q.isApart = false → pr q = true → q.holds tc val entry act = true)
    (ranges : rangesWellFormed st = true) {as bs : List (StepR T)} {same : Bool} (k : Nat)
    (judged : judgeSteps tc pr base as bs same = .disjoint ∨ judgeSteps tc pr base bs as same = .disjoint)
    (na : .deref ∉ as) (nb : .deref ∉ bs) (sib : SibsO (some x))
    (nd : base.elemsDistinct tc = true → NodupO (some x)) (ha : WalkNow tc val st false x as y)
    (hb : WalkNow tc val st (!(bs.drop k).isEmpty) x (bs.take k) z) : y.clears z := by
  have yes' : ∀ q, noApart pr q = true → q.isApart = false ∧ q.holds tc val entry act = true := by
    intro q hq
    obtain ⟨no, holds⟩ := Bool.and_eq_true_iff.mp hq
    have no : q.isApart = false := by simpa using no
    exact ⟨no, yes q no holds⟩
  rcases walks_part cells yes' ranges as (bs.take k) (bs.drop k) base same x y z
    (by rw [List.take_append_drop, noApart_steps, noApart_steps]; exact judged) na
    (fun m => nb (List.mem_of_mem_take m)) sib nd ha hb with h | ⟨_, h⟩
  · exact clears_of_apart h
  · exact h

end CallProof
end Kernel
