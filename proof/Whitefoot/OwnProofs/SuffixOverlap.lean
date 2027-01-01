module

public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OwnProofs.Interface

/-!
# Suffixes of one captured target (L4, block D, part 5c3)

A successful formation supplies the bounds for the common overlap walk.
For a prefix answer we also relate the extra machine path components to
the depth of the resulting selection, including a range without elements.
-/

@[expose] public section


namespace Kernel

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store}
  {pr : Query Ty → Bool} {act : ActId} {sel x y : Sel} {s t : List (StepR Ty)}

/-! ## Bounded steps from the target -/

theorem formation_ok {a : StepR Ty} (h : formationStep tc val st sel a = some x) :
    ovStep tc val st (some sel) a = some x ∧ OkO tc val st (some sel) a := by
  unfold formationStep at h
  split at h
  · rename_i ok
    obtain ⟨hb, hs⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨by rw [ov_step_some]; exact h, ?_, ov_step_capacity (o := some sel) hs⟩
    have len : ovLen st (some sel) = sel.len? st := by cases sel <;> rfl
    cases a with
    | index t i =>
      rw [len]
      cases hl : sel.len? st with
      | none => simp [Sel.stepBound, hl] at hb
      | some n => exact ⟨n, rfl, by simpa [Sel.stepBound, hl] using hb⟩
    | range t lo hi =>
      rw [len]
      cases hl : sel.len? st with
      | none => simp [Sel.stepBound, hl] at hb
      | some n => exact ⟨n, rfl, by simpa [Sel.stepBound, hl] using hb⟩
    | segment t i =>
      refine ⟨?_, fun q hq => by cases hq; exact hs⟩
      rw [len]
      cases hl : sel.len? st with
      | none => simp [Sel.stepBound, hl] at hb
      | some n => exact ⟨n, rfl, by simpa [Sel.stepBound, hl] using hb⟩
    | _ => trivial
  · contradiction

omit [DecidableEq Ty] in
theorem page_formation_nonempty {a : StepR Ty} (hp : a.isPage = true)
    (h : formationStep tc val st sel a = some x) : x.places.isEmpty = false := by
  cases a <;> try contradiction
  case page t k =>
    unfold formationStep at h
    split at h
    · rename_i ok
      have bound := (Bool.and_eq_true_iff.mp ok).1
      cases sel with
      | elems => contradiction
      | one q =>
        cases hd : descriptor st q with
        | none => simp [selStep, hd] at h
        | some d =>
          obtain ⟨n, head, cap⟩ := d
          have len := (ov_desc_words hd).1
          simp only [Sel.stepBound, Sel.pageBound, len, Option.any_some, Bool.and_eq_true,
            decide_eq_true_eq] at bound
          have fit := (Nat.le_div_iff_mul_le bound.1).mp (Nat.succ_le_of_lt bound.2)
          have start : val k * tc.pageSize t < n := by
            unfold pageCount at fit
            rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at fit
            omega
          have upper : val k * tc.pageSize t < (val k + 1) * tc.pageSize t := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
          simp only [selStep, hd, Option.map_some, Option.some.injEq] at h
          subst x
          have diff : 0 < min ((val k + 1) * tc.pageSize t) n - val k * tc.pageSize t := by omega
          simp [Sel.places, slotPlaces, offsets, ← List.length_eq_zero_iff, Nat.ne_of_gt diff]
    · contradiction

omit [DecidableEq Ty] in
theorem ov_formation_none (tc : TypeCells Ty) (val : Valuation) (st : Store) (ss : List (StepR Ty)) :
    ss.foldl (fun o a => o.bind fun z => formationStep tc val st z a) (none : Option Sel) = none := by
  induction ss with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The walk uses the lengths of the actual selections. In particular it
does not use a length answer about an anchor to bound a suffix index. -/
theorem ov_stepsFrom (h : stepsFrom tc val st sel s = some x) (hs : shapedFrom tc val st sel s = true) :
    s.foldl (ovStep tc val st) (some sel) = some x ∧ OkFrom tc val st (some sel) s := by
  induction s generalizing sel with
  | nil => exact ⟨h, trivial⟩
  | cons a ss ih =>
    rw [shapedFrom, Bool.and_eq_true] at hs
    unfold stepsFrom at h
    simp only [List.foldl_cons, Option.bind_some] at h
    cases he : formationStep tc val st sel a with
    | none =>
      rw [he, ov_formation_none] at h
      cases h
    | some z =>
      rw [he] at h hs
      obtain ⟨eq, ok⟩ := formation_ok he
      obtain ⟨eqs, oks⟩ := ih h hs.2
      rw [List.foldl_cons, eq, OkFrom, eq]
      exact ⟨eqs, ok, oks⟩

/-! ## Depth of a successful walk -/

/-- All elements are two components under the base. This depth also
records the position of the base when there is no element. -/
def Sel.pathDepth : Sel → Nat
  | .one p => p.path.length
  | .elems b _ => b.path.length + 2

theorem ov_place_depth {p : Place} (hs : SibsO (some sel)) (hp : p ∈ sel.places) :
    p.path.length = sel.pathDepth := by
  cases sel with
  | one q =>
    rw [ov_mem_one.mp hp]
    rfl
  | elems b es =>
    obtain ⟨k, rfl⟩ := (hs : SlotsOf b es) p hp
    simp [Place.below, Sel.pathDepth]

/-- What a selection's lengths take lies as deep as what it selects. -/
theorem ov_cell_depth {p : Place} (hs : SibsO (some sel)) (hp : ovCell (some sel) p) :
    p.path.length = sel.pathDepth := by
  rcases hp with hp | ⟨b, es, n, eq, _, rfl⟩
  · exact ov_place_depth hs hp
  · cases eq
    simp [Place.below, Sel.pathDepth]

private theorem base_depth {p : RunBase} (hp : p ∈ sel.base?) : p.path.length < sel.pathDepth := by
  cases sel with
  | one => cases hp
  | elems b es =>
    have eq : some b = some p := hp
    cases eq
    simp [Sel.pathDepth]

/-! ## Selections in a frozen object's value -/

theorem ov_place_frozen {p : Place} (hs : SibsO (some sel)) (hp : p ∈ sel.places) :
    p.root.isFrozen = sel.inFrozen := by
  cases sel with
  | one q =>
    rw [ov_mem_one.mp hp]
    rfl
  | elems b es =>
    obtain ⟨k, rfl⟩ := (hs : SlotsOf b es) p hp
    rfl

theorem ov_reach_frozen {p : Place} (hs : SibsO (some sel)) (hp : p ∈ sel.reach) :
    p.root.isFrozen = sel.inFrozen := by
  cases sel with
  | one q => exact ov_place_frozen hs hp
  | elems b es =>
    rcases ov_reach_elems.mp hp with h | ⟨_, rfl⟩
    · exact ov_place_frozen hs h
    · rfl

theorem ov_cell_frozen {p : Place} (hs : SibsO (some sel)) (hp : ovCell (some sel) p) :
    p.root.isFrozen = sel.inFrozen := by
  rcases hp with hp | ⟨b, es, n, eq, _, rfl⟩
  · exact ov_place_frozen hs hp
  · cases eq
    rfl

theorem ov_base_frozen {b : RunBase} (hb : b ∈ sel.base?) : b.root.isFrozen = sel.inFrozen := by
  cases sel with
  | one => cases hb
  | elems p es =>
    have eq : some p = some b := hb
    cases eq
    rfl

/-- A step other than a referent or a content step stays on its side of a
frozen value's boundary. -/
theorem ov_step_side {a : StepR Ty} (hs : SibsO (some sel)) (ha : a ≠ .deref) (hc : a ≠ .content)
    (he : ovStep tc val st (some sel) a = some x) : x.inFrozen = sel.inFrozen := by
  cases x with
  | one q =>
    obtain ⟨k, rest, eq⟩ := ov_below_step (tc := tc) (val := val) (st := st) hs ha hc q
      (by rw [he]; exact ov_reach_one.mpr rfl)
    show q.root.isFrozen = _
    rw [eq]
    rfl
  | elems b es =>
    show b.toPlace.root.isFrozen = _
    rw [ov_step_base (.inl ha) he]
    rfl

/-- A step other than a referent step leaves no frozen value, and a content
step enters one. -/
theorem ov_step_frozen {a : StepR Ty} (hs : SibsO (some sel)) (ha : a ≠ .deref)
    (he : ovStep tc val st (some sel) a = some x) (h : sel.inFrozen = true ∨ a = .content) :
    x.inFrozen = true := by
  by_cases hc : a = .content
  · subst hc
    rw [ov_step_some] at he
    rcases ov_content_shape (tc := tc) (val := val) (st := st) sel with e | ⟨_, _, _, _, e⟩ <;>
      rw [e] at he <;> cases he
    rfl
  exact (ov_step_side hs ha hc he).trans (h.resolve_right hc)

theorem ov_sibs_fold (hwf : rangesWellFormed st = true) (ss : List (StepR Ty)) {o : Option Sel} (ho : SibsO o) :
    SibsO (ss.foldl (ovStep tc val st) o) := by
  induction ss generalizing o with
  | nil => exact ho
  | cons a ss ih => exact ih (ov_sibs_step hwf ho a)

omit [DecidableEq Ty] in
theorem ov_none (tc : TypeCells Ty) (val : Valuation) (st : Store) (ss : List (StepR Ty)) :
    ss.foldl (ovStep tc val st) none = none := by
  induction ss with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- A walk that takes no content step stays on its side of a frozen value's
boundary. -/
theorem ov_fold_side (hwf : rangesWellFormed st = true) (hs : SibsO (some sel)) (hd : StepR.deref ∉ s)
    (hc : StepR.content ∉ s) (he : s.foldl (ovStep tc val st) (some sel) = some x) :
    x.inFrozen = sel.inFrozen := by
  induction s generalizing sel with
  | nil => cases he; rfl
  | cons a ss ih =>
    rw [List.foldl_cons] at he
    cases hstep : ovStep tc val st (some sel) a with
    | none =>
      rw [hstep, ov_none] at he
      contradiction
    | some z =>
      have hz := ov_sibs_step (tc := tc) (val := val) hwf hs a
      rw [hstep] at hz he
      rw [ih hz (fun h => hd (List.mem_cons_of_mem _ h)) (fun h => hc (List.mem_cons_of_mem _ h)) he]
      exact ov_step_side hs (fun e => hd (by simp [e])) (fun e => hc (by simp [e])) hstep

/-- A walk that ends outside every frozen value starts outside them and takes
no content step. -/
theorem ov_fold_frozen (hwf : rangesWellFormed st = true) (hs : SibsO (some sel)) (hd : StepR.deref ∉ s)
    (he : s.foldl (ovStep tc val st) (some sel) = some x) (h : sel.inFrozen = true ∨ .content ∈ s) :
    x.inFrozen = true := by
  induction s generalizing sel with
  | nil =>
    cases he
    exact h.resolve_right List.not_mem_nil
  | cons a ss ih =>
    have ha : a ≠ .deref := fun e => hd (by simp [e])
    have hss : StepR.deref ∉ ss := fun h => hd (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons] at he
    cases hstep : ovStep tc val st (some sel) a with
    | none =>
      rw [hstep, ov_none] at he
      contradiction
    | some z =>
      have hz := ov_sibs_step (tc := tc) (val := val) hwf hs a
      rw [hstep] at hz he
      refine ih hz hss he ?_
      rcases h with h | h
      · exact .inl (ov_step_frozen hs ha hstep (.inl h))
      · rcases List.mem_cons.mp h with e | h
        · exact .inl (ov_step_frozen hs ha hstep (.inr e.symm))
        · exact .inr h

theorem ov_no_prefix_of_apart {p q : Place} (h : p.overlaps q = false) :
    machineRel.properPrefix p q = false ∧ p.covers q = false := by
  have hc : p.covers q = false := (Bool.or_eq_false_iff.mp h).1
  refine ⟨?_, hc⟩
  cases hp : machineRel.properPrefix p q with
  | false => rfl
  | true =>
    simp only [machineRel, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at hp
    have ht : p.covers q = true := ov_covers_iff.mpr ⟨hp.1.1.symm, hp.2⟩
    exact ht.symm.trans hc

/-- Where one of two selections lies in a frozen value, nothing the first
selects is above what the second does outside such a value. -/
theorem ov_frozen_beside (sx : SibsO (some x)) (sy : SibsO (some y))
    (h : x.inFrozen = true ∨ y.inFrozen = true) {w : Place} (hw : w ∈ x.places) :
    (∀ q ∈ y.places, (machineRel.properPrefix w q && !w.root.isFrozen) = false ∧ w.strikes q = false) ∧
      ∀ b ∈ y.base?, w.strikes b = false := by
  have other {q : Place} (hq : y.inFrozen = true → q.root.isFrozen = true) (nf : w.root.isFrozen = false) :
      w.overlaps q = false := by
    refine ov_overlaps_of_root fun e => ?_
    rw [ov_place_frozen sx hw] at nf
    have hq := hq (h.resolve_left (by rw [nf]; decide))
    rw [← e, ov_place_frozen sx hw, nf] at hq
    cases hq
  have at_ (q) (hq : q ∈ y.places) (nf : w.root.isFrozen = false) : w.overlaps q = false :=
    other (fun f => (ov_place_frozen sy hq).trans f) nf
  refine ⟨fun q hq => ⟨ov_outside_of fun nf => (ov_no_prefix_of_apart (at_ q hq nf)).1,
    ov_outside_of fun nf => (ov_no_prefix_of_apart (at_ q hq nf)).2⟩, fun b hb => ?_⟩
  refine ov_outside_of fun nf => (ov_no_prefix_of_apart (other (fun f => ?_) nf)).2
  cases y with
  | one => cases hb
  | elems p es =>
    have eq : some p = some b := hb
    cases eq
    exact f

/-! ## The depth of one step -/

private theorem depth_one {q : Place} {a : StepR Ty} (ha : a ≠ .deref) (hc : a ≠ .content)
    (he : selStep tc val st (.one q) a = some x) :
    x.base?.isSome = a.selectsElems ∧
      x.pathDepth = q.path.length + (if a.isSlot then 2 else 1) := by
  cases a with
  | deref => contradiction
  | content => contradiction
  | field _ | payload _ _ | measure _ =>
    simp only [selStep, Option.some.injEq] at he
    subst x
    simp [Sel.base?, Sel.pathDepth, StepR.selectsElems, StepR.isSlot, Place.below]
  | key i =>
    rcases ov_sel_key (tc := tc) (val := val) (st := st) q i with e | e <;> rw [e] at he <;> cases he
    simp [Sel.base?, Sel.pathDepth, StepR.selectsElems, StepR.isSlot, Place.below]
  | keys i =>
    rcases ov_sel_keys (tc := tc) (val := val) (st := st) q i with e | ⟨_, e, _, _⟩ <;>
      rw [e] at he <;> cases he
    exact ⟨rfl, rfl⟩
  | segment u i =>
    rcases ov_sel_segment (tc := tc) (val := val) (st := st) q u i with e | ⟨_, _, _, _, e⟩ <;>
      rw [e] at he <;> cases he
    exact ⟨rfl, rfl⟩
  | index _ _ | range _ _ _ | segAll _ | page _ _ | part _ _ =>
    cases hd : descriptor st q with
    | none => simp [selStep, hd] at he
    | some d =>
      obtain ⟨n, hh, c⟩ := d
      simp [selStep, hd, slotPlaces, Layout.slotPath] at he
      subst x
      simp [Sel.base?, Sel.pathDepth, StepR.selectsElems, StepR.isSlot, Place.below, Place.run, RunBase.advance]

/-- Which steps select elements does not depend on the store. -/
theorem ov_step_kind {z : Sel} {a : StepR Ty} (ha : a ≠ .deref) (he : selStep tc val st z a = some x) :
    x.base?.isSome = a.selectsElems := by
  by_cases hc : a = .content
  · subst hc
    rcases ov_content_shape (tc := tc) (val := val) (st := st) z with e | ⟨_, _, _, _, e⟩ <;>
      rw [e] at he <;> cases he
    rfl
  cases z with
  | one => exact (depth_one ha hc he).1
  | elems b es =>
    cases a with
    | deref => contradiction
    | index u i =>
      rw [ov_sel_elems_index] at he
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp he
      rfl
    | range u lo hi =>
      rw [ov_sel_elems_range] at he
      split at he
      · cases he
      · cases he
        rfl
    | measure m =>
      rw [ov_sel_elems_measure] at he
      split at he
      · cases he
        rfl
      · cases he
    | _ => cases he

/-- A successful walk that ends outside every frozen value has the computed
depth for its actual starting kind. A range preserves its base through a
re-slice, even one with no elements. -/
theorem ov_suffixDepth (hwf : rangesWellFormed st = true) (hs : SibsO (some sel))
    (hd : StepR.deref ∉ s) (he : s.foldl (ovStep tc val st) (some sel) = some x)
    (nf : x.inFrozen = false) :
    SibsO (some x) ∧ ∃ m, suffixDepth sel.base?.isSome s = some m ∧
      x.pathDepth = sel.pathDepth + m := by
  induction s generalizing sel with
  | nil => cases he; exact ⟨hs, 0, rfl, rfl⟩
  | cons a ss ih =>
    have ha : a ≠ .deref := fun e => hd (by simp [e])
    have hss : StepR.deref ∉ ss := fun h => hd (List.mem_cons_of_mem _ h)
    have hc : a ≠ .content := by
      rintro rfl
      rw [ov_fold_frozen hwf hs hd he (.inr List.mem_cons_self)] at nf
      cases nf
    rw [List.foldl_cons] at he
    cases hstep : ovStep tc val st (some sel) a with
    | none =>
      rw [hstep, ov_none] at he
      contradiction
    | some z =>
      rw [hstep] at he
      have hz := ov_sibs_step (tc := tc) (val := val) hwf hs a
      rw [hstep] at hz
      obtain ⟨sx, m, hm, hl⟩ := ih hz hss he
      refine ⟨sx, ?_⟩
      rw [ov_step_some] at hstep
      cases sel with
      | one q =>
        obtain ⟨kind, len⟩ := depth_one ha hc hstep
        rw [kind] at hm
        refine ⟨(if a.isSlot then 2 else 1) + m, ?_, ?_⟩
        · have eq : suffixDepth false (a :: ss) =
              (suffixDepth a.selectsElems ss).map ((if a.isSlot then 2 else 1) + ·) := by
            cases a <;> first | rfl | contradiction
          change suffixDepth false (a :: ss) = _
          rw [eq, hm]
          rfl
        · rw [hl, len, Nat.add_assoc]
          rfl
      | elems b es =>
        cases a with
        | deref => contradiction
        | index u i =>
          rw [ov_sel_elems_index] at hstep
          obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hstep
          have len := ov_place_depth (p := p) hs (ov_mem_of_get es _ _ hp)
          change x.pathDepth = p.path.length + m at hl
          rw [len] at hl
          exact ⟨m, hm, hl⟩
        | range u lo hi =>
          rw [ov_sel_elems_range] at hstep
          split at hstep
          · contradiction
          cases hstep
          exact ⟨m, hm, hl⟩
        | measure k =>
          rw [ov_sel_elems_measure] at hstep
          split at hstep
          case isFalse => contradiction
          cases hstep
          have len : (Sel.one (b.below [Layout.lengths, es.length])).pathDepth = (Sel.elems b es).pathDepth := by
            simp [Sel.pathDepth, Place.below]
          rw [len] at hl
          exact ⟨m, hm, hl⟩
        | _ => cases hstep

/-! ## Comparing prefixes -/

/-- The extra depth check only adds possible ancestors. The disjointness
filter is shared by the old and extended comparisons. -/
theorem ov_suffix_preserves (cmp : Nat → Nat → Bool) (s t : List (StepR Ty)) (hit : Bool)
    (h : (cmp (levelsOf s) (levelsOf t) && hit) = true) : (suffixMayReach cmp s t && hit) = true := by
  obtain ⟨hc, hh⟩ := Bool.and_eq_true_iff.mp h
  simp [suffixMayReach, hc, hh]

/-- A comparison that asks one more question answers no only where the
question it extends does. -/
theorem ov_and_of_or {a b c : Bool} (h : ((a || b) && c) = false) : (a && c) = false := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact h

omit [DecidableEq Ty] in
theorem ov_cut_prefix (t : List (StepR Ty)) (n : Nat) : takeLevels t n <+: t := by
  unfold takeLevels
  cases (List.range (t.length + 1)).reverse.find? (fun k => decide (levelsOf (t.take k) ≤ n)) with
  | none => exact ⟨t, rfl⟩
  | some k => exact ⟨t.drop k, List.take_append_drop k t⟩

/-- A separating pair in the cut is still present in the full comparison. -/
theorem ov_judgeSteps_append {base : RPlace Ty} {same : Bool}
    (h : judgeSteps tc pr base s t same = .disjoint) (rest : List (StepR Ty)) :
    judgeSteps tc pr base s (t ++ rest) same = .disjoint := by
  induction s generalizing base t same with
  | nil => cases t <;> cases same <;> simp [judgeSteps] at h
  | cons a ss ih =>
    cases t with
    | nil => simp [judgeSteps] at h
    | cons b ts =>
      cases he : stepJudge tc pr base a b <;>
        simp only [List.cons_append, judgeSteps, he] at h ⊢
      · exact ih h
      · exact ih h
      · contradiction

/-- A negative prefix answer either separates the two full walks or
excludes the requested comparison of their actual depths. -/
theorem ov_prefixWalkFrom {entry : Store} (cells : LawfulCells tc)
    (hf : ∀ q, pr q = true → q.answerHolds tc val entry act = true)
    (hwf : rangesWellFormed st = true) {base : RPlace Ty}
    (hs : SibsO (some sel)) (hn : base.elemsDistinct tc = true → NodupO (some sel))
    (ex : s.foldl (ovStep tc val st) (some sel) = some x) (ox : OkFrom tc val st (some sel) s)
    (ey : t.foldl (ovStep tc val st) (some sel) = some y) (oy : OkFrom tc val st (some sel) t)
    (fx : x.inFrozen = false) (fy : y.inFrozen = false)
    (cmp : Nat → Nat → Bool) (add : ∀ k m n, cmp (k + m) (k + n) = cmp m n)
    (h : (suffixMayReach cmp s t &&
      judgeSteps tc pr base s (takeLevels t (levelsOf s)) true != .disjoint) = false) :
    ApartBaseO (some x) (some y) ∨
      SibsO (some x) ∧ SibsO (some y) ∧ cmp x.pathDepth y.pathDepth = false := by
  by_cases hj : judgeSteps tc pr base s (takeLevels t (levelsOf s)) true = .disjoint
  · obtain ⟨rest, he⟩ := ov_cut_prefix t (levelsOf s)
    have full := ov_judgeSteps_append hj rest
    rw [he] at full
    have apart := ov_walkFrom cells hf hwf full hs hn ox oy
    rw [ex, ey] at apart
    exact .inl apart
  rw [bne_iff_ne.mpr hj, Bool.and_true] at h
  simp only [suffixMayReach, depthAt, Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨_, ds⟩, dt⟩, one⟩, elems⟩ := h
  obtain ⟨sx, m, hm, lx⟩ := ov_suffixDepth hwf hs (by simpa using ds) ex fx
  obtain ⟨sy, n, hn', ly⟩ := ov_suffixDepth hwf hs (by simpa using dt) ey fy
  refine .inr ⟨sx, sy, ?_⟩
  rw [lx, ly, add]
  cases kind : sel.base?.isSome with
  | false =>
    rw [kind] at hm hn'
    rw [hm, hn'] at one
    exact one
  | true =>
    rw [kind] at hm hn'
    rw [hm, hn'] at elems
    exact elems

theorem ov_no_cover {p q : Place} (h : q.path.length < p.path.length) : p.covers q = false := by
  cases he : p.covers q with
  | false => rfl
  | true => exact absurd (ov_covers_iff.mp he).2.length_le (Nat.not_le.mpr h)

theorem ov_base_of_depth (sx : SibsO (some x)) (h : y.pathDepth ≤ x.pathDepth)
    {w : Place} (hw : w ∈ x.places) : ∀ b ∈ y.base?, w.covers b = false := by
  intro b hb
  apply ov_no_cover
  rw [ov_place_depth sx hw]
  exact Nat.lt_of_lt_of_le (base_depth hb) h

theorem ov_base_of_apart (ha : ApartBaseO (some x) (some y))
    {w : Place} (hw : w ∈ x.places) : ∀ b ∈ y.base?, w.strikes b = false := by
  intro b hb
  cases y with
  | one => cases hb
  | elems p es =>
    have eq : some p = some b := hb
    cases eq
    exact ha.2 w (ov_places_reach hw) b es rfl

/-- The same of two places compared outside the value of a frozen object. -/
theorem ov_no_prefix_of_clear {p q : Place} (h : p.clashes q = false) :
    (machineRel.properPrefix p q && !p.root.isFrozen) = false ∧ p.strikes q = false :=
  ⟨ov_outside_of fun nf => (ov_no_prefix_of_apart (ov_unfrozen nf h)).1, ov_clear_strikes h⟩

/-- The overlap and both REF-2 prefix comparisons of two covers of one
identity protect the selected places and the base of a captured range. -/
theorem suffixJudgmentAtAccess : SuffixJudgmentAtAccess := by
  intro Ty _ tc pr val entry st act sel x y a b id s t _ _ cells hwf hf start hs ht hx hy
  have init : SibsO (some sel) ∧ NodupO (some sel) := by
    cases sel with
    | one => exact ⟨trivial, trivial⟩
    | elems p es => exact ov_range_ok (r := p.root) (keys := []) start
  obtain ⟨ex, ox⟩ := ov_stepsFrom hx hs
  obtain ⟨ey, oy⟩ := ov_stepsFrom hy ht
  by_cases frozen : x.inFrozen = true ∨ y.inFrozen = true
  · have sx := ov_sibs_fold (tc := tc) (val := val) hwf s init.1
    have sy := ov_sibs_fold (tc := tc) (val := val) hwf t init.1
    rw [ex] at sx
    rw [ey] at sy
    refine ⟨fun _ w hw => ?_, fun _ w hw => ?_, fun h w hw => ?_⟩
    · have both := ov_frozen_beside sx sy frozen hw
      exact ⟨fun q hq => (both.1 q hq).1, both.2⟩
    · have both := ov_frozen_beside sx sy frozen hw
      exact ⟨fun q hq => (both.1 q hq).2, both.2⟩
    · have hj : judgeSteps tc pr a s t true = .disjoint := by simpa [overlapsLoc, judgeLoc] using h
      have ha := ov_walkFrom cells hf hwf hj init.1 (fun _ => init.2) ox oy
      rw [ex, ey] at ha
      exact ⟨fun q hq => ha.1 w (ov_places_reach hw) q (ov_places_reach hq), ov_base_of_apart ha hw⟩
  obtain ⟨fx, fy⟩ := not_or.mp frozen
  have pref := ov_prefixWalkFrom cells hf hwf (base := ⟨.binding "", []⟩) init.1
    (fun _ => init.2) ex ox ey oy (Bool.eq_false_iff.mpr fx) (Bool.eq_false_iff.mpr fy)
  refine ⟨?_, ?_, ?_⟩
  · intro h w hw
    simp only [mayProperPrefix, beq_self_eq_true, ↓reduceIte] at h
    rcases pref (fun m n => decide (m < n)) (by intros; simp) (ov_and_of_or h) with ha | ⟨sx, sy, le⟩
    · exact ⟨fun q hq => (ov_no_prefix_of_clear (ha.1 w (ov_places_reach hw) q (ov_places_reach hq))).1, ov_base_of_apart ha hw⟩
    · have ge : y.pathDepth ≤ x.pathDepth := by simpa using le
      refine ⟨?_, fun b hb => ov_outside (ov_base_of_depth sx ge hw b hb)⟩
      intro q hq
      apply ov_outside
      have hle : q.path.length ≤ w.path.length := by rw [ov_place_depth sx hw, ov_place_depth sy hq]; exact ge
      simp [machineRel, Nat.not_lt.mpr hle]
  · intro h w hw
    simp only [mayPrefixOrSelf, beq_self_eq_true, ↓reduceIte] at h
    rcases pref (fun m n => decide (m ≤ n)) (by intros; simp) h with ha | ⟨sx, sy, lt⟩
    · exact ⟨fun q hq => (ov_no_prefix_of_clear (ha.1 w (ov_places_reach hw) q (ov_places_reach hq))).2, ov_base_of_apart ha hw⟩
    · have gt : y.pathDepth < x.pathDepth := by simpa using lt
      refine ⟨?_, fun b hb => ov_outside (ov_base_of_depth sx (Nat.le_of_lt gt) hw b hb)⟩
      intro q hq
      apply ov_outside
      apply ov_no_cover
      rw [ov_place_depth sx hw, ov_place_depth sy hq]
      exact gt
  · intro h w hw
    have hj : judgeSteps tc pr a s t true = .disjoint := by simpa [overlapsLoc, judgeLoc] using h
    have ha := ov_walkFrom cells hf hwf hj init.1 (fun _ => init.2) ox oy
    rw [ex, ey] at ha
    exact ⟨fun q hq => ha.1 w (ov_places_reach hw) q (ov_places_reach hq), ov_base_of_apart ha hw⟩

/-- The original statement compares in the answering store itself. -/
theorem suffixJudgmentSound : SuffixJudgmentSound := by
  intro Ty _ tc pr val st
  exact suffixJudgmentAtAccess Ty tc pr val st st

end Kernel
