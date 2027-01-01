module

public import Whitefoot.ChapterSettingProof.SelectionLayout
public import Whitefoot.ChapterSettingProof.RangeWords
public import Whitefoot.ChapterSettingProof.CountWords
public import Whitefoot.ChapterSettingProof.Rows
public import Whitefoot.ChapterSettingProof.Equality
public import Whitefoot.ChapterSettingProof.Presence
public import Whitefoot.CarriedNames

/-! # The chapters' state laws

`ChapterInput.stateLaws` combines the proofs of the operation table laws
in `ChapterSettingProof/Rows.lean`, the type and storage laws in
`ChapterSettingProof` and the measure facts below.
-/

@[expose] public section


namespace Kernel

/-! ## Types, measures and parts -/

/-- A measure's facts name only the value and the measure. -/
def ChapterMeasureFactsNames : Prop := ChapterLaw fun σ =>
  ∀ (ty : σ.Ty) (m : String) (x y : Term), ∀ rel ∈ σ.fullMeasureFacts ty m x y,
    ∀ z ∈ rel.names, z ∈ x.names ∨ z ∈ y.names

/-- A measure's facts read the measure and other measures of the same value, and
no part of the value beside them. -/
def ChapterMeasureFactsUses : Prop := ChapterLaw fun σ =>
  ∀ (ty : σ.Ty) (m : String) (x y : Term), ∀ rel ∈ σ.fullMeasureFacts ty m x y,
    ∀ bs, ∀ u ∈ rel.readUses bs, u ∈ y.readUses bs ∨ ∃ k, u ∈ (Term.measure x k).readUses bs

/-- A measure's facts are stable where the value and the measure are. -/
def ChapterMeasureFactsStable : Prop := ChapterLaw fun σ =>
  ∀ (ty : σ.Ty) (m : String) (x y : Term),
    x.stable = true → y.stable = true → ∀ rel ∈ σ.fullMeasureFacts ty m x y, rel.stable = true

private theorem literal_measure_fact (I : ChapterInput) (ty : MT) (m : String) (y : Term)
    (r : Rel) (hr : r ∈ I.measureFacts ty m y) :
    ∃ op n, r = .cmp op y (.lit 64 false n) := by
  cases ty with
  | owned t =>
    simp only [ChapterInput.measureFacts] at hr
    split at hr
    case isFalse => cases hr
    cases h : I.measureCell (.owned t) m with
    | none => simp [h] at hr
    | some cell =>
      simp only [h, Option.map_some, Option.getD_some] at hr
      cases cap : constCapacityOf t <;> cases cell <;> simp [MeasureCell.facts, cap] at hr
      all_goals first | exact ⟨_, _, hr⟩ | exact ⟨_, _, hr.2⟩
  | _ => cases hr

private theorem sibling_names (x : Term) (m z : String) : z ∈ (Term.measure x m).names ↔ z ∈ x.names := by
  simp only [Frames.mem_names_iff, Term.normAt, Term.formedReads, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨s,h | rfl,hs⟩
    · exact ⟨s,h,hs⟩
    · exact Carry.root_formed (x.normAt false) hs
  · rintro ⟨s,h,hs⟩
    exact ⟨s,Or.inl h,hs⟩

private theorem link_names (link : MeasureLink) (x y : Term) (r : Rel)
    (hr : r ∈ link.relations x y) (z : String) (hz : z ∈ r.names) : z ∈ x.names ∨ z ∈ y.names := by
  have cmp (op : Cmp) (a b : Term) : z ∈ (Rel.cmp op a b).names ↔ z ∈ a.names ∨ z ∈ b.names := by
    simp only [Rel.names, Term.names, Rel.reads, List.mem_eraseDups, List.filterMap_append, List.mem_append]
  have both (a b : Rel) : z ∈ (Rel.truth2 .bor a b).names ↔ z ∈ a.names ∨ z ∈ b.names := by
    simp only [Rel.names, Rel.reads, List.mem_eraseDups, List.filterMap_append, List.mem_append]
  have zero : (Term.lit 64 false 0).names = [] := rfl
  cases link <;> simp [MeasureLink.relations] at hr
  all_goals
    first | subst r | rcases hr with rfl | rfl | rfl
    all_goals
      simp only [both, cmp, sibling_names, zero, List.not_mem_nil, or_false, false_or] at hz
      first | exact hz | exact Or.comm.mp hz

theorem chapterMeasureFactsNames : ChapterMeasureFactsNames := by
  intro I _ ty m x y r hr z hz
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨op, n, rfl⟩ := literal_measure_fact I ty m y r hr
    right
    have empty : (Term.lit 64 false n).reads = [] := rfl
    simpa only [Rel.names, Rel.reads, empty, List.append_nil, Term.names] using hz
  · exact link_names _ _ _ _ hr _ hz

private theorem lit_uses (bs : List Binder) (b : Nat) (s : Bool) (z : Int) : (Term.lit b s z).readUses bs = [] := by
  simp [Term.readUses, Term.norm, Term.normAt, Term.usesIn]

theorem chapterMeasureFactsUses : ChapterMeasureFactsUses := by
  intro I _ ty m x y r hr bs u hu
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨op, n, rfl⟩ := literal_measure_fact I ty m y r hr
    left
    simpa only [Rel.readUses, lit_uses, List.append_nil] using hu
  · generalize I.chapterSetting.measureLink ty m = link at hr
    cases link <;> simp only [MeasureLink.relations, List.mem_cons, List.not_mem_nil, or_false] at hr
    · subst r
      exact (List.mem_append.1 hu).imp_right fun h => ⟨"cap", h⟩
    · rcases hr with rfl | rfl | rfl <;>
        simp only [Rel.readUses, lit_uses, List.append_nil, List.nil_append, List.mem_append] at hu
      · exact hu.imp_right fun h => ⟨"len", h⟩
      · exact hu.symm.imp_right fun h => ⟨"len", h⟩
      · exact hu.symm.imp_right fun h => ⟨"len", h⟩

theorem chapterMeasureFactsStable : ChapterMeasureFactsStable := by
  intro I _ ty m x y hx hy r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨op, n, rfl⟩ := literal_measure_fact I ty m y r hr
    simp [Rel.stable, Term.stable, hy]
  · generalize I.chapterSetting.measureLink ty m = link at hr
    cases link <;> simp [MeasureLink.relations] at hr
    all_goals
      first | subst r | rcases hr with rfl | rfl | rfl
      all_goals simp [Rel.stable, Term.stable, hx, hy]

/-- A value of an integer type is an integer of its range [TYPE-1]. -/
def ChapterRanges : Prop := ChapterLaw fun σ =>
  ∀ (w : Owned) (ty : σ.Ty) (lo hi : Int), σ.typed w ty = true → σ.range ty = some (lo, hi) →
    ∃ b s z, w = .int b s z ∧ lo ≤ z ∧ z ≤ hi

/-- What a path selects in a value of a type is a value of the path's type. -/
def ChapterParts : Prop := ChapterLaw fun σ =>
  ∀ (idx : String → Option Int) (w : Owned) (ty : σ.Ty) (path : SPath) (q : Path) (ty' : σ.Ty)
      (w' : Owned),
    σ.typed w ty = true → walkPath σ idx w ty path = some (q, ty') → w.at? q = some w' → σ.typed w' ty' = true

/-- A value of a type with a part that steps of the type lead to replaced by a
value of the part's type is one of the type [TYPE-12]. The part may be a slot that no
offset selects; it holds a value, so a vacant one is not filled. -/
def ChapterPartReplaced : Prop := ChapterLaw fun σ =>
  ∀ (w w' w'' : Owned) (ty ty' : σ.Ty) (q : Path),
    σ.typed w ty = true → TypeLeads σ (tagsIn w) ty q ty' → (w.at? q).isSome = true → σ.typed w' ty' = true →
    w.setAt q (some w') = some w'' → σ.typed w'' ty = true

/-- No measure is the whole value. -/
def ChapterMeasureInside : Prop := ChapterLaw fun σ =>
  ∀ (ty : σ.Ty) (a : Owned) (m : String), σ.measurePath ty a m ≠ some []

/-- What a selector names in a range's projection depends on the number of
elements alone. -/
def ChapterProjectionRowSlots : Prop := ChapterLaw fun σ =>
  ∀ (ty el : σ.Ty) (a b : Owned) (sel : SRowSelection) idx,
    σ.element ty = some el → a.partCount = b.partCount →
    σ.rowSlots (σ.projectionTy ty) a sel idx = σ.rowSlots (σ.projectionTy ty) b sel idx

/-- A value of a type holds a value at each part a step reaches [TYPE-12]. -/
def ChapterPartPresent : Prop := ChapterLaw fun σ =>
  ∀ (ty el : σ.Ty) (a : Owned) (s : ObservationStep) (p : Path),
    σ.typed a ty = true → s.part σ a ty = some (p, el) → (a.at? p).isSome = true

/-- What a value of a type holds in a slot is one of the type's elements [TYPE-12]. -/
def ChapterSlotsTyped : Prop := ChapterLaw fun σ =>
  ∀ (ty el : σ.Ty) (a c : Owned) (k : Nat), σ.typed a ty = true → σ.element ty = some el →
    a.at? (σ.toRelSetting.slotPath ty k) = some c → σ.typed c el = true

/-- Each present entry of a typed map has its entry type [TYPE-12]. -/
def ChapterEntriesTyped : Prop := ChapterLaw fun σ =>
  ∀ (ty el : σ.Ty) (a c : Owned) (k : Nat), σ.typed a ty = true → σ.entry ty = some el →
    a.at? (σ.toRelSetting.slotPath ty k) = some c → σ.typed c el = true

/-- Where a subscript selects one element, each offset below the length selects
a slot. -/
def ChapterSlotInside : Prop := ChapterLaw fun σ =>
  ∀ (ty el : σ.Ty) (a : Owned) (z n : Int), σ.typed a ty = true → σ.element ty = some el →
    σ.selectsElement ty = true →
    σ.measure ty "len" a = some n → 0 ≤ z → z < n → (σ.slot ty a z).isSome = true

/-- A value of a type has each measure of the type, a `u64` [MSR-1]. -/
def ChapterMeasurePresent : Prop := ChapterLaw fun σ =>
  ∀ (ty : σ.Ty) (m : String) (a : Owned), σ.typed a ty = true → σ.hasMeasure ty m = true →
    ∃ z, σ.measure ty m a = some z ∧ inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true

/-- The converse of equality by parts on complete comparisons [OP-16]. -/
def ChapterEqualValues : Prop := ChapterLaw EqualValues

theorem chapterRanges : ChapterRanges := fun I _ => ChapterInput.ranges (I := I)

theorem chapterMeasureInside : ChapterMeasureInside := fun I _ => ChapterInput.measure_inside (I := I)

theorem chapterProjectionRowSlots : ChapterProjectionRowSlots := fun I _ => ChapterInput.projection_row_slots (I := I)

theorem chapterMeasurePresent : ChapterMeasurePresent := fun I _ => ChapterInput.measure_present (I := I)

theorem chapterParts : ChapterParts := by
  intro I L idx w ty path q el c typed walk found
  exact ChapterInput.occupied L.plain typed
    (DescribeProof.ReferencesSelect.leads_of_walk path w ty el q walk) found

theorem chapterPartReplaced : ChapterPartReplaced := fun _ L => ChapterInput.replaced L.plain

theorem chapterSlotsTyped : ChapterSlotsTyped := by
  intro I L ty el a c k typed elem found
  exact ChapterInput.occupied L.plain typed
    (.cons _ [] el el (.slot k el elem) (.nil _ _)) (by simpa only [List.append_nil] using found)

theorem chapterEntriesTyped : ChapterEntriesTyped := by
  intro I L ty el a c k typed elem found
  exact ChapterInput.occupied L.plain typed
    (.cons _ [] el el (.entry k el elem) (.nil _ _)) (by simpa only [List.append_nil] using found)

theorem chapterSlotInside : ChapterSlotInside := fun I _ => ChapterInput.slot_inside (I := I)

theorem chapterPartPresent : ChapterPartPresent := fun _ L => ChapterInput.part_present L.plain

theorem chapterEqualValues : ChapterEqualValues := fun _ L => ChapterInput.equal_values L

/-- The original, stronger observation agreement suffices on the structural domain. -/
theorem ChapterInput.equal_of_observations {I : ChapterInput} (L : I.Lawful) (t : MT) (a b : Owned)
    (ha : I.typed a t = true) (hb : I.typed b t = true) (domain : EqualityDomain I.chapterSetting t)
    (same : ∀ q p u x y, SPath.subscripts q = [] →
      walkPath I.chapterSetting (fun _ => none) a t q = some (p, u) → a.at? p = some x → b.at? p = some y →
      x.tag? = y.tag? ∧ (Val.ofOwned x).asInt = (Val.ofOwned y).asInt) : eqValue a b = true := by
  apply equal_values L t a b ha hb domain
  intro q p u x y no walk left right
  have h := same q p u x y no walk left right
  exact ⟨fun _ => h.1, fun _ => h.2⟩

/-! ## All of them -/

/-- The chapters' setting meets every law of `StateLaws`, for a lawful input. -/
theorem ChapterInput.stateLaws {I : ChapterInput} (L : I.Lawful) :
    StateLaws I.chapterSetting where
  theory_sound := (ChapterInput.theory_laws (I := I)).1
  theory_sup := (ChapterInput.theory_laws (I := I)).2.1
  sup_holds := (ChapterInput.theory_laws (I := I)).2.2
  row_facts := ChapterInput.rowFacts I L
  row_commutes := ChapterInput.rowCommutes I L
  row_cmp := ChapterInput.rowCmp I L
  row_truth := ChapterInput.rowTruth I L
  row_query := ChapterInput.rowQuery I L
  row_value := ChapterInput.rowValue I L
  float_values := ChapterInput.floatValues
  truth_variants := ChapterInput.truth_variants L
  row_facts_names := ChapterInput.rowFactsNames I L
  measure_facts_names := chapterMeasureFactsNames I L
  measure_facts_uses := chapterMeasureFactsUses I L
  row_facts_stable := ChapterInput.rowFactsStable I L
  measure_facts_stable := chapterMeasureFactsStable I L
  ranges := chapterRanges I L
  variants := ChapterInput.variants_law
  parts := chapterParts I L
  part_replaced := chapterPartReplaced I L
  entry_slots := ChapterInput.entry_slots
  typed_entry_layout := fun _ _ _ => ChapterInput.typed_entry_layout (I := I)
  entry_alone := ChapterInput.entry_alone
  literal_measures := ChapterInput.measures_law
  measures ty m x y f w z hx read hy typed agree r hr :=
    (List.mem_append.mp hr).elim (ChapterInput.measures_law ty m x y f w z hx read hy r)
      (ChapterInput.linked_measures ty m x y f w z read hy typed agree r)
  const_bounds := ChapterInput.const_bounds
  range_ordered := ChapterInput.range_ordered
  variants_distinct := ChapterInput.variants_distinct L
  layout_stable := ChapterInput.layout_stable
  measure_path := ChapterInput.measure_path
  slot_admitted := ChapterInput.slot_admitted
  segment_admitted := ChapterInput.segment_admitted
  layout_apart := ChapterInput.layout_apart
  slots_apart := ChapterInput.slots_apart
  steps_fields := ChapterInput.steps_fields
  steps_payloads := ChapterInput.steps_payloads
  measure_inside := chapterMeasureInside I L
  lookup_reads := ChapterInput.lookup_reads
  wild_slots_beside := ChapterInput.slots_beside
  layout_flat := ChapterInput.layout_flat
  wild_part_slots := ChapterInput.part_slots
  parts_unmapped := ChapterInput.parts_unmapped
  entries_no_field := ChapterInput.entries_no_field
  projection_row_slots := chapterProjectionRowSlots I L
  projection_slots := ChapterInput.projection_slots
  validity_extends d r :=
    ⟨⟨r, [], ⟨none, []⟩, true⟩ :: d, by
      show ((r == r && true) || ValidityDigest.valid d r) = true
      rw [beq_self_eq_true]
      rfl, fun r' h => by
      show ((r == r' && true) || ValidityDigest.valid d r') = true
      rw [show ValidityDigest.valid d r' = true from h, Bool.or_true]⟩
  referent_no_value := ChapterInput.referent_no_value
  int_no_referent := ChapterInput.int_no_referent
  referent_not_reference := ChapterInput.referent_not_reference
  part_plain := ChapterInput.part_plain
  int_no_element := ChapterInput.int_no_element
  int_no_field := ChapterInput.int_no_field
  int_no_payload := ChapterInput.int_no_payload
  int_no_entry := ChapterInput.int_no_entry
  referent_plain := ChapterInput.referent_plain
  referent_no_part := ChapterInput.referent_no_part
  element_len := ChapterInput.element_len
  slot_outside := ChapterInput.slot_outside
  parts_distinct := ChapterInput.parts_distinct
  part_present := chapterPartPresent I L
  part_inside := ChapterInput.part_inside
  slots_typed := chapterSlotsTyped I L
  entries_typed := chapterEntriesTyped I L
  entries_viewed := ChapterInput.entries_viewed
  slot_inside := chapterSlotInside I L
  run_slots := ChapterInput.run_slots
  segment_order := ChapterInput.segment_order
  descriptor_slots := ChapterInput.descriptor_slots
  slots_aligned := ChapterInput.slots_aligned
  support_beside_len := ChapterInput.support_beside_len
  slot_within_both := ChapterInput.slot_within_both
  window_parts := ChapterInput.window_parts
  row_keeps := L.rowKeeps
  row_changes := L.rowChanges
  count_range := by
    intro z filtered
    change (decide (0 ≤ z) && decide (z ≤ (2 : Int) ^ 64 - 1)) = true at filtered
    simp only [Bool.and_eq_true, decide_eq_true_eq] at filtered
    change decide (0 ≤ z ∧ z < (2 : Int) ^ 64) = true
    exact decide_eq_true (by omega)
  range_words := ChapterInput.range_words I
  count_words := ChapterInput.count_words I
  measure_present := chapterMeasurePresent I L
  equal_values := chapterEqualValues I L
  same_ty := ChapterInput.same_ty
  same_ty_refl := ChapterInput.same_ty_refl
  const_names := L.constNames

end Kernel
