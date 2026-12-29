import Whitefoot.ChapterSettingProof.Inside
import Whitefoot.CarriedNames

/-!
# Which laws of `StateLaws` the chapters' setting is still to be proved to meet

`ChapterSettingProof/Parts.lean`, `Layout.lean`, `Values.lean` and `Windows.lean` prove most
laws of `ChapterInput.chapterSetting`. Each other one is a statement here, open until
its proof: #2085 proves those of the operation table's rows and #2084 those of
types, measures and parts. `ChapterInput.stateLaws` gives `StateLaws` of the
setting from them, so a law added to `StateLaws` is proved or stated here in
the same change.
-/

namespace Kernel

/-- A law holds of the chapters' setting over every lawful input. -/
def ChapterLaw (P : StateSetting → Prop) : Prop := ∀ I : ChapterInput, I.Lawful → P I.chapterSetting

/-! ## The operation table's rows (#2085) -/

/-- The facts a row states of its result hold of the value the operation gives. -/
def ChapterRowFacts : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (args : List Term) (res : Term) (ws : List Owned) (z : Owned)
      (f : RelFrame σ.toRelSetting),
    σ.apply r ws = some z → args.mapM (fun t => evalVal σ.toRelSetting f t) = some (ws.map Val.ofOwned) →
    evalVal σ.toRelSetting f res = some (Val.ofOwned z) →
    ∀ rel ∈ σ.rowFacts r args res, evalRel σ.toRelSetting f rel = some true

/-- A row marked commutative gives one value for both orders of its operands. -/
def ChapterRowCommutes : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (x y : Owned), σ.commutes r = true → σ.apply r [y, x] = σ.apply r [x, y]

/-- A comparison's row gives the truth of the relation it is read as. -/
def ChapterRowCmp : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (op : Cmp) (x y z : Owned) (a b : Term) (f : RelFrame σ.toRelSetting),
    σ.rowCmp r = some op → σ.apply r [x, y] = some z →
    evalVal σ.toRelSetting f a = some (Val.ofOwned x) → evalVal σ.toRelSetting f b = some (Val.ofOwned y) →
    ∃ t, evalRel σ.toRelSetting f (.cmp op a b) = some t ∧ z = Owned.bool t

/-- A row of truth values gives the value its truth table does. -/
def ChapterRowTruth : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (k : TruthRow) (ws : List Owned) (z : Owned),
    σ.rowTruth r = some k → σ.apply r ws = some z →
    ∃ bs t, ws = bs.map Owned.bool ∧ k.apply bs = some t ∧ z = Owned.bool t

/-- A query's row gives the truth of the relation that names it. -/
def ChapterRowQuery : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (ws : List Owned) (z : Owned) (args : Terms) (f : RelFrame σ.toRelSetting),
    σ.rowQuery r = true → σ.apply r ws = some z → evalVals σ.toRelSetting f args = some (ws.map Val.ofOwned) →
    ∃ t, evalRel σ.toRelSetting f (.bare (.row r [] args)) = some t ∧ z = Owned.bool t

/-- A row's facts name only its operands and its result. -/
def ChapterRowFactsNames : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (args : List Term) (res : Term), ∀ rel ∈ σ.rowFacts r args res,
    ∀ x ∈ rel.names, x ∈ args.flatMap Term.names ∨ x ∈ res.names

/-- A row's facts are stable where its operands and its result are. -/
def ChapterRowFactsStable : Prop := ChapterLaw fun σ =>
  ∀ (r : String) (args : List Term) (res : Term),
    args.all Term.stable = true → res.stable = true → ∀ rel ∈ σ.rowFacts r args res, rel.stable = true

/-! ## Types, measures and parts (#2084) -/

/-- A measure's facts name only the value and the measure. -/
def ChapterMeasureFactsNames : Prop := ChapterLaw fun σ =>
  ∀ (ty : σ.Ty) (m : String) (x y : Term), ∀ rel ∈ σ.fullMeasureFacts ty m x y,
    ∀ z ∈ rel.names, z ∈ x.names ∨ z ∈ y.names

/-- A measure's facts are stable where the value and the measure are. -/
def ChapterMeasureFactsStable : Prop := ChapterLaw fun σ =>
  ∀ (ty : σ.Ty) (m : String) (x y : Term),
    x.stable = true → y.stable = true → ∀ rel ∈ σ.fullMeasureFacts ty m x y, rel.stable = true

private theorem literal_measure_fact (I : ChapterInput) (ty : MT) (m : String) (y : Term)
    (r : Rel) (hr : r ∈ I.measureFacts ty m y) :
    ∃ op n, r = .cmp op y (.lit 64 false n) := by
  cases ty with
  | owned t =>
    unfold ChapterInput.measureFacts at hr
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

/-- Two values of an equality type with the same variants and integers, and no
part with elements, are equal [OP-16]. -/
def ChapterEqualValues : Prop := ChapterLaw fun σ =>
  ∀ (ty : σ.Ty) (a b : Owned), σ.isEquality ty = true → σ.typed a ty = true → σ.typed b ty = true →
    (∀ (q : SPath) (u : σ.Ty), q.subscripts = [] → pathTy σ ty q = some u → σ.element u = none) →
    (∀ (q : SPath) (p : Path) (u : σ.Ty) (x y : Owned), q.subscripts = [] →
      walkPath σ (fun _ => none) a ty q = some (p, u) → a.at? p = some x → b.at? p = some y →
      x.tag? = y.tag? ∧ (Val.ofOwned x).asInt = (Val.ofOwned y).asInt) →
    eqValue a b = true

/-! ## All of them -/

/-- The chapters' setting meets every law of `StateLaws`, given those still
open. -/
theorem ChapterInput.stateLaws {I : ChapterInput} (L : I.Lawful)
    (rowFacts : ChapterRowFacts) (rowCommutes : ChapterRowCommutes) (rowCmp : ChapterRowCmp)
    (rowTruth : ChapterRowTruth) (rowQuery : ChapterRowQuery) (rowFactsNames : ChapterRowFactsNames)
    (rowFactsStable : ChapterRowFactsStable) (ranges : ChapterRanges) (parts : ChapterParts)
    (partReplaced : ChapterPartReplaced)
    (measureInside : ChapterMeasureInside) (projectionRowSlots : ChapterProjectionRowSlots)
    (partPresent : ChapterPartPresent) (slotsTyped : ChapterSlotsTyped) (slotInside : ChapterSlotInside)
    (measurePresent : ChapterMeasurePresent) (equalValues : ChapterEqualValues) :
    StateLaws I.chapterSetting where
  theory_sound := (ChapterInput.theory_laws (I := I)).1
  theory_sup := (ChapterInput.theory_laws (I := I)).2.1
  sup_holds := (ChapterInput.theory_laws (I := I)).2.2
  row_facts := rowFacts I L
  row_commutes := rowCommutes I L
  row_cmp := rowCmp I L
  row_truth := rowTruth I L
  row_query := rowQuery I L
  truth_variants := ChapterInput.truth_variants L
  row_facts_names := rowFactsNames I L
  measure_facts_names := chapterMeasureFactsNames I L
  row_facts_stable := rowFactsStable I L
  measure_facts_stable := chapterMeasureFactsStable I L
  ranges := ranges I L
  variants := ChapterInput.variants_law
  parts := parts I L
  part_replaced := partReplaced I L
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
  measure_inside := measureInside I L
  lookup_reads := ChapterInput.lookup_reads
  slots_beside := ChapterInput.slots_beside
  part_slots := ChapterInput.part_slots
  projection_row_slots := projectionRowSlots I L
  projection_slots := ChapterInput.projection_slots
  referent_no_value := ChapterInput.referent_no_value
  referent_single := ChapterInput.referent_single
  int_no_referent := ChapterInput.int_no_referent
  referent_not_reference := ChapterInput.referent_not_reference
  part_plain := ChapterInput.part_plain
  int_no_element := ChapterInput.int_no_element
  int_no_field := ChapterInput.int_no_field
  int_no_payload := ChapterInput.int_no_payload
  referent_plain := ChapterInput.referent_plain
  element_len := ChapterInput.element_len
  slot_outside := ChapterInput.slot_outside
  parts_distinct := ChapterInput.parts_distinct
  part_present := partPresent I L
  part_inside := ChapterInput.part_inside
  slots_typed := slotsTyped I L
  slot_inside := slotInside I L
  run_slots := ChapterInput.run_slots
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
  measure_present := measurePresent I L
  equal_values := equalValues I L
  same_ty := ChapterInput.same_ty
  same_ty_refl := ChapterInput.same_ty_refl
  const_names := L.constNames

end Kernel
