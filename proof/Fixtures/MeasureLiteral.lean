import Fixtures.FirstCaseCalls
import Whitefoot.CoverCheck
import Whitefoot.ChapterSettingLaws
import Whitefoot.DescribeProof.EdgeMeasures
import Whitefoot.DescribeProof.TransferShapes
import Whitefoot.StateProof.Measures

/-! # A measure demanded only after taking the other arm of a join

The symbolic code can observe an untyped literal from the untaken arm.
The capacity link holds on every typed value. So the state at the point a
symbolic run reaches need not cover the arrival, where the run keeps nothing of
its edges (`EveryRunCovered`). A run that keeps what a source program's edges give
does (`runsCovered`), and no source program has this code's edge (`outside_source`). -/

namespace MeasureLiteral
open Kernel Kernel.StateProof Kernel.StateProof.Extend

inductive Kind where
  | word | truth | measured
  deriving DecidableEq

def typed : Owned → Kind → Bool
  | w, .word => w.isInt 64 false
  | .agg false t .nil, .truth => decide (t < 2)
  | .agg false 0 .nil, .measured => true
  | _, _ => false

def setting (full : Bool) : StateSetting where
  Ty := Kind
  sameTy := fun x y => decide (x = y)
  named := fun _ => none
  int := fun _ _ => .word
  isInteger := fun t => decide (t = .word)
  unsigned := fun t => decide (t = .word)
  isEquality := fun _ => false
  variants := fun t => if t = .truth then some ["False", "True"] else none
  field := fun _ _ => none
  payloadField := fun _ _ _ => none
  accessible := fun _ _ => false
  referent := fun _ => none
  element := fun _ => none
  slot := fun _ _ _ => none
  hasMeasure := fun t m => decide (t = .measured) && (m == "len" || m == "cap")
  measure := fun t m a => if t = .measured then
      if m == "len" then some 1 else if m == "cap" then some (if full || a.tag?.isSome then 1 else 0)
      else none
    else none
  History := Bool
  refValid := fun h _ => h
  rowType := fun _ _ _ => none
  rowTotal := fun _ _ => false
  rowQuery := fun _ => false
  rowValue := fun _ _ _ _ => none
  constant := fun _ => none
  Carried := Empty
  carries := fun _ => []
  truth := .truth
  typed := typed
  range := fun t => if t = .word then some (0, 2^64 - 1) else none
  rowCmp := fun _ => none
  rowTruth := fun _ => none
  rowFacts := fun _ _ _ => []
  apply := fun _ _ => none
  measureFacts := fun _ _ _ _ => []
  measureLink := fun t m => if t = .measured ∧ m = "len" then .capacity else .none
  constBounds := fun _ => none
  rowPaths := fun _ _ => []
  rowWrites := fun _ => []
  component := fun _ => []
  carriedClause := Empty.elim
  theoryContra := fun _ => false
  theorySup := fun _ _ => none
  partSteps := fun _ => []
  partDepth := 0

variable {b : Bool}

private theorem measured_value {w : Owned} (h : typed w .measured = true) :
    w = .agg false 0 .nil := by
  unfold typed at h
  split at h <;> first | rfl | contradiction

private theorem link {ty : Kind} {m : String} {x y : Term} {r : Rel}
    (h : r ∈ (setting b).fullMeasureFacts ty m x y) :
    ty = .measured ∧ m = "len" ∧ r = .cmp .le y (.measure x "cap") := by
  by_cases e : ty = .measured ∧ m = "len"
  · exact ⟨e.1, e.2, by simpa [StateSetting.fullMeasureFacts, setting, e, MeasureLink.relations] using h⟩
  · simp [StateSetting.fullMeasureFacts, setting, e, MeasureLink.relations] at h

private theorem no_part (t : (setting b).Ty) (a : Owned) (s : ObservationStep) :
    s.part (setting b) a t = none := by
  change Kind at t
  cases s <;> cases t <;> rfl

private theorem layout (t : Kind) (a c : Owned) (q : LayoutQuery) (tags : a.tag? = c.tag?) :
    SameLayout (setting b) t a c q := by
  refine ⟨rfl, ?_⟩
  cases q with
  | slot => rfl
  | segment => intro _ _ _; rfl
  | rowSlots => intro; rfl
  | measure => exact ⟨rfl, by simp [setting, tags]⟩

theorem laws (b : Bool) : StateLaws (setting b) where
  theory_sound := by intro _ _ _ h; cases h
  theory_sup := by intro _ _ _ h; cases h
  sup_holds := by intro _ _ _ _ _ h; cases h
  row_facts := by intro _ _ _ _ _ _ h; cases h
  row_commutes := by intros; rfl
  row_cmp := by intro _ _ _ _ _ _ _ _ h; cases h
  row_truth := by intro _ _ _ _ h; cases h
  row_query := by intro _ _ _ _ _ h; cases h
  truth_variants := rfl
  row_facts_names := by intro _ _ _ _ h; cases h
  measure_facts_names := by
    intro ty m x y r hr z hz
    obtain ⟨_, _, rfl⟩ := link hr
    have sibling : z ∈ (Term.measure x "cap").names ↔ z ∈ x.names := by
      simp only [Frames.mem_names_iff, Term.normAt, Term.formedReads, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨s,h | rfl,hs⟩
        · exact ⟨s,h,hs⟩
        · exact Carry.root_formed (x.normAt false) hs
      · rintro ⟨s,h,hs⟩
        exact ⟨s,Or.inl h,hs⟩
    apply Or.comm.mp
    rw [← sibling]
    simpa only [Rel.names, Term.names, Rel.reads, List.mem_eraseDups, List.filterMap_append, List.mem_append] using hz
  measure_facts_uses := by
    intro ty m x y r hr bs u hu
    obtain ⟨_, _, rfl⟩ := link hr
    exact (List.mem_append.mp hu).imp id fun h => ⟨"cap", h⟩
  validity_extends := fun _ _ => ⟨true, rfl, fun _ _ => rfl⟩
  row_facts_stable := by intro _ _ _ _ _ _ h; cases h
  measure_facts_stable := by
    intro ty m x y hx hy r hr
    obtain ⟨_, _, rfl⟩ := link hr
    simp [Rel.stable, Term.stable, hx, hy]
  ranges := by
    intro w ty lo hi hw hr
    change Kind at ty
    cases ty <;> simp [setting] at hr
    obtain ⟨rfl, rfl⟩ := hr
    change w.isInt 64 false = true at hw
    cases w <;> simp [Owned.isInt, inRange] at hw
    exact ⟨_, _, _, rfl, hw.2.1, by omega⟩
  variants := by
    intro w ty vs hw hv
    change Kind at ty
    cases ty <;> simp [setting] at hv
    subst vs
    change typed w .truth = true at hw
    unfold typed at hw
    split at hw <;> first | contradiction | exact ⟨_, _, _, rfl, of_decide_eq_true hw⟩
  parts := by
    intro idx w ty path q el a hw walk at_
    cases path with
    | nil =>
      change some ([], ty) = some (q, el) at walk
      cases walk
      cases w <;> simp [Owned.at?] at at_ <;> subst a <;> exact hw
    | cons s rest =>
      change Kind at ty
      cases s <;> cases ty <;> simp [walkPath, setting] at walk
  part_replaced := by
    intro w a c ty el q _ reach _ _ set
    cases reach with
    | nil => cases w <;> cases set
    | cons _ _ _ _ step _ => cases step <;> simp [setting] at *
  literal_measures := by intro _ _ _ _ _ _ _ _ _ _ _ h; cases h
  measures := by
    intro ty m x y f w z _ hm hy hw siblings r hr
    obtain ⟨rfl, rfl, rfl⟩ := link hr
    obtain rfl := measured_value hw
    change some (1 : Int) = some z at hm
    cases hm
    have cap := siblings "cap" 1 (by cases b <;> rfl)
    rw [evalRel, hy, cap]
    rfl
  const_bounds := by intro _ _ _ h; cases h
  range_ordered := by
    intro ty lo hi hr
    change Kind at ty
    cases ty <;> simp [setting] at hr
    obtain ⟨rfl, rfl⟩ := hr
    decide
  variants_distinct := by
    intro ty vs h
    change Kind at ty
    cases ty <;> simp [setting] at h
    subst vs
    decide
  layout_stable := fun t a c q h _ _ => layout t a c q h
  measure_path := by intros; rfl
  slot_admitted := fun t a c z h _ _ _ => layout t a c (.slot z) h
  segment_admitted := fun t a c z h _ _ _ => layout t a c (.segment z) h
  layout_apart := by
    intro a ty s t q
    change Kind at ty
    cases s <;> cases ty <;> rfl
  slots_apart := by intros; rfl
  steps_fields := by intro _ _ _ _ h; cases h
  steps_payloads := by intro _ _ _ _ _ h; cases h
  measure_inside := by intro _ _ _ h; cases h
  lookup_reads := by intro _ _ _ _ _ _ _ h; cases h
  slots_beside := by intro _ _ _ _ _ h; cases h
  layout_flat := by
    intro t a q
    exact ⟨fun _ h => (by cases h), Nat.le_refl 1⟩
  part_slots := by intro _ _ _ h; change false = true at h; cases h
  parts_unmapped := by
    intro ty w hw
    refine ⟨?_, fun _ _ h => by cases h⟩
    rintro m rfl
    change Kind at ty
    cases ty <;> cases hw
  entries_no_field := by intros; rfl
  projection_row_slots := by intros; rfl
  projection_slots := by intro _ _ h; cases h
  referent_no_value := by intro _ _ _ h; cases h
  int_no_referent := by intros; rfl
  referent_not_reference := by intros; rfl
  part_plain := by intros; rfl
  int_no_element := by intros; rfl
  int_no_range := by intro _ _ _ h; cases h
  range_element := by intro _ _ _ _ h; cases h
  int_no_field := by intros; rfl
  int_no_payload := by intros; rfl
  referent_plain := by intro _ _ h; cases h
  element_len := by intro _ _ h; cases h
  slot_outside := by intro _ _ _ _ h; cases h
  parts_distinct := by intro _ _ _ _ _ _ _ h; rw [no_part] at h; cases h
  part_present := by intro _ _ _ _ _ _ h; rw [no_part] at h; cases h
  part_inside := by intro _ _ _ _ _ _ h; rw [no_part] at h; cases h
  plain_tags := by
    intro _ _ _ _
    exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun h => (by cases h)⟩
  slots_typed := by intro _ _ _ _ _ _ h; cases h
  entries_typed := by intro _ _ _ _ _ _ h; cases h
  slot_inside := by intro _ _ _ _ _ _ h; cases h
  run_slots := by intro _ _ h; cases h
  segment_order := by intro _ _ h; cases h
  descriptor_slots := by intro _ _ h; cases h
  slots_aligned := by intro _ _ _ _ _ _ _ _ _ _ h; cases h
  support_beside_len := by intro _ _ _ _ h; cases h
  slot_within_both := by intros; rfl
  window_parts := by intro _ _ _ _ _ _ _ _ h; cases h
  row_keeps := by intro _ _ _ _ _ _ _ _ _ _ _ h; cases h
  row_changes := by intro _ _ _ _ _ _ _ _ _ _ _ h; cases h
  end_rows :=
    { layout := by intro _ _ h; cases h
      take := by intro _ _ _ _ h; cases h
      place := by intro _ _ _ _ _ _ h; cases h
      elements := ⟨fun _ _ => [], (by intro _ _ _ _ _ _ _ h; cases h), (by intro _ _ _ _ _ h; cases h)⟩ }
  count_range := by
    intro z h
    change (decide (0 ≤ z) && decide (z ≤ 2^64 - 1)) = true at h
    simp [inRange] at *
    omega
  range_words := by intro _ _ _ _ h; cases h
  count_words := by
    constructor
    · intro z ty h
      change Kind at ty
      cases ty <;> simp [setting, typed, Owned.isInt, inRange] at h
      exact h.1
    · intro z h
      exact h
    · intro n g z ty m h
      change Kind at ty
      cases ty <;> first | rfl | cases h
    · intro _ _ _ _ h; cases h
  measure_present := by
    intro t m a ha hm
    simp [setting] at hm
    obtain ⟨rfl, hm⟩ := hm
    obtain rfl := measured_value ha
    rcases hm with rfl | rfl <;> cases b <;> exact ⟨1, rfl, rfl⟩
  equal_values := by
    intro ty _ _ _ _ domain _
    have h := domain [] ty rfl rfl
    change false = true at h
    cases h
  same_ty := by
    have reflected : ∀ x y : Kind, decide (x = y) = true → x = y := fun _ _ => of_decide_eq_true
    exact reflected
  same_ty_refl := by intro a; change Kind at a; exact decide_eq_true rfl
  const_names := by intro _ h; cases h

inductive Point where
  | start | merge | test
  deriving DecidableEq

inductive Code (full demand : Bool) where
  | only

def sig (b : Bool) : EntrySig (setting b) :=
  { fn := "f", params := [], contract := ⟨[], "result", [], []⟩, ctx := {} }

def arms (b : Bool) : List (Point × List (Act (setting b))) :=
  [(.start, []), (.start, [.lit "x" (.int 64 false 1) Kind.measured])]

def term (d : Bool) : Term := if d then .measure (.name "x") "len" else .lit 64 false 1

def test (b d : Bool) : Act (setting b) := .arm "x" [.literal (term d)] 0 "a"

variable {d : Bool}

instance : SymCode (Code b d) Point (setting b) where
  order _ := [.start, .merge, .test]
  nextInputs _ _ := []
  into _ p := match p with
    | .start => .entry (sig b)
    | .merge => .join "j" .start (arms b)
    | .test => .step .merge [test b d]

def code (b d : Bool) : Code b d := .only
def derive (b : Bool) : State (setting b) → Obligation → Bool := fun _ _ => false
def initial (b : Bool) : ArrivalAt (setting b) := ⟨{}, {}, false, fun _ => none, fun _ => none⟩
def arrived (b : Bool) : ArrivalAt (setting b) :=
  { initial b with took := fun x => if x == "j" then some 0 else none }
def empty (b : Bool) := stateAtEntry (setting b) (sig b)
/-- The selected input is empty. The union nevertheless contains x. -/
def merged (b : Bool) : State (setting b) :=
  { nodes := [⟨"x", .val (.lit (.int 64 false 1)), Kind.measured⟩], joins := [([], "j", [0, 1])] }

theorem merge_lookup (b d : Bool) :
    stateAt (code b d) (derive b) Point.merge = some (merged b) := by kernel_rfl

def raw (b d : Bool) := (merged b).perform (test b d)
def closed (b d : Bool) := (raw b d).readMeasures

def prior (b : Bool) (w : SValuation) : Prop :=
  ∃ v, True ∧ CoversUnder (setting b) (empty b) (initial b) v ∧
    w = v.atJoin (empty b) (initial b) "j" 0
def out (b d : Bool) := FromAct (merged b) (test b d) (arrived b) (arrived b) (prior b)
def absent : SValuation := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def chosen (b : Bool) := absent.atJoin (empty b) (initial b) "j" 0

theorem formed (b d : Bool) : CodeFormed (setting b) (code b d) (derive b) := by
  refine ⟨⟨by change [Point.start, .merge, .test].Nodup; decide, ?_, ?_⟩, ?_⟩
  · intro pre p post eq
    change [Point.start, .merge, .test] = pre ++ p :: post at eq
    match pre with
    | [] => cases eq; intro _ h; cases h
    | [_] =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      change ∀ x ∈ [Point.start, .start, .start], x ∈ [Point.start]
      simp
    | [_, _] =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
      change ∀ x ∈ [Point.merge], x ∈ [Point.start, .merge]
      simp
    | _ :: _ :: _ :: _ => simp at eq
  · intro p _
    change p ∈ [Point.start, .merge, .test]
    cases p <;> decide
  · intro p _
    cases b <;> cases d <;> cases p <;> decide +kernel

theorem accepted (b d : Bool) : HeadersAccepted (setting b) (code b d) (derive b) := by
  intro q _ _ _ _ h
  cases q <;> cases h

theorem entered (b : Bool) : EntryArrival (setting b) (sig b) (initial b) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · intro _ h; cases h
  · intro _ c; cases c
  · intro _ h; cases h

theorem merged_run (b d : Bool) :
    SymRun (setting b) (code b d) (derive b) (fun _ _ _ => True) .merge (arrived b) (prior b) :=
  .join .merge "j" .start (arms b) 0 .start [] (empty b) (initial b) (initial b)
    (fun _ => True) (fun _ => True) rfl rfl rfl
    (.entry Point.start (sig b) (initial b) rfl (entered b)) (.nil _ _ _)

theorem taken (b d : Bool) (v : SValuation) :
    ActTaken (setting b) (merged b) v (arrived b) (arrived b) (test b d) := by
  refine ⟨rfl, ?_⟩
  intro fact hf _
  have facts : ((merged b).perform (test b d)).facts =
      [{ id := "a", cond := [], stated := .rel (.cmp .eq (.name "x") (term d)), source := .arm }] := by kernel_rfl
  change fact ∈ ((merged b).perform (test b d)).facts at hf
  rw [facts] at hf
  obtain rfl := List.mem_singleton.mp hf
  change evalRel (setting b).toRelSetting _ (.cmp .eq (.name "x") (term d)) = some true
  cases d <;> kernel_rfl

theorem run (b d : Bool) :
    SymRun (setting b) (code b d) (derive b) (fun _ _ _ => True) .test (arrived b) (out b d) :=
  .step Point.merge Point.test [test b d] (merged b) (arrived b) (arrived b) (prior b) (out b d)
    rfl (merge_lookup b d) (merged_run b d)
    (.cons _ _ [] _ (arrived b) _ _ _ (fun v _ _ => ⟨[], fun _ _ => rfl, taken b d (v.supply [])⟩)
      (.nil _ _ _))

theorem joined (b : Bool) : prior b (chosen b) ∧
    CoversUnder (setting b) (merged b) (arrived b) (chosen b) ∧
    CarriedHold (setting b) (merged b) (chosen b) {} {} false := by
  refine ⟨⟨absent, trivial, checkCovers_sound (kind := id) (by kernel_rfl) rfl rfl, rfl⟩,
    checkCovers_sound (kind := id) (by kernel_rfl) rfl rfl, ?_⟩
  intro _ h; cases h

theorem before_reads (b d : Bool) :
    transferRule (setting b) (derive b) (stateAt (code b d) (derive b)) (SymCode.into (code b d) .test)
      = some (raw b d) ∧ out b d (chosen b) ∧
    CoversUnder (setting b) (raw b d) (arrived b) (chosen b) ∧
    CarriedHold (setting b) (raw b d) (chosen b) {} {} false := by
  refine ⟨by kernel_rfl, ⟨chosen b, [], (joined b).1, (joined b).2.1, fun _ _ => rfl,
    taken b d _, fun _ _ => rfl, fun _ _ => rfl⟩, ?_, ?_⟩
  · cases d <;> exact checkCovers_sound (kind := id) (by kernel_rfl) rfl rfl
  · intro _ h; cases h

def conclusion (b d : Bool) : Prop :=
  ∃ st v, stateAt (code b d) (derive b) .test = some st ∧ out b d v ∧
    CoversUnder (setting b) st (arrived b) v ∧ CarriedHold (setting b) st v {} {} false

theorem literal_control : conclusion false false :=
  ⟨raw false false, chosen false, by kernel_rfl, (before_reads false false).2⟩

theorem capacity_control : conclusion true true := by
  refine ⟨closed true true, chosen true, by kernel_rfl, (before_reads true true).2.1,
    checkCovers_sound (kind := id) (by kernel_rfl) rfl rfl, ?_⟩
  intro _ h
  have nil : (closed true true).carried = [] := by kernel_rfl
  rw [nil] at h
  cases h

theorem sources (b : Bool) : MeasureSources (setting b) := by
  intro _ _ _ _ _ _ _ h
  cases h

theorem raw_untyped (b : Bool) (v : SValuation) : ¬ MeasuresTyped (setting b) (raw b true) v := by
  intro h
  have plain : PlainlyRead (raw b true) ("x", "len") :=
    ⟨{ id := "a", cond := [], stated := .rel (.cmp .eq (.name "x") (term true)), source := .arm },
      List.mem_of_getElem? (i := 0) (by kernel_rfl), rfl, .cmp .eq (.name "x") (term true), rfl,
      List.mem_of_getElem? (i := 0) (by kernel_rfl)⟩
  have bad := h _ plain ⟨"x", .val (.lit (.int 64 false 1)), Kind.measured⟩
    (List.mem_of_getElem? (i := 0) (by kernel_rfl)) rfl (.int 64 false 1) (by kernel_rfl)
  cases bad

theorem untyped (v : SValuation) : ¬ MeasuresTyped (setting true) (closed true true) v := by
  intro h
  have plain : PlainlyRead (closed true true) ("x", "len") :=
    ⟨{ id := "a", cond := [], stated := .rel (.cmp .eq (.name "x") (term true)), source := .arm },
      List.mem_of_getElem? (i := 0) (by kernel_rfl), rfl, .cmp .eq (.name "x") (term true), rfl,
      List.mem_of_getElem? (i := 0) (by kernel_rfl)⟩
  have bad := h _ plain ⟨"x", .val (.lit (.int 64 false 1)), Kind.measured⟩
    (List.mem_of_getElem? (i := 2) (by kernel_rfl)) rfl (.int 64 false 1) (by kernel_rfl)
  cases bad

theorem no_cover (v : SValuation) : ¬ CoversUnder (setting false) (closed false true) (arrived false) v := by
  intro cov
  let linkFact : Fact := {
    id := "measure len of x:measure0", cond := []
    stated := .rel (.cmp .le (.name "measure len of x") (.measure (.name "x") "cap")), source := .measure }
  have mem : linkFact ∈ (closed false true).facts := List.mem_of_getElem? (i := 3) (by kernel_rfl)
  have bad := (cov.2.2.2.2 linkFact mem rfl).1 True.intro
  have failed : evalRel (setting false).toRelSetting
      (frameOf (setting false) (closed false true) (evalAll (setting false) v (closed false true)) {} {} false)
      (.cmp .le (.name "measure len of x") (.measure (.name "x") "cap")) = some false := by kernel_rfl
  replace bad := failed.symm.trans bad
  cases bad

/-- Every arrival a symbolic run reaches is covered by the state its point
holds, for every formed code and sound derivation, whatever the run keeps. -/
def EveryRunCovered : Prop :=
  ∀ {C P : Type} (σ : StateSetting) [BEq P] [LawfulBEq P] [SymCode C P σ] (c : C)
    (derives : State σ → Obligation → Bool) (p : P) (a : ArrivalAt σ) (inputs : SValuation → Prop),
    StateLaws σ → DerivesSound σ derives → HeadersAccepted σ c derives →
    CodeFormed σ c derives → SymRun σ c derives (fun _ _ _ => True) p a inputs →
    ∃ st v, stateAt c derives p = some st ∧ inputs v ∧ CoversUnder σ st a v ∧
      CarriedHold σ st v a.entry a.store a.history

theorem refuted : ¬ EveryRunCovered := by
  intro step
  have sound : DerivesSound (setting false) (derive false) := by intro _ _ _ _ h; cases h
  obtain ⟨st, v, found, _, cov, _⟩ := step (setting false) (code false true) (derive false) .test
    (arrived false) (out false true) (laws false) sound (accepted false true) (formed false true) (run false true)
  have lookup : stateAt (code false true) (derive false) Point.test = some (closed false true) := by kernel_rfl
  rw [lookup] at found
  cases found
  exact no_cover v cov

theorem outside_source : ¬ EdgeShape (test false true) := by
  intro shape
  have lit := shape (.literal (term true)) List.mem_cons_self
  obtain ⟨_, _, _, impossible⟩ := lit
  cases impossible

theorem outside_transfer (p : SPt) :
    ¬ TransferShape (σ := setting false) (.step p [test false true]) :=
  fun shape => outside_source (shape _ List.mem_cons_self)

end MeasureLiteral
