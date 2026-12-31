module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.RegionSteps
public import Whitefoot.ObligationProblem.TermProof
public import Whitefoot.StateProof.Writes.Observations
public import Whitefoot.StateRows

/-!
# What a region shows of whole values is typed

A write leaves each place a parameter refers to a value of its type. A region of the
parameter, read of such values, shows only typed parts, whatever variants and lengths
they now have: each step of it leads to a part of the type the step gives, and each
selection of slots answers (`Selecting`). The second is what the tokens of the row say
(`RowRegion.Selects`), and what a contract's reads say, which select no group.

- `whole_typed`: the parts shown of one value.
- `range_typed`: the parts shown of a range's elements.
- `run_typed`: the same after a write. What a selector names there depends on the number
  of elements alone, so it is taken from the elements before the write.
- `row_selecting`, `region_selecting`: the regions of a parameter select.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace WholeTyped

open Writes

variable {σ : StateSetting}

/-- No step of the observation selects a group. -/
def Plain (o : ObservationPath) : Prop := ∀ sel picks, ObservationStep.group sel picks ∉ o

/-- The selector names slots, or none, in each value of the type, and the picks have
the positions they pick by. -/
def GroupGiven (σ : StateSetting) (idx : String → Option Int) (sel : SRowSelection)
    (picks : List (RunPick (Option Int))) (ty : σ.Ty) : Prop :=
  ∀ a, σ.typed a ty = true → ((positionsOf σ idx false ty (some a) sel).bind (pickRun picks)).isSome = true

/-- The observation, made of values of the type, has the value of each position it
names, and each group it selects is given. -/
def Selecting (σ : StateSetting) (idx : String → Option Int) : ObservationPath → σ.Ty → Prop
  | [], _ => True
  | .missing :: _, _ => False
  | .field f :: o, ty => ∀ i el, σ.field ty f = some (i, el) → Selecting σ idx o el
  | .payload v f :: o, ty => ∀ i el, σ.payloadField ty v f = some (i, el) → Selecting σ idx o el
  | .index _ :: o, ty => ∀ el, σ.element ty = some el → Selecting σ idx o el
  | .every :: o, ty => ∀ el, σ.element ty = some el → Selecting σ idx o el
  | .measure _ :: _, _ => True
  | .group sel picks :: o, ty =>
    GroupGiven σ idx sel picks ty ∧ ∀ el, σ.element ty = some el → Selecting σ idx o el

/-! ## The parts shown of one value -/

theorem absent_typed {base : Path} {x : ObservedPart} (h : x ∈ [absentPart base]) : x.typed = true := by
  obtain rfl := List.mem_singleton.1 h
  rfl

theorem words_typed {projected : Bool} {base : Path} {ty : σ.Ty} {w : Option Owned} {q : LayoutQuery}
    {x : ObservedPart} (h : x ∈ layoutWords σ projected base ty w q) : x.typed = true := by
  cases w with
  | none => exact (List.not_mem_nil (show x ∈ ([] : List ObservedPart) from h)).elim
  | some a =>
    cases projected with
    | true => exact (List.not_mem_nil (show x ∈ ([] : List ObservedPart) from h)).elim
    | false =>
      rw [layoutWords_list] at h
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
      rfl

/-- A subscript of a value shows typed parts where the rest of the observation does. -/
theorem index_typed (laws : StateLaws σ) {idx : String → Option Int} {o : ObservationPath} {base : Path} {ty : σ.Ty}
    {w : Option Owned}
    (below : ∀ el, σ.element ty = some el → ∀ (base : Path) (c : Owned), σ.typed c el = true →
      ∀ x ∈ observePath σ idx o base el (some c) false, x.typed = true)
    (typed : ∀ a, w = some a → σ.typed a ty = true) (z : Int) :
    ∀ x ∈ observePath σ idx (.index z :: o) base ty w false, x.typed = true := by
  intro x hx
  cases w with
  | none =>
    rw [observe_index_none] at hx
    exact absent_typed hx
  | some a =>
    cases he : σ.element ty with
    | none =>
      rw [step_index_none idx z o base ty _ _ he] at hx
      exact absent_typed hx
    | some el =>
      rw [observe_index idx z o base ty el a he] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact words_typed (projected := false) (w := some a) (q := .slot z) (base := base) (ty := ty) hx
      · cases hs : σ.slot ty a z with
        | none =>
          rw [hs] at hx
          exact absent_typed hx
        | some k =>
          rw [hs] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · rfl
          · have part : ObservationStep.part σ a ty (.index z) = some (σ.toRelSetting.slotPath ty k, el) := by
              simp only [ObservationStep.part, he, hs]
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el a _ _ (typed a rfl) part)
            rw [hc] at hx
            exact below el he _ c (ObligationProblem.part_typed laws (typed a rfl) part hc) x hx

/-- What an observation that selects shows of a value of the type is typed. Where there
is no value it shows nothing of one. -/
theorem whole_typed (laws : StateLaws σ) (idx : String → Option Int) : ∀ (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned), Selecting σ idx o ty → (∀ a, w = some a → σ.typed a ty = true) →
      ∀ x ∈ observePath σ idx o base ty w false, x.typed = true
  | [], _, _, w, _, typed, _, hx => by
    rw [observe_nil, List.mem_singleton] at hx
    rw [hx]
    cases w with
    | none => rfl
    | some a => exact typedHeld_of_typed laws (typed a rfl)
  | .missing :: _, _, _, _, sel, _, _, _ => False.elim sel
  | .field f :: o, base, ty, w, sel, typed, x, hx => by
    cases hf : σ.field ty f with
    | none =>
      rw [step_field_none idx f o base ty w false hf] at hx
      exact absent_typed hx
    | some e =>
      obtain ⟨k, el⟩ := e
      rw [step_field idx f o base ty el k w false hf] at hx
      cases w with
      | none =>
        rw [ite_eq_right (show ¬ ((none : Option Owned).isSome = true) from Bool.false_ne_true)] at hx
        exact absent_typed hx
      | some a =>
        rw [ite_eq_left (show (some a).isSome = true from rfl)] at hx
        have part : ObservationStep.part σ a ty (.field f) = some ([k], el) := by
          simp only [ObservationStep.part, hf, Option.map_some]
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el a _ _ (typed a rfl) part)
        rw [Option.bind_some, hc] at hx
        exact whole_typed laws idx o _ el (some c) (sel k el hf)
          (fun _ e => by cases e; exact ObligationProblem.part_typed laws (typed a rfl) part hc) x hx
  | .payload u f :: o, _, ty, w, sel, typed, x, hx => by
    rw [step_payload] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    cases hv : σ.variants ty with
    | none =>
      rw [hv] at hx
      exact (List.not_mem_nil hx).elim
    | some vs =>
      cases hf : σ.payloadField ty u f with
      | none =>
        rw [hv, hf] at hx
        exact (List.not_mem_nil hx).elim
      | some e =>
        obtain ⟨k, el⟩ := e
        rw [hv, hf] at hx
        dsimp only at hx
        split at hx
        · next hc =>
          cases w with
          | none => simp at hc
          | some a =>
            have part : ObservationStep.part σ a ty (.payload u f) = some ([k], el) := by
              simp only [ObservationStep.part, hv, hf]
              exact ite_eq_left hc
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el a _ _ (typed a rfl) part)
            rw [Option.bind_some, hc] at hx
            exact whole_typed laws idx o _ el (some c) (sel k el hf)
              (fun _ e => by cases e; exact ObligationProblem.part_typed laws (typed a rfl) part hc) x hx
        · exact (List.not_mem_nil hx).elim
  | .measure _ :: _, _, _, _, _, _, _, hx => by
    rw [step_measure] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact words_typed hx
    · obtain rfl := List.mem_singleton.1 hx
      rfl
  | .index z :: o, _, _, _, sel, typed, x, hx =>
    index_typed laws (fun el he base c hc => whole_typed laws idx o base el (some c) (sel el he)
      (fun _ e => by cases e; exact hc)) typed z x hx
  | .every :: o, _, _, _, sel, typed, x, hx => by
    rw [step_every] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact words_typed hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
    exact index_typed laws (fun el he base c hc => whole_typed laws idx o base el (some c) (sel el he)
      (fun _ e => by cases e; exact hc)) typed _ x hx
  | .group g picks :: o, base, ty, w, sel, typed, x, hx => by
    obtain ⟨given, below⟩ := sel
    cases w with
    | none =>
      rw [observe_group_none] at hx
      exact absent_typed hx
    | some a =>
      by_cases hs : ∃ lo hi, g = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := hs
        rw [observe_interval] at hx
        obtain ⟨ks, hk⟩ := Option.isSome_iff_exists.1
          (show ((intervalOffsets idx lo hi).bind (pickRun picks)).isSome = true from given a (typed a rfl))
        rw [hk] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
        exact index_typed laws (fun el he base c hc => whole_typed laws idx o base el (some c) (below el he)
          (fun _ e => by cases e; exact hc)) typed _ x hx
      · have hs : ∀ lo hi, g ≠ .interval lo hi := fun lo hi e => hs ⟨lo, hi, e⟩
        rw [observe_group idx g picks o base ty a hs] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact words_typed hx
        have given := given a (typed a rfl)
        rw [positionsOf_slots hs, ite_eq_right Bool.false_ne_true] at given
        obtain ⟨ks, hk⟩ := Option.isSome_iff_exists.1 given
        rw [hk] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        obtain ⟨k, _, hx⟩ := List.mem_flatMap.1 hx
        cases he : σ.element ty with
        | none =>
          rw [stored_none idx o base ty _ _ k he] at hx
          exact absent_typed hx
        | some el =>
          rw [stored_whole idx o base ty el a k he] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · rfl
          exact whole_typed laws idx o _ el _ (below el he) (fun c hc => laws.slots_typed ty el a c k (typed a rfl) he hc)
            x hx

/-! ## The parts shown of a range -/

/-- What an observation shows of a range whose elements are values of the type is typed,
where the measure it starts with is the length and the group it starts with is given. -/
theorem range_typed (laws : StateLaws σ) (idx : String → Option Int) {o : ObservationPath} {ty el : σ.Ty}
    (he : σ.element ty = some el) {b : Owned}
    (whole : ∀ i < b.partCount, ∃ c, b.at? [i] = some c ∧ σ.typed c el = true) (sel : Selecting σ idx o ty)
    (length : ∀ m rest, o = .measure m :: rest → (m == "len") = true)
    (given : ∀ g picks rest, o = .group g picks :: rest →
      ((positionsOf σ idx true ty (some b) g).bind (pickRun picks)).isSome = true) :
    ∀ x ∈ observePath σ idx o [] ty (some b) true, x.typed = true := by
  have index : ∀ rest, Selecting σ idx rest el → ∀ (z : Int),
      ∀ x ∈ observePath σ idx (.index z :: rest) [] ty (some b) true, x.typed = true := by
    intro rest sel z x hx
    rw [observe_slot idx z rest [] ty el b he] at hx
    by_cases hc : 0 ≤ z ∧ z.toNat < b.partCount
    · rw [ite_eq_left hc] at hx
      dsimp only at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      obtain ⟨c, at_, typed⟩ := whole _ hc.2
      rw [at_] at hx
      exact whole_typed laws idx rest _ el (some c) sel (fun _ e => by cases e; exact typed) x hx
    · rw [ite_eq_right hc] at hx
      exact absent_typed hx
  have offsets : ∀ rest, Selecting σ idx rest el → ∀ ks : Option (List Nat × Option Nat),
      ks.isSome = true → ∀ x ∈ offsetsPart σ idx rest [] ty b true ks, x.typed = true := by
    intro rest sel ks given x hx
    cases ks with
    | none => cases given
    | some ks =>
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
      exact index rest sel _ x hx
  obtain ⟨noField, noPayload⟩ := range_steps laws he
  intro x hx
  cases o with
  | nil =>
    rw [observe_elements idx [] ty el b he] at hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c, at_, typed⟩ := whole k (List.mem_range.1 hk)
    show (b.at? [k]).all _ = true
    rw [at_]
    exact typedHeld_of_typed laws typed
  | cons s o =>
    cases s with
    | missing => exact False.elim sel
    | field f =>
      rw [step_field_none idx f o [] ty _ _ (noField f)] at hx
      exact absent_typed hx
    | payload u f =>
      rw [step_payload] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      cases hv : σ.variants ty with
      | none =>
        rw [hv] at hx
        exact (List.not_mem_nil hx).elim
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [hv, hf] at hx
          exact (List.not_mem_nil hx).elim
        | some e =>
          obtain ⟨k, t⟩ := e
          rw [hv, hf] at hx
          dsimp only at hx
          split at hx
          · next hc =>
            have no := noPayload b u f vs k t hv hf
            rw [Option.bind_some, no] at hc
            cases hc
          · exact (List.not_mem_nil hx).elim
    | measure m =>
      rw [observe_measure_range] at hx
      obtain rfl := List.mem_singleton.1 hx
      exact length m o rfl
    | index z => exact index o (sel el he) z x hx
    | every =>
      rw [observe_every_range] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
      exact index o (sel el he) _ x hx
    | group g picks =>
      have below := sel.2 el he
      by_cases hs : ∃ lo hi, g = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := hs
        rw [observe_interval] at hx
        exact offsets o below _ (given _ _ _ rfl) x hx
      · have hs : ∀ lo hi, g ≠ .interval lo hi := fun lo hi e => hs ⟨lo, hi, e⟩
        rw [observe_group_range idx g picks o [] ty _ hs] at hx
        have given := given _ _ _ rfl
        rw [positionsOf_slots hs] at given
        exact offsets o below _ given x hx

/-- What an observation shows of a range whose elements are values of the type is typed,
where it was typed of as many elements before. -/
theorem run_typed (laws : StateLaws σ) (idx : String → Option Int) {o : ObservationPath} {ty el : σ.Ty}
    (he : σ.element ty = some el) {a b : Owned} (count : b.partCount = a.partCount)
    (whole : ∀ i < b.partCount, ∃ c, b.at? [i] = some c ∧ σ.typed c el = true) (sel : Selecting σ idx o ty)
    (before : ∀ x ∈ observePath σ idx o [] ty (some a) true, x.typed = true) :
    ∀ x ∈ observePath σ idx o [] ty (some b) true, x.typed = true := by
  have some_ : ∀ rest (ks : Option (List Nat × Option Nat)), (∀ x ∈ offsetsPart σ idx rest [] ty a true ks, x.typed = true) →
      ks.isSome = true := by
    intro rest ks before
    cases ks with
    | none => exact absurd (before _ (List.mem_singleton.2 rfl)) Bool.false_ne_true
    | some ks => rfl
  refine range_typed laws idx he whole sel (fun m rest e => ?_) fun g picks rest e => ?_
  · subst e
    rw [observe_measure_range] at before
    have length := before _ (List.mem_singleton.2 rfl)
    exact length
  · subst e
    by_cases hs : ∃ lo hi, g = .interval lo hi
    · obtain ⟨lo, hi, rfl⟩ := hs
      rw [observe_interval] at before
      exact some_ rest _ before
    · have hs : ∀ lo hi, g ≠ .interval lo hi := fun lo hi e => hs ⟨lo, hi, e⟩
      rw [observe_group_range idx g picks rest [] ty _ hs] at before
      rw [positionsOf_slots hs]
      show ((σ.rowSlots (σ.projectionTy ty) b g idx).bind (pickRun picks)).isSome = true
      rw [laws.projection_row_slots ty el b a g idx he count]
      exact some_ rest _ before

/-! ## The regions of a parameter -/

theorem observed_index {eval : Term → Option Int} {x : String} {z : Int} (h : eval (.name x) = some z) :
    SStep.observed eval (.index x) = .index z := by
  simp [SStep.observed, h]

theorem steps_plain (eval : Term → Option Int) (path : SPath) : Plain (path.map (SStep.observed eval)) := by
  intro g picks mem
  obtain ⟨s, _, eq⟩ := List.mem_map.1 mem
  cases s with
  | field f => cases eq
  | payload v f => cases eq
  | index x =>
    unfold SStep.observed at eq
    dsimp only at eq
    cases h : eval (.name x) with
    | none => rw [h] at eq; cases eq
    | some z => rw [h] at eq; cases eq

/-- The steps of an entry's path, whose positions have values, select where what comes
after them does at the type they reach. -/
theorem steps_selecting {eval : Term → Option Int} {idx : String → Option Int} : ∀ (path : SPath) (ty : σ.Ty)
    (tail : ObservationPath), (∀ x ∈ path.subscripts, ∃ k : Nat, eval (.name x) = some (k : Int)) →
      (∀ b, pathTy σ ty path = some b → Selecting σ idx tail b) → Selecting σ idx (path.map (SStep.observed eval) ++ tail) ty
  | [], ty, _, _, h => h ty rfl
  | .field f :: rest, ty, tail, pos, h => by
    show ∀ i el, σ.field ty f = some (i, el) → Selecting σ idx (rest.map (SStep.observed eval) ++ tail) el
    intro i el hf
    refine steps_selecting rest el tail (fun x hx => pos x hx) fun b hb => h b ?_
    show (σ.field ty f).bind _ = some b
    rw [hf]
    exact hb
  | .payload v f :: rest, ty, tail, pos, h => by
    show ∀ i el, σ.payloadField ty v f = some (i, el) → Selecting σ idx (rest.map (SStep.observed eval) ++ tail) el
    intro i el hf
    refine steps_selecting rest el tail (fun x hx => pos x hx) fun b hb => h b ?_
    show (σ.payloadField ty v f).bind _ = some b
    rw [hf]
    exact hb
  | .index x :: rest, ty, tail, pos, h => by
    obtain ⟨k, hk⟩ := pos x List.mem_cons_self
    show Selecting σ idx (SStep.observed eval (.index x) :: (rest.map (SStep.observed eval) ++ tail)) ty
    rw [observed_index hk]
    show ∀ el, σ.element ty = some el → Selecting σ idx (rest.map (SStep.observed eval) ++ tail) el
    intro el he
    refine steps_selecting rest el tail (fun x hx => pos x (List.mem_cons_of_mem _ hx)) fun b hb => h b ?_
    show (σ.element ty).bind _ = some b
    rw [he]
    exact hb

/-- A pick whose positions are natural numbers. -/
def NaturalPick : RunPick (Option Int) → Prop
  | .at x => ∃ k : Nat, x = some (k : Int)
  | .within lo hi => (∃ k : Nat, lo = some (k : Int)) ∧ ∃ k : Nat, hi = some (k : Int)
  | .count => True

theorem picks_given : ∀ {picks : List (RunPick (Option Int))} (ks : List Nat), (∀ p ∈ picks, NaturalPick p) →
    (pickRun picks ks).isSome = true
  | [], _, _ => rfl
  | .count :: _, _, _ => rfl
  | .at x :: rest, ks, nat => by
    obtain ⟨k, rfl⟩ : ∃ k : Nat, x = some (k : Int) := nat _ List.mem_cons_self
    exact picks_given (picks := rest) _ fun p hp => nat p (List.mem_cons_of_mem _ hp)
  | .within lo hi :: rest, ks, nat => by
    obtain ⟨⟨l, rfl⟩, h, rfl⟩ : (∃ k : Nat, lo = some (k : Int)) ∧ ∃ k : Nat, hi = some (k : Int) :=
      nat _ List.mem_cons_self
    show (if 0 ≤ (l : Int) ∧ 0 ≤ (h : Int) then pickRun rest _ else none).isSome = true
    rw [ite_eq_left (And.intro (Int.natCast_nonneg l) (Int.natCast_nonneg h))]
    exact picks_given (picks := rest) _ fun p hp => nat p (List.mem_cons_of_mem _ hp)

/-- The ends of an interval and the positions of its picks have values. -/
theorem interval_given {idx : String → Option Int} {lo hi : String} {picks : List (RunPick (Option Int))}
    (ends : ∀ n ∈ [lo, hi], ∃ k : Nat, idx n = some (k : Int)) (nat : ∀ p ∈ picks, NaturalPick p) :
    ((intervalOffsets idx lo hi).bind (pickRun picks)).isSome = true := by
  obtain ⟨l, hl⟩ := ends lo List.mem_cons_self
  obtain ⟨h, hh⟩ := ends hi (List.mem_cons_of_mem _ List.mem_cons_self)
  have offs : intervalOffsets idx lo hi = some (List.range' (l : Int).toNat ((h : Int) - l).toNat) := by
    show ((idx lo).bind fun l => (idx hi).bind fun h =>
      if 0 ≤ l ∧ 0 ≤ h then some (List.range' l.toNat (h - l).toNat) else none) = _
    rw [hl, hh]
    exact ite_eq_left (e := none) (And.intro (Int.natCast_nonneg l) (Int.natCast_nonneg h))
  rw [offs]
  exact picks_given _ nat

theorem picks_natural {eval : Term → Option Int} {picks : List (RunPick String)}
    (pos : ∀ p ∈ picks, ∀ n ∈ p.positions, ∃ k : Nat, eval (.name n) = some (k : Int)) :
    ∀ p ∈ picks.map (RunPick.map fun x => eval (.name x)), NaturalPick p := by
  intro p mem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 mem
  cases q with
  | «at» x => exact pos _ hq x List.mem_cons_self
  | within lo hi => exact ⟨pos _ hq lo List.mem_cons_self, pos _ hq hi (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | count => trivial

/-- What the steps of a region select is a run or slots, and never a whole place or a
measure. -/
theorem selects_parts : ∀ (t : List DeclaredStep) (sel : SRowSelection) (picks : List (RunPick String)),
    (.select sel picks ∈ (readRowSteps t).1 ∨ .select sel picks ∈ (readRowSteps t).2.2) →
      sel.starts = true ∨ ∃ lo hi, sel = .interval lo hi
  | [], _, _, h => by
    rcases h with h | h <;> cases h
  | .inl s :: t, sel, picks, h => by
    have one : ∀ s : SStep, .select sel picks ∈ RegionStep.step s :: (readRowSteps t).1 →
        .select sel picks ∈ (readRowSteps t).1 := fun s h => (List.mem_cons.1 h).elim (fun e => nomatch e) id
    refine selects_parts t sel picks (.inl ?_)
    cases s with
    | index i => exact h.elim (one _) id
    | field f => exact h.elim (one _) (one _)
    | payload v f => exact h.elim (one _) (one _)
  | .inr s :: t, sel, picks, h => by
    cases hs : s.starts with
    | true =>
      rw [readRowSteps_starts hs] at h
      have h : .select sel picks ∈ (if s.ordered then RegionStep.select s (readRowSteps t).2.1 :: (readRowSteps t).2.2
          else .select s [] :: (readRowSteps t).1) := h.elim id id
      cases ho : s.ordered with
      | true =>
        rw [ho] at h
        rcases List.mem_cons.1 h with e | h
        · cases e
          exact .inl hs
        · exact selects_parts t sel picks (.inr h)
      | false =>
        rw [ho] at h
        rcases List.mem_cons.1 h with e | h
        · cases e
          exact .inl hs
        · exact selects_parts t sel picks (.inl h)
    | false =>
      cases s with
      | whole => exact selects_parts t sel picks h
      | measure m =>
        have one : .select sel picks ∈ RegionStep.measure m :: (readRowSteps t).1 →
            .select sel picks ∈ (readRowSteps t).1 := fun h => (List.mem_cons.1 h).elim (fun e => nomatch e) id
        refine selects_parts t sel picks (.inl (h.elim one fun h => ?_))
        by_cases e : m = "len"
        · subst e
          exact h
        · have shape : (readRowSteps (.inr (.measure m) :: t)).2 = ([], .measure m :: (readRowSteps t).1) := by
            simp [readRowSteps, e]
          rw [shape] at h
          exact one h
      | interval lo hi =>
        rcases h with h | h
        · rcases List.mem_cons.1 h with e | h
          · cases e
            exact .inr ⟨lo, hi, rfl⟩
          · exact selects_parts t sel picks (.inr h)
        · exact selects_parts t sel picks (.inr h)
      | _ => cases hs

/-- The steps of a region select where each selects what its tokens write and every
position has a value. -/
theorem tail_selecting {eval : Term → Option Int} : ∀ (l : List RegionStep) (ty : σ.Ty), RegionSelects σ ty l →
    (∀ s ∈ l, ∀ n ∈ s.positions, ∃ k : Nat, eval (.name n) = some (k : Int)) →
      (∀ sel picks, .select sel picks ∈ l → sel.starts = true ∨ ∃ lo hi, sel = .interval lo hi) →
        Selecting σ (fun x => eval (.name x)) (l.map (RegionStep.observed eval)) ty
  | [], _, _, _, _ => True.intro
  | .measure _ :: _, _, _, _, _ => True.intro
  | .step s :: l, ty, sel, pos, parts => by
    have next := fun el (h : pathTy σ ty [s] = some el) => tail_selecting l el (sel.2 el h)
      (fun x hx => pos x (List.mem_cons_of_mem _ hx)) fun g p hg => parts g p (List.mem_cons_of_mem _ hg)
    cases s with
    | field f =>
      intro i el hf
      refine next el ?_
      show (σ.field ty f).bind _ = some el
      rw [hf]
      rfl
    | payload v f =>
      intro i el hf
      refine next el ?_
      show (σ.payloadField ty v f).bind _ = some el
      rw [hf]
      rfl
    | index x =>
      obtain ⟨k, hk⟩ := pos _ List.mem_cons_self x List.mem_cons_self
      show Selecting σ _ (SStep.observed eval (.index x) :: l.map (RegionStep.observed eval)) ty
      rw [observed_index hk]
      intro el he
      refine next el ?_
      show (σ.element ty).bind _ = some el
      rw [he]
      rfl
  | .select g picks :: l, ty, sel, pos, parts => by
    have nat := picks_natural (eval := eval) (picks := picks) fun p hp n hn =>
      pos _ List.mem_cons_self n (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, hn⟩))
    have ends : ∀ n ∈ g.positions, ∃ k : Nat, eval (.name n) = some (k : Int) := fun n hn =>
      pos _ List.mem_cons_self n (List.mem_append_left _ hn)
    refine And.intro ?_ fun el he => tail_selecting l el (sel.2 el he)
      (fun x hx => pos x (List.mem_cons_of_mem _ hx)) fun g p hg => parts g p (List.mem_cons_of_mem _ hg)
    have given : ∀ (g : SRowSelection) (tc : TypeCells σ.Ty) (offs : Owned → Nat → Nat → List Nat),
        (∀ lo hi, g ≠ .interval lo hi) → SlotsGiven σ tc ty g (fun x => eval (.name x)) offs →
          GroupGiven σ (fun x => eval (.name x)) g (picks.map (RunPick.map fun x => eval (.name x))) ty := by
      intro g tc offs hs slots a typed
      obtain ⟨_, _, _, _, _, _, eq⟩ := slots a typed
      rw [(positionsOf_slots hs _ false ty a).trans eq]
      exact picks_given _ nat
    have here := sel.1
    cases g with
    | interval lo hi => exact fun a _ => interval_given ends nat
    | page i =>
      obtain ⟨tc, _, _, _, slots⟩ := here
      obtain ⟨k, hk⟩ := ends i List.mem_cons_self
      exact given _ tc _ (fun _ _ e => by cases e) (slots _ k hk)
    | segment i =>
      obtain ⟨tc, _, _, slots⟩ := here
      obtain ⟨k, hk⟩ := ends i List.mem_cons_self
      exact given _ tc _ (fun _ _ e => by cases e) (slots _ k hk)
    | window part =>
      obtain ⟨tc, _, _, _, _, _, _, slots⟩ := here
      exact given _ tc _ (fun _ _ e => by cases e) (slots _)
    | all => exact False.elim here
    | reached p => exact False.elim here
    | whole =>
      rcases parts _ _ List.mem_cons_self with h | ⟨_, _, h⟩ <;> cases h
    | measure m =>
      rcases parts _ _ List.mem_cons_self with h | ⟨_, _, h⟩ <;> cases h

/-- The region of an entry whose tokens write its selections, and whose positions have
values, selects. -/
theorem row_selecting {eval : Term → Option Int} (r : RowRegion) {ty : σ.Ty} (sel : r.Selects σ ty)
    (pos : ∀ x ∈ r.positions, ∃ k : Nat, eval (.name x) = some (k : Int)) :
    Selecting σ (fun x => eval (.name x)) (r.region eval) ty :=
  steps_selecting r.path ty _ (fun x hx => pos x (RowRegion.positions_path hx)) fun b hb =>
    tail_selecting r.tail b (sel.2 b hb) (fun _ hs n hn => pos n (RowRegion.positions_tail hs hn))
      fun g p h => selects_parts r.after g p (.inl h)

/-- What an entry's region selects of a range's elements by their ends is given. -/
theorem row_interval_given {eval : Term → Option Int} (r : RowRegion)
    (pos : ∀ x ∈ r.positions, ∃ k : Nat, eval (.name x) = some (k : Int)) {lo hi : String}
    {picks : List (RunPick (Option Int))} (mem : .group (.interval lo hi) picks ∈ r.region eval) :
    ((intervalOffsets (fun x => eval (.name x)) lo hi).bind (pickRun picks)).isSome = true := by
  rcases List.mem_append.1 mem with mem | mem
  · exact absurd mem (steps_plain eval r.path _ _)
  obtain ⟨s, hs, e⟩ := List.mem_map.1 mem
  have pos : ∀ n ∈ s.positions, ∃ k : Nat, eval (.name n) = some (k : Int) := fun n hn =>
    pos n (RowRegion.positions_tail hs hn)
  cases s with
  | step s =>
    exact absurd (List.mem_singleton.2 e.symm) (steps_plain eval [s] _ _)
  | measure m => cases e
  | select g l =>
    cases g with
    | interval a b =>
      cases e
      exact interval_given (fun n hn => pos n (List.mem_append_left _ hn)) (picks_natural fun p hp n hn =>
        pos n (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, hn⟩)))
    | _ => exact nomatch e

/-- An observation of no group, each position of which has a value, selects. -/
theorem plain_selecting {idx : String → Option Int} : ∀ (o : ObservationPath) (ty : σ.Ty), Plain o →
    ObservationStep.missing ∉ o → Selecting σ idx o ty
  | [], _, _, _ => True.intro
  | .missing :: _, _, _, no => absurd List.mem_cons_self no
  | .measure _ :: _, _, _, _ => True.intro
  | .group g p :: _, _, plain, _ => absurd List.mem_cons_self (plain g p)
  | .field _ :: o, _, plain, no => fun _ el _ =>
    plain_selecting o el (fun g p h => plain g p (List.mem_cons_of_mem _ h)) fun h => no (List.mem_cons_of_mem _ h)
  | .payload _ _ :: o, _, plain, no => fun _ el _ =>
    plain_selecting o el (fun g p h => plain g p (List.mem_cons_of_mem _ h)) fun h => no (List.mem_cons_of_mem _ h)
  | .index _ :: o, _, plain, no => fun el _ =>
    plain_selecting o el (fun g p h => plain g p (List.mem_cons_of_mem _ h)) fun h => no (List.mem_cons_of_mem _ h)
  | .every :: o, _, plain, no => fun el _ =>
    plain_selecting o el (fun g p h => plain g p (List.mem_cons_of_mem _ h)) fun h => no (List.mem_cons_of_mem _ h)

theorem plain_append {o o' : ObservationPath} (h : Plain o) (h' : Plain o') : Plain (o ++ o') := fun g p mem =>
  (List.mem_append.1 mem).elim (h g p) (h' g p)

/-- A clause's read selects no group. -/
theorem observation_plain (pos : Term → ObservationStep) (hp : ∀ t g p, pos t ≠ .group g p) :
    ∀ t : Term, Plain (t.observation pos)
  | .field t f => plain_append (observation_plain pos hp t) fun g p h => by cases List.mem_singleton.1 h
  | .payload t v f => plain_append (observation_plain pos hp t) fun g p h => by cases List.mem_singleton.1 h
  | .index t i => plain_append (observation_plain pos hp t) fun g p h => hp i g p (List.mem_singleton.1 h).symm
  | .measure t m => plain_append (observation_plain pos hp t) fun g p h => by cases List.mem_singleton.1 h
  | .deref _ => fun _ _ h => (List.not_mem_nil h).elim
  | .lit .. | .flt .. | .name _ | .entry _ | .row .. | .add .. | .sub .. | .mul .. => fun g p h => by
    cases List.mem_singleton.1 h

/-- Each region of a parameter whose entries write their selections, and whose positions
have values, selects. -/
theorem region_selecting {d : FormalReads} {eval : Term → Option Int} {ty : σ.Ty}
    (rows : ∀ row ∈ d.rows, row.Selects σ ty)
    (values : ∀ row ∈ d.rows, ∀ x ∈ row.positions, ∃ k : Nat, eval (.name x) = some (k : Int))
    (known : ∀ o ∈ d.regions σ eval false, ObservationStep.missing ∉ o) :
    ∀ o ∈ d.regions σ eval false, Selecting σ (fun x => eval (.name x)) o ty := by
  intro o mem
  have known := known o mem
  have clause : ∀ (req : Bool) (l : List ReadUse), o ∈ (l.filter fun u => false || u.selection == some false).map
      (ReadUse.region σ d req eval) → Selecting σ (fun x => eval (.name x)) o ty := by
    intro req l mem
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 mem
    refine plain_selecting _ ty (observation_plain _ (fun t g p => ?_) u.term) known
    show (if u.keepPosition σ d req t then keptStep eval t else .every) ≠ .group g p
    split
    · unfold keptStep
      split
      · exact fun e => nomatch e
      · split <;> exact fun e => nomatch e
    · intro e
      cases e
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨row, hr, rfl⟩ := List.mem_map.1 mem
      exact row_selecting row (rows row hr) (values row hr)
    · exact clause true _ mem
  · exact clause false _ mem

end WholeTyped
end StateProof
end Kernel
