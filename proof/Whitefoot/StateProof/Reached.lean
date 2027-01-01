module

public import Whitefoot.RegionReads
public import Whitefoot.RegionSteps
public import Whitefoot.StateProof.Frozen
public import Whitefoot.StateProof.RowPlaces
public import Whitefoot.ViewsProof.DuringCall

/-!
# A region read as a call reaches it

A call's row names a window's last element, or the slot after it, for every slot
its removals or appends reach. The state reads the part so (`RowRegion.reached`)
and chapter 9 the path (`stepsDuringCall`). A region that goes the way of a path
goes, read so, the way of the path read so (`goes_during`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

open Writes RegionReads Frozen

variable {σ : StateSetting} {T : Type} {tc : TypeCells T}

/-! ## The words an observation lists are support -/

/-- A part an observation compares for its content is no word of a layout. -/
theorem descriptor_support (i : String → Option Int) : ∀ (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (w : Option Owned) (projected : Bool), ∀ x ∈ observePath σ i o base ty w projected, x.descriptor = true →
      x.support = true
  | [], base, ty, w, projected, x, hx, hd => by
    have hno : ∀ y : ObservedPart, y.descriptor = false → x = y → x.support = true := by
      intro y hy he
      rw [he, hy] at hd
      cases hd
    cases projected with
    | false =>
      rw [observe_nil, List.mem_singleton] at hx
      exact hno _ rfl hx
    | true =>
      cases he : σ.element ty with
      | none =>
        rw [RowPlaces.elements_untyped i base ty w he, List.mem_singleton] at hx
        exact hno _ rfl hx
      | some el =>
        cases w with
        | none =>
          rw [observe_elements_none, List.mem_singleton] at hx
          exact hno _ rfl hx
        | some a =>
          rw [observe_elements i base ty el a he] at hx
          obtain ⟨k, _, hk⟩ := List.mem_map.1 hx
          exact hno _ rfl hk.symm
  | s :: o, base, ty, w, projected, x, hx, hd => by
    have ih := fun base ty w => descriptor_support i o base ty w false x
    have hno : ∀ y : ObservedPart, y.descriptor = false → x = y → x.support = true := by
      intro y hy he
      rw [he, hy] at hd
      cases hd
    have hwords : ∀ q, x ∈ layoutWords σ projected base ty w q → x.support = true :=
      fun q h => (layoutWords_words base ty w q projected x h).2.1
    have hindex : ∀ z : Int, x ∈ observePath σ i (.index z :: o) base ty w projected → x.support = true := by
      intro z h
      cases he : σ.element ty with
      | none =>
        rw [step_index_none i z o base ty w projected he, List.mem_singleton] at h
        exact hno _ rfl h
      | some el =>
        rw [step_index i z o base ty el w projected he] at h
        rcases List.mem_append.1 h with h | h
        · exact hwords _ h
        · cases hk : slotOf σ projected ty w z with
          | none =>
            rw [hk] at h
            exact hno _ rfl (List.mem_singleton.1 h)
          | some k =>
            rw [hk] at h
            rcases List.mem_cons.1 h with h | h
            · exact hno _ rfl h
            · exact ih _ _ _ h hd
    have hstored : ∀ k : Nat, x ∈ storedParts σ i o base ty w projected k → x.support = true := by
      intro k h
      unfold storedParts at h
      split at h
      · exact hno _ rfl (List.mem_singleton.1 h)
      · split at h
        · rcases List.mem_cons.1 h with h | h
          · exact hno _ rfl h
          · exact ih _ _ _ h hd
        · exact hno _ rfl (List.mem_singleton.1 h)
    cases s with
    | missing =>
      rw [observe_missing, List.mem_singleton] at hx
      exact hno _ rfl hx
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none i f o base ty w projected hf, List.mem_singleton] at hx
        exact hno _ rfl hx
      | some e =>
        rw [step_field i f o base ty e.2 e.1 w projected hf] at hx
        split at hx
        · exact ih _ _ _ hx hd
        · exact hno _ rfl (List.mem_singleton.1 hx)
    | payload u f =>
      rw [step_payload] at hx
      rcases List.mem_cons.1 hx with h | h
      · exact hno _ rfl h
      · split at h
        · split at h
          · exact ih _ _ _ h hd
          · cases h
        · cases h
    | index z => exact hindex z hx
    | measure m =>
      cases projected with
      | true =>
        rw [step_length, List.mem_singleton] at hx
        exact hno _ rfl hx
      | false =>
        rw [step_measure] at hx
        rcases List.mem_append.1 hx with h | h
        · exact hwords _ h
        · exact hno _ rfl (List.mem_singleton.1 h)
    | every =>
      rw [step_every] at hx
      rcases List.mem_append.1 hx with h | h
      · exact hwords _ h
      · rcases List.mem_cons.1 h with h | h
        · exact hno _ rfl h
        · obtain ⟨j, _, hin⟩ := List.mem_flatMap.1 h
          exact hindex _ hin
    | group sel picks =>
      rw [step_group] at hx
      rcases List.mem_append.1 hx with h | h
      · by_cases hs : ∃ lo hi, sel = .interval lo hi
        · obtain ⟨lo, hi, rfl⟩ := hs
          cases h
        · rw [positionWords_slots (fun lo hi h => hs ⟨lo, hi, h⟩)] at h
          exact hwords _ h
      · split at h
        · exact hno _ rfl (List.mem_singleton.1 h)
        · rcases List.mem_cons.1 h with h | h
          · exact hno _ rfl h
          · obtain ⟨k, _, hin⟩ := List.mem_flatMap.1 h
            by_cases hs : ∃ lo hi, sel = .interval lo hi
            · obtain ⟨lo, hi, rfl⟩ := hs
              exact hindex _ hin
            · rw [selectedParts_slots (fun lo hi h => hs ⟨lo, hi, h⟩)] at hin
              exact hstored k hin

/-! ## The region of an entry read as a call reaches it -/

theorem reached_word (w : WinPart) : reachedPart (partWord w) = partWord w.duringCall := by
  cases w <;> first
    | rfl
    | decide

/-! ## The way it goes -/

theorem during_cons {s : StepR T} (h : s.duringCall = s) (ts : List (StepR T)) :
    stepsDuringCall (s :: ts) = s :: stepsDuringCall ts := by
  cases ts with
  | nil => exact congrArg (fun x => [x]) h
  | cons => rfl

theorem during_ne {s : StepR T} : ∀ {ts : List (StepR T)}, ts ≠ [] → stepsDuringCall (s :: ts) = s :: stepsDuringCall ts
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem during_nil {ts : List (StepR T)} (h : ts ≠ []) : stepsDuringCall ts ≠ [] := by
  intro e
  have len := congrArg List.length e
  rw [ViewsProof.stepsDuringCall_length, List.length_nil] at len
  exact h (List.eq_nil_of_length_eq_zero len)

theorem during_ranges : ∀ {rs : List (StepR T)}, RangesOnly rs → ∀ ts, stepsDuringCall (rs ++ ts) = rs ++ stepsDuringCall ts
  | [], _, _ => rfl
  | r :: rs, ranges, ts => by
    obtain ⟨b, l, h, rfl⟩ := ranges r List.mem_cons_self
    rw [List.cons_append, List.cons_append, during_cons (s := StepR.range b l h) rfl,
      during_ranges (fun s hs => ranges s (List.mem_cons_of_mem _ hs)) ts]

theorem during_only {rs : List (StepR T)} (ranges : RangesOnly rs) : stepsDuringCall rs = rs := by
  have h := during_ranges ranges []
  rw [show stepsDuringCall ([] : List (StepR T)) = [] from rfl, List.append_nil] at h
  exact h

theorem ordered_during {r : StepR T} (h : r.ordered = true) : r.duringCall = r := by
  cases r with
  | part t w => cases w <;> first | rfl | exact absurd h Bool.false_ne_true
  | _ => rfl

theorem during_range {ts rest : List (StepR T)} {b : T} {lo hi : Sym} (h : stepsDuringCall ts = .range b lo hi :: rest) :
    ∃ rest', ts = .range b lo hi :: rest' := by
  cases ts with
  | nil => cases h
  | cons r ts =>
    have first : r = .range b lo hi ∨ r.duringCall = .range b lo hi := by
      cases ts with
      | nil => exact Or.inr (List.cons.inj (show r.duringCall :: [] = StepR.range b lo hi :: rest from h)).1
      | cons t ts =>
        exact Or.inl (List.cons.inj (show r :: stepsDuringCall (t :: ts) = StepR.range b lo hi :: rest from h)).1
    rcases first with e | e
    · exact ⟨ts, by rw [e]⟩
    · refine ⟨ts, ?_⟩
      cases r <;> first
        | exact congrArg (fun x => x :: ts) e
        | (simp [StepR.duringCall] at e)

section Groups

variable {Fit : T → Owned → Prop} {idx : String → Option Int} {val : Valuation}

/-- A selection read as a call reaches it names the elements its step names, read so. -/
theorem group_during {t u : σ.Ty} {sel : SRowSelection} {r : StepR T} (seen : GroupSeen σ tc Fit idx val t u sel r)
    (picks : List (RunPick (Option Int))) :
    ∃ sel', reachedStep (.group sel picks) = .group sel' picks ∧ GroupSeen σ tc Fit idx val t u sel' r.duringCall := by
  cases seen with
  | interval plain hl hh alike => exact ⟨_, rfl, .interval plain hl hh alike⟩
  | page plain hi alike => exact ⟨_, rfl, .page plain hi alike⟩
  | segment plain hi alike => exact ⟨_, rfl, .segment plain hi alike⟩
  | @window b w plain alike =>
    refine ⟨.window (partWord w.duringCall), ?_, .window plain alike⟩
    show ObservationStep.group (.window (reachedPart (partWord w))) picks = _
    rw [reached_word]

theorem seen_during {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (h : Seen σ tc Fit idx val t o ts) :
    Seen σ tc Fit idx val t (o.map reachedStep) (stepsDuringCall ts) := by
  induction h with
  | cut t o => exact .cut t _
  | field hf _ ih =>
    rw [during_cons (s := StepR.field _) rfl]
    exact .field hf ih
  | payload hv hi hf _ ih =>
    rw [during_cons (s := StepR.payload _ _) rfl]
    exact .payload hv hi hf ih
  | index plain named alike _ ih =>
    rw [during_cons (s := StepR.index _ _) rfl]
    exact .index plain named alike ih
  | measure hm words => exact .measure hm words
  | @group t u sel r picks rest rs o seen front narrows =>
    obtain ⟨sel', eq, seen'⟩ := group_during seen picks
    rw [List.map_cons, eq]
    rcases front with ordered | none_
    · rw [during_cons (ordered_during ordered), during_only (RowPlaces.narrows_ranges narrows)]
      rw [ordered_during ordered] at seen'
      exact .group seen' (Or.inl ordered) narrows
    · subst none_
      exact .group seen' (Or.inr rfl) narrows
  | @picked t u sel r picks rs o b s z ts seen ordered narrows reads rest ih =>
    obtain ⟨sel', eq, seen'⟩ := group_during seen picks
    rw [ordered_during ordered] at seen'
    rw [List.map_cons, eq, during_cons (ordered_during ordered), during_ranges (RowPlaces.narrows_ranges narrows),
      during_cons (s := StepR.index b s) rfl]
    exact .picked seen' ordered narrows reads ih
  | @counted t u sel r picks rest rs o ts seen ordered narrows =>
    obtain ⟨sel', eq, seen'⟩ := group_during seen picks
    rw [ordered_during ordered] at seen'
    rw [List.map_cons, eq, during_cons (ordered_during ordered), during_ranges (RowPlaces.narrows_ranges narrows)]
    exact .counted _ seen' ordered narrows
  | @each t u b w w' o ts plain alike one read more rest ih =>
    rw [during_ne more]
    show Seen σ tc Fit idx val t (.group (.window (reachedPart (partWord w'))) [] :: o.map reachedStep)
      (.part b w :: stepsDuringCall ts)
    rw [reached_word]
    refine .each plain alike one (Or.inr ?_) (during_nil more) ih
    rcases read with e | e
    · rw [e]
    · rw [e]
      cases w <;> rfl

theorem run_during {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (h : RunSeen σ tc Fit idx val t o ts) :
    RunSeen σ tc Fit idx val t (o.map reachedStep) (stepsDuringCall ts) := by
  cases h with
  | cut o => exact .cut _
  | measure m o ts => exact .measure m _ _
  | index he named h =>
    rw [during_cons (s := StepR.index _ _) rfl]
    exact .index he named (seen_during h)
  | group he hl hh narrows =>
    rw [during_cons (s := StepR.range _ _ _) rfl, during_only (RowPlaces.narrows_ranges narrows)]
    exact .group he hl hh narrows
  | picked he hl hh narrows reads rest =>
    rw [during_cons (s := StepR.range _ _ _) rfl, during_ranges (RowPlaces.narrows_ranges narrows),
      during_cons (s := StepR.index _ _) rfl]
    exact .picked he hl hh narrows reads (seen_during rest)
  | counted ts he hl hh narrows =>
    rw [during_cons (s := StepR.range _ _ _) rfl, during_ranges (RowPlaces.narrows_ranges narrows)]
    exact .counted _ he hl hh narrows

end Groups

theorem typed_during {b : T} {ts : List (StepR T)} (h : PathTyped tc b ts) : PathTyped tc b (stepsDuringCall ts) := by
  induction h with
  | nil b => exact .nil b
  | field plain elem struct_ hf _ ih =>
    rw [during_cons (s := StepR.field _) rfl]
    exact .field plain elem struct_ hf ih
  | payload plain elem hv hf _ ih =>
    rw [during_cons (s := StepR.payload _ _) rfl]
    exact .payload plain elem hv hf ih
  | index plain elem keyed _ ih =>
    rw [during_cons (s := StepR.index _ _) rfl]
    exact .index plain elem keyed ih
  | @many b u r rs plain elem keyed hb front ranges =>
    rcases front with ordered | none_
    · rw [during_cons (ordered_during ordered), during_only ranges]
      exact .many plain elem keyed hb (Or.inl ordered) ranges
    · subst none_
      refine .many (r := r.duringCall) plain elem keyed ?_ (Or.inr rfl) ranges
      rw [← hb]
      cases r <;> rfl
  | picked plain elem keyed hb ordered ranges _ ih =>
    rw [during_cons (ordered_during ordered), during_ranges ranges, during_cons (s := StepR.index _ _) rfl]
    exact .picked plain elem keyed hb ordered ranges ih
  | counted m plain elem keyed hb ordered ranges =>
    rw [during_cons (ordered_during ordered), during_ranges ranges]
    exact .counted m plain elem keyed hb ordered ranges
  | slot plain elem keyed one more _ ih =>
    rw [during_ne more]
    exact .slot plain elem keyed one (during_nil more) ih
  | measure m plain elem => exact .measure m plain elem

theorem runTyped_during {u : T} {ts : List (StepR T)} (h : RunTyped tc u ts) : RunTyped tc u (stepsDuringCall ts) := by
  cases h with
  | many ranges =>
    rw [during_only ranges]
    exact .many ranges
  | picked ranges rest =>
    rw [during_ranges ranges, during_cons (s := StepR.index _ _) rfl]
    exact .picked ranges (typed_during rest)
  | counted m ranges =>
    rw [during_ranges ranges]
    exact .counted m ranges

/-- A region read as a call reaches it reads no window's `last` or `next` as the one slot of
the moment. -/
theorem reached_wide (o : ObservationPath) : RowPlaces.Wide (o.map reachedStep) := by
  intro w one picks hm
  obtain ⟨s, _, eq⟩ := List.mem_map.1 hm
  have no : ∀ p : String, reachedPart p ≠ "last" ∧ reachedPart p ≠ "next" := by
    intro p
    unfold reachedPart
    by_cases h1 : p = "last"
    · subst h1
      simp
    by_cases h2 : p = "next"
    · subst h2
      simp
    · simp [h1, h2]
  cases s with
  | group sel ps =>
    cases sel with
    | window p =>
      have eq : ObservationStep.group (.window (reachedPart p)) ps = .group (.window (partWord w)) picks := eq
      injection eq with eq _
      injection eq with eq
      cases w with
      | last => exact (no p).1 eq
      | next => exact (no p).2 eq
      | _ => exact Bool.false_ne_true one
    | _ => simp [reachedStep] at eq
  | _ => simp [reachedStep] at eq

/-- A region that goes the way of a path goes, read as a call reaches it, the way of
the path read so. -/
theorem goes_during {d : FormalReads} {idx : String → Option Int} {val : Valuation} {ty : σ.Ty} {t : T}
    {o : ObservationPath} {ts : List (StepR T)} (h : Goes σ tc d idx val ty t o ts) :
    Goes σ tc d idx val ty t (o.map reachedStep) (stepsDuringCall ts) := by
  unfold Goes at h ⊢
  cases hm : d.mode with
  | none =>
    rw [hm] at h
    show _ ∧ _
    exact ⟨seen_during h.1, typed_during h.2⟩
  | some m =>
    rw [hm] at h
    obtain ⟨seen, ⟨u, hu, typed⟩, view⟩ := h
    show _ ∧ _
    refine ⟨run_during seen, ⟨u, hu, runTyped_during typed⟩, fun b lo hi rest e => ?_⟩
    obtain ⟨rest', eq⟩ := during_range e
    exact view b lo hi rest' eq

end StateProof
end Kernel
