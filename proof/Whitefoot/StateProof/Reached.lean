module

public import Whitefoot.RegionReads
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
    | group sel =>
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

/-- `RowRegion.reached` of one step of a region. -/
def reachedStep : ObservationStep → ObservationStep
  | .group (.window p) => .group (.window (reachedPart p))
  | s => s

theorem reached_word (w : WinPart) : reachedPart (partWord w) = partWord w.duringCall := by
  cases w <;> first
    | rfl
    | decide

private theorem append_map {f : ObservationStep → ObservationStep} {A m m' C : ObservationPath} (ha : A.map f = A)
    (hm : m.map f = m') (hc : C.map f = C) : A ++ m' ++ C = (A ++ m ++ C).map f := by
  rw [List.map_append, List.map_append, ha, hm, hc]

theorem region_reached (eval : Term → Option Int) (r : RowRegion) :
    r.reached.region eval = (r.region eval).map reachedStep := by
  obtain ⟨path, selection, suffix⟩ := r
  have plain : ∀ (g : SStep → ObservationStep), (∀ s, reachedStep (g s) = g s) → ∀ p : SPath,
      (p.map g).map reachedStep = p.map g := by
    intro g hg p
    rw [List.map_map]
    exact List.map_congr_left fun s _ => hg s
  cases selection <;>
    (refine append_map (plain _ (fun s => ?_) path) rfl (plain _ (fun s => ?_) suffix) <;> cases s <;>
      first
        | rfl
        | (rename_i x; dsimp only; cases eval (.name x) <;> rfl))

/-! ## The way it goes -/

theorem during_cons {s : StepR T} (h : s.duringCall = s) (ts : List (StepR T)) :
    stepsDuringCall (s :: ts) = s :: stepsDuringCall ts := by
  cases ts with
  | nil => exact congrArg (fun x => [x]) h
  | cons => rfl

theorem seen_during {Fit : T → Owned → Prop} {idx : String → Option Int} {val : Valuation} {t : σ.Ty}
    {o : ObservationPath} {ts : List (StepR T)} (h : Seen σ tc Fit idx val t o ts) :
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
  | interval plain hl hh alike => exact .interval plain hl hh alike
  | page plain hi alike => exact .page plain hi alike
  | segment plain hi alike => exact .segment plain hi alike
  | @window t u b w o plain alike =>
    show Seen σ tc Fit idx val t (.group (.window (reachedPart (partWord w))) :: o.map reachedStep)
      [.part b w.duringCall]
    rw [reached_word]
    exact .window plain alike

theorem run_during {Fit : T → Owned → Prop} {idx : String → Option Int} {val : Valuation} {t : σ.Ty}
    {o : ObservationPath} {ts : List (StepR T)} (h : RunSeen σ tc Fit idx val t o ts) :
    RunSeen σ tc Fit idx val t (o.map reachedStep) (stepsDuringCall ts) := by
  cases h with
  | cut o => exact .cut _
  | measure m o ts => exact .measure m _ _
  | index he named h =>
    rw [during_cons (s := StepR.index _ _) rfl]
    exact .index he named (seen_during h)
  | interval he hl hh => exact .interval he hl hh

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
  | @many b u r plain elem keyed hb =>
    refine .many (r := r.duringCall) plain elem keyed ?_
    rw [← hb]
    cases r <;> rfl
  | measure m plain elem => exact .measure m plain elem

theorem runTyped_during {u : T} {ts : List (StepR T)} (h : RunTyped tc u ts) : RunTyped tc u (stepsDuringCall ts) := by
  cases h with
  | nil => exact .nil
  | index rest =>
    rw [during_cons (s := StepR.index _ _) rfl]
    exact .index (typed_during rest)
  | range b lo hi => exact .range b lo hi
  | measure m => exact .measure m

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
    refine ⟨run_during seen, ⟨u, hu, runTyped_during typed⟩, fun b lo hi e => ?_⟩
    cases typed with
    | nil =>
      have e : ([] : List (StepR T)) = [.range b lo hi] := e
      cases e
    | @index b' k ts rest =>
      rw [during_cons (s := StepR.index _ _) rfl] at e
      cases e
    | range b' lo' hi' => exact view _ _ _ rfl
    | measure m =>
      have e : ([.measure m] : List (StepR T)) = [.range b lo hi] := e
      cases e

end StateProof
end Kernel
