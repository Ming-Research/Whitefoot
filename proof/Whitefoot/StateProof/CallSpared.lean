module

public import Whitefoot.StateProof.OwnEntry
public import Whitefoot.StateProof.RowTrail

/-!
# What a call's write spares of another parameter

A call may write the length of a window, which no write of the function's own does
[TYPE-2]. The length is a word outside the window's slots, so it overlaps another
parameter's observation only where that observes the same word of the same window
(`words_meet`). An element or a segment is looked up by the length, which the
comparison at a call passes over. A part and a page lie by it, and a measure is it:
then a compared path of the other parameter leads to the length, or to a place around
it, and the written entry is apart from that (`length_spared`).

`formal_spared_call` is `formal_spared` of a call's write.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace UnderRow

open Writes PlacesAgree RegionReads PlacesSeen MidRow TypedPath OwnEntry

variable {σ : StateSetting} {T K : Type} [DecidableEq T] {tc : TypeCells T} {val : Valuation}

/-! ## Words of windows -/

theorem heads_meet {c : Place} {i j : Nat} {r r' : Path}
    (h : (c.below (i :: r)).overlaps (c.below (j :: r')) = true) : i = j := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · have h : c.path ++ i :: r <+: c.path ++ j :: r' := (ov_covers_iff.1 h).2
    exact (List.cons_prefix_cons.1 ((List.prefix_append_right_inj _).1 h)).1
  · have h : c.path ++ j :: r' <+: c.path ++ i :: r := (ov_covers_iff.1 h).2
    exact (List.cons_prefix_cons.1 ((List.prefix_append_right_inj _).1 h)).1.symm

omit [DecidableEq T] in
/-- Two words outside the slots of two windows overlap only where they are one word of
one window. -/
theorem words_meet {rt : Root → Option T} {t : Store} {c c' : Place} {b b' e e' : T} {i i' : Nat} {r r' : Path}
    (addr : RowEdit.addressTy tc t rt c = some b) (elem : tc.elem b = some e)
    (addr' : RowEdit.addressTy tc t rt c' = some b') (elem' : tc.elem b' = some e') (hi : i ≠ Layout.slots)
    (hi' : i' ≠ Layout.slots) (h : (c'.below (i' :: r')).overlaps (c.below (i :: r)) = true) : c' = c ∧ i' = i := by
  have meet : c'.overlaps c = false → False := fun apart => by
    rw [ov_apart_of_covers apart (ov_covers_below c' _) (ov_covers_below c _)] at h
    cases h
  cases above : c'.covers c with
  | false =>
    exfalso
    rcases under_window addr addr' elem above with apart | ⟨j, more, rfl⟩
    · exact meet apart
    · rw [below_twice] at h
      exact hi (heads_meet h).symm
  | true =>
    cases back : c.covers c' with
    | true =>
      have same := covers_antisymm above back
      subst same
      exact ⟨rfl, heads_meet h⟩
    | false =>
      exfalso
      rcases under_window addr' addr elem' back with apart | ⟨j, more, rfl⟩
      · refine meet ?_
        rw [StateProof.overlaps_comm]
        exact apart
      · rw [below_twice] at h
        exact hi' (heads_meet h)

/-! ## The end of a path -/

/-- A measure of the path is its last step. -/
def MeasureLast (ts : List (StepR T)) : Prop := ∀ k m, ts[k]? = some (.measure m) → k + 1 = ts.length

section Ends

omit [DecidableEq T]

theorem last_cons {r : StepR T} {ts : List (StepR T)} (no : ∀ m, r ≠ .measure m) (h : MeasureLast ts) :
    MeasureLast (r :: ts) := by
  intro k m hk
  cases k with
  | zero => exact absurd (Option.some.inj hk) (no m)
  | succ k =>
    rw [List.getElem?_cons_succ] at hk
    rw [List.length_cons, h k m hk]

theorem last_nil : MeasureLast ([] : List (StepR T)) := by
  intro k m hk
  cases hk

theorem last_one (m : Nat) : MeasureLast ([.measure m] : List (StepR T)) := by
  intro k m' hk
  cases k with
  | zero => rfl
  | succ k => cases hk

theorem last_ranges {ts : List (StepR T)} (h : MeasureLast ts) : ∀ {rs : List (StepR T)}, RangesOnly rs →
    MeasureLast (rs ++ ts)
  | [], _ => h
  | r :: rs, ranges => by
    obtain ⟨b, l, u, rfl⟩ := ranges r List.mem_cons_self
    exact last_cons (fun m e => by cases e) (last_ranges h fun s hs => ranges s (List.mem_cons_of_mem _ hs))

theorem last_only {rs : List (StepR T)} (ranges : RangesOnly rs) : MeasureLast rs := by
  have h := last_ranges last_nil ranges
  rw [List.append_nil] at h
  exact h

theorem path_measure {b : T} {ts : List (StepR T)} (h : PathTyped tc b ts) : MeasureLast ts := by
  have based : ∀ {r : StepR T} {b : T}, r.baseTy? = some b → ∀ m, r ≠ .measure m := by
    intro r b hb m e
    rw [e] at hb
    cases hb
  induction h with
  | nil => exact last_nil
  | field _ _ _ _ _ ih | payload _ _ _ _ _ ih | index _ _ _ _ ih | slot _ _ _ _ _ _ ih =>
    exact last_cons (fun m e => by cases e) ih
  | many _ _ _ hb _ ranges => exact last_cons (based hb) (last_only ranges)
  | picked _ _ _ hb _ ranges _ ih =>
    exact last_cons (based hb) (last_ranges (last_cons (fun m e => by cases e) ih) ranges)
  | counted m _ _ _ hb _ ranges => exact last_cons (based hb) (last_ranges (last_one m) ranges)
  | measure m => exact last_one m

/-- A measure ends a typed path. -/
theorem from_measure {u : T} {x : Sel} {ts : List (StepR T)} (h : FromTyped tc u x ts) : MeasureLast ts := by
  cases x with
  | one c => exact path_measure h
  | elems b es =>
    have h : RunTyped tc u ts := h
    cases h with
    | many ranges => exact last_only ranges
    | picked ranges rest => exact last_ranges (last_cons (fun m e => by cases e) (path_measure rest)) ranges
    | counted m ranges => exact last_ranges (last_one m) ranges

end Ends

/-! ## A write of a length -/

/-- A length that lies under a written entry overlaps no word the state observes along a
path the entry sidesteps, but one an element or a segment is looked up by. -/
theorem length_spared {rt : Root → Option T} {s t : Store} {D : List Place} {x : Sel} {ts : List (StepR T)}
    {q c' z : Place} {b' e' u : T} {y : ObservedPart} (typed : FromTyped tc u x ts)
    (sidesteps : Sidesteps tc val s D q x ts) (under : q.covers (c'.below [Layout.len]) = true)
    (addr' : RowEdit.addressTy tc t rt c' = some b') (elem' : tc.elem b' = some e')
    (word : WordIn tc rt val s t x ts y z) :
    (∃ k r rest i bit, WalkNow tc val s true x (ts.take k) (.one c') ∧ ts[k]? = some r ∧
      z = c'.below (Layout.len :: rest) ∧ y.lookup = some (i, bit) ∧ LookupPosition tc val r i) ∨
      (c'.below [Layout.len]).overlaps z = false := by
  obtain ⟨k, c, b, e, r, i, rest, hc, addr, elem, hr, hi, read, rfl⟩ := word
  cases ov : (c'.below [Layout.len]).overlaps (c.below (i :: rest)) with
  | false => exact Or.inr rfl
  | true =>
    obtain ⟨rfl, rfl⟩ := words_meet addr elem addr' elem' hi (by decide) ov
    have inside : k < ts.length := (List.getElem?_eq_some_iff.1 hr).1
    have meets : ∀ us, Away tc val s q x us →
        (us = ts.take k ++ [.measure Layout.len] ∨ us <+: ts.take k) → False := by
      intro us away named
      obtain ⟨more, Y, walk, a, ha, cov⟩ : ∃ more Y, WalkNow tc val s more x us Y ∧ ∃ a ∈ Y.places,
          a.covers (c'.below [Layout.len]) = true := by
        rcases named with rfl | ⟨after, eq⟩
        · have step : StepNow tc val s false (.one c') (.measure Layout.len : StepR T) (.one (c'.below [Layout.len])) :=
            (show formationStep tc val s (.one c') (.measure Layout.len : StepR T) = some _ from rfl)
          exact ⟨false, .one (c'.below [Layout.len]),
            CallProof.walk_join (bs := [.measure Layout.len]) hc ⟨_, step, rfl⟩, _,
            List.mem_singleton.2 rfl, ov_covers_refl _⟩
        · rw [← eq] at hc
          obtain ⟨Y, one, two⟩ := CallProof.walk_split hc
          have front : ∀ r ∈ after, r ∈ ts.take k := fun r hr => by
            rw [← eq]
            exact List.mem_append_right _ hr
          obtain ⟨a, ha, cov⟩ := walk_over two
            (fun hm => by
              have bad := typed.plain _ (List.mem_of_mem_take (front _ hm))
              cases bad)
            (fun i m hi => by
              obtain ⟨j, hj⟩ := List.getElem?_of_mem (front _ (List.mem_of_getElem? hi))
              rw [List.getElem?_take] at hj
              split at hj
              · rename_i less
                have := from_measure typed j m hj
                omega
              · cases hj)
            c' (List.mem_singleton.2 rfl)
          exact ⟨_, Y, one, a, ha, ov_covers_trans cov (ov_covers_below _ _)⟩
      have no := ov_apart_of_covers (away.1 more Y walk a ha) under cov
      unfold Place.overlaps at no
      rw [ov_covers_refl] at no
      cases no
    rcases read rfl with looked | byLength | ⟨m, rfl, eq⟩
    · obtain ⟨pos, bit, lookup, frozen⟩ := looked
      exact Or.inl ⟨k, r, rest, pos, bit, hc, hr, rfl, lookup, frozen⟩
    · obtain ⟨us, away, named⟩ := sidesteps.2.2 k r hr byLength
      exact absurd named (meets us away)
    · cases eq
      refine absurd (Or.inl ?_) (meets ts sidesteps.1)
      have last := from_measure typed k _ hr
      have whole : ts.take (k + 1) = ts := by
        rw [last]
        exact List.take_length
      rw [List.take_add_one, hr] at whole
      exact whole.symm

/-! ## A call's write -/

omit [DecidableEq T] in
/-- A call's write that each observed part of a parameter spares, but for the lengths
elements and segments are looked up by, leaves the parameter protected. -/
theorem protectedApart_call {st : State σ} {a : ArrivalAt σ} {d : FormalReads} {ver : String} {ty : σ.Ty} {h : Held}
    {p : Place} (capture : a.capture d = some h) (hty : st.tyOf ver = some ty)
    (typed : ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.typed = true)
    (spared : ∀ y ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store h), y.typed = true →
      ∀ z, physicalObservation h y = some z → y.lookup.isSome = true ∨ Spared p y z) :
    protectedApart st a d ver p (atCall := true) = true := by
  unfold protectedApart
  rw [capture, hty]
  refine List.all_eq_true.2 fun y hy => ?_
  rw [typed y hy, Bool.true_and, Bool.true_and]
  cases hz : physicalObservation h y with
  | none => exact Bool.or_true _
  | some z =>
    show (y.lookup.isSome || if y.prefixOnly then !p.covers z else !z.overlaps p) = true
    rcases spared y hy (typed y hy) z hz with looked | ⟨one, two⟩
    · rw [looked]
      rfl
    · cases hp : y.prefixOnly with
      | true => simp only [one, ↓reduceIte, Bool.not_false, Bool.or_true]
      | false => simp only [overlaps_comm z p, two hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]

variable [TypeSys T] [ContractReads K] {self : Boundary T K} {o : OverlapAt T} {s : Store} {act : ActId}
  {rt : Root → Option T} {S : State σ} {a : ArrivalAt σ} {d : FormalReads} {ty : σ.Ty} {t u : T} {h : Held} {x : Sel}

/-- A write through a different parameter either spares the observation or
writes the length used by a lookup. Keep the compared path and the walk of its
beginning so that the lookup can be checked against the change of length. -/
theorem formal_call_observation (lawful : LawfulCells tc) (cells : o.tc = tc) {D : List Place}
    (wrote : Wrote tc rt s D a.store) (F : FormalAt σ tc rt val self o s act S a d ty t u h x)
    (below : RowRangesApartOn self o val s act)
    (since : ∀ e ∈ D, ∃ z, Placed self o val s act z e) {p : Place}
    (writable : CallWritable tc rt a.store p) {y : String} (ne : y ≠ d.parameter)
    (source : Placed self o val s act y p)
    {part : ObservedPart} {z : Place}
    (member : part ∈ observed S d (a.inputs d) a.entry ty (captureContents a.store h))
    (physical : physicalObservation h part = some z) :
    Spared p part z ∨ ∃ (c : Place) (ts : List (StepR T)) (k : Nat), ∃ r rest i bit v code,
      p = c.below [Layout.len] ∧
      (v, code) ∈ comparedCovers self ∧ o.resolve code = some (.path ⟨.refParam d.parameter, ts⟩) ∧
      FromTyped tc u x ts ∧ (⟨.refParam d.parameter, ts.take k⟩ : RPlace T).WalksTo tc val s act true (.one c) ∧
      ts[k]? = some r ∧ z = c.below (Layout.len :: rest) ∧ part.lookup = some (i, bit) ∧
      LookupPosition tc val r i := by
  subst cells
  obtain ⟨q, entered, under⟩ := source
  obtain ⟨ts, typed, ⟨sidesteps, origin⟩, found⟩ := observed_found (val := val) lawful wrote F.sel F.mode F.fit F.comes
    (P := fun ts => Sidesteps o.tc val s D q x ts ∧
      (ts = [.measure (Layout.len + 1)] ∨ ∃ v c, (v, c) ∈ comparedCovers self ∧
        o.resolve c = some (.path ⟨.refParam d.parameter, ts⟩)))
    (formal_paths F below since ne entered) part member (F.typed part member) z physical
  rcases spared_or_word sidesteps.1 sidesteps.2.1 under found with spared | word
  · exact Or.inl spared
  rcases writable with address | ⟨c, b, e, addr, elem, rfl⟩
  · exact Or.inl (Spared.of_apart (word_away sidesteps.1 under address word))
  rcases length_spared typed sidesteps under addr elem word with
    ⟨k, r, rest, i, bit, walk, step, place, lookup, pos⟩ | off
  · rcases origin with rfl | ⟨v, code, mem, res⟩
    · cases k with
      | zero => cases step; cases pos
      | succ k => cases step
    have nd : .deref ∉ ts.take k := fun hm => Bool.false_ne_true (typed.plain _ (List.mem_of_mem_take hm))
    exact Or.inr ⟨c, ts, k, r, rest, i, bit, v, code, rfl, mem, res, typed, walks_of F.root nd walk,
      step, place, lookup, pos⟩
  · exact Or.inl (Spared.of_apart off)

/-- `formal_spared` of a call's write, which may be of a length. -/
theorem formal_spared_call (lawful : LawfulCells tc) (cells : o.tc = tc) {D : List Place}
    (wrote : Wrote tc rt s D a.store) (F : FormalAt σ tc rt val self o s act S a d ty t u h x)
    (below : RowRangesApartOn self o val s act)
    (since : ∀ e ∈ D, ∃ z, Placed self o val s act z e) {ver : String} (hty : S.tyOf ver = some ty) {p : Place}
    (writable : CallWritable tc rt a.store p) {y : String} (ne : y ≠ d.parameter)
    (source : Placed self o val s act y p) : protectedApart S a d ver p (atCall := true) = true := by
  refine protectedApart_call F.held hty F.typed fun part member _ z physical => ?_
  rcases formal_call_observation lawful cells wrote F below since writable ne source member physical with
    spared | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lookup, _⟩
  · exact .inr spared
  · exact .inl (by rw [lookup]; rfl)

end UnderRow
end StateProof
end Kernel
