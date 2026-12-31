module

public import Whitefoot.CallProof.Widened
public import Whitefoot.StateProof.OwnEntry
public import Whitefoot.StateProof.Reached

/-!
# A call's write is attributed to an entry of the caller's row

A path a call writes begins with an entry of the caller's row [EFF-2]. The caller's
state reads that entry as the call reaches it (`RowRegion.reached`): a window's last
element, or the slot after it, stands for every slot the call's removals or appends
reach. A call may also write the length of a window, where the entry is that length.
The entry can stop before a final interval or include the elements still in
bounds (`selected_entry`). Its last step can also be widened (`stands_reached`)
or name a measure (`seen_length`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace CallAttributed

open Writes PlacesAgree RegionReads PlacesSeen MidRow TypedPath RowPlaces OwnEntry

variable {σ : StateSetting} {T K : Type} {tc : TypeCells T} {val : Valuation} {st : Store}

/-! ## An entry read as a call reaches it -/

theorem variants_reached : ∀ {ts : List (StepR T)} {x : Sel}, VariantsHeld tc val st x ts →
    VariantsHeld tc val st x (stepsDuringCall ts)
  | [], _, _ => trivial
  | [s], x, h => by
    refine ⟨?_, fun _ _ => trivial⟩
    have h : tagHeld st x s := h.1
    show tagHeld st x s.duringCall
    cases s with
    | part => cases x <;> trivial
    | _ => exact h
  | s :: t :: ts, _, h => ⟨h.1, fun y hy => variants_reached (h.2 y hy)⟩

theorem fits_reached {Fit : T → Owned → Prop} : ∀ {ts : List (StepR T)} {x : Sel}, FitsAlong tc val st Fit x ts →
    FitsAlong tc val st Fit x (stepsDuringCall ts)
  | [], _, _ => trivial
  | [s], x, h => by
    refine ⟨fun q b a hq hb ha => ?_, fun _ _ _ => trivial⟩
    have hb : s.duringCall.baseTy? = some b := hb
    refine h.1 q b a hq ?_ ha
    cases s <;> exact hb
  | s :: t :: ts, _, h => ⟨h.1, fun v y hy => fits_reached (h.2 v y hy)⟩

theorem offsets_reached (w : WinPart) (n c : Nat) : ∀ j ∈ partOffsets w n c, j ∈ partOffsets w.duringCall n c := by
  intro j hj
  cases w with
  | next =>
    unfold partOffsets at hj
    dsimp only at hj
    split at hj
    · rw [List.mem_singleton.1 hj]
      exact mem_offsets.2 ⟨Nat.le_refl _, by assumption⟩
    · cases hj
  | last =>
    unfold partOffsets at hj
    dsimp only at hj
    split at hj
    · rw [List.mem_singleton.1 hj]
      exact mem_offsets.2 ⟨Nat.zero_le _, by omega⟩
    · cases hj
  | _ => exact hj

variable [DecidableEq T]

/-- What a path selects it selects read as a call reaches it. -/
theorem stands_reached : ∀ {ts : List (StepR T)} {x y : Sel}, StandsFrom tc val st x ts y →
    ∃ z, StandsFrom tc val st x (stepsDuringCall ts) z ∧ ∀ e ∈ y.places, e ∈ z.places
  | [], _, y, h => ⟨y, h, fun _ he => he⟩
  | [s], x, y, h => by
    cases s with
    | part t w =>
      obtain ⟨y', hy, next⟩ := stands_step h
      cases stands_end next
      obtain ⟨bound, shaped⟩ := stands_first h
      cases x with
      | elems b es => cases (show (none : Option Sel) = some y from hy)
      | one q =>
        obtain ⟨⟨n, d, c⟩, hd, rfl⟩ := Option.map_eq_some_iff.1
          (show (descriptor st q).map (fun (n, h, c) =>
            Sel.elems q.run (slotPlaces (tc.subscript t) q h c (partOffsets w n c))) = some y from hy)
        have sel : selStep tc val st (.one q) (.part t w.duringCall) =
            some (.elems q.run (slotPlaces (tc.subscript t) q d c (partOffsets w.duringCall n c))) := by
          simp only [selStep, hd, Option.map_some]
        refine ⟨_, StandsFrom.cons (s := .part t w.duringCall) rfl shaped sel ⟨rfl, rfl⟩, fun e he => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (show e ∈ slotPlaces (tc.subscript t) q d c (partOffsets w n c) from he)
        exact List.mem_map.2 ⟨j, offsets_reached w n c j hj, rfl⟩
    | _ => exact ⟨y, h, fun _ he => he⟩
  | s :: t :: ts, _, _, h => by
    obtain ⟨y, hy, next⟩ := stands_step h
    obtain ⟨z, stands, sub⟩ := stands_reached next
    exact ⟨z, stands_cons (stands_first h) hy stands, sub⟩

omit [DecidableEq T] in
theorem duringCall_length : ∀ ts : List (StepR T), (stepsDuringCall ts).length = ts.length
  | [] => rfl
  | [_] => rfl
  | _ :: t :: ts => congrArg (· + 1) (duringCall_length (t :: ts))

omit [DecidableEq T] in
/-- A step of a path read as a call reaches it that is no part is one of the path. -/
theorem duringCall_at : ∀ {ts : List (StepR T)} {i : Nat} {s : StepR T}, (stepsDuringCall ts)[i]? = some s →
    ∃ r, ts[i]? = some r ∧ (s = r ∨ s = r.duringCall)
  | [], _, _, h => by cases h
  | [r], i, s, h => by
    cases i with
    | zero =>
      cases h
      exact ⟨r, rfl, Or.inr rfl⟩
    | succ i => cases h
  | r :: t :: ts, i, s, h => by
    cases i with
    | zero =>
      cases h
      exact ⟨r, rfl, Or.inl rfl⟩
    | succ i =>
      have h : (stepsDuringCall (t :: ts))[i]? = some s := h
      obtain ⟨r', hr, same⟩ := duringCall_at h
      exact ⟨r', by rw [List.getElem?_cons_succ]; exact hr, same⟩

omit [DecidableEq T] in
theorem duringCall_measure {ts : List (StepR T)} {m : Nat} (h : StepR.measure m ∈ stepsDuringCall ts) :
    StepR.measure m ∈ ts := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  obtain ⟨r, hr, same⟩ := duringCall_at hi
  have eq : r = .measure m := by
    rcases same with same | same
    · exact same.symm
    · cases r <;> first
        | exact same.symm
        | cases same
  rw [← eq]
  exact List.mem_of_getElem? hr

omit [DecidableEq T] in
theorem measure_duringCall {m : Nat} : ∀ {ts : List (StepR T)}, StepR.measure m ∈ ts →
    StepR.measure m ∈ stepsDuringCall ts
  | [], h => by cases h
  | [s], h => by
    rw [← List.mem_singleton.1 h]
    exact List.mem_singleton.2 rfl
  | s :: t :: ts, h => by
    rcases List.mem_cons.1 h with h | h
    · rw [h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (measure_duringCall h)

omit [DecidableEq T] in
theorem reachedStep_index {s : ObservationStep} {z : Int} (h : reachedStep s = .index z) : s = .index z := by
  unfold reachedStep at h
  split at h
  · cases h
  · exact h

omit [DecidableEq T] in
theorem reachedStep_measure {s : ObservationStep} {m : String} (h : reachedStep s = .measure m) : s = .measure m := by
  unfold reachedStep at h
  split at h
  · cases h
  · exact h

omit [DecidableEq T] in
theorem reachedStep_group {s : ObservationStep} {sel : SRowSelection} {picks : List (RunPick (Option Int))}
    (h : reachedStep s = .group sel picks) : ∃ sel', s = .group sel' picks := by
  unfold reachedStep at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · exact ⟨_, h⟩

omit [DecidableEq T] in
theorem whole_reached {o : ObservationPath} {ts : List (StepR T)} (h : Whole val o ts) :
    Whole val (o.map reachedStep) (stepsDuringCall ts) := by
  obtain ⟨len, none_, clear, reads, runs⟩ := h
  refine ⟨by rw [List.length_map, duringCall_length, len], fun m hm => none_ m (duringCall_measure hm), fun m hm => ?_,
    fun i z b s hz hs => ?_, fun sel picks hg => ?_⟩
  · obtain ⟨r, hr, eq⟩ := List.mem_map.1 hm
    rw [reachedStep_measure eq] at hr
    exact clear m hr
  · rw [List.getElem?_map] at hz
    obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.1 hz
    rw [reachedStep_index eq] at hr
    obtain ⟨r', hr', same⟩ := duringCall_at hs
    refine reads i z b s hr ?_
    rw [hr']
    rcases same with same | same
    · rw [same]
    · cases r' <;> first
        | (rw [same]; rfl)
        | cases same
  · obtain ⟨r, hr, eq⟩ := List.mem_map.1 hg
    obtain ⟨sel', rfl⟩ := reachedStep_group eq
    exact runs sel' picks hr

/-! ## An entry that ends at a measure -/

section Length

variable {Fit : T → Owned → Prop} {idx : String → Option Int}

/-- Where the path a region goes the way of ends at a measure, the region's own part
there is at the word the path selects, where it is one the state finds. -/
theorem seen_length {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (alike : Seen σ tc Fit idx val t o ts) :
    (∃ m, StepR.measure m ∈ ts) → (∀ z, ObservationStep.index z ∈ o → ∃ k : Nat, z = (k : Int)) →
      ∀ {p : Place} {base : Path} {X : Sel} {e z : Place}, FitsAlong tc val st Fit (.one p) ts →
      SelectsNow tc val st (.one p) ts X → VariantsHeld tc val st (.one p) ts → e ∈ X.places → e.covers z = true →
      (∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true) →
      (∀ x ∈ observePath σ idx o base t (ownedAt st p) false, x.backed = true) →
        ∃ x ∈ observePath σ idx o base t (ownedAt st p) false, x.support = false ∧
          ∃ r, x.path = base ++ r ∧ p.below r = e := by
  have part : ∀ (p : Place) (i : Nat), ownedAt st (p.below [i]) = (ownedAt st p).bind fun a => a.at? [i] :=
    fun p i => ownedAt_suffix st p [i]
  have tail : ∀ {r : StepR T} {ts : List (StepR T)}, (∀ m, r ≠ .measure m) → (∃ m, StepR.measure m ∈ r :: ts) →
      ∃ m, StepR.measure m ∈ ts := by
    rintro r ts no ⟨m, hm⟩
    rcases List.mem_cons.1 hm with hm | hm
    · exact absurd hm.symm (no m)
    · exact ⟨m, hm⟩
  induction alike with
  | cut t o =>
    rintro ⟨m, hm⟩
    cases hm
  | @field t u f i o ts hf rest ih =>
    intro ends nat p base X e z fits stands vs he hc above backed
    obtain ⟨_, y, hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    have hy' : some (Sel.one (p.below [i])) = some y := hy
    cases hy'
    have under := selects_under (seen_direct rest) next e he
    have there : (ownedAt st p).isSome = true :=
      above p [i] (List.cons_ne_nil _ _) (ov_covers_trans under hc)
    rw [observe_field idx f o base t u i _ hf, ite_eq_left there, ← part p i] at backed ⊢
    obtain ⟨x, hx, plain, r, hr, eq⟩ :=
      ih (tail (fun _ h => by cases h) ends) (fun z hz => nat z (List.mem_cons_of_mem _ hz))
        (fits.2 trivial (.one (p.below [i])) rfl) next (vs.2 (.one (p.below [i])) rfl) he hc above backed
    refine ⟨x, hx, plain, [i] ++ r, by rw [hr, List.append_assoc], ?_⟩
    rw [← below_twice]
    exact eq
  | @payload t u vn f vs' v i o ts hv named hf rest ih =>
    intro ends nat p base X e z fits stands vs he hc above backed
    obtain ⟨_, y, hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    have hy' : some (Sel.one (p.below [i])) = some y := hy
    cases hy'
    have variant : tagHeld st (.one p) (.payload v i : StepR T) := vs.1
    have tag : (ownedAt st p).bind Owned.tag? = some v := by
      obtain ⟨a, ha, ht⟩ : ∃ a, ownedAt st p = some a ∧ a.tag? = some v := variant
      rw [ha]
      exact ht
    have cond : (((ownedAt st p).bind Owned.tag?).isSome && indexIn vn vs' == (ownedAt st p).bind Owned.tag?) = true := by
      rw [tag, named]
      simp
    rw [observe_payload idx vn f o base t u i vs' _ hv hf, ite_eq_left cond, ← part p i] at backed ⊢
    obtain ⟨x, hx, plain, r, hr, eq⟩ :=
      ih (tail (fun _ h => by cases h) ends) (fun z hz => nat z (List.mem_cons_of_mem _ hz))
        (fits.2 variant (.one (p.below [i])) rfl) next (vs.2 (.one (p.below [i])) rfl) he hc above
        fun x hx => backed x (List.mem_cons_of_mem _ hx)
    refine ⟨x, List.mem_cons_of_mem _ hx, plain, [i] ++ r, by rw [hr, List.append_assoc], ?_⟩
    rw [← below_twice]
    exact eq
  | @index t u b s z' o ts plain reads he rest ih =>
    intro ends nat p base X e z fits stands vs hm hc above backed
    obtain ⟨k, hk⟩ := nat z' List.mem_cons_self
    have at_ : z' = ((val s : Nat) : Int) := by rw [reads k hk]; exact hk
    subst at_
    obtain ⟨⟨bound, shaped⟩, y, hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    obtain ⟨n, d, c, hd⟩ := shaped_words (show (Sel.one p).lenShaped tc st b = true from shaped)
    have sel : selStep tc val st (.one p) (.index b s) =
        some (.one (p.below (Layout.slotPath ((tc.subscript b).slot d c (val s))))) := by
      simp only [selStep, hd, Option.bind_some]
      rfl
    have hy' := hy
    rw [sel] at hy'
    cases hy'
    have under := selects_under (seen_direct rest) next e hm
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
      (above p (Layout.slotPath ((tc.subscript b).slot d c (val s))) (List.cons_ne_nil _ _) (ov_covers_trans under hc))
    obtain ⟨wn, wh, wc⟩ := words_of ha hd
    have inside : val s < n := by
      have bound' : (wordAt st p Layout.len).any (fun n => decide (val s < n)) = true := bound
      rw [wordAt_eq ha, wn] at bound'
      exact of_decide_eq_true bound'
    have list := index_found (idx := idx) he plain ha (fits.1 p b a rfl rfl ha) wn wh wc inside o base
    rw [ha, list] at backed ⊢
    obtain ⟨x, hx, clear, r, hr, eq⟩ :=
      ih (tail (fun _ h => by cases h) ends) (fun z hz => nat z (List.mem_cons_of_mem _ hz))
        (fits.2 trivial _ sel) next (vs.2 _ sel) hm hc above
        fun x hx => backed x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    refine ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), clear,
      Layout.slotPath ((tc.subscript b).slot d c (val s)) ++ r, by rw [hr, List.append_assoc], ?_⟩
    rw [← below_twice]
    exact eq
  | @measure t m k o hm _ =>
    intro _ _ p base X e z _ stands _ he _ _ backed
    obtain ⟨_, y, hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    have hy' : some (Sel.one (p.below [k])) = some y := hy
    cases hy'
    cases selects_end next
    rw [List.mem_singleton.1 he]
    rw [step_measure] at backed ⊢
    have found := backed _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 found
    obtain ⟨a, _, at_⟩ := Option.bind_eq_some_iff.1 hq
    refine ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), ?_, [k], ?_, rfl⟩
    · dsimp only
      rw [hq]
      rfl
    · dsimp only
      rw [hq, hm a q at_]
      rfl
  | interval | page | segment | window =>
    rintro ⟨m, hm⟩
    cases List.mem_singleton.1 hm

/-- `seen_length` through a reference to a range. -/
theorem run_length {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (alike : RunSeen σ tc Fit idx val t o ts)
    (ends : ∃ m, StepR.measure m ∈ ts) (nat : ∀ z, ObservationStep.index z ∈ o → ∃ k : Nat, z = (k : Int))
    {b : RunBase} {es ks : List Place} {X : Sel} {e z : Place} (fits : FitsAlong tc val st Fit (.elems b es) ts)
    (stands : SelectsNow tc val st (.elems b es) ts X) (vs : VariantsHeld tc val st (.elems b es) ts)
    (he : e ∈ X.places) (hc : e.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true)
    (backed : ∀ x ∈ observePath σ idx o [] t (some (projectRange st es)) true, x.backed = true) :
    ∃ x ∈ observePath σ idx o [] t (some (projectRange st es)) true, x.support = false ∧
      physicalObservation (.range b es ks) x = some e := by
  cases alike with
  | cut =>
    obtain ⟨m, hm⟩ := ends
    cases hm
  | measure m o =>
    rw [step_length] at backed
    have bad := backed _ (List.mem_singleton.2 rfl)
    cases bad
  | interval =>
    obtain ⟨m, hm⟩ := ends
    cases List.mem_singleton.1 hm
  | @index u c s z' o ts hu reads rest =>
    obtain ⟨k, hk⟩ := nat z' List.mem_cons_self
    have at_ : z' = ((val s : Nat) : Int) := by rw [reads k hk]; exact hk
    subst at_
    obtain ⟨⟨bound, _⟩, y, hy, next⟩ := selects_step stands (fun _ _ _ eq => by cases eq)
    have inside : val s < es.length := of_decide_eq_true (show decide (val s < es.length) = true from bound)
    have hes : es[val s]? = some es[val s] := List.getElem?_eq_getElem inside
    have sel : selStep tc val st (.elems b es) (.index c s) = some (.one es[val s]) := by
      show es[val s]?.map Sel.one = _
      rw [hes]
      rfl
    rw [sel] at hy
    cases hy
    have list : observePath σ idx (.index ((val s : Nat) : Int) :: o) [] t (some (projectRange st es)) true =
        { absentPart [] with number := some (Int.ofNat (val s)) } ::
          observePath σ idx o [val s] u (ownedAt st es[val s]) false := by
      have h := observe_run (idx := idx) st es hu o [] inside
      rw [run_part, hes, Option.bind_some] at h
      exact h
    rw [list] at backed ⊢
    have ends' : ∃ m, StepR.measure m ∈ ts := by
      obtain ⟨m, hm⟩ := ends
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
      · exact ⟨m, hm⟩
    obtain ⟨x, hx, clear, r, hr, eq⟩ := seen_length rest ends' (fun z hz => nat z (List.mem_cons_of_mem _ hz))
      (fits.2 trivial _ sel) next (vs.2 _ sel) he hc above fun x hx => backed x (List.mem_cons_of_mem _ hx)
    refine ⟨x, List.mem_cons_of_mem _ hx, clear, ?_⟩
    unfold physicalObservation
    rw [hr]
    show es[val s]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = some e
    rw [hes, ← eq]
    rfl

end Length

/-! ## The places a state gives an entry -/

omit [DecidableEq T] in
theorem mapM_each {α β : Type} {f : α → Option β} : ∀ (l : List α) {ys : List β}, l.mapM f = some ys →
    ∀ x ∈ l, ∀ y, f x = some y → y ∈ ys
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, ys, h, x, hx, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hb] at hy
      cases hy
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mapM_each l hbs x hx y hy)

omit [DecidableEq T] in
/-- What the places a state gives a row say of its parts. -/
theorem places_parts {row : RowRegion} {idx : String → Option Int} {ty : σ.Ty} {h : Held} {w : Option Owned}
    {ps : List Place} (places : row.places σ idx ty h w = some ps) :
    (∀ x ∈ row.parts σ idx ty w (heldRange h), x.typed = true ∧ x.backed = true) ∧
      ∀ x ∈ row.parts σ idx ty w (heldRange h), x.support = false → ∀ z, physicalObservation h x = some z →
        z ∈ ps := by
  have opened : ((guard ((row.parts σ idx ty w (heldRange h)).all (fun x => x.typed && x.backed) = true) : Option Unit).bind
      fun _ => ((row.parts σ idx ty w (heldRange h)).filter fun x => !x.support).mapM (physicalObservation h)) =
      some ps := by
    rw [← places]
    cases h <;> rfl
  obtain ⟨_, all, map⟩ := Option.bind_eq_some_iff.1 opened
  refine ⟨fun x hx => Bool.and_eq_true_iff.1 (List.all_eq_true.1 (of_guard_some all) x hx), fun x hx plain z hz => ?_⟩
  exact mapM_each _ map x (List.mem_filter.2 ⟨hx, by rw [plain]; rfl⟩) z hz

omit [DecidableEq T] in
/-- An offset a row's region has is the value of a position of the row. -/
theorem region_index {row : RowRegion} {eval : Term → Option Int} {z : Int}
    (h : ObservationStep.index z ∈ row.region eval) : ∃ x ∈ row.positions, eval (.name x) = some z := by
  have one : ∀ s : SStep, ObservationStep.index z = s.observed eval →
      ∃ x ∈ SPath.subscripts [s], eval (.name x) = some z := by
    intro s eq
    cases s with
    | field => cases eq
    | payload => cases eq
    | index x =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      have eq : ObservationStep.index z = ((eval (.name x)).map ObservationStep.index).getD .missing := eq
      cases hx : eval (.name x) with
      | none =>
        rw [hx] at eq
        cases eq
      | some k =>
        rw [hx] at eq
        cases eq
        rfl
  unfold RowRegion.region at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, hs, eq⟩ := List.mem_map.1 h
    obtain ⟨x, hx, at_⟩ := one s eq.symm
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hx
    rw [List.mem_singleton.1 hy] at e
    exact ⟨x, RowRegion.positions_path (List.mem_filterMap.2 ⟨s, hs, e⟩), at_⟩
  · obtain ⟨s, hs, eq⟩ := List.mem_map.1 h
    cases s with
    | step s =>
      obtain ⟨x, hx, at_⟩ := one s eq.symm
      exact ⟨x, RowRegion.positions_tail hs hx, at_⟩
    | measure m => cases eq
    | select sel picks => cases eq

/-! ## What lies under a beginning of the path -/

/-- `OwnEntry.stands_over` of a path that may take a measure of a window. -/
theorem stands_within : ∀ {ts : List (StepR T)} {x z : Sel}, StandsFrom tc val st x ts z → .deref ∉ ts →
    MeasuresOne tc val st x ts → ∀ e ∈ z.places, ∃ c ∈ x.places, c.covers e = true
  | [], _, _, h, _, _, e, he => by
    cases stands_end h
    exact ⟨e, he, ov_covers_refl e⟩
  | r :: ts, x, _, h, nd, one, e, he => by
    obtain ⟨y, hy, next⟩ := stands_step h
    have rest : MeasuresOne tc val st y ts := by
      intro i m hi
      obtain ⟨c, hc⟩ := one (i + 1) m (by rw [List.getElem?_cons_succ]; exact hi)
      rw [List.take_succ_cons, walk_cons, hy] at hc
      exact ⟨c, hc⟩
    obtain ⟨c, hc, cov⟩ := stands_within next (fun hm => nd (List.mem_cons_of_mem _ hm)) rest e he
    have first : ∃ c' ∈ x.places, c'.covers c = true := by
      by_cases hm : ∃ m, r = .measure m
      · obtain ⟨m, rfl⟩ := hm
        obtain ⟨p, hp⟩ := one 0 m rfl
        have eq : x = .one p := Option.some.inj hp
        subst eq
        have hy : some (Sel.one (p.below [m])) = some y := hy
        cases hy
        rw [List.mem_singleton.1 hc]
        exact ⟨p, List.mem_singleton.2 rfl, ov_covers_below _ _⟩
      · exact step_over hy (fun eq => nd (by rw [eq]; exact List.mem_cons_self)) (fun m eq => hm ⟨m, eq⟩) c hc
    obtain ⟨c', hc', cov'⟩ := first
    exact ⟨c', hc', ov_covers_trans cov' cov⟩

omit [DecidableEq T] in
theorem measures_drop {x y : Sel} {ts : List (StepR T)} (h : MeasuresOne tc val st x ts) (k : Nat)
    (walk : walkFrom tc val st (some x) (ts.take k) = some y) : MeasuresOne tc val st y (ts.drop k) := by
  intro i m hi
  rw [List.getElem?_drop] at hi
  obtain ⟨c, hc⟩ := h _ m hi
  refine ⟨c, ?_⟩
  rw [List.take_add] at hc
  unfold walkFrom at hc walk ⊢
  rw [List.foldl_append, walk] at hc
  exact hc

/-- A strict prefix stops before the possible cut. The selected element lies
under a place of the prefix, also when the range is taken of a captured run. -/
theorem strict_prefix {x X : Sel} {ts : List (StepR T)} {k : Nat} (lt : k < ts.length)
    (sel : SelectsNow tc val st x ts X) (nd : .deref ∉ ts) (one : MeasuresOne tc val st x ts)
    {e : Place} (he : e ∈ X.places) :
    ∃ Y, StandsFrom tc val st x (ts.take k) Y ∧ ∃ c ∈ Y.places, c.covers e = true := by
  have cover_front : ∀ {us : List (StepR T)} {Z : Sel}, StandsFrom tc val st x us Z →
      .deref ∉ us → MeasuresOne tc val st x us → ∀ q ∈ Z.places, q.covers e = true →
      ∃ Y, StandsFrom tc val st x (us.take k) Y ∧ ∃ c ∈ Y.places, c.covers e = true := by
    intro us Z full direct measures q hq cov
    obtain ⟨Y, front, back⟩ := stands_take k full
    obtain ⟨c, hc, above⟩ := stands_within back (fun hm => direct (List.mem_of_mem_drop hm))
      (measures_drop measures k front.2) q hq
    exact ⟨Y, front, c, hc, ov_covers_trans above cov⟩
  rcases sel with full | ⟨front, t, l, h, z, rfl, pre, cut⟩
  · exact cover_front full nd one e he (ov_covers_refl e)
  · rw [List.length_append, List.length_singleton] at lt
    rw [List.take_append_of_le_length (show k ≤ front.length by omega)]
    have measures : MeasuresOne tc val st x front := by
      intro i m hi
      have index := (List.getElem?_eq_some_iff.1 hi).1
      obtain ⟨q, hq⟩ := one i m (by rw [List.getElem?_append_left index]; exact hi)
      rw [List.take_append_of_le_length (Nat.le_of_lt index)] at hq
      exact ⟨q, hq⟩
    have direct : .deref ∉ front := fun hm => nd (List.mem_append_left _ hm)
    cases z with
    | one p =>
      exact cover_front pre direct measures p List.mem_cons_self
        (below_under cut (q := p) (fun q hq => by rw [List.mem_singleton.1 hq]; exact ov_covers_refl p) e he)
    | elems b es =>
      simp only [Sel.rangeBelow] at cut
      split at cut
      · cases cut
      · cases cut
        exact cover_front pre direct measures e (List.mem_of_mem_drop (List.mem_of_mem_take he)) (ov_covers_refl e)

/-- The matching row may name either the whole path, including its final
interval, or a prefix whose last window part must itself be widened. -/
theorem selected_entry {x X : Sel} {ts : List (StepR T)} (k : Nat)
    (sel : SelectsNow tc val st x (stepsDuringCall ts) X)
    (vs : VariantsHeld tc val st x (stepsDuringCall ts))
    (fits : FitsAlong tc val st (Shaped tc) x (stepsDuringCall ts)) (nd : .deref ∉ ts)
    (one : MeasuresOne tc val st x (stepsDuringCall ts)) {e : Place} (he : e ∈ X.places) :
    ∃ Z, SelectsNow tc val st x (stepsDuringCall (ts.take k)) Z ∧
      VariantsHeld tc val st x (stepsDuringCall (ts.take k)) ∧
      FitsAlong tc val st (Shaped tc) x (stepsDuringCall (ts.take k)) ∧
      ∃ c ∈ Z.places, c.covers e = true := by
  by_cases long : ts.length ≤ k
  · rw [List.take_of_length_le long]
    exact ⟨X, sel, vs, fits, e, he, ov_covers_refl e⟩
  have lt : k < (stepsDuringCall ts).length := by rw [duringCall_length]; omega
  have direct : .deref ∉ stepsDuringCall ts := CallProof.reached_deref (Or.inr rfl) nd
  obtain ⟨Y, front, c, hc, cov⟩ := strict_prefix lt sel direct one he
  have vs := variants_take k vs
  have fits := fits_take k fits
  rcases ViewsProof.stepsDuringCall_take ts k with eq | eq
  · rw [eq] at front vs fits
    obtain ⟨Z, full, sub⟩ := stands_reached front
    exact ⟨Z, .inl full, variants_reached vs, fits_reached fits, c, sub c hc, cov⟩
  · rw [eq] at front vs fits
    exact ⟨Y, .inl front, vs, fits, c, hc, cov⟩

/-! ## The entry -/

/-- A counted path selects a place under the resolved row, including
when the entry names a measure. The caller and the callee may obtain
the positions from different valuations. -/
theorem counted_places {row : RowRegion} {d : FormalReads} {eval : Term → Option Int}
    {ty : σ.Ty} {t : T} {ts : List (StepR T)} {h : Held} {x Z : Sel} {c' z : Place} {ps : List Place}
    (counted : CountedRow σ tc d eval val ty t row ts)
    (nat : ∀ x ∈ row.positions, ∃ k : Nat, eval (.name x) = some (k : Int))
    (hmode : heldRange h = d.mode.isSome) (sel : h.sel? = some x)
    (stands' : SelectsNow tc val st x (stepsDuringCall ts) Z)
    (vs' : VariantsHeld tc val st x (stepsDuringCall ts))
    (fits' : FitsAlong tc val st (Shaped tc) x (stepsDuringCall ts))
    (hc' : c' ∈ Z.places) (hc : c'.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true)
    (places : row.reached.places σ (fun x => eval (.name x)) ty h (captureContents st h) = some ps) :
    ∃ q ∈ ps, q.covers z = true := by
  obtain ⟨goes, whole, measured⟩ := counted
  have goes' : Goes σ tc d (fun x => eval (.name x)) val ty t
      (row.reached.region eval) (stepsDuringCall ts) := by
    rw [RowRegion.region_reached]
    exact goes_during goes
  obtain ⟨good, each⟩ := places_parts places
  cases hm : row.measured with
  | false =>
    have whole' : Whole val (row.reached.region eval)
        (stepsDuringCall ts) := by
      rw [RowRegion.region_reached]
      exact whole_reached (whole hm)
    obtain ⟨ps', places', under⟩ := row_covers goes' whole' hmode sel fits' stands' vs' hc' hc
      above fun y hy => (good y hy).1
    rw [places] at places'
    cases places'
    exact under
  | true =>
    have ends : ∃ m, StepR.measure m ∈ stepsDuringCall ts := by
      obtain ⟨m, hm⟩ := measured hm
      exact ⟨m, measure_duringCall hm⟩
    have nat' : ∀ z, ObservationStep.index z ∈ row.reached.region eval →
        ∃ k : Nat, z = (k : Int) := by
      intro z hz
      rw [RowRegion.region_reached] at hz
      obtain ⟨s, hs, eq⟩ := List.mem_map.1 hz
      rw [reachedStep_index eq] at hs
      obtain ⟨x, hx, at_⟩ := region_index hs
      obtain ⟨k, hk⟩ := nat x hx
      rw [hk] at at_
      exact ⟨k, (Option.some.inj at_).symm⟩
    obtain ⟨y, hy, plain, at_⟩ : ∃ y ∈ row.reached.parts σ (fun x => eval (.name x)) ty
        (captureContents st h) (heldRange h), y.support = false ∧ physicalObservation h y = some c' := by
      cases h with
      | owned => cases sel
      | ref b ks =>
        cases sel
        have goes' : Seen σ tc (Shaped tc) (fun x => eval (.name x)) val ty
            (row.reached.region eval) (stepsDuringCall ts) := by
          unfold Goes at goes'
          cases hm : d.mode with
          | none =>
            rw [hm] at goes'
            exact goes'.1
          | some m =>
            rw [hm] at hmode
            exact absurd (show false = true from hmode) Bool.false_ne_true
        obtain ⟨y, hy, clear, r, path, eq⟩ := seen_length goes' ends nat' (base := []) fits' stands' vs' hc'
          hc above fun y hy => (good y hy).2
        refine ⟨y, hy, clear, ?_⟩
        rw [← eq]
        show some (⟨b.root, b.path ++ y.path⟩ : Place) = some (b.below r)
        rw [path]
        rfl
      | range b es ks =>
        cases sel
        have goes' : RunSeen σ tc (Shaped tc) (fun x => eval (.name x)) val ty
            (row.reached.region eval) (stepsDuringCall ts) := by
          unfold Goes at goes'
          cases hm : d.mode with
          | none =>
            rw [hm] at hmode
            exact absurd (show true = false from hmode).symm Bool.false_ne_true
          | some m =>
            rw [hm] at goes'
            exact goes'.1
        exact run_length goes' ends nat' fits' stands' vs' hc' hc above
          fun y hy => (good y hy).2
    exact ⟨c', each y hy plain c' at_, hc⟩

/-- A position renaming also preserves a terminal range clipped at the current length. -/
theorem projected_now {ts us : List (StepR T)} {x y : Sel}
    (sh : SameShapes ts us) (vs : SamePositions val val ts us) (nd : .deref ∉ ts)
    (h : SelectsNow tc val st x ts y) : SelectsNow tc val st x us y := by
  rcases h with stood | ⟨front, t, lo, hi, z, rfl, stood, below⟩
  · exact .inl (projected_stands sh vs nd stood)
  unfold SameShapes at sh
  unfold SamePositions at vs
  rcases List.eq_nil_or_concat us with rfl | ⟨pre, b, rfl⟩
  · simp at sh
  rw [List.concat_eq_append] at sh vs ⊢
  rw [List.map_append, List.map_append] at sh vs
  obtain ⟨shape, last⟩ := List.append_inj' sh rfl
  obtain ⟨vals, ends⟩ := List.append_inj' vs rfl
  have last : StepR.shape (.range t lo hi) = b.shape := (List.cons.inj last).1
  cases b <;> simp only [StepR.shape, reduceCtorEq, StepR.range.injEq, and_true] at last
  cases last
  simp only [List.map_cons, List.map_nil, StepR.syms, List.cons.injEq, and_true] at ends
  refine .inr ⟨pre, _, _, _, z, rfl, projected_stands shape vals
    (fun h => nd (List.mem_append_left _ h)) stood, ?_⟩
  rw [← ends.1, ← ends.2]
  exact below

variable [TypeSys T] [ContractReads K]

/-- A write under a path a call reaches is attributed to the function's row, where the
path begins with a compared written entry and the state finds the places of that entry
as the call reaches it. -/
theorem call_attributed {self : Boundary T K} {o : OverlapAt T} {S : State σ} {a : ArrivalAt σ} {root ver : String}
    {d : FormalReads} {ty : σ.Ty} {t : T} {h : Held} (listed : ParameterListed σ tc self o d ty t)
    (read : CoversRead self o (positionTerms σ d) (frozenIndex S a.entry (a.inputs d) d) val)
    (nat : ∀ row ∈ d.rows, ∀ x ∈ row.positions, ∃ k : Nat,
      frozenIndex S a.entry (a.inputs d) d (.name x) = some (k : Int))
    {c : CodePath} {ts : List (StepR T)} {k : Nat} (entry : (true, c) ∈ comparedCovers self)
    {us : List (StepR T)} (res : o.resolve c = some (.path ⟨.refParam d.parameter, us⟩))
    (sh : SameShapes (ts.take k) us) (vals : SamePositions val val (ts.take k) us) (hd : S.formal? root = some d)
    (capture : a.capture d = some h) (rootVer : S.rootVer root = some ver) (hty : S.tyOf ver = some ty)
    (hmode : heldRange h = d.mode.isSome) {x X : Sel} (sel : h.sel? = some x)
    (stands : SelectsNow tc val a.store x (stepsDuringCall ts) X)
    (vs : VariantsHeld tc val a.store x (stepsDuringCall ts))
    (fits : FitsAlong tc val a.store (Shaped tc) x (stepsDuringCall ts)) (nd : .deref ∉ ts)
    (one : MeasuresOne tc val a.store x (stepsDuringCall ts)) {e z : Place} (he : e ∈ X.places)
    (hc : e.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt a.store c).isSome = true)
    (found : ∀ row ∈ d.writes, CallEntryMatches σ tc (comparedCovers self) o.resolve d
        (frozenIndex S a.entry (a.inputs d) d) val ty t row us →
      (row.reached.places σ (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) ty h
        (captureContents a.store h)).isSome = true) :
    attributedWrite S a root z = true := by
  obtain ⟨row, mem, goes, whole, measured⟩ := listed.counted _ val read c _ entry res
  obtain ⟨ps, places⟩ := Option.isSome_iff_exists.1 (found row mem ⟨⟨c, entry, res⟩, goes, whole, measured⟩)
  obtain ⟨Z, stands', vs', fits', c', hc', cov⟩ := selected_entry k stands vs fits nd one he
  have widened : SameShapes (stepsDuringCall (ts.take k)) (stepsDuringCall us) := by
    unfold SameShapes at sh ⊢
    rw [CallProof.steps_shape, CallProof.steps_shape, sh]
  have positions := CallProof.positions_during vals
  have direct : .deref ∉ stepsDuringCall (ts.take k) :=
    CallProof.reached_deref (ts := ts.take k) (Or.inr rfl) (fun h => nd (List.mem_of_mem_take h))
  have named := projected_now widened positions direct stands'
  obtain ⟨tags, shaped⟩ := projected_fits widened positions vs' fits'
  have under := counted_places (row := row) (d := d) (eval := frozenIndex S a.entry (a.inputs d) d)
    (t := t) (ts := us) ⟨goes, whole, measured⟩ (nat row (List.mem_append_right _ mem))
    hmode sel named tags shaped hc' (ov_covers_trans cov hc) above places
  unfold attributedWrite
  simp only [hd, capture, rootVer, Option.bind_some, hty]
  refine List.any_eq_true.2 ⟨row, mem, ?_⟩
  rw [Bool.false_and, Bool.not_false, Bool.true_and, ite_eq_right Bool.false_ne_true, places]
  exact List.any_eq_true.2 under

end CallAttributed
end StateProof
end Kernel
