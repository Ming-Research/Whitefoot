module

public import Whitefoot.CallProof.PresentLocations
public import Whitefoot.CallProof.RowWalks
public import Whitefoot.CallProof.Widened
public import Whitefoot.StateProof.OwnEntry
public import Whitefoot.StateProof.Reached

/-!
# A call's write is attributed to an entry of the caller's row

A path a call writes begins with an entry of the caller's row [EFF-2]. The caller's
state reads that entry as the call reaches it (`RowRegion.reached`): a window's last
element, or the slot after it, stands for every slot the call's removals or appends
reach. A call may also write the length of a window, where the entry is that length.
The entry can stop before the write's path does (`selected_entry`), its last step can be
widened (`held_last`), and it can name a measure (`RowPlaces.row_reaches`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace CallAttributed

open Writes PlacesAgree RegionReads PlacesSeen MidRow TypedPath RowPlaces OwnEntry

variable {σ : StateSetting} {T K : Type} {tc : TypeCells T} {val : Valuation} {st : Store}

/-! ## An entry read as a call reaches it -/

theorem fits_reached {Fit : T → Owned → Prop} : ∀ {ts : List (StepR T)} {x : Sel}, FitsAlong tc val st Fit x ts →
    FitsAlong tc val st Fit x (stepsDuringCall ts)
  | [], _, _ => trivial
  | [s], x, h => by
    refine ⟨fun q b a hq hb ha => ?_, fun _ _ _ => trivial⟩
    have hb : s.duringCall.baseTy? = some b := hb
    refine h.1 q b a hq ?_ ha
    cases s <;> exact hb
  | s :: t :: ts, x, h => ⟨h.1, fun v y hy => fits_reached (h.2 v y (by
      have hy : StepNow tc val st (!(stepsDuringCall (t :: ts)).isEmpty) x s y := hy
      cases ts <;> exact hy))⟩

theorem duringCall_length : ∀ ts : List (StepR T), (stepsDuringCall ts).length = ts.length
  | [] => rfl
  | [_] => rfl
  | _ :: t :: ts => congrArg (· + 1) (duringCall_length (t :: ts))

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

theorem reachedStep_measure {s : ObservationStep} {m : String} (h : reachedStep s = .measure m) : s = .measure m := by
  unfold reachedStep at h
  split at h
  · cases h
  · exact h

theorem reachedStep_group {s : ObservationStep} {sel : SRowSelection} {picks : List (RunPick (Option Int))}
    (h : reachedStep s = .group sel picks) : ∃ sel', s = .group sel' picks := by
  unfold reachedStep at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · exact ⟨_, h⟩

theorem step_offsets (s : ObservationStep) : observedOffsets (reachedStep s) = observedOffsets s := by
  cases s with
  | group sel picks => cases sel <;> rfl
  | _ => rfl

theorem offsets_reached (o : ObservationPath) : (o.map reachedStep).flatMap observedOffsets = o.flatMap observedOffsets :=
  offsets_map step_offsets o

theorem whole_reached {o : ObservationPath} {ts : List (StepR T)} (h : Whole o ts) :
    Whole (o.map reachedStep) (stepsDuringCall ts) := by
  obtain ⟨len, none_, clear, nat, runs⟩ := h
  refine ⟨by rw [offsets_reached, duringCall_length, len], fun m hm => none_ m (duringCall_measure hm), fun m hm => ?_,
    fun z hz => nat z (by rw [offsets_reached] at hz; exact hz), fun sel picks hg => ?_⟩
  · obtain ⟨r, hr, eq⟩ := List.mem_map.1 hm
    rw [reachedStep_measure eq] at hr
    exact clear m hr
  · obtain ⟨r, hr, eq⟩ := List.mem_map.1 hg
    obtain ⟨sel', rfl⟩ := reachedStep_group eq
    exact runs sel' picks hr

/-! ## The places a state gives an entry -/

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

/-- An offset a row's region has is the value of a position of the row. -/
theorem region_offset {row : RowRegion} {eval : Term → Option Int} {z : Int}
    (h : some z ∈ (row.region eval).flatMap observedOffsets) : ∃ x ∈ row.positions, eval (.name x) = some z := by
  have one : ∀ s : SStep, some z ∈ observedOffsets (s.observed eval) →
      ∃ x ∈ SPath.subscripts [s], eval (.name x) = some z := by
    intro s h
    cases s with
    | field => cases List.mem_singleton.1 (show some z ∈ [(none : Option Int)] from h)
    | payload => cases List.mem_singleton.1 (show some z ∈ [(none : Option Int)] from h)
    | index x =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      have h : some z ∈ observedOffsets (((eval (.name x)).map ObservationStep.index).getD .missing) := h
      cases hx : eval (.name x) with
      | none =>
        rw [hx] at h
        cases List.mem_singleton.1 (show some z ∈ [(none : Option Int)] from h)
      | some k =>
        rw [hx] at h
        exact (List.mem_singleton.1 (show some z ∈ [some k] from h)).symm
  obtain ⟨step, hs, hz⟩ := List.mem_flatMap.1 h
  unfold RowRegion.region at hs
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨s, inPath, rfl⟩ := List.mem_map.1 hs
    obtain ⟨x, hx, at_⟩ := one s hz
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hx
    rw [List.mem_singleton.1 hy] at e
    exact ⟨x, RowRegion.positions_path (List.mem_filterMap.2 ⟨s, inPath, e⟩), at_⟩
  · obtain ⟨s, inTail, rfl⟩ := List.mem_map.1 hs
    cases s with
    | step s =>
      obtain ⟨x, hx, at_⟩ := one s hz
      exact ⟨x, RowRegion.positions_tail inTail hx, at_⟩
    | measure m => cases List.mem_singleton.1 (show some z ∈ [(none : Option Int)] from hz)
    | select sel picks =>
      rcases List.mem_cons.1 (show some z ∈ (none : Option Int) ::
        (picks.map (RunPick.map fun n => eval (.name n))).map _ from hz) with hz | hz
      · cases hz
      · obtain ⟨q, hq, eq⟩ := List.mem_map.1 hz
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
        cases p with
        | «at» n =>
          exact ⟨n, RowRegion.positions_tail inTail (List.mem_append_right _
            (List.mem_flatMap.2 ⟨_, hp, List.mem_singleton.2 rfl⟩)), eq⟩
        | within => cases eq
        | count => cases eq

/-! ## What lies under a beginning of the path -/

theorem measures_drop {x y : Sel} {ts : List (StepR T)} (h : MeasuresOne tc val st x ts) (k : Nat)
    (walk : WalkNow tc val st true x (ts.take k) y) : MeasuresOne tc val st y (ts.drop k) := by
  intro i m hi z hz
  rw [List.getElem?_drop] at hi
  refine h _ m hi z ?_
  rw [List.take_add]
  exact CallProof.walk_join walk hz

/-- The matching row may name either the whole path, or a beginning of it whose last window
part must itself be widened. -/
theorem selected_entry [DecidableEq T] {x X : Sel} {ts : List (StepR T)} (k : Nat)
    (walk : HeldWalk tc val st false x (stepsDuringCall ts) X)
    (fits : FitsAlong tc val st (Shaped tc) x (stepsDuringCall ts)) (nd : .deref ∉ ts)
    (one : MeasuresOne tc val st x (stepsDuringCall ts)) {e : Place} (he : e ∈ X.places) :
    ∃ Z, SelectsAt tc val st true false x (stepsDuringCall (ts.take k)) Z ∧
      FitsAlong tc val st (Shaped tc) x (stepsDuringCall (ts.take k)) ∧ ∃ c ∈ Z.places, c.covers e = true := by
  by_cases long : ts.length ≤ k
  · rw [List.take_of_length_le long]
    exact ⟨X, selectsAt_call walk, fits, e, he, ov_covers_refl e⟩
  have direct : .deref ∉ stepsDuringCall ts := CallProof.reached_deref (Or.inr rfl) nd
  have flag : (false || !((stepsDuringCall ts).drop k).isEmpty) = true := by
    cases d : (stepsDuringCall ts).drop k with
    | nil =>
      have len := List.drop_eq_nil_iff.1 d
      rw [duringCall_length] at len
      exact absurd len long
    | cons => rfl
  have whole : SelectsAt tc val st true false x ((stepsDuringCall ts).take k ++ (stepsDuringCall ts).drop k) X := by
    rw [List.take_append_drop]
    exact selectsAt_call walk
  obtain ⟨Y, first, second⟩ := held_split whole
  rw [flag] at first
  obtain ⟨c, hc, cov⟩ := walk_over (held_during second).now (fun hm => direct (List.mem_of_mem_drop hm))
    (measures_drop one k (held_during first).now) e he
  obtain ⟨Z, last, sub⟩ := held_last first
  have last : SelectsAt tc val st true false x (stepsDuringCall ((stepsDuringCall ts).take k)) Z := last
  have same : stepsDuringCall ((stepsDuringCall ts).take k) = stepsDuringCall (ts.take k) := by
    rcases ViewsProof.stepsDuringCall_take ts k with eq | eq
    · rw [eq]
    · rw [eq, CallProof.during_twice]
  have fits := fits_reached (fits_take k fits)
  rw [same] at last fits
  exact ⟨Z, last, fits, c, sub c hc, cov⟩

/-! ## The entry -/

/-- A counted path selects a place under the resolved row, including
when the entry names a measure. The caller and the callee may obtain
the positions from different valuations. -/
theorem counted_places [DecidableEq T] {row : RowRegion} {d : FormalReads} {eval : Term → Option Int}
    {ty : σ.Ty} {t : T} {ts : List (StepR T)} {h : Held} {x Z : Sel} {c' z : Place} {ps : List Place}
    (counted : CountedRow σ tc d eval val ty t row ts)
    (nat : ∀ x ∈ row.positions, ∃ k : Nat, eval (.name x) = some (k : Int))
    (hmode : heldRange h = d.mode.isSome) (sel : h.sel? = some x) (nd : .deref ∉ stepsDuringCall ts)
    (walk : SelectsAt tc val st true false x (stepsDuringCall ts) Z)
    (fits' : FitsAlong tc val st (Shaped tc) x (stepsDuringCall ts))
    (hc' : c' ∈ Z.places) (hc : c'.covers z = true)
    (above : ∀ (c : Place) (l : Path), l ≠ [] → (c.below l).covers z = true → (ownedAt st c).isSome = true)
    (places : row.reached.places σ (fun x => eval (.name x)) ty h (captureContents st h) = some ps) :
    ∃ q ∈ ps, q.covers z = true := by
  obtain ⟨goes, whole, measured⟩ := counted
  have region : row.reached.region eval = (row.region eval).map reachedStep := RowRegion.region_reached eval row
  have goes' : Goes σ tc d (fun x => eval (.name x)) val ty t (row.reached.region eval) (stepsDuringCall ts) := by
    rw [region]
    exact goes_during goes
  obtain ⟨good, each⟩ := places_parts places
  have ends : Ends (row.reached.region eval) (stepsDuringCall ts) := by
    cases hm : row.measured with
    | false =>
      rw [region]
      exact whole_ends (whole_reached (whole hm))
    | true =>
      obtain ⟨m, hm⟩ := measured hm
      exact Or.inr ⟨m, measure_duringCall hm⟩
  have nat' : ∀ z, some z ∈ (row.reached.region eval).flatMap observedOffsets → ∃ k : Nat, z = (k : Int) := by
    intro z hz
    rw [region, offsets_reached] at hz
    obtain ⟨x, hx, at_⟩ := region_offset hz
    obtain ⟨k, hk⟩ := nat x hx
    rw [hk] at at_
    exact ⟨k, (Option.some.inj at_).symm⟩
  obtain ⟨y, hy, plain, at_⟩ := row_reaches goes' nd nat' ends (fun _ => by rw [region]; exact reached_wide _) hmode sel
    fits' walk hc' hc above good
  exact ⟨c', each y hy plain c' at_, hc⟩

variable [DecidableEq T] [TypeSys T] [ContractReads K]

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
    (walk : HeldWalk tc val a.store false x (stepsDuringCall ts) X)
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
  obtain ⟨Z, walk', fits', c', hc', cov⟩ := selected_entry k walk fits nd one he
  have widened : SameShapes (stepsDuringCall (ts.take k)) (stepsDuringCall us) := by
    unfold SameShapes at sh ⊢
    rw [CallProof.steps_shape, CallProof.steps_shape, sh]
  have positions := CallProof.positions_during vals
  have direct : .deref ∉ stepsDuringCall (ts.take k) :=
    CallProof.reached_deref (ts := ts.take k) (Or.inr rfl) (fun h => nd (List.mem_of_mem_take h))
  have under := counted_places (row := row) (d := d) (eval := frozenIndex S a.entry (a.inputs d) d)
    (t := t) (ts := us) ⟨goes, whole, measured⟩ (nat row (List.mem_append_right _ mem))
    hmode sel (CallProof.from_deref (CallProof.from_shapes widened false) direct) (held_alike widened positions walk')
    (fits_alike widened positions fits') hc' (ov_covers_trans cov hc) above places
  unfold attributedWrite
  simp only [hd, capture, rootVer, Option.bind_some, hty]
  refine List.any_eq_true.2 ⟨row, mem, ?_⟩
  rw [Bool.false_and, Bool.not_false, Bool.true_and, ite_eq_right Bool.false_ne_true, places]
  exact List.any_eq_true.2 under

end CallAttributed
end StateProof
end Kernel
