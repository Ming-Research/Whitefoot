module

public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.FirstReads
public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.SiteEdges
public import Whitefoot.ConcurrencyProof.PlacesAbove
public import Whitefoot.OwnProofs.CallEntry

/-!
# What a site's members keep of the activation that reached it (part L8, #2024)

A state places each of its roots at a binding of an activation above the
origin the reading activation runs in, as every reference a machine's store
holds does (`placed_local`, from `Lineage.Roots`). A member's first activation
is of an origin below that one, so:

- beginning the members, and ending one, keep the store at every root such a
  state is placed at (`inOrder_same`, `drop_same`);
- an arrival whose entry, places and edges taken are those of an earlier one,
  and whose store is kept so, reads what the earlier one read (`kept_reading`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SitePlaces

open ReadyArrivalsProof StrandLocal StateProof

/-! ## The places of a record -/

variable {P : Type}

/-- The root is no binding, or one of an activation above the origin `o`. -/
def AboveOrigin (o : StrandId) (r : Root) : Prop := ∀ a name, r = .binding a name → a.1 <+: o

/-- What an activation's record gives is above its origin. -/
structure RecordLocal (act : ActId) (r : ArrivalRecord P) : Prop where
  entry : Lineage.Roots r.entry
  opened : ∀ e ∈ r.opened, Lineage.Local act.1 e.2

private theorem own_local (act : ActId) (x : String) : Lineage.Local act.1 (Place.binding act x) := by
  intro a name e
  cases e
  exact List.prefix_refl _

theorem referred_local {t : Store} (ok : Lineage.Roots t) {act : ActId} {x : String} {p : Place}
    (h : referredPlace t act x = some p) : Lineage.Local act.1 p := by
  have held : ∀ v, t.get? (Place.binding act x) = some v → ∀ q ∈ v.places, Lineage.Local act.1 q := by
    intro v hv q hq
    have root : t.root? (.binding act x) = some v := hv
    obtain ⟨a, name, same, near⟩ := ok.lookup root q hq
    cases same
    exact near
  unfold referredPlace at h
  split at h
  · rename_i found
    cases h
    exact held _ found _ (ref_places.mpr (.inl rfl))
  · rename_i found
    cases h
    exact held _ found _ (range_places.mpr (.inr (.inl rfl)))
  · cases h

theorem opened_local {t : Store} (ok : Lineage.Roots t) (act : ActId) :
    ∀ (pairs : List (String × String)) (opened : List (String × Place)), (∀ e ∈ opened, Lineage.Local act.1 e.2) →
      ∀ e ∈ openedAfter t act pairs opened, Lineage.Local act.1 e.2
  | [], _, h => h
  | (r, x) :: rest, opened, h => by
    refine opened_local ok act rest
      ((referredPlace t act x).toList.map (r, ·) ++ opened.filter (·.1 != r)) fun e he => ?_
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact referred_local ok (Option.mem_toList.mp hq)
    · exact h e (List.mem_filter.mp he).1

/-- Every record of a list is local to its activation. -/
def Recorded (w : ArrivalState P) : Prop := ∀ s act r, w.get (s, act) = some r → RecordLocal act r

section Records

variable [BEq P] [PointReading P] {joinOf : JoinMap P} {preds : P → List P}
  {opens : P → List (String × String)}

theorem step_local {w : ArrivalState P} {m : Machine P} (ok : Lineage.Roots m.store) (h : Recorded w)
    (a : StepArrival P) : Recorded (arrivalStep joinOf preds opens w a m) := by
  intro s act r hr
  by_cases same : (s, act) = (a.strand, a.frame.readAct)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [step_get_self] at hr
    cases found : w.get (a.strand, a.frame.readAct) with
    | none =>
      rw [found] at hr
      obtain rfl := Option.some.inj hr
      exact ⟨ok, fun e (h : e ∈ ([] : List (String × Place))) => by cases h⟩
    | some r0 =>
      rw [found] at hr
      obtain rfl := Option.some.inj hr
      have old := h _ _ _ found
      exact ⟨old.entry, opened_local ok _ _ _ old.opened⟩
  · rw [step_get_other w a m same] at hr
    exact h s act r hr

theorem into_local {m : Machine P} (ok : Lineage.Roots m.store) :
    ∀ (as : List (StepArrival P)) (w : ArrivalState P), Recorded w → Recorded (arrivalsInto joinOf preds opens w as m)
  | [], _, h => h
  | a :: as, w, h => into_local ok as (arrivalStep joinOf preds opens w a m) (step_local ok h a)

theorem records_local : ∀ (prior : List (Machine P)) (m : Machine P), (∀ n ∈ m :: prior, Lineage.Roots n.store) →
    ∀ w, recordsAt joinOf preds opens (m :: prior) = some w → Recorded w
  | [], m, ok, w, h => by
    rw [recordsAt_one] at h
    cases h
    exact into_local (ok m List.mem_cons_self) _ _ fun _ _ _ h => by simp [ArrivalState.get] at h
  | m0 :: before, m, ok, w, h => by
    obtain ⟨u, hu⟩ := recordsAt_some (joinOf := joinOf) (preds := preds) (opens := opens) before m0
    rw [recordsAt_cons hu] at h
    cases h
    exact into_local (ok m List.mem_cons_self) _ _
      (records_local before m0 (fun n hn => ok n (List.mem_cons_of_mem _ hn)) u hu)

end Records

theorem places_local {entry : Store} (ok : Lineage.Roots entry) {opened : List (String × Place)} {act : ActId}
    (h : ∀ e ∈ opened, Lineage.Local act.1 e.2) {referent : String → Option String} {r : String} {p : Place}
    (at_ : placesAt entry opened act referent r = some p) : Lineage.Local act.1 p := by
  unfold placesAt at at_
  split at at_
  · split at at_
    · next constant =>
      cases at_
      rw [rootPlace_of _ constant]
      exact fun _ _ root => by cases root
    · split at at_
      · rename_i found
        cases at_
        exact h _ (Formed.mem_of_lookup _ _ _ found)
      · split at at_
        · cases at_
          exact own_local _ _
        · exact referred_local ok at_
  · cases at_
    exact own_local _ _

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- Every machine of an execution holds references only to bindings above the
one that holds them. -/
theorem stores_local {ms : List (Machine SourcePt)}
    (rows : ∀ n ∈ ms, RowsStayLocalIn (R.started src start received) env n) (ex : Execution (R.started src start received) env ms) : ∀ n ∈ ms, Lineage.Roots n.store := by
  intro n hn
  obtain ⟨later, earlier, eq⟩ := List.append_of_mem hn
  have reach := newest_reached (execution_suffix ms n earlier ex ⟨later, eq.symm⟩)
  exact (PlacesAbove.along (rows n hn) reach (.refl _)).1.1.roots

/-- Each root an arrival places is at a binding above the origin of the
activation it is read in. -/
theorem placed_local {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ok : ∀ n ∈ m :: prior, Lineage.Roots n.store) (s : StrandId) (f : Frame SourcePt) {r : String} {p : Place}
    (at_ : (R.reading src m prior s f).place r = some p) : AboveOrigin f.readAct.1 p.root := by
  obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
    (opens := (R.symbolic src).opens) prior m
  have hw' : R.recordsOf src (m :: prior) = some w := hw
  have all : Recorded w := records_local prior m ok w hw
  unfold Reader.reading arrivalRead recordKey at at_
  dsimp only at at_
  rw [hw', Option.bind_some] at at_
  cases found : w.get (s, f.readAct) with
  | none =>
    simp only [found, Option.map_none, Option.getD_none] at at_
    exact places_local (ok m List.mem_cons_self) (fun _ h => by cases h) at_
  | some rec_ =>
    simp only [found, Option.map_some, Option.getD_some] at at_
    exact places_local (all _ _ _ found).entry (all _ _ _ found).opened at_

/-! ## The store -/

theorem bindArgs_acts (s : Store) (a : ActId) (args : List (String × Held)) :
    (bindArgs s a args).acts = a :: s.acts := by
  suffices ∀ (l : List (String × Held)) (u : Store),
      (l.foldl (fun t d => t.setRoot (.binding a d.1) (some d.2)) u).acts = u.acts from
    this args (s.beginActivation a)
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons d ds ih => exact fun u => ih (u.setRoot (.binding a d.1) (some d.2))

theorem bind_same {Z : Root → Prop} (s : Store) (a : ActId) (args : List (String × Held))
    (out : ∀ x, ¬ Z (.binding a x)) : SameOn Z s (bindArgs s a args) where
  root r hr := bindArgs_other s a args r fun x e => out x (e ▸ hr)
  act b n hb := by
    rw [bindArgs_acts]
    refine ⟨fun h => ?_, List.mem_cons_of_mem _⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact absurd hb (out n)
    · exact h

/-- Whether an entry of the store stays where activation `a` ends. -/
def stays (a : ActId) : Root × Held → Bool
  | (.binding b _, _) => b != a
  | _ => true

theorem drop_same {Z : Root → Prop} (s : Store) (a : ActId) (out : ∀ x, ¬ Z (.binding a x)) :
    SameOn Z s (s.dropActivation a) where
  root r hr := by
    have keep : ∀ l : List (Root × Held), (l.filter (stays a)).find? (·.1 == r) = l.find? (·.1 == r) := by
      intro l
      induction l with
      | nil => rfl
      | cons d l ih =>
        obtain ⟨q, v⟩ := d
        rw [List.filter_cons]
        by_cases here : q = r
        · subst here
          have kept : stays a (q, v) = true := by
            cases q with
            | binding b x =>
              refine bne_iff_ne.mpr fun e => ?_
              subst e
              exact out x hr
            | _ => rfl
          rw [ite_eq_left kept]
          simp
        · have skip : ∀ t : List (Root × Held), ((q, v) :: t).find? (·.1 == r) = t.find? (·.1 == r) :=
            fun t => by simp [here]
          rw [skip l]
          split
          · rw [skip]
            exact ih
          · exact ih
    have roots : (s.dropActivation a).roots = s.roots.filter (stays a) :=
      List.filter_congr fun ⟨q, _⟩ _ => by cases q <;> rfl
    unfold Store.root?
    rw [roots, keep]
  act b n hb := by
    refine ⟨fun h => (List.mem_filter.mp h).1, fun h => List.mem_filter.mpr ⟨h, bne_iff_ne.mpr fun e => ?_⟩⟩
    subst e
    exact out n hb

/-- An activation of an origin below `o` is not above it. -/
theorem below_out (o : StrandId) (k n : Nat) (x : String) : ¬ AboveOrigin o (.binding (o ++ [k], n) x) := by
  intro h
  have := (h _ _ rfl).length_le
  simp only [List.length_append, List.length_singleton] at this
  omega

/-- Beginning a site's members in order keeps the store at the bindings above
the origin that reached the site. -/
theorem inOrder_same (o : StrandId) (site : Nat) : ∀ (es : List (P × List (String × Held))) (m : Machine P) (i : Nat),
    SameOn (AboveOrigin o) m.store (inOrderMembers m o site i es).1.store
  | [], _, _ => SameOn.refl _
  | (_, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    exact (bind_same m.store (o ++ [(m.counts o).started], 0) args fun x => below_out o _ _ x).trans
      (inOrder_same o site rest (inOrderNext m o site i args) (i + 1))

/-! ## An arrival that reads what an earlier one read -/

section Reading

variable {σ : StateSetting} {C Q : Type} [BEq Q] [SymCode C Q σ] {c : C} {derives : State σ → Obligation → Bool}
  {q : Q}

/-- What an arrival at a point keeps of an earlier one there, where the store
is kept at the roots the state is placed at. -/
theorem kept_reading {Z : Root → Prop} {a a' : ArrivalAt σ} {inputs : SValuation → Prop}
    (formed : ∀ state, stateAt c derives q = some state → state.WellFormed = true) (entry : a'.entry = a.entry)
    (place : a'.place = a.place) (took : a'.took = a.took) (kept : SameOn Z a.store a'.store)
    (constants : ConstantsKept σ.toRelSetting a.store a'.store)
    (placed : ∀ state, stateAt c derives q = some state → ∀ r ∈ state.roots, ∀ p, a.place r.1 = some p → Z p.root) :
    Settles c derives q inputs a a' ∧ a'.took = a.took ∧
      (VersionsFollowStore c derives q a inputs → VersionsFollowStore c derives q a' inputs) := by
  refine ⟨⟨entry, place, fun state at_ v _ cover => ?_⟩, took, fun follow state at_ v admitted cover => ?_⟩
  · exact Others.untouched_of_kept (Z := Z) kept constants cover (placed state at_)
  · have cover' := Others.covers_back (Z := Z) (formed state at_) entry place took kept constants cover (placed state at_)
    rw [Others.versionsFollow_same (Z := Z) entry place kept cover' (placed state at_)]
    exact follow state at_ v admitted cover'

end Reading

/-! ## Slots before a statement returns -/

/-- At these phases only the first read or move can ask for a slot,
and that slot holds the whole result of the preceding call. -/
private theorem slots_kept {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {c : SrcCode σ} {row : Row SourcePt}
    {pt : SourcePt} {act : ActId} (early : pt.phase < 4 ∨ 5 ≤ pt.phase ∧ pt.phase ≤ 7 ∨ pt.phase = 11 ∨ pt.phase = 16) :
    hiddenSlots prm sp source c row pt act =
      (match row with
      | .read p _ => if p = Place.binding act (hiddenName "result" pt.pos) then
          [(hiddenName "result" pt.pos, s!"{pt.pos}.0 result", (none : Option (Nat × Nat)))] else []
      | .consume p _ _ => if p = Place.binding act (hiddenName "result" pt.pos) then
          [(hiddenName "result" pt.pos, s!"{pt.pos}.0 result", (none : Option (Nat × Nat)))] else []
      | _ => []) := by
  unfold hiddenSlots
  dsimp only
  have kept : ¬ [4, 9, 12, 13, 14].contains pt.phase = true := by
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [ite_eq_right kept, List.append_nil]
  have drop : ∀ xs ys : List (String × String × Option (Nat × Nat)), ys = [] → xs ++ ys = xs := by
    intro xs ys eq
    rw [eq, List.append_nil]
  apply drop
  split
  · split
    · have made : (pt.phase - 20) / 2 = 0 := by omega
      rw [ite_eq_right (show ¬ pt.phase = 17 by omega), made]
      rfl
    · rfl
  · rfl

/-- At these phases only the first read or move can ask for a slot,
and that slot holds the whole result of the preceding call. -/
theorem early_slots {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {c : SrcCode σ} {row : Row SourcePt}
    {pt : SourcePt} {act : ActId} (early : pt.phase < 4 ∨ 5 ≤ pt.phase ∧ pt.phase ≤ 7) :
    hiddenSlots prm sp source c row pt act =
      (match row with
      | .read p _ => if p = Place.binding act (hiddenName "result" pt.pos) then
          [(hiddenName "result" pt.pos, s!"{pt.pos}.0 result", (none : Option (Nat × Nat)))] else []
      | .consume p _ _ => if p = Place.binding act (hiddenName "result" pt.pos) then
          [(hiddenName "result" pt.pos, s!"{pt.pos}.0 result", (none : Option (Nat × Nat)))] else []
      | _ => []) :=
  slots_kept (by omega)

open FirstReads in
/-- A row at a phase no value of the statement is kept to, but for a call's
result, lists no slot of an earlier row where it does not begin by taking
that result. -/
theorem no_slots_kept {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {c : SrcCode σ} {row : Row SourcePt}
    {pt : SourcePt} {act : ActId} (early : pt.phase < 4 ∨ pt.phase = 5 ∨ pt.phase = 7 ∨ pt.phase = 11 ∨ pt.phase = 16)
    (begins : Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) row) :
    hiddenSlots prm sp source c row pt act = [] := by
  rw [slots_kept (by omega)]
  cases row <;> first | rfl | exact ite_eq_right fun e => begins (congrArg Place.root e)

open FirstReads in
/-- A row at a phase no value of the statement is kept to, but for a call's
result, lists no slot of an earlier row where it does not begin by taking
that result. -/
theorem no_slots_early {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {c : SrcCode σ} {row : Row SourcePt}
    {pt : SourcePt} {act : ActId} (early : pt.phase < 4 ∨ 5 ≤ pt.phase ∧ pt.phase ≤ 7)
    (begins : Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) row) :
    hiddenSlots prm sp source c row pt act = [] := by
  rw [early_slots early]
  cases row <;> first | rfl | exact ite_eq_right fun e => begins (congrArg Place.root e)

theorem no_slots {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {c : SrcCode σ} {row : Row SourcePt}
    {pt : SourcePt} {act : ActId} (early : pt.phase < 4 ∨ pt.phase = 5 ∨ pt.phase = 7)
    (begins : FirstReads.Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) row) :
    hiddenSlots prm sp source c row pt act = [] :=
  no_slots_early (by omega) begins

end SitePlaces
end DescribeProof
end Kernel
