module

public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.StateProof.CallWrites.Stored

/-!
# A call's writes keep the returned arrival covered: `CallWritesCovered` (piece 9a)

The valuation after the call gives each version the row's entries make what
the store holds of the written root after the call (`newInputs`). Under it
each root's version is what `Fold.lean` says it became (`Became`). A root no
place was written through keeps its version's content, and the store keeps
what the state reads of it. A written root's version has the parts of the
store after the call at the written places, and `Places.lean` compares it with
that store at the other parts: they agree at those the version and the store
before the call were alike at, which `CallReturned` gives of each part the
call shows (`shownAlike`).

The order of the row's entries plays no part, since each takes its places from
the state before the call and its parts from one store.

A table row's call then gives each window it is passed what the row gives
there (`callValued`). The store holds what the row gives at the store's
operands, so each window keeps what a written root's version holds
(`storing_step`, by `Stored.lean`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace CallWrites

open Growing Extend Writes CallReads
open Iterations (FormalParts formalParts_of)

variable {σ : StateSetting}

/-! ## The inputs of the new versions -/

/-- The input of each new version of a call's region: what `input` gives its
root. -/
def newInputs (st T : State σ) (input : String → Option Held) : List (String × Option Held) :=
  T.nodes.filterMap fun n =>
    if st.has n.name then none
    else match n.kind with
      | .ver (.region _ _ src _) => some (n.name, input src.root)
      | _ => none

theorem newInputs_mem {st T : State σ} {input : String → Option Held} {x : String} {c : Option Held}
    (h : (x, c) ∈ newInputs st T input) :
    ∃ n ∈ T.nodes, n.name = x ∧ st.has x = false ∧
      ∃ old before src row, n.kind = .ver (.region old before src row) ∧ c = input src.root := by
  obtain ⟨n, hn, h⟩ := List.mem_filterMap.1 h
  cases hh : st.has n.name with
  | true =>
    rw [hh] at h
    simp at h
  | false =>
    rw [hh] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next old before src row hk =>
      cases h
      exact ⟨n, hn, rfl, hh, _, _, _, _, hk, rfl⟩
    · cases h

theorem lookup_some {β : Type} {x : String} {b : β} : ∀ {l : List (String × β)}, (x, b) ∈ l → ∃ c, l.lookup x = some c
  | (y, d) :: l, h => by
    rw [List.lookup_cons]
    cases hb : x == y with
    | true => exact ⟨d, rfl⟩
    | false =>
      rcases List.mem_cons.1 h with he | he
      · cases he
        simp at hb
      · exact lookup_some he

theorem newInputs_fresh {st T : State σ} {input : String → Option Held} :
    ∀ n ∈ st.nodes, (newInputs st T input).lookup n.name = none := by
  intro n hn
  cases hl : (newInputs st T input).lookup n.name with
  | none => rfl
  | some c =>
    obtain ⟨_, _, _, h, _⟩ := newInputs_mem (mem_of_lookup _ hl)
    rw [StateProof.has_of_mem hn] at h
    cases h

theorem newInputs_own {st T : State σ} (hT : WF T) (v : SValuation) {input : String → Option Held} {n : SNode σ}
    (hn : n ∈ T.nodes) (hs : st.has n.name = false) {old before : String} {src : RangeSource} {row : RowRegion}
    (hk : n.kind = .ver (.region old before src row)) :
    (v.supply (newInputs st T input)).own n.name = input src.root := by
  have hm : (n.name, input src.root) ∈ newInputs st T input := by
    refine List.mem_filterMap.2 ⟨n, hn, ?_⟩
    rw [hs, hk]
    rfl
  obtain ⟨c, hc⟩ := lookup_some hm
  obtain ⟨n', hn', hne, _, _, _, src', _, hk', hcc⟩ := newInputs_mem (mem_of_lookup _ hc)
  have h1 := node?_of_mem hT.nodup hn'
  rw [hne, node?_of_mem hT.nodup hn] at h1
  cases h1
  rw [hk] at hk'
  cases hk'
  show ((newInputs st T input).lookup n.name).getD _ = _
  simp only [hc, hcc, Option.getD_some]

/-! ## The written places -/

/-- A place the call's row writes. -/
def WrittenAt (st : State σ) (info : CallInfo σ) (u : SValuation) (s : Store) (z : Place) : Prop :=
  ∃ e ∈ callWrites σ info st.canon, ∃ t ps, chosenTargets st u e = [t] ∧ rowPlaces σ st u s e.1 t e.2 = some ps ∧ z ∈ ps

/-- A path of the root `r` the call's row writes. -/
def PathAt (st : State σ) (info : CallInfo σ) (u : SValuation) (s : Store) (r : String) (x : Path) : Prop :=
  ∃ e ∈ callWrites σ info st.canon, PathsOf st u s e r x

/-- A place the call's row writes through another root than `r`. -/
def OtherAt (st : State σ) (info : CallInfo σ) (u : SValuation) (s : Store) (r : String) (z : Place) : Prop :=
  ∃ e ∈ callWrites σ info st.canon, ∃ t ps, chosenTargets st u e = [t] ∧ rowPlaces σ st u s e.1 t e.2 = some ps ∧
    t.root ≠ r ∧ z ∈ ps

theorem written_split {st : State σ} {info : CallInfo σ} {u : SValuation} {s : Store} (r : String) {z : Place}
    (h : WrittenAt st info u s z) :
    (∃ e ∈ callWrites σ info st.canon, ∃ q, PathsOf st u s e r q ∧ pathOf st u r e.1 z = some q) ∨
      OtherAt st info u s r z := by
  obtain ⟨e, he, t, ps, h1, h2, hz⟩ := h
  by_cases hr : t.root = r
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h3⟩ := rowPlaces_spec h2
    obtain ⟨q, hq, _⟩ := h3 z hz
    rw [hr] at hq
    exact Or.inl ⟨e, he, q, ⟨t, ps, h1, h2, hr, z, hz, hq⟩, hq⟩
  · exact Or.inr ⟨e, he, t, ps, h1, h2, hr, hz⟩

theorem ownPaths_of {st : State σ} {info : CallInfo σ} {u : SValuation} {a a' : ArrivalAt σ} {r : String} {c : Held}
    (K : Captured st u a a' r c) :
    OwnPaths (WrittenAt st info u a.store) (PathAt st info u a.store r) (OtherAt st info u a.store r) c where
  apart := K.apart
  own := by
    rintro q ⟨e, he, t, ps, h1, h2, h3, z, hz, hq⟩
    exact ⟨z, K.path e.1 z q hq, e, he, t, ps, h1, h2, hz⟩
  split := by
    intro z hz
    rcases written_split r hz with ⟨e, he, q, h1, h2⟩ | h
    · exact Or.inl ⟨q, ⟨e, he, h1⟩, K.path e.1 z q h2⟩
    · exact Or.inr h

/-! ## The premises on what the call shows -/

theorem mem_callPlaces {st : State σ} {info : CallInfo σ} {u : SValuation} {s : Store} {r : String} {z : Place} :
    (r, z) ∈ callPlaces σ st info u s ↔ ∃ e ∈ callWrites σ info st.canon, ∃ t ∈ chosenTargets st u e,
      t.root = r ∧ z ∈ (rowPlaces σ st u s e.1 t e.2).getD [] := by
  unfold callPlaces chosenTargets
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := List.mem_flatMap.1 h
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
    obtain ⟨z', hz, h⟩ := List.mem_map.1 h
    cases h
    exact ⟨e, he, t, ht, rfl, hz⟩
  · rintro ⟨e, he, t, ht, rfl, hz⟩
    exact List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨z, hz, rfl⟩⟩⟩

/-- A place the call's row writes of a root is one of the root's paths. -/
theorem places_path {st : State σ} {info : CallInfo σ} {u : SValuation} {s : Store}
    (hone : ∀ e ∈ callWrites σ info st.canon, ∃ t ps, chosenTargets st u e = [t] ∧
      rowPlaces σ st u s e.1 t e.2 = some ps) {r : String} {y : Place} (hy : (r, y) ∈ callPlaces σ st info u s) :
    ∃ e q, PathAt st info u s r q ∧ pathOf st u r e y = some q := by
  obtain ⟨e, he, t, ht, g3, g4⟩ := mem_callPlaces.1 hy
  obtain ⟨t', ps, g1, g2⟩ := hone e he
  rw [g1] at ht
  have htt := List.mem_singleton.1 ht
  subst htt
  rw [g2] at g4
  have hyp : y ∈ ps := g4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, g5⟩ := rowPlaces_spec g2
  obtain ⟨q, hq, _⟩ := g5 y hyp
  rw [g3] at hq
  exact ⟨e.1, q, ⟨e, he, t, ps, g1, g2, g3, y, hyp, hq⟩, hq⟩

/-- What the call shows of a written formal: each part observed after it lies
at or below a written place of the root, or was alike before the call. -/
theorem shown_parts {st : State σ} {info : CallInfo σ} {u : SValuation} {a a' : ArrivalAt σ}
    (h : shownAlike σ st u a a' (callPlaces σ st info u a.store) = true)
    (hone : ∀ e ∈ callWrites σ info st.canon, ∃ t ps, chosenTargets st u e = [t] ∧
      rowPlaces σ st u a.store e.1 t e.2 = some ps)
    {r o : String} (hm : (r, o) ∈ st.roots) {d : FormalReads} (hf : st.formal? r = some d) {c : Held} {ty : σ.Ty}
    (K : Captured st u a a' r c) (hcap : a.capture d = some c) (hty : st.tyOf o = some ty)
    (hw : ∃ x, PathAt st info u a.store r x) {part : ObservedPart}
    (hp : part ∈ observed st d (a.inputs d) a.entry ty (captureContents a'.store c)) {z : Place}
    (hz : placeOf c part.path = some z) :
    (∃ q, PathAt st info u a.store r q ∧ q <+: part.path) ∨
      Alike (contentValue (evalAll σ u st) o) (captureContents a.store c) part := by
  have h1 := List.all_eq_true.1 (show st.roots.all _ = true from h) (r, o) hm
  dsimp only at h1
  rw [hf, Option.all_some] at h1
  have hany : ((callPlaces σ st info u a.store).any fun w => w.1 == r) = true := by
    obtain ⟨x, e, he, t, ps, g1, g2, g3, y, hy, _⟩ := hw
    refine List.any_eq_true.2 ⟨(r, y), mem_callPlaces.2 ⟨e, he, t, ?_, g3, ?_⟩, by simp⟩
    · rw [g1]
      exact List.mem_cons_self
    · rw [g2]
      exact hy
  rw [hany, hcap, hty] at h1
  have h2 := List.all_eq_true.1 (show (observed st d (a.inputs d) a.entry ty (captureContents a'.store c)).all _ = true
    from h1) part hp
  rw [physical_placeOf, hz, Option.all_some, Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · obtain ⟨⟨r', y⟩, hy, h3⟩ := List.any_eq_true.1 h2
    rw [Bool.and_eq_true, beq_iff_eq] at h3
    obtain ⟨h3, h4⟩ := h3
    have h3' : r' = r := h3
    subst h3'
    obtain ⟨e, q, hq, hpath⟩ := places_path hone hy
    exact Or.inl ⟨q, hq, placeOf_order K.apart (K.path e y q hpath) hz h4⟩
  · exact Or.inr (alike_of_partAlike h2)

/-! ## The premises of the return, under the new valuation -/

/-- What `CallReturned` gives of the row's places. -/
structure Returned (st : State σ) (info : CallInfo σ) (u : SValuation) (a a' : ArrivalAt σ) : Prop where
  same : a.sameBut a'
  one : ∀ e ∈ callWrites σ info st.canon, ∃ t ps, chosenTargets st u e = [t] ∧
    rowPlaces σ st u a.store e.1 t e.2 = some ps
  attributed : ∀ e ∈ callWrites σ info st.canon, ∀ t ps, chosenTargets st u e = [t] →
    rowPlaces σ st u a.store e.1 t e.2 = some ps → ∀ z ∈ ps, attributedWrite st a t.root z = true
  changed : Changed (WrittenAt st info u a.store) a.store a'.store
  own : ∀ r, KeptAbove (fun z => (r, z) ∈ callPlaces σ st info u a.store) a.store a'.store
  others : ∀ r z, OtherAt st info u a.store r z → ∃ root, root ≠ r ∧ PlaceApart st a root z true ∧
    PlaceApart st a' root z true
  shown : shownAlike σ st u a a' (callPlaces σ st info u a.store) = true
  kept : lookupsKept st a a' (callPlaces σ st info u a.store) = true
  typed : StoreTyped σ st a'

theorem returned_of {st : State σ} {info : CallInfo σ} {v u : SValuation} {a a' : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (he : evalAll σ u st = evalAll σ v st) (hp : u.place = v.place) (ht : u.took = v.took)
    (h : CallReturned σ st info v a a' params result) : Returned st info u a a' := by
  obtain ⟨hsame, _, hframe, hwrites, hshown, hkept, _, htyped, _⟩ := h
  have hsel : ∀ memo, RefTarget.selected u memo = RefTarget.selected v memo := by
    intro memo
    funext t
    unfold RefTarget.selected SValuation.holds
    rw [ht]
  have hchosen : ∀ e, chosenTargets st u e =
      (st.targetsOf st.nodes.length e.1).filter (RefTarget.selected v (evalAll σ v st)) := by
    intro e
    unfold chosenTargets
    rw [hsel, he]
  have hheld : ∀ root ref, heldWithin σ st u root ref = heldWithin σ st v root ref := by
    intro root ref
    unfold heldWithin
    rw [he, hp]
  have hrows : ∀ ref t row, rowPlaces σ st u a.store ref t row = rowPlaces σ st v a.store ref t row := by
    intro ref t row
    unfold rowPlaces
    simp only [hsel, he, hp, hheld]
  have hone : ∀ e ∈ callWrites σ info st.canon, ∃ t ps, chosenTargets st u e = [t] ∧
      rowPlaces σ st u a.store e.1 t e.2 = some ps ∧ ∀ q ∈ ps, attributedWrite st a t.root q = true ∧
        PlaceApart st a t.root q true ∧ PlaceApart st a' t.root q true ∧
        ancestorsKept (callPlaces σ st info v a.store) a.store a'.store (t.root, q) = true := by
    intro e hm
    obtain ⟨t, ps, h1, h2, h3⟩ := hwrites e hm
    exact ⟨t, ps, (hchosen e).trans h1, (hrows _ _ _).trans h2, h3⟩
  have hpl : callPlaces σ st info u a.store = callPlaces σ st info v a.store := by
    unfold callPlaces
    simp only [hsel, he, hrows]
  have hown : ∀ r, KeptAbove (fun z => (r, z) ∈ callPlaces σ st info u a.store) a.store a'.store := by
    intro r q hq z hz hne hno
    obtain ⟨e, hm, t, ht, hr, hq⟩ := mem_callPlaces.1 hq
    obtain ⟨t', ps, h1, h2, h3⟩ := hone e hm
    rw [h1] at ht
    cases List.mem_singleton.1 ht
    rw [h2] at hq
    have h4 := (h3 q hq).2.2.2
    rw [hr, ← hpl] at h4
    exact ancestors_agg h4 hz hne hno
  refine ⟨hsame, fun e hm => ?_, fun e hm t ps h1 h2 q hq => ?_, ⟨fun z hz => ?_, ?_⟩, hown, ?_, ?_, by rw [hpl]; exact hkept,
    htyped⟩
  · obtain ⟨t, ps, h1, h2, _⟩ := hone e hm
    exact ⟨t, ps, h1, h2⟩
  · obtain ⟨t', ps', h1', h2', h3⟩ := hone e hm
    rw [h1] at h1'
    cases h1'
    rw [h2] at h2'
    cases h2'
    exact (h3 q hq).1
  · refine hframe z fun e hm t htm hst qs hqs q hq hov => ?_
    obtain ⟨t', ps, h1, h2, _⟩ := hone e hm
    have h3 : t ∈ chosenTargets st u e := by
      rw [hchosen]
      exact List.mem_filter.2 ⟨htm, hst⟩
    rw [h1] at h3
    have h4 := List.mem_singleton.1 h3
    subst h4
    rw [hz q ⟨e, hm, t, qs, h1, (hrows _ _ _).trans hqs, hq⟩] at hov
    cases hov
  · rintro q ⟨e, hm, t, ps, h1, h2, hq⟩ z hz hne hno
    refine hown t.root q (mem_callPlaces.2 ⟨e, hm, t, by rw [h1]; exact List.mem_cons_self, rfl, by rw [h2]; exact hq⟩)
      z hz hne fun q' hq' => hno q' ?_
    obtain ⟨e', hm', t', ht', _, hq'⟩ := mem_callPlaces.1 hq'
    obtain ⟨t2, ps', h1', h2', _⟩ := hone e' hm'
    rw [h1'] at ht'
    cases List.mem_singleton.1 ht'
    rw [h2'] at hq'
    exact ⟨e', hm', _, ps', h1', h2', hq'⟩
  · rintro r q ⟨e, hm, t, ps, h1, h2, hne, hq⟩
    obtain ⟨t', ps', h1', h2', h3⟩ := hone e hm
    rw [h1] at h1'
    cases h1'
    rw [h2] at h2'
    cases h2'
    exact ⟨t.root, hne, (h3 q hq).2.1, (h3 q hq).2.2.1⟩
  · rw [hpl]
    unfold shownAlike at hshown ⊢
    rw [he]
    exact hshown

/-- The row's agreement reads a valuation's contents, places and joins. -/
theorem rowAgrees_same {st : State σ} {info : CallInfo σ} {v u : SValuation} {a a' : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} (he : evalAll σ u st = evalAll σ v st) (hp : u.place = v.place)
    (ht : u.took = v.took) : rowAgrees σ st info u a a' params = rowAgrees σ st info v a a' params := by
  have hsel : ∀ memo, RefTarget.selected u memo = RefTarget.selected v memo := by
    intro memo
    funext t
    unfold RefTarget.selected SValuation.holds
    rw [ht]
  have hplace : ∀ memo t, TableTarget.place u memo t = TableTarget.place v memo t := by
    intro memo t
    unfold TableTarget.place
    rw [hsel, hp]
  have hgives : ∀ op, (tableCall st info op).gives σ u (evalAll σ v st) st.tyOf =
      (tableCall st info op).gives σ v (evalAll σ v st) st.tyOf := fun op =>
    tableGives_congr _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by unfold SValuation.holds; rw [ht])
      (fun _ _ => by rw [hp])
  have hheld : ∀ root ref, heldWithin σ st u root ref = heldWithin σ st v root ref := by
    intro root ref
    unfold heldWithin
    rw [he, hp]
  have hplaces : callPlaces σ st info u a.store = callPlaces σ st info v a.store := by
    unfold callPlaces rowPlaces
    simp only [hsel, he, hp, hheld]
  have hpicks : ∀ memo, TableOperand.picksOne u memo = TableOperand.picksOne v memo := by
    intro memo
    funext o
    cases o with
    | value x => rfl
    | ref ts => simp only [TableOperand.picksOne, hsel]
  have hlacks : ∀ op k t, (tableCall st info op).lacks σ u (evalAll σ v st) st.tyOf k t =
      (tableCall st info op).lacks σ v (evalAll σ v st) st.tyOf k t := by
    intro op k t
    unfold TableCall.lacks
    rw [hpicks, hsel, hplace, hgives, hp]
  have hleads : ∀ root p x y z, leadsBelow σ st u a' root p x y z = leadsBelow σ st v a' root p x y z := by
    intro root p x y z
    unfold leadsBelow
    simp only [hsel, he]
  unfold rowAgrees
  simp only [he, hgives, hplace, hplaces, hlacks, hleads]

/-! ## A written root -/

/-- The version of a root some place is written through holds what the store
holds after the call. -/
theorem written_holds (laws : StateLaws σ) {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u : SValuation}
    (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (R : Returned st info u a a') {r o : String}
    (hm : (r, o) ∈ st.roots) {N : Option Held}
    (hcon : (ownedOf (rootContent st a' r) = none ∧ N = rootContent st a' r) ∨
      ∃ w p m, contentIn (evalAll σ u st) o = some (.owned w) ∧ ownedOf (rootContent st a' r) = some p ∧
        N = some (.owned m) ∧ Mixed (PathAt st info u a.store r) w p m ∧
        (∀ q, PathAt st info u a.store r q → Due (PathAt st info u a.store r) w p q) ∧ ∃ x, PathAt st info u a.store r x) :
    HoldsAfter st a a' u r o N := by
  rcases hcon with h | ⟨w, p, m, h1, h2, h3, M, T, hx⟩
  · exact Or.inl h
  refine Or.inr ⟨p, m, h2, h3, ?_⟩
  obtain ⟨p0, hp0, hag⟩ := hc.2.2.2.1 (r, o) hm
  have hp0' : a.place r = some p0 := hp0
  have hu : u.place r = some p0 := by
    rw [hc.2.1]
    exact hp0'
  have hp0'' : a'.place r = some p0 := by
    rw [R.same.2.1]
    exact hp0'
  unfold RootAgreement at hag
  cases hf : st.formal? r with
  | none =>
    rw [hf] at hag
    dsimp only at hag ⊢
    have K : Captured st u a a' r (.ref p0) := captured_ordinary hf hu hp0''
    have hafter := K.after
    rw [h2] at hafter
    have hpm : p.at? [] = m.at? [] := by
      refine value_after (ownPaths_of K) R.changed hafter.symm M T (x := []) (z := ⟨p0.root, p0.path ++ []⟩) rfl ?_
        fun q hq => ?_
      · show w.at? [] = (ownedAt a.store p0).bind fun v => v.at? []
        rw [ownedAt_eq, hag.1, h1]
        rfl
      · obtain ⟨root, hne, h, _⟩ := R.others r q hq
        rw [List.append_nil]
        exact placeApart_ordinary h hm hne hf hp0'
    rw [Writes.at_nil, Writes.at_nil] at hpm
    exact (Option.some.inj hpm).symm
  | some d =>
    rw [hf] at hag
    dsimp only at hag ⊢
    obtain ⟨c, ty, F⟩ := formalParts_of laws hag
    obtain ⟨hcap, hidx⟩ := formal_frame hc hr hm hf F
    have hcap' : a'.capture d = some c := by
      unfold ArrivalAt.capture at hcap ⊢
      rw [R.same.1, R.same.2.1]
      exact hcap
    have hin' : a'.inputs d = a.inputs d := by
      unfold ArrivalAt.inputs
      rw [R.same.1, R.same.2.1]
    have K : Captured st u a a' r c := captured_formal hf hu F hcap'
    intro c1 ty1 hc1 hty1
    have hcc : c1 = c := Option.some.inj (hc1.symm.trans hcap)
    have htt : ty1 = ty := Option.some.inj (hty1.symm.trans F.verTy)
    subst hcc
    subst htt
    have hafter := K.after
    rw [h2] at hafter
    have ho : contentValue (evalAll σ u st) o = some w := contentValue_of h1
    refine ⟨?_, fun hnr hreg => ?_, fun part hobs z hz => ?_⟩
    · rintro b es ks rfl
      have hpe : p = projectRange a'.store es := Option.some.inj hafter
      refine ⟨?_, by rw [hpe]; rfl, by rw [hpe]; exact projectRange_count _ _⟩
      obtain ⟨q, hq⟩ := hx
      have hne : ∀ q', PathAt st info u a.store r q' → ¬ q' <+: ([] : Path) := by
        intro q' hq' hpre
        obtain ⟨z', hz', _⟩ := (ownPaths_of (info := info) K).own q' hq'
        rw [List.prefix_nil.1 hpre] at hz'
        cases hz'
      have h4 := M.above [] hne
      have h5 := (shape_over T hq List.nil_prefix hne).1
      have h6 := h5.symm.trans h4.symm
      rw [shapeAt_nil, shapeAt_nil] at h6
      exact Option.some.inj h6
    · by_cases hwhole : PathAt st info u a.store r []
      · have hmp := M.under [] [] hwhole (Takes.whole w p) (List.prefix_refl _)
        rw [Writes.at_nil, Writes.at_nil] at hmp
        rw [Option.some.inj hmp]
        obtain ⟨e, he, t, ps, g1, g2, g3, z, hz, hq⟩ := hwhole
        have hat := R.attributed e he t ps g1 g2 z hz
        rw [g3] at hat
        have h := whole_range laws hc hr R.same hm hf F hnr (K.path e.1 z [] hq) hat R.typed hafter.symm
        exact ⟨h, h⟩
      · obtain ⟨x, hxq⟩ := hx
        have hno : ∀ q, PathAt st info u a.store r q → ¬ q <+: ([] : Path) := fun q hq hpre =>
          hwhole (by rw [← List.prefix_nil.1 hpre]; exact hq)
        obtain ⟨g1, g2⟩ := shape_over T hxq List.nil_prefix hno
        have g3 := M.above [] hno
        rw [shapeAt_nil] at g1 g2 g3
        rw [shapeAt_nil] at g1 g3
        obtain ⟨tg, hwt⟩ := shape_tag (show w.shape.isSome = true from g2)
        have hp1 : p.tag? = some tg := (shape_parts (Option.some.inj g1)).1.symm.trans hwt
        have hm1 : m.tag? = some tg := (shape_parts (Option.some.inj g3)).1.trans hwt
        obtain ⟨_, hv0, _⟩ := F.plain hnr (observed_some hreg)
        rw [ho] at hv0
        exact ⟨(inRange_tag _ (.inl ⟨tg, hm1, hwt⟩)).trans hv0, (inRange_tag _ (.inl ⟨tg, hp1, hwt⟩)).trans hv0⟩
    · rw [hafter] at hobs ⊢
      have h := alike_after (ownPaths_of K) R.changed hafter.symm M T hz (fun hl q hq => by
          obtain ⟨root, hne, _, h⟩ := R.others r q hq
          refine protected_parts (placeApart_formal h hm hne hf) hcap' F.verTy part ?_ z hz fun _ => hl
          rw [hin', R.same.1]
          exact hobs) (fun hl => by
          rcases lookup_kept R.kept hm hf hcap F.verTy hobs hz hl with ⟨y, hy, hcov⟩ | h
          · obtain ⟨e, q, hq, hpath⟩ := places_path R.one hy
            exact Or.inl ⟨q, hq, placeOf_order K.apart (K.path e y q hpath) hz hcov⟩
          · rw [hafter]
            exact Or.inr h) (by
          rw [← ho]
          exact shown_parts R.shown R.one hm hf K hcap F.verTy hx hobs hz)
      rw [← hafter]
      exact h

/-! ## The windows a table row gives -/

/-- What the version `n` of a root of a state after some of the windows holds,
`o` being the root's version before the call: what `o` holds, where no place
of the root is written, or what the store holds of the root after the
call. -/
def RootAfter (st S : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ) (u : SValuation) (r o n : String) : Prop :=
  S.tyOf n = S.tyOf o ∧
    (((∀ x, ¬ PathAt st info u a.store r x) ∧ contentIn (evalAll σ u S) n = contentIn (evalAll σ u S) o) ∨
      HoldsAfter st a a' u r o (contentIn (evalAll σ u S) n))

/-- What each window of a row's call keeps, `T` being the state after the
call's writes. -/
structure Storing (st T : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ) (u : SValuation) (S : State σ) : Prop where
  inv : ThroughInv st S
  nodes : ∀ n ∈ S.nodes, n ∈ T.nodes ∨ Prefixed info.site n.name
  roots : ∀ rv ∈ S.roots, ∃ o, (rv.1, o) ∈ st.roots ∧ RootAfter st S info a a' u rv.1 o rv.2
  ver : ∀ r n, S.rootVer r = some n → ∃ o, st.rootVer r = some o ∧ RootAfter st S info a a' u r o n

/-- The state one window makes: the root of the window's path has one version more, of the
type it had, holding what the row puts into the version before. -/
theorem stored_version (laws : StateLaws σ) {st S S' : State σ} {info : CallInfo σ} {u : SValuation} (w : WF st)
    (cf : CallFormed info st) {op : String} (inv : ThroughInv st S) {k : Nat} {t : TableTarget}
    (hx : (k, t) ∈ (tableCall st info op).windows)
    (full : (tableCall st info op).lacks σ u (evalAll σ u st) st.tyOf k t = false) {old : String} {ty : σ.Ty}
    (hrv : S.rootVer t.src.root = some old) (hty : S.tyOf old = some ty)
    (step : storedStep info.site (tableCall st info op) S (k, t) = S') :
    ∃ ver, Prefixed info.site ver ∧ ThroughInv st S' ∧ (∃ n : SNode σ, n.name = ver ∧ S'.nodes = n :: S.nodes) ∧
      S'.roots = (t.src.root, ver) :: S.roots.filter (·.1 != t.src.root) ∧ S'.rootVer t.src.root = some ver ∧
      (∀ r, r ≠ t.src.root → S'.rootVer r = S.rootVer r) ∧ S'.tyOf ver = some ty ∧
      contentIn (evalAll σ u S') ver =
        match (contentValue (evalAll σ u S) old).bind
          ((tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t) with
        | some w => some (Held.owned w)
        | none => contentIn (evalAll σ u S) old := by
  have I' := storedStep_inv laws cf (tableCall_has w cf op) inv hx
  rw [step] at I'
  subst step
  revert I'
  have steps : storedStep info.site (tableCall st info op) S (k, t) =
      (S.addNode (S.unused s!"{info.site} row {k}")
        (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root (S.unused s!"{info.site} row {k}") := by
    simp only [storedStep, hrv, hty]
  rw [steps]
  obtain ⟨_, hnew, _⟩ := unused_apart S s!"{info.site} row {k}" []
  have hpre : Prefixed info.site (S.unused s!"{info.site} row {k}") :=
    unused_prefixed S (rowName_prefixed info.site k) []
  generalize S.unused s!"{info.site} row {k}" = ver at hnew hpre ⊢
  intro I'
  have hnodes : ((S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver).nodes =
      ⟨ver, .ver (.stored old (tableCall st info op) k t), ty⟩ :: S.nodes := addNode_nodes S ver _ ty hnew
  have hself : ((S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver).node? ver =
      some ⟨ver, .ver (.stored old (tableCall st info op) k t), ty⟩ := addNode_node?_self S ver _ ty hnew
  have hrs : ((S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver).roots =
      (t.src.root, ver) :: S.roots.filter (·.1 != t.src.root) := by
    show (t.src.root, ver) :: (S.addNode ver _ ty).roots.filter _ = _
    rw [addNode_roots]
  have hself' : ((S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver).rootVer
      t.src.root = some ver := setRoot_rootVer_self _ _ _
  have hother : ∀ r, r ≠ t.src.root →
      ((S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver).rootVer r =
        S.rootVer r := by
    intro r hne
    rw [setRoot_rootVer_ne _ _ hne]
    unfold State.rootVer
    rw [addNode_roots]
  generalize (S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver = S'
    at I' hnodes hself hrs hself' hother ⊢
  have C : Same S S' u u := Same.of_kept inv.wf.wellFormed I'.wf.wellFormed
    (fun n hn => by rw [hnodes]; exact List.mem_cons_of_mem _ hn) u
  have C0 : Same st S' u u := Same.of_kept w.wellFormed I'.wf.wellFormed I'.rooted.adds.nodes u
  have hold : S.has old = true := has_of_tyOf hty
  have hcontent : contentIn (evalAll σ u S') ver =
      match (contentValue (evalAll σ u S) old).bind
        ((tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t) with
      | some w => some (Held.owned w)
      | none => contentIn (evalAll σ u S) old := by
    rw [content_node I'.wf u hself rfl]
    have reads := tableCall_has w cf op
    have hputs : (tableCall st info op).puts σ u (evalAll σ u S') S'.tyOf k t =
        (tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t :=
      tablePuts_congr _ k t (fun y hy => C0.content y (reads y hy)) (fun y hy => C0.types y (reads y hy))
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun y hy => C0.content y (reads y (table_target_reads (windows_targets hx) y hy))) rfl rfl
    have hlacks : (tableCall st info op).lacks σ u (evalAll σ u S') S'.tyOf k t = false := by
      rw [tableLacks_congr _ k t (fun y hy => C0.content y (reads y hy)) (fun y hy => C0.types y (reads y hy))
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun y hy => C0.content y (reads y (table_target_reads (windows_targets hx) y hy)))
        (fun y hy => C0.types y (reads y (table_target_reads (windows_targets hx) y hy))) rfl rfl]
      exact full
    show (if (tableCall st info op).lacks σ u (evalAll σ u S') S'.tyOf k t = true then none
      else match (contentValue (evalAll σ u S') old).bind
        ((tableCall st info op).puts σ u (evalAll σ u S') S'.tyOf k t) with
      | some w => some (Held.owned w)
      | none => contentIn (evalAll σ u S') old) = _
    rw [hputs, hlacks, C.value hold, C.content _ hold] <;> rfl
  exact ⟨ver, hpre, I', ⟨_, rfl, hnodes⟩, hrs, hself', hother, Extend.tyOf_of_node? hself, hcontent⟩

/-- A row that runs leaves each of its windows a content. -/
theorem window_full {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {op : String} (hop : σ.rowOp info.callee = some op)
    (hrow : rowAgrees σ st info u a a' params = true) {k : Nat} {t : TableTarget}
    (hx : (k, t) ∈ (tableCall st info op).windows) :
    (tableCall st info op).lacks σ u (evalAll σ u st) st.tyOf k t = false := by
  unfold rowAgrees at hrow
  rw [hop, Option.all_some] at hrow
  simpa using List.all_eq_true.1 (Bool.and_eq_true_iff.1 hrow).1 (k, t) hx

/-- A successful one-window row fixes both outputs. The singleton
premises exclude a vacuous comparison by Option.all or a truncated zip. -/
theorem returned_single_window {callee op : String} {before after : Store}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {p : Place} {window value : Owned}
    (row : σ.rowOp callee = some op)
    (ran : rowExecuted σ callee params result before after = true)
    (places : windowPlaces params = [p])
    (answer : storeGives σ op before params = some ([window], value)) :
    ownedAt after p = some window ∧ ownedOf (some result.held) = some value := by
  unfold rowExecuted at ran
  rw [row, Option.all_some, answer, Option.all_some] at ran
  dsimp only at ran
  rw [places, Bool.and_eq_true] at ran
  have written := List.all_eq_true.mp ran.2 (p, window) List.mem_cons_self
  exact ⟨of_decide_eq_true written, of_decide_eq_true ran.1⟩

/-- The descriptor dependencies used to find the next slot are reads.
Only the length word and a selected slot can be written. -/
private theorem append_path {ty : σ.Ty} (layout : WindowChanges.MachineWindow σ ty)
    (idx : String → Option Int) (a : Owned) {row : RowRegion} {part : ObservedPart}
    (kind : row = { path := [], selection := .measure "len" } ∨
      row = { path := [], selection := .window "next" })
    (member : part ∈ row.parts σ idx ty (some a) false) (terminal : part.support = false) :
    part.path = [Layout.len] ∨ ∃ k, part.path = Layout.slotPath k := by
  rcases kind with rfl | rfl
  · change part ∈ observePath σ idx [.measure "len"] [] ty (some a) false at member
    rw [observe_measure] at member
    rcases List.mem_append.mp member with dep | word
    · exact absurd (layoutWords_marks [] ty a _ part dep).2 (by simp [terminal])
    · rw [List.mem_singleton.mp word, layout.len]
      exact .inl rfl
  · change part ∈ observePath σ idx [.group (.window "next")] [] ty (some a) false at member
    rw [observe_group idx (.window "next") [] [] ty a (by intro lo hi; nofun)] at member
    rcases List.mem_append.mp member with dep | slots
    · exact absurd (layoutWords_marks [] ty a _ part dep).2 (by simp [terminal])
    cases h : σ.rowSlots ty a (.window "next") idx with
    | none =>
      rw [h, slotsPart] at slots
      rw [List.mem_singleton.mp slots] at terminal
      cases terminal
    | some ks =>
      rw [h, slotsPart] at slots
      rcases List.mem_cons.mp slots with rfl | slots
      · cases terminal
      obtain ⟨k, _, step⟩ := List.mem_flatMap.mp slots
      obtain ⟨el, he⟩ := Option.isSome_iff_exists.mp layout.element
      rw [stored_whole idx _ _ _ _ _ _ he] at step
      rcases List.mem_cons.mp step with rfl | leaf
      · cases terminal
      rw [observePath] at leaf
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at leaf
      subst part
      exact .inr ⟨k, by simp [RelSetting.slotPath, layout.slots, Layout.slotPath]⟩

/-- Use the frame at the capacity word itself. This also works when
the next-slot selection was empty and hence gives no bound on length. -/
theorem append_capacity {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ}
    {v : SValuation} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {p : Place} {ks : List Place} {ty : σ.Ty} {initial current : Owned}
    (layout : WindowChanges.MachineWindow σ ty)
    (returned : CallReturned σ st info v a a' params result)
    (writes : ∀ w ∈ callWrites σ info st.canon,
      contentIn (evalAll σ v st) (st.canon w.1) = some (.ref p ks) ∧
      (st.tyOf (st.canon w.1)).bind σ.referent = some ty ∧
      (w.2 = { path := [], selection := .measure "len" } ∨
       w.2 = { path := [], selection := .window "next" }))
    (before : ownedAt a.store p = some initial) (after : ownedAt a'.store p = some current) :
    initial.at? [Layout.cap] = current.at? [Layout.cap] := by
  have frame := returned.2.2.1 ⟨p.root, p.path ++ [Layout.cap]⟩
  have same : ownedAt a'.store ⟨p.root, p.path ++ [Layout.cap]⟩ =
      ownedAt a.store ⟨p.root, p.path ++ [Layout.cap]⟩ := by
    unfold ownedAt
    suffices eq : a'.store.get? ⟨p.root, p.path ++ [Layout.cap]⟩ =
        a.store.get? ⟨p.root, p.path ++ [Layout.cap]⟩ by rw [eq]
    apply frame
    intro w hw t _ _ qs resolved q hq overlap
    obtain ⟨capture, referent, kind⟩ := writes w hw
    obtain ⟨c, u, _, _, target, hc, hu, _, _, _, places, _⟩ := rowPlaces_spec resolved
    have held : c = .ref p ks := Option.some.inj (hc.symm.trans capture)
    have typed : u = ty := Option.some.inj (hu.symm.trans referent)
    subst c u
    unfold RowRegion.places at places
    obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp places
    obtain ⟨part, mem, phys⟩ := Extend.mapM_mem _ mapped q hq
    obtain ⟨member, terminal⟩ := List.mem_filter.mp mem
    have path := append_path layout _ target kind member (by simpa using terminal)
    rw [physical_placeOf] at phys
    have point : q = ⟨p.root, p.path ++ part.path⟩ := (Option.some.inj phys).symm
    rw [point] at overlap
    rcases path with len | ⟨k, slot⟩
    · rw [len] at overlap
      exact Bool.false_ne_true ((ov_below_apart p [] (u := Layout.len) (v := Layout.cap)
        [] [] (by decide)).symm.trans overlap)
    · rw [slot] at overlap
      exact Bool.false_ne_true ((ov_below_apart p [] (u := Layout.slots) (v := Layout.cap)
        [k] [] (by decide)).symm.trans overlap)
  rw [ownedAt_suffix, ownedAt_suffix, before, after] at same
  exact same.symm

/-- Recover the exact ordered row answer from the call's returned
contents. The reference is first and every remaining operand is a
value, so no second window can disappear in the zip. -/
theorem back_outputs {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ}
    {v : SValuation} {ref result : RootEntry σ.toRelSetting}
    {rest : List (RootEntry σ.toRelSetting)} {p : Place} {ks : List Place}
    {op : String} {ty : σ.Ty} {initial current value : Owned} {args : List (σ.Ty × Owned)}
    (returned : CallReturned σ st info v a a' (ref :: rest) result)
    (row : σ.rowOp info.callee = some op)
    (held : ref.held = .ref p ks) (target : σ.referent ref.ty = some ty)
    (before : ownedAt a.store p = some initial) (after : ownedAt a'.store p = some current)
    (output : result.held = .owned value)
    (values : ∀ e ∈ rest, ∃ x, e.held = .owned x)
    (operands : rest.mapM (storeOperand σ a.store) = some args)
    (success : ∃ w r, σ.rowStored op ((ty, initial) :: args) = some ([w], r)) :
    σ.rowStored op ((ty, initial) :: args) = some ([current], value) := by
  obtain ⟨w, r, answer⟩ := success
  have tail : windowPlaces rest = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    obtain ⟨x, hx⟩ := values e he
    simp [hx]
  have places : windowPlaces (ref :: rest) = [p] := by
    unfold windowPlaces at tail ⊢
    simp [held, tail]
  have arg : storeOperand σ a.store ref = some (ty, initial) := by
    simp [storeOperand, held, target, before]
  have ran := returned.2.2.2.2.2.2.2.2.2.1
  have store : storeGives σ op a.store (ref :: rest) = some ([w], r) := by
    simp [storeGives, List.mapM_cons, arg, operands, answer]
  obtain ⟨written, got⟩ := returned_single_window row ran places store
  rw [output] at got
  have eq : value = r := Option.some.inj got
  rw [Option.some.inj (after.symm.trans written), eq]
  exact answer

/-- The row gives the returned window and its agreement with the version. -/
theorem window_stored {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {k : Nat} {t : TableTarget} {op : String} (hop : σ.rowOp info.callee = some op)
    (hran : rowExecuted σ info.callee params result a.store a'.store = true)
    (hrow : rowAgrees σ st info u a a' params = true) (hx : (k, t) ∈ (tableCall st info op).windows)
    {ws' : List Owned} {r' w' : Owned} {z : Place} {q : Path}
    (hg : (tableCall st info op).gives σ u (evalAll σ u st) st.tyOf = some (ws', r'))
    (hpl : t.place u (evalAll σ u st) = some (z, q)) (hw' : ws'[k]? = some w') :
    ∃ wk, ownedAt a'.store z = some wk ∧
      windowAlike σ st a a' (callPlaces σ st info u a.store) t.src.root z w' wk = true ∧
      leadsBelow σ st u a' t.src.root z ((contentValue (evalAll σ u st) t.before).bind (·.at? q)) (some wk)
        (some w') = true := by
  -- What it gives at the store's, which the store after the call holds.
  unfold rowAgrees at hrow
  rw [hop, Option.all_some] at hrow
  dsimp only at hrow
  replace hrow := (Bool.and_eq_true_iff.1 hrow).2
  rw [hg, Option.all_some] at hrow
  dsimp only at hrow
  obtain ⟨⟨ws, r⟩, hgs, hrow⟩ := any_some hrow
  dsimp only at hrow
  rw [Bool.and_eq_true] at hrow
  have h3 := List.all_eq_true.1 hrow.2 (k, t) hx
  dsimp only at h3
  rw [hpl, Option.all_some] at h3
  dsimp only at h3
  rw [hw', Option.all_some, Bool.and_eq_true] at h3
  obtain ⟨hat, h3⟩ := h3
  have hat' : (windowPlaces params)[k]? = some z := of_decide_eq_true hat
  obtain ⟨wk, hwk, hal⟩ := any_some h3
  unfold rowExecuted at hran
  rw [hop, Option.all_some, hgs, Option.all_some] at hran
  dsimp only at hran
  rw [Bool.and_eq_true] at hran
  have hafter : ownedAt a'.store z = some wk := by
    have hz : (z, wk) ∈ (windowPlaces params).zip ws :=
      List.mem_of_getElem? (i := k) (List.getElem?_zip_eq_some.2 ⟨hat', hwk⟩)
    have h := List.all_eq_true.1 hran.2 (z, wk) hz
    exact of_decide_eq_true h
  have both := Bool.and_eq_true_iff.1 hal
  exact ⟨wk, hafter, both.1, both.2⟩

/-- The window a row puts into a version: its place and path, what it gives there, and what
the store after the call holds at the place. -/
theorem window_given {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {op : String}
    (hop : σ.rowOp info.callee = some op) (hran : rowExecuted σ info.callee params result a.store a'.store = true)
    (hrow : rowAgrees σ st info u a a' params = true) {k : Nat} {t : TableTarget}
    (hx : (k, t) ∈ (tableCall st info op).windows) {m m' : Owned}
    (hput : (tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t m = some m') :
    ∃ z q w' wk, t.place u (evalAll σ u st) = some (z, q) ∧ w'.putPart q m = some m' ∧
      ownedAt a'.store z = some wk ∧
      windowAlike σ st a a' (callPlaces σ st info u a.store) t.src.root z w' wk = true ∧
      leadsBelow σ st u a' t.src.root z ((contentValue (evalAll σ u st) t.before).bind (·.at? q)) (some wk)
        (some w') = true := by
  -- What the row gives at the versions' operands.
  unfold TableCall.puts at hput
  cases hg : (tableCall st info op).gives σ u (evalAll σ u st) st.tyOf with
  | none =>
    rw [hg] at hput
    cases hput
  | some g =>
  obtain ⟨ws', r'⟩ := g
  cases hpl : t.place u (evalAll σ u st) with
  | none =>
    rw [hg, hpl] at hput
    cases hput
  | some pq =>
  obtain ⟨z, q⟩ := pq
  rw [hg, hpl] at hput
  dsimp only at hput
  obtain ⟨w', hw', hput⟩ := Option.bind_eq_some_iff.1 hput
  obtain ⟨wk, after, alike⟩ := window_stored hop hran hrow hx hg hpl hw'
  exact ⟨z, q, w', wk, rfl, hput, after, alike⟩

/-- The path of a window leads from what its root was captured at to the window's place. -/
theorem window_path {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u : SValuation} {op : String} {k : Nat}
    {t : TableTarget} (hx : (k, t) ∈ (tableCall st info op).windows) {c : Held}
    (K : Captured st u a a' t.src.root c) {z : Place} {q : Path}
    (hpl : t.place u (evalAll σ u st) = some (z, q)) : placeOf c q = some z := by
  obtain ⟨_, ref, before, _, _, _, hte⟩ := tableTarget_spec (windows_targets hx)
  refine K.path (st.canon ref) z q ?_
  unfold TableTarget.place at hpl
  split at hpl
  · split at hpl
    · obtain ⟨q', h4, h5⟩ := Option.map_eq_some_iff.1 hpl
      cases h5
      rw [hte] at h4 ⊢
      exact h4
    · cases hpl
  · cases hpl

/-- A window's operand is read in the version its root had before the call. -/
theorem window_before {st : State σ} {info : CallInfo σ} {op : String} {k : Nat} {t : TableTarget}
    (hx : (k, t) ∈ (tableCall st info op).windows) : st.rootVer t.src.root = some t.before := by
  obtain ⟨_, ref, before, _, _, hb, hte⟩ := tableTarget_spec (windows_targets hx)
  rw [hte]
  exact hb

/-- The window one path names keeps the rest: where the row gives nothing or
another path is taken, the version holds what it held. -/
theorem storing_step (laws : StateLaws σ) {st S T : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} (w : WF st)
    (cf : CallFormed info st) (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (R : Returned st info u a a')
    {op : String} (hop : σ.rowOp info.callee = some op)
    (hran : rowExecuted σ info.callee params result a.store a'.store = true)
    (hrow : rowAgrees σ st info u a a' params = true) (I : Storing st T info a a' u S) {k : Nat} {t : TableTarget}
    (hx : (k, t) ∈ (tableCall st info op).windows) :
    Storing st T info a a' u (storedStep info.site (tableCall st info op) S (k, t)) := by
  have I' := storedStep_inv laws cf (tableCall_has w cf op) I.inv hx
  cases hrv : S.rootVer t.src.root with
  | none =>
    simp only [storedStep, hrv]
    exact I
  | some old =>
    cases hty : S.tyOf old with
    | none =>
      simp only [storedStep, hrv, hty]
      exact I
    | some ty =>
      obtain ⟨S', step⟩ : ∃ S', storedStep info.site (tableCall st info op) S (k, t) = S' := ⟨_, rfl⟩
      obtain ⟨ver, hpre, _, ⟨n0, hname, hnodes⟩, hrs, hself', hother, htyn, hcontent⟩ :=
        stored_version laws w cf I.inv hx (window_full hop hrow hx) hrv hty step
      rw [step] at I' ⊢
      have C : Same S S' u u := Same.of_kept I.inv.wf.wellFormed I'.wf.wellFormed
        (fun n hn => by rw [hnodes]; exact List.mem_cons_of_mem _ hn) u
      have C0 : Same st S' u u := Same.of_kept w.wellFormed I'.wf.wellFormed I'.rooted.adds.nodes u
      have hvers : ∀ r o, (r, o) ∈ st.roots → S.has o = true := fun r o hm =>
        I.inv.rooted.adds.kept.has (has_of_isVer (w.rootsVer _ hm))
      have moved : ∀ r o n n', S.has n = true → (r, o) ∈ st.roots → RootAfter st S info a a' u r o n →
          S'.tyOf n' = S'.tyOf n → contentIn (evalAll σ u S') n' = contentIn (evalAll σ u S') n →
            RootAfter st S' info a a' u r o n' := by
        intro r o n n' hn hm h h3 h4
        obtain ⟨h1, h2⟩ := h
        refine ⟨by rw [h3, C.types _ hn, C.types _ (hvers r o hm), h1], ?_⟩
        rw [h4, C.content _ hn, C.content _ (hvers r o hm)]
        exact h2
      obtain ⟨o, hroot, hafter0⟩ := I.ver t.src.root old hrv
      have hm : (t.src.root, o) ∈ st.roots := mem_of_lookup _ hroot
      have hnewroot : RootAfter st S' info a a' u t.src.root o ver := by
          have hold : S.has old = true := has_of_tyOf hty
          obtain ⟨h1, h2⟩ := id hafter0
          have htyv : S'.tyOf ver = S'.tyOf old := by
            rw [C.types _ hold, hty]
            exact htyn
          cases hp : (contentValue (evalAll σ u S) old).bind
              ((tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t) with
          | none =>
            rw [hp] at hcontent
            exact moved _ o old ver hold hm hafter0 htyv (hcontent.trans (C.content _ hold).symm)
          | some m' =>
            rw [hp] at hcontent
            obtain ⟨m, hm0, hput⟩ := Option.bind_eq_some_iff.1 hp
            have hmv : contentIn (evalAll σ u S) old = some (.owned m) := by
              rw [contentValue_eq] at hm0
              exact owned_of_some hm0
            obtain ⟨z, q, w', wk, hpl, hput, hafter, hal, _⟩ := window_given hop hran hrow hx hput
            -- The window's path of the version.
            obtain ⟨c, K, hcap⟩ := root_capture laws hc hr R.same hm
            have hq : placeOf c q = some z := window_path hx K hpl
            have hwritten : ∃ x, PathAt st info u a.store t.src.root x := by
              unfold windowAlike at hal
              simp only [Bool.and_eq_true] at hal
              obtain ⟨⟨r1, y⟩, hy, hy1⟩ := List.any_eq_true.1 hal.1.1.1
              have hr1 : r1 = t.src.root := beq_iff_eq.1 hy1
              subst hr1
              obtain ⟨e, he, t', ht', g1, g2⟩ := mem_callPlaces.1 hy
              obtain ⟨t2, ps, g3, g4⟩ := R.one e he
              rw [g3] at ht'
              have htt := List.mem_singleton.1 ht'
              subst htt
              rw [g4] at g2
              have hyp : y ∈ ps := g2
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, g5⟩ := rowPlaces_spec g4
              obtain ⟨x, hxp, _⟩ := g5 y hyp
              rw [g1] at hxp
              exact ⟨x, e, he, t', ps, g3, g4, g1, y, hyp, hxp⟩
            have H : HoldsAfter st a a' u t.src.root o (some (.owned m)) := by
              rcases h2 with ⟨h2, _⟩ | h2
              · obtain ⟨x, hx⟩ := hwritten
                exact absurd hx (h2 x)
              · rw [hmv] at h2
                exact h2
            refine ⟨?_, Or.inr ?_⟩
            · rw [C.types _ (hvers _ _ hm)]
              exact htyv.trans ((C.types _ hold).trans h1)
            · rw [hcontent]
              exact holds_put K hcap hroot hq hafter hal H hput
      refine ⟨I', fun n hn => ?_, fun rv hrv' => ?_, fun r n hrn => ?_⟩
      · rw [hnodes] at hn
        rcases List.mem_cons.1 hn with rfl | hn
        · exact Or.inr (by rw [hname]; exact hpre)
        · exact I.nodes n hn
      · rw [hrs] at hrv'
        rcases List.mem_cons.1 hrv' with rfl | hrv'
        · exact ⟨o, hm, hnewroot⟩
        · obtain ⟨h1, _⟩ := List.mem_filter.1 hrv'
          obtain ⟨o', hm', h2⟩ := I.roots rv h1
          exact ⟨o', hm', moved _ _ _ _ (has_of_isVer (I.inv.wf.rootsVer rv h1)) hm' h2 rfl rfl⟩
      · by_cases hr' : r = t.src.root
        · subst hr'
          rw [hself'] at hrn
          cases hrn
          exact ⟨o, hroot, hnewroot⟩
        · rw [hother r hr'] at hrn
          obtain ⟨o', hm', h2⟩ := I.ver r n hrn
          exact ⟨o', hm', moved _ _ _ _ (has_of_isVer (I.inv.wf.rootsVer _ (mem_of_lookup _ hrn)))
            (mem_of_lookup _ hm') h2 rfl rfl⟩

/-- What the writes leave of a root, in the form the windows keep. -/
theorem became_after (laws : StateLaws σ) {st T : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u : SValuation}
    (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (R : Returned st info u a a') (C : Same st T u u)
    {r o n : String} (hm : (r, o) ∈ st.roots) (ho : st.has o = true) (hty : T.tyOf n = T.tyOf o)
    (hB : Became (PathAt st info u a.store r) (PathAt st info u a.store r) (rootContent st a' r) (contentIn (evalAll σ u T) n)
      (contentIn (evalAll σ u T) o)) : RootAfter st T info a a' u r o n := by
  refine ⟨hty, ?_⟩
  rcases hB with h | h | ⟨x, p, m, h1, h2, h3, M, hT⟩
  · exact Or.inl h
  · exact Or.inr (written_holds laws hc hr R hm (Or.inl h))
  · by_cases hx : ∃ y, PathAt st info u a.store r y
    · rw [C.content _ ho] at h1
      exact Or.inr (written_holds laws hc hr R hm (Or.inr ⟨x, p, m, h1, h2, h3, M, hT, hx⟩))
    · exact Or.inl ⟨fun y hy => hx ⟨y, hy⟩, by rw [h1, h3, M.untouched fun y hy => hx ⟨y, hy⟩]⟩

/-! ## The statement -/

/-- Each written path no other is above can be taken from the store after the
call. -/
theorem takes_written (laws : StateLaws σ) {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u : SValuation}
    (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (R : Returned st info u a a') {e : String × RowRegion}
    (he : e ∈ callWrites σ info st.canon) {t : RefTarget} {ps : List Place} (h1 : chosenTargets st u e = [t])
    (h2 : rowPlaces σ st u a.store e.1 t e.2 = some ps) {w p : Owned}
    (hw : (st.rootVer t.root).bind (contentValue (evalAll σ u st)) = some w)
    (hp : ownedOf (rootContent st a' t.root) = some p) {z : Place} (hz : z ∈ ps) :
    ∃ q, pathOf st u t.root e.1 z = some q ∧ Due (PathAt st info u a.store t.root) w p q := by
  obtain ⟨_, _, w', stored, _, _, _, hw', hst, _, _, h3⟩ := rowPlaces_spec h2
  rw [hw] at hw'
  cases hw'
  obtain ⟨o, ho, _⟩ := Option.bind_eq_some_iff.1 hw
  obtain ⟨c, K, _⟩ := root_capture laws hc hr R.same (mem_of_lookup _ ho)
  obtain ⟨q, hq, hal⟩ := h3 z hz
  refine ⟨q, hq, due_of (own := fun z => (t.root, z) ∈ callPlaces σ st info u a.store) K.apart ?_ (fun z hz => ?_)
    (R.own t.root) (K.stored _ _ _ hst) (K.after.symm.trans hp) ⟨e, he, t, ps, h1, h2, rfl, z, hz, hq⟩ hal⟩
  · rintro x ⟨e', he', t', ps', g1, g2, g3, y, hy, hx⟩
    exact ⟨y, K.path e'.1 y x hx, mem_callPlaces.2
      ⟨e', he', t', by rw [g1]; exact List.mem_cons_self, g3, by rw [g2]; exact hy⟩⟩
  · obtain ⟨e', x, hx, hpath⟩ := places_path R.one hz
    exact ⟨x, hx, K.path e' z x hpath⟩

/-- The versions the row writes under any valuation recording the returned inputs. -/
theorem reached_written (laws : StateLaws σ) {st : State σ} {info : CallInfo σ}
    {a a' : ArrivalAt σ} {u : SValuation} (w : WF st) (cf : CallFormed info st)
    (hcu : CoversUnder σ st a u) (hr : st.formalsRooted = true) (R : Returned st info u a a')
    (hinputs : CallInputs st info a' u) :
    Reached st u (rootContent st a') (PathAt st info u a.store) (PathAt st info u a.store)
      (callWritten σ st info) := by
  have hfold := callWritten_eq st info
  rw [hfold]
  refine (fold_reached laws w cf (s := a.store) _ 0 st (fun _ _ => False) (Wrote.refl w.wellFormed) (Reached.start w u _ _)
      (fun e hm => ?_) ?_).congr fun r x => ⟨fun h => h.elim False.elim id, Or.inr⟩
  · obtain ⟨t, ps, h1, h2⟩ := R.one e hm
    exact ⟨hm, t, ps, h1, h2, fun x hx p hp z hz => takes_written laws hcu hr R hm h1 h2 hx hp hz⟩
  · rw [← hfold]
    exact hinputs

theorem call_rooted {st : State σ} {info : CallInfo σ} (hf : info.formedIn st = true) :
    st.formalsRooted = true := by
  unfold CallInfo.formedIn at hf
  rw [Bool.and_eq_true] at hf
  have h := hf.1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact h

/-- The region fold and table updates hold for every continuation valuation
that carries the caller's inputs and supplies the returned regions. -/
theorem call_storing {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (laws : StateLaws σ) (hw : st.WellFormed = true) (hf : info.formedIn st = true)
    (hcu : CoversUnder σ st a u) (hret : CallReturned σ st info v a a' params result)
    (he : evalAll σ u st = evalAll σ v st) (hp : u.place = v.place) (ht : u.took = v.took)
    (hinputs : CallInputs st info a' u) :
    Reached st u (rootContent st a') (PathAt st info u a.store) (PathAt st info u a.store)
      (callWritten σ st info) ∧ Storing st (callWritten σ st info) info a a' u (callValued σ st info) := by
  have hr := call_rooted hf
  have w := wellFormed_iff.1 hw
  have cf := callFormed_of hf
  have I := callWritten_inv laws w cf
  obtain ⟨T, hT⟩ : ∃ T, T = callWritten σ st info := ⟨_, rfl⟩
  have hfold := callWritten_eq st info
  rw [← hT] at I hfold
  unfold CallInputs at hinputs
  rw [← hT] at hinputs ⊢
  have R : Returned st info u a a' := returned_of he hp ht hret
  have C : Same st T u u := Same.of_kept hw I.wf.wellFormed I.rooted.adds.nodes u
  have hreached : Reached st u (rootContent st a') (PathAt st info u a.store) (PathAt st info u a.store) T := by
    rw [hfold]
    refine (fold_reached laws w cf (s := a.store) _ 0 st (fun _ _ => False) (Wrote.refl hw) (Reached.start w u _ _)
      (fun e hm => ?_) ?_).congr fun r x => ⟨fun h => h.elim False.elim id, Or.inr⟩
    · obtain ⟨t, ps, h1, h2⟩ := R.one e hm
      exact ⟨hm, t, ps, h1, h2, fun x hx p hp z hz => takes_written laws hcu hr R hm h1 h2 hx hp hz⟩
    · rw [← hfold]
      exact hinputs
  have hver : ∀ r o, (r, o) ∈ st.roots → st.has o = true := fun r o hm => has_of_isVer (w.rootsVer _ hm)
  have hstart : Storing st T info a a' u T := ⟨I, fun n hn => Or.inl hn, fun rv hrv => by
      obtain ⟨o, hm, hty, hB⟩ := hreached.mem rv hrv
      exact ⟨o, hm, became_after laws hcu hr R C hm (hver _ _ hm) hty hB⟩, fun r n hrn => by
      obtain ⟨o, hm, hty, hB⟩ := hreached.ver r n hrn
      exact ⟨o, hm, became_after laws hcu hr R C (mem_of_lookup _ hm) (hver _ _ (mem_of_lookup _ hm)) hty hB⟩⟩
  have hran : rowExecuted σ info.callee params result a.store a'.store = true := hret.2.2.2.2.2.2.2.2.2.1
  have hrow : rowAgrees σ st info u a a' params = true := by
    rw [rowAgrees_same he hp ht]
    exact hret.2.2.2.2.2.2.2.2.2.2
  have V : Storing st T info a a' u (callValued σ st info) := by
    unfold callValued
    rw [← hT]
    split
    · next op hop =>
      exact foldl_inv (Storing st T info a a' u) _
        (fun S x hx hS => storing_step laws w cf hcu hr R hop hran hrow hS (k := x.1) (t := x.2) hx) _ hstart
    · exact hstart
  exact ⟨hreached, V⟩

end CallWrites
end StateProof

open StateProof StateProof.CallWrites StateProof.Growing StateProof.Extend StateProof.Writes StateProof.CallReads in
/-- Retain the complete region fold before the table updates, as well
as the version after all table updates, at one valuation. -/
theorem callWritesReached :
  ∀ (σ : StateSetting) (st : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ) (v : SValuation)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting),
    StateLaws σ → st.WellFormed = true → info.formedIn st = true →
    CoversUnder σ st a v → CallReturned σ st info v a a' params result →
    ∃ w, CoversUnder σ (callValued σ st info) a' w ∧ KeepsInputs st v w ∧ CallInputs st info a' w ∧
      w = v.supply (newInputs st (callWritten σ st info) (rootContent st a')) ∧
      Reached st w (rootContent st a') (PathAt st info w a.store) (PathAt st info w a.store)
        (callWritten σ st info) ∧ Storing st (callWritten σ st info) info a a' w (callValued σ st info) ∧
      ∀ n ∈ (callValued σ st info).nodes, n ∈ st.nodes ∨ n.name.startsWith (info.site ++ " ") = true := by
  intro σ st info a a' v params result laws hw hf hc hret
  have w := wellFormed_iff.1 hw
  have cf := callFormed_of hf
  obtain ⟨N, W⟩ := callWritten_wrote hw info cf.formed.nodes
  have I := callWritten_inv laws w cf
  obtain ⟨T, hT⟩ : ∃ T, T = callWritten σ st info := ⟨_, rfl⟩
  rw [← hT] at W I
  obtain ⟨u, hu⟩ : ∃ u, u = v.supply (newInputs st T (rootContent st a')) := ⟨_, rfl⟩
  have he : evalAll σ u st = evalAll σ v st := by
    rw [hu]
    exact evalAll_supply v st _ newInputs_fresh
  have hcu : CoversUnder σ st a u := by
    rw [hu]
    exact coversUnder_supply _ newInputs_fresh hc
  have hinputs : ∀ n ∈ T.nodes, st.has n.name = false → ∀ old before src row,
      n.kind = .ver (.region old before src row) → u.own n.name = rootContent st a' src.root := by
    intro n hn hs old before src row hk
    rw [hu]
    exact newInputs_own I.wf v hn hs hk
  have hnames : ∀ n ∈ T.nodes, n ∈ st.nodes ∨ Prefixed info.site n.name := by
    intro n hn
    obtain ⟨new, hnodes, hnamed⟩ := W.nodes
    rw [hnodes] at hn
    exact (List.mem_append.1 hn).elim (fun h => Or.inr (hnamed n h).prefixed) Or.inl
  have inputs : CallInputs st info a' u := by
    unfold CallInputs
    rw [← hT]
    exact hinputs
  obtain ⟨hreached, V⟩ := call_storing laws hw hf hcu hret he
    (Eq.trans (congrArg SValuation.place hu) rfl) (Eq.trans (congrArg SValuation.took hu) rfl) inputs
  rw [← hT] at hreached V
  have R : Returned st info u a a' := returned_of he (Eq.trans (congrArg SValuation.place hu) rfl)
    (Eq.trans (congrArg SValuation.took hu) rfl) hret
  have hr := call_rooted hf
  have hfacts := (callValued_versions hw info cf.formed.nodes).facts
  obtain ⟨S, hS⟩ : ∃ S, S = callValued σ st info := ⟨_, rfl⟩
  rw [← hS] at V hfacts ⊢
  have CS : Same st S u u := Same.of_kept hw V.inv.wf.wellFormed V.inv.rooted.adds.nodes u
  have hnamesS : ∀ n ∈ S.nodes, n ∈ st.nodes ∨ Prefixed info.site n.name := fun n hn =>
    (V.nodes n hn).elim (hnames n) Or.inr
  have hent : ∀ x, S.has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x hx
    obtain ⟨n, hn, hne⟩ := Extend.has_iff.1 hx
    rcases hnamesS n hn with h | h
    · exact Extend.has_iff.2 ⟨n, h, hne⟩
    · exact absurd hne (prefixed_ne_entry cf.formed.site h x)
  rw [← hT]
  refine ⟨u, ?_, ?_, ?_, hu, hreached, V, fun n hn => (hnamesS n hn).imp id fun h => ?_⟩
  · classical
    refine covers_after hw V.inv.rooted V.inv.wf hfacts hent hcu R.same
      (fun r => decide (∃ x, PathAt st info u a.store r x)) (fun r hrm hex p hp => ?_) fun rv hrv => ?_
    · have hno : ¬ ∃ x, PathAt st info u a.store r.1 x := of_decide_eq_false hex
      refine reads_kept laws hcu hr R.changed (ver := r.2) R.same R.kept (fun y hy => ?_) hrm (fun q hq => ?_) hp
      · obtain ⟨_, q, hq, _⟩ := places_path R.one hy
        exact hno ⟨q, hq⟩
      rcases written_split r.1 hq with ⟨e, hm, x, h1, _⟩ | h
      · exact absurd ⟨x, e, hm, h1⟩ hno
      · obtain ⟨root, hne, _, h1⟩ := R.others r.1 q h
        exact ⟨root, hne, h1⟩
    · obtain ⟨o, hm, hty, hB⟩ := V.roots rv hrv
      rcases hB with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨decide_eq_false fun ⟨x, hx⟩ => h1 x hx, o, hm, h2, hty⟩
      · exact Or.inr (holds_agrees laws hw hcu hr CS hent (formal?_of_eq V.inv.rooted.known V.inv.rooted.names)
          R.same R.typed hm (V.inv.wf.rootsVer rv hrv) hty h)
  · intro n _
    rw [he]
  · intro n hn hs old before src row hk
    rw [← hT] at hn
    exact hinputs n hn hs old before src row hk
  · rw [String.startsWith_string_iff]
    exact h

/-- **A call's writes keep the returned arrival covered.** -/
theorem callWritesCovered : CallWritesCovered := by
  intro σ st info a a' v params result laws hw hf hc hret
  obtain ⟨u, raw, kept, inputs, _, _, _, names⟩ :=
    callWritesReached σ st info a a' v params result laws hw hf hc hret
  exact ⟨u, raw, kept, inputs, names⟩

end Kernel
