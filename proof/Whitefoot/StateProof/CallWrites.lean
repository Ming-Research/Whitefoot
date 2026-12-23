import Whitefoot.StateProof.CallWrites.Roots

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
-/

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
    cases h
  | false =>
    rw [hh] at h
    simp only [Bool.false_eq_true, if_false] at h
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
  rw [hc, hcc]
  rfl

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

theorem alike_of_partAlike {A B : Option Owned} {part : ObservedPart} (h : partAlike A B part = true) :
    Alike A B part := by
  unfold partAlike at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hv : part.prefixOnly = false → (A.bind fun x => x.at? part.path) = B.bind fun x => x.at? part.path := by
    intro hp
    rw [hp] at h2
    exact of_decide_eq_true h2
  refine ⟨fun y hy => ?_, hv⟩
  by_cases he : y = part.path
  · rw [he]
    cases hp : part.prefixOnly with
    | true =>
      rw [hp] at h2
      exact beq_iff_eq.1 h2
    | false =>
      unfold Kernel.shapeAt
      rw [hv hp]
  · have hlt : y.length < part.path.length := by
      rcases Nat.lt_or_ge y.length part.path.length with h3 | h3
      · exact h3
      · exact absurd (hy.eq_of_length (Nat.le_antisymm hy.length_le h3)) he
    have h3 : (Kernel.shapeAt A (part.path.take y.length) == Kernel.shapeAt B (part.path.take y.length)) = true :=
      List.all_eq_true.1 h1 y.length (List.mem_range.2 hlt)
    rw [← List.prefix_iff_eq_take.1 hy] at h3
    exact beq_iff_eq.1 h3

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
  dsimp only at h2
  rw [physical_placeOf, hz, Option.all_some, Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · obtain ⟨⟨r', y⟩, hy, h3⟩ := List.any_eq_true.1 h2
    rw [Bool.and_eq_true, beq_iff_eq] at h3
    obtain ⟨h3, h4⟩ := h3
    have h3' : r' = r := h3
    subst h3'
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
    exact Or.inl ⟨q, ⟨e, he, t, ps, g1, g2, g3, y, hyp, hq⟩, placeOf_order K.apart (K.path e.1 y q hq) hz h4⟩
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
  others : ∀ r z, OtherAt st info u a.store r z → ∃ root, root ≠ r ∧ PlaceApart st a root z ∧ PlaceApart st a' root z
  shown : shownAlike σ st u a a' (callPlaces σ st info u a.store) = true
  typed : StoreTyped σ st a'

theorem returned_of {st : State σ} {info : CallInfo σ} {v u : SValuation} {a a' : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (he : evalAll σ u st = evalAll σ v st) (hp : u.place = v.place) (ht : u.took = v.took)
    (h : CallReturned σ st info v a a' params result) : Returned st info u a a' := by
  obtain ⟨hsame, _, hframe, hwrites, hshown, _, htyped, _⟩ := h
  have hsel : ∀ t : RefTarget, t.selected u (evalAll σ u st) = t.selected v (evalAll σ v st) := by
    intro t
    unfold RefTarget.selected SValuation.holds
    rw [he, ht]
  have hchosen : ∀ e, chosenTargets st u e =
      (st.targetsOf st.nodes.length e.1).filter (RefTarget.selected v (evalAll σ v st)) := by
    intro e
    unfold chosenTargets
    exact congrArg (fun f => List.filter f (st.targetsOf st.nodes.length e.1)) (funext hsel)
  have hrows : ∀ ref t row, rowPlaces σ st u a.store ref t row = rowPlaces σ st v a.store ref t row := by
    intro ref t row
    unfold rowPlaces
    simp only [hsel, he, hp]
  have hone : ∀ e ∈ callWrites σ info st.canon, ∃ t ps, chosenTargets st u e = [t] ∧
      rowPlaces σ st u a.store e.1 t e.2 = some ps ∧ ∀ q ∈ ps, attributedWrite st a t.root q = true ∧
        PlaceApart st a t.root q ∧ PlaceApart st a' t.root q ∧ ancestorsKept a.store a'.store q = true := by
    intro e hm
    obtain ⟨t, ps, h1, h2, h3⟩ := hwrites e hm
    exact ⟨t, ps, (hchosen e).trans h1, (hrows _ _ _).trans h2, h3⟩
  refine ⟨hsame, fun e hm => ?_, fun e hm t ps h1 h2 q hq => ?_, ⟨fun z hz => ?_, ?_⟩, ?_, ?_, htyped⟩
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
  · rintro q ⟨e, hm, t, ps, h1, h2, hq⟩
    obtain ⟨t', ps', h1', h2', h3⟩ := hone e hm
    rw [h1] at h1'
    cases h1'
    rw [h2] at h2'
    cases h2'
    exact (h3 q hq).2.2.2
  · rintro r q ⟨e, hm, t, ps, h1, h2, hne, hq⟩
    obtain ⟨t', ps', h1', h2', h3⟩ := hone e hm
    rw [h1] at h1'
    cases h1'
    rw [h2] at h2'
    cases h2'
    exact ⟨t.root, hne, (h3 q hq).2.1, (h3 q hq).2.2.1⟩
  · have hpl : callPlaces σ st info u a.store = callPlaces σ st info v a.store := by
      have hf : RefTarget.selected u (evalAll σ u st) = RefTarget.selected v (evalAll σ v st) := funext hsel
      unfold callPlaces
      simp only [hf, hrows]
    rw [hpl]
    unfold shownAlike at hshown ⊢
    rw [he]
    exact hshown

/-! ## A written root -/

/-- The version of a root some place is written through agrees with the store
after the call. -/
theorem written_agrees (laws : StateLaws σ) {st S : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u : SValuation}
    (hw : st.WellFormed = true) (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (C : Same st S u u)
    (hent : ∀ x, S.has (entryVerName x) = true → st.has (entryVerName x) = true)
    (hformal : ∀ r, S.formal? r = st.formal? r) (R : Returned st info u a a') {r o n : String} (hm : (r, o) ∈ st.roots)
    (hnv : S.isVer n = true) (ht : S.tyOf n = S.tyOf o)
    (hcon : (ownedOf (rootContent st a' r) = none ∧ contentIn (evalAll σ u S) n = rootContent st a' r) ∨
      ∃ w p m, contentIn (evalAll σ u S) o = some (.owned w) ∧ ownedOf (rootContent st a' r) = some p ∧
        contentIn (evalAll σ u S) n = some (.owned m) ∧ Mixed (PathAt st info u a.store r) w p m ∧
        (∀ q, PathAt st info u a.store r q → Takes w p q) ∧ ∃ x, PathAt st info u a.store r x) :
    ∃ p0, a'.place r = some p0 ∧ RootAgreement S (evalAll σ u S) a'.entry a'.store r n p0 := by
  obtain ⟨p0, hp0, hag⟩ := hc.2.2.2.1 (r, o) hm
  have hp0' : a.place r = some p0 := hp0
  have hu : u.place r = some p0 := by
    rw [hc.2.1]
    exact hp0'
  have hp0'' : a'.place r = some p0 := by
    rw [R.same.2.1]
    exact hp0'
  have hoh : st.has o = true := has_of_isVer (wf_rootVer hw (r, o) hm)
  refine ⟨p0, hp0'', ?_⟩
  unfold RootAgreement at hag
  cases hf : st.formal? r with
  | none =>
    rw [hf] at hag
    dsimp only at hag
    have K : Captured st u a a' r (.ref p0) := captured_ordinary hf hu hp0''
    have hroot : rootContent st a' r = a'.store.get? p0 := by
      unfold rootContent
      rw [hf, hp0'']
      rfl
    refine ordinary_after R.same hc C hent hm hf ((hformal r).trans hf) hp0' R.typed hoh ht ?_
    rcases hcon with ⟨_, h⟩ | ⟨w, p, m, h1, h2, h3, M, T, _⟩
    · rw [h, hroot]
    · rw [C.content o hoh] at h1
      have hafter := K.after
      rw [h2] at hafter
      rw [hroot] at h2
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
      rw [h3, ← Option.some.inj hpm]
      exact owned_of_some h2
  | some d =>
    rw [hf] at hag
    dsimp only at hag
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
    have hnt : S.tyOf n = some ty := by rw [ht, C.types o hoh, F.verTy]
    have hafter := K.after
    rcases hcon with ⟨h1, h2⟩ | ⟨w, p, m, h1, h2, h3, M, T, hx⟩
    · rw [h1] at hafter
      have hn : contentValue (evalAll σ u S) n = none := by rw [contentValue_eq, h2, h1]
      refine formal_after laws hw R.same hc hr C hm hf ((hformal r).trans hf) F hnv hnt R.typed (fun b es he => ?_)
        (fun _ _ => by rw [hn, ← hafter]; exact ⟨rfl, rfl, rfl⟩) fun reg _ => by rw [hn, ← hafter]
      rw [he] at hafter
      cases hafter
    · rw [h2] at hafter
      have hn : contentValue (evalAll σ u S) n = some m := contentValue_of h3
      have ho : contentValue (evalAll σ u st) o = some w := by
        rw [C.content o hoh] at h1
        exact contentValue_of h1
      have hshape : ∀ b es, c = .range b es → p.shape = m.shape ∧ p.partCount = es.length := by
        rintro b es rfl
        have hpe : p = projectRange a'.store es := Option.some.inj hafter
        refine ⟨?_, by rw [hpe]; exact projectRange_count _ _⟩
        obtain ⟨q, hq⟩ := hx
        obtain ⟨z, hz, _⟩ := (ownPaths_of (info := info) K).own q hq
        have hne : ∀ q', PathAt st info u a.store r q' → ¬ q' <+: ([] : Path) := by
          intro q' hq' hpre
          obtain ⟨z', hz', _⟩ := (ownPaths_of (info := info) K).own q' hq'
          rw [List.prefix_nil.1 hpre] at hz'
          cases hz'
        have h4 := M.above [] hne
        have h5 := ((T q hq).above [] List.nil_prefix fun he => hne q hq (he ▸ List.prefix_refl _)).1
        have h6 := h5.symm.trans h4.symm
        rw [shapeAt_nil, shapeAt_nil] at h6
        exact Option.some.inj h6
      refine formal_after laws hw R.same hc hr C hm hf ((hformal r).trans hf) F hnv hnt R.typed (fun b es he => ?_)
        (fun hnr hreg => ?_) fun reg hreg => ?_
      · obtain ⟨h4, h5⟩ := hshape b es he
        exact ⟨m, hn, by rw [← (shape_parts h4).2]; exact h5⟩
      · rw [hn, ← hafter]
        have hpm : inTypeRange σ (.owned m) ty = true ∧ inTypeRange σ (.owned p) ty = true := by
          by_cases hwhole : PathAt st info u a.store r []
          · have hmp := M.under [] [] hwhole (List.prefix_refl _)
            rw [Writes.at_nil, Writes.at_nil] at hmp
            rw [Option.some.inj hmp]
            obtain ⟨e, he, t, ps, g1, g2, g3, z, hz, hq⟩ := hwhole
            have hat := R.attributed e he t ps g1 g2 z hz
            rw [g3] at hat
            have h := whole_range laws hc hr R.same hm hf F hnr (K.path e.1 z [] hq) hat R.typed hafter.symm
            exact ⟨h, h⟩
          · obtain ⟨x, hxq⟩ := hx
            obtain ⟨g1, g2⟩ := (T x hxq).above [] List.nil_prefix fun he => hwhole (by rw [he]; exact hxq)
            have g3 := M.above [] fun q hq hpre => hwhole (by rw [← List.prefix_nil.1 hpre]; exact hq)
            rw [shapeAt_nil] at g1 g2 g3
            rw [shapeAt_nil] at g1 g3
            obtain ⟨tg, hwt⟩ := shape_tag (show w.shape.isSome = true from g2)
            have hp1 : p.tag? = some tg := (shape_parts (Option.some.inj g1)).1.symm.trans hwt
            have hm1 : m.tag? = some tg := (shape_parts (Option.some.inj g3)).1.trans hwt
            obtain ⟨_, hv0, _⟩ := F.plain hnr (observed_some hreg)
            rw [ho] at hv0
            exact ⟨(inRange_tag ty hm1 hwt).trans hv0, (inRange_tag ty hp1 hwt).trans hv0⟩
        exact ⟨rfl, hpm.1, hpm.2⟩
      · rw [hn, ← hafter]
        refine (region_alike laws F.held _ reg (fun b es he => ?_) fun part hpart z hz => ?_).symm
        · obtain ⟨h4, h5⟩ := hshape b es he
          exact ⟨p, m, rfl, rfl, h4, h5⟩
        · have hobs : part ∈ observed st d (a.inputs d) a.entry ty (captureContents a'.store c) := by
            rw [← hafter]
            exact mem_observed hidx hreg hpart
          refine alike_after (ownPaths_of K) R.changed hafter.symm M T hz (fun q hq => ?_) ?_
          · obtain ⟨root, hne, _, h⟩ := R.others r q hq
            refine protected_parts (placeApart_formal h hm hne hf) hcap' F.verTy part ?_ z hz
            rw [hin', R.same.1]
            exact hobs
          · rw [← ho]
            exact shown_parts R.shown R.one hm hf K hcap F.verTy hx hobs hz

/-! ## The statement -/

/-- A root's captured value and its version before the call. -/
theorem root_captured (laws : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ} {u : SValuation}
    (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (hs : a.sameBut a') {r o : String}
    (hm : (r, o) ∈ st.roots) : ∃ c, Captured st u a a' r c := by
  obtain ⟨p0, hp0, hag⟩ := hc.2.2.2.1 (r, o) hm
  have hu : u.place r = some p0 := by
    rw [hc.2.1]
    exact hp0
  unfold RootAgreement at hag
  cases hf : st.formal? r with
  | none => exact ⟨_, captured_ordinary hf hu (by rw [hs.2.1]; exact hp0)⟩
  | some d =>
    rw [hf] at hag
    dsimp only at hag
    obtain ⟨c, ty, F⟩ := formalParts_of laws hag
    obtain ⟨hcap, _⟩ := formal_frame hc hr hm hf F
    refine ⟨c, captured_formal hf hu F ?_⟩
    unfold ArrivalAt.capture at hcap ⊢
    rw [hs.1, hs.2.1]
    exact hcap

/-- Each written path can be taken from the store after the call. -/
theorem takes_written (laws : StateLaws σ) {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {u : SValuation}
    (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (R : Returned st info u a a') {e : String × RowRegion}
    (he : e ∈ callWrites σ info st.canon) {t : RefTarget} {ps : List Place} (h1 : chosenTargets st u e = [t])
    (h2 : rowPlaces σ st u a.store e.1 t e.2 = some ps) {w p : Owned}
    (hw : (st.rootVer t.root).bind (contentValue (evalAll σ u st)) = some w)
    (hp : ownedOf (rootContent st a' t.root) = some p) {z : Place} (hz : z ∈ ps) :
    ∃ q, pathOf st u t.root e.1 z = some q ∧ Takes w p q := by
  obtain ⟨_, _, w', stored, _, _, _, hw', hst, _, _, h3⟩ := rowPlaces_spec h2
  rw [hw] at hw'
  cases hw'
  obtain ⟨o, ho, _⟩ := Option.bind_eq_some_iff.1 hw
  obtain ⟨c, K⟩ := root_captured laws hc hr R.same (mem_of_lookup _ ho)
  obtain ⟨q, hq, hal⟩ := h3 z hz
  refine ⟨q, hq, takes_of (ownPaths_of (info := info) K) R.changed (K.stored _ _ _ hst) (K.after.symm.trans hp)
    ⟨e, he, t, ps, h1, h2, rfl, z, hz, hq⟩ hal⟩

end CallWrites
end StateProof

open StateProof StateProof.CallWrites StateProof.Growing StateProof.Extend StateProof.Writes StateProof.CallReads in
/-- **A call's writes keep the returned arrival covered.** -/
theorem callWritesCovered : CallWritesCovered := by
  intro σ st info a a' v params result laws hw hf hc hret
  have w := wellFormed_iff.1 hw
  have cf := callFormed_of hf
  have hr : st.formalsRooted = true := by
    unfold CallInfo.formedIn at hf
    rw [Bool.and_eq_true] at hf
    have h := hf.1
    simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
    exact h
  obtain ⟨N, W⟩ := callWritten_wrote hw info cf.formed.nodes
  have I := callWritten_inv laws w cf
  obtain ⟨T, hT⟩ : ∃ T, T = callWritten σ st info := ⟨_, rfl⟩
  have hfold := callWritten_eq st info
  rw [← hT] at W I hfold ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = v.supply (newInputs st T (rootContent st a')) := ⟨_, rfl⟩
  have he : evalAll σ u st = evalAll σ v st := by
    rw [hu]
    exact evalAll_supply v st _ newInputs_fresh
  have hcu : CoversUnder σ st a u := by
    rw [hu]
    exact coversUnder_supply _ newInputs_fresh hc
  have R : Returned st info u a a' := returned_of he (by rw [hu]; rfl) (by rw [hu]; rfl) hret
  have hinputs : ∀ n ∈ T.nodes, st.has n.name = false → ∀ old before src row,
      n.kind = .ver (.region old before src row) → u.own n.name = rootContent st a' src.root := by
    intro n hn hs old before src row hk
    rw [hu]
    exact newInputs_own I.wf v hn hs hk
  have C : Same st T u u := Same.of_kept hw I.wf.wellFormed I.rooted.adds.nodes u
  have hnames : ∀ n ∈ T.nodes, n ∈ st.nodes ∨ Prefixed info.site n.name := by
    intro n hn
    obtain ⟨new, hnodes, hnamed⟩ := W.nodes
    rw [hnodes] at hn
    exact (List.mem_append.1 hn).elim (fun h => Or.inr (hnamed n h).prefixed) Or.inl
  have hent : ∀ x, T.has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x hx
    obtain ⟨n, hn, hne⟩ := Extend.has_iff.1 hx
    rcases hnames n hn with h | h
    · exact Extend.has_iff.2 ⟨n, h, hne⟩
    · exact absurd hne (prefixed_ne_entry cf.formed.site h x)
  have hreached : Reached st u (rootContent st a') (PathAt st info u a.store) T := by
    rw [hfold]
    refine (fold_reached laws w cf (s := a.store) _ 0 st (fun _ _ => False) (Wrote.refl hw) (Reached.start w u _)
      (fun e hm => ?_) ?_).congr fun r x => ⟨fun h => h.elim False.elim id, Or.inr⟩
    · obtain ⟨t, ps, h1, h2⟩ := R.one e hm
      exact ⟨hm, t, ps, h1, h2, fun x hx p hp z hz => takes_written laws hcu hr R hm h1 h2 hx hp hz⟩
    · rw [← hfold]
      exact hinputs
  refine ⟨u, ?_, ?_, ?_, fun n hn => (hnames n hn).imp id fun h => ?_⟩
  · classical
    refine covers_after hw I.rooted I.wf W.facts hent hcu R.same (fun r => decide (∃ x, PathAt st info u a.store r x))
      (fun r hrm hex p hp => ?_) fun rv hrv => ?_
    · have hno : ¬ ∃ x, PathAt st info u a.store r.1 x := of_decide_eq_false hex
      refine reads_kept laws hcu hr R.changed (ver := r.2) hrm (fun q hq => ?_) hp
      rcases written_split r.1 hq with ⟨e, hm, x, h1, _⟩ | h
      · exact absurd ⟨x, e, hm, h1⟩ hno
      · obtain ⟨root, hne, h1, _⟩ := R.others r.1 q h
        exact ⟨root, hne, h1⟩
    · obtain ⟨o, hm, hty, hB⟩ := hreached.mem rv hrv
      have agrees := written_agrees laws hw hcu hr C hent (formal?_of_eq I.rooted.known I.rooted.names) R
        (n := rv.2) hm (I.wf.rootsVer rv hrv) hty
      rcases hB with ⟨h1, h2⟩ | h | ⟨x, p, m, h1, h2, h3, M, hT⟩
      · exact Or.inl ⟨decide_eq_false fun ⟨x, hx⟩ => h1 x hx, o, hm, h2, hty⟩
      · exact Or.inr (agrees (Or.inl h))
      · by_cases hx : ∃ y, PathAt st info u a.store rv.1 y
        · exact Or.inr (agrees (Or.inr ⟨x, p, m, h1, h2, h3, M, hT, hx⟩))
        · refine Or.inl ⟨decide_eq_false hx, o, hm, ?_, hty⟩
          rw [h1, h3, M.untouched fun y hy => hx ⟨y, hy⟩]
  · intro n _
    rw [he]
  · intro n hn hs old before src row hk
    rw [← hT] at hn
    exact hinputs n hn hs old before src row hk
  · rw [String.startsWith_string_iff]
    exact h

end Kernel
