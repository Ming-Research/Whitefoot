module

public import Whitefoot.StateProof.CallWrites.Fold

/-!
# What a root's agreement takes of a returned call

A root of the state is read through one captured value: an ordinary root's
place, or a formal's capture (`Captured`). `ordinary_after` and `formal_after`
give STATE-1's agreement of a root after the call from what its version
became, and `reads_kept` says that a root no place was written through reads
what it read, both by comparing the parts the state observes (`region_alike`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace CallWrites

open Growing Extend Writes CallReads
open Iterations (FormalParts formalParts_of)

variable {σ : StateSetting}

/-! ## A root's captured value -/

/-- `c` is the value through which the root `r` is read: its paths lead to
the places the row's entries resolve, and its contents are what the store
holds of the root. -/
structure Captured (st : State σ) (u : SValuation) (a a' : ArrivalAt σ) (r : String) (c : Held) : Prop where
  apart : Apart c
  path : ∀ ref z q, pathOf st u r ref z = some q → placeOf c q = some z
  stored : ∀ ref s x, (st.rangeSource r ref).stored (u.place r) ((st.projectionOf r).bind (contentIn (evalAll σ u st))) s =
    some x → captureContents s c = some x
  after : ownedOf (rootContent st a' r) = captureContents a'.store c

theorem path_plain {src : RangeSource} {b z : Place} {ks : List Place} {parent : Option Held} {q : Path} (hs : src.projection = none)
    (h : src.versionPath (some b) parent z = some q) : placeOf (.ref b ks) q = some z := by
  have h1 := versionPath_lands h
  rw [hs] at h1
  obtain ⟨b', hb, hz⟩ := h1
  cases hb
  exact congrArg some hz.symm

theorem path_range {src : RangeSource} {z : Place} {b : RunBase} {es ks : List Place} {c : String} {base : Option Place} {q : Path}
    (hs : src.projection = some c) (h : src.versionPath base (some (.range b es ks)) z = some q) :
    placeOf (.range b es ks) q = some z := by
  unfold RangeSource.versionPath at h
  rw [hs] at h
  dsimp only at h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  have hq : es.idxOf e :: z.path.drop e.path.length = q := Option.some.inj h
  have hc : e.covers z = true := by
    have h1 := List.find?_some he
    exact h1
  have hi : es.idxOf e < es.length := List.idxOf_lt_length_iff.2 (List.mem_of_find?_eq_some he)
  obtain ⟨r, rfl⟩ := covers_split hc
  rw [← hq]
  show es[es.idxOf e]?.map (fun p => (⟨p.root, p.path ++ (e.path ++ r).drop e.path.length⟩ : Place)) = _
  rw [List.getElem?_eq_getElem hi, List.getElem_idxOf hi, Option.map_some, List.drop_left]

theorem captured_ordinary {st : State σ} {u : SValuation} {a a' : ArrivalAt σ} {r : String} {p : Place}
    (hf : st.formal? r = none) (hu : u.place r = some p) (hp : a'.place r = some p) :
    Captured st u a a' r (.ref p) := by
  have hproj : st.projectionOf r = none := by
    unfold State.projectionOf
    rw [hf]
    rfl
  refine ⟨fun _ _ _ h => (nomatch h), fun ref z q h => ?_, fun ref s x h => ?_, ?_⟩
  · unfold pathOf at h
    rw [hu] at h
    exact path_plain (src := st.rangeSource r ref) hproj h
  · rw [hu] at h
    unfold RangeSource.stored at h
    rw [show (st.rangeSource r ref).projection = none from hproj] at h
    exact h
  · unfold rootContent
    rw [hf, hp]
    exact (ownedAt_eq _ _).symm

theorem captured_formal {st : State σ} {u : SValuation} {a a' : ArrivalAt σ} {r ver : String} {p : Place}
    {d : FormalReads} {c : Held} {ty : σ.Ty} {now : Store} (hf : st.formal? r = some d) (hu : u.place r = some p)
    (F : FormalParts st d (evalAll σ u st) a.entry now r ver p c ty) (hcap : a'.capture d = some c) :
    Captured st u a a' r c := by
  have hproj := projection_of_formal hf
  have hheld := F.held
  have hafter : ownedOf (rootContent st a' r) = captureContents a'.store c := by
    unfold rootContent
    rw [hf]
    dsimp only
    rw [hcap]
    exact ownedOf_map _
  cases hm : d.mode with
  | none =>
    rw [hm] at hproj hheld
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hproj
    cases c with
    | owned _ => cases hheld
    | range _ _ => simp [captureTyped] at hheld
    | ref b ks =>
      have hb : p = b := by
        simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at hheld
        exact hheld.1.2
      subst hb
      refine ⟨fun _ _ _ h => (nomatch h), fun ref z q h => ?_, fun ref s x h => ?_, hafter⟩
      · unfold pathOf at h
        rw [hu] at h
        exact path_plain (src := st.rangeSource r ref) hproj h
      · rw [hu] at h
        unfold RangeSource.stored at h
        rw [show (st.rangeSource r ref).projection = none from hproj] at h
        exact h
  | some mode =>
    rw [hm] at hproj hheld
    simp only [Option.isSome_some, ↓reduceIte] at hproj
    cases c with
    | owned _ => cases hheld
    | ref _ => simp [captureTyped] at hheld
    | range b es ks =>
      simp only [captureTyped, Bool.and_eq_true] at hheld
      refine ⟨fun b' es' ks' h => ?_, fun ref z q h => ?_, fun ref s x h => ?_, hafter⟩
      · cases h
        exact hheld.1.1.2
      · unfold pathOf at h
        rw [hproj, Option.bind_some, F.capture] at h
        exact path_range (src := st.rangeSource r ref) hproj h
      · rw [hproj, Option.bind_some, F.capture] at h
        unfold RangeSource.stored at h
        rw [show (st.rangeSource r ref).projection = some d.capture from hproj] at h
        exact h

/-! ## The parts of one region -/

theorem at_beyond {a : Owned} (ha : a.shape.isSome = true) {i : Nat} (h : a.partCount ≤ i) (t : Path) :
    a.at? (i :: t) = none := by
  cases a with
  | agg hp tg ps =>
    cases hg : ps.get? i with
    | none => simp [Owned.at?, hg]
    | some x =>
      have h1 := get?_lt ps i x hg
      have h2 : ps.length ≤ i := h
      omega
  | _ => simp [Owned.shape] at ha

theorem alike_beyond {a b : Owned} {part : ObservedPart} {i : Nat} {t : Path} (hs : a.shape = b.shape)
    (ha : a.shape.isSome = true) (hi : a.partCount ≤ i) (hp : part.path = i :: t) : Alike (some a) (some b) part := by
  have hi' : b.partCount ≤ i := by
    rw [← (shape_parts hs).2]
    exact hi
  have hb : b.shape.isSome = true := by
    rw [← hs]
    exact ha
  have hv : (some a).bind (fun x => x.at? part.path) = (some b).bind fun x => x.at? part.path := by
    rw [hp]
    show a.at? (i :: t) = b.at? (i :: t)
    rw [at_beyond ha hi, at_beyond hb hi']
  refine ⟨fun y hy _ => ?_, fun _ _ => hv, fun z _ _ => by rw [hv]⟩
  · rw [hp] at hy
    cases y with
    | nil => rw [shapeAt_nil, shapeAt_nil, Option.map_some, Option.map_some, hs]
    | cons j y =>
      obtain ⟨u, hu⟩ := hy
      have hj : j = i := (List.cons.inj hu).1
      rw [hj, shapeAt_some, shapeAt_some, at_beyond ha hi, at_beyond hb hi']

/-- Two contents of a formal's capture, alike at each observed part that lies
at a place, are observed alike. -/
theorem region_alike (laws : StateLaws σ) {c : Held} {ty : σ.Ty} {mode : Option RangeMode} {entry : Store} {p : Place}
    (hc : captureTyped σ ty mode entry p c = true) (i : String → Option Int) (o : ObservationPath)
    {A B : Option Owned} (hcount : ∀ b es ks, c = .range b es ks → ∃ x y, A = some x ∧ B = some y ∧ x.shape = y.shape ∧
      x.shape.isSome = true ∧ x.partCount = es.length)
    (H : ∀ part ∈ observePath σ i o [] ty A mode.isSome, ∀ z, placeOf c part.path = some z → Alike A B part) :
    observePath σ i o [] ty B mode.isSome = observePath σ i o [] ty A mode.isSome := by
  have hm := capture_mode hc
  cases c with
  | owned _ => cases hc
  | ref q ks =>
    have hm' : mode.isSome = false := hm.symm
    rw [hm'] at H ⊢
    exact observe_alike_whole laws i o ty fun part hp => H part hp _ rfl
  | range b es ks =>
    have hm' : mode.isSome = true := hm.symm
    rw [hm'] at H ⊢
    obtain ⟨x, y, rfl, rfl, hs, ha, hn⟩ := hcount b es ks rfl
    obtain ⟨_, _, _, _, hel⟩ := Iterations.range_of_mode hc hm'
    obtain ⟨el, hel⟩ := Option.isSome_iff_exists.1 hel
    refine observe_alike_range laws i o hel hs fun part hp hne => ?_
    cases hz : placeOf (.range b es ks) part.path with
    | some z => exact H part hp z hz
    | none =>
      obtain ⟨j, t, hj⟩ := List.exists_cons_of_ne_nil hne
      rw [hj] at hz
      have hnone : es[j]? = none := Option.map_eq_none_iff.1
        (show es[j]?.map (fun p => (⟨p.root, p.path ++ t⟩ : Place)) = none from hz)
      exact alike_beyond hs ha (by rw [hn]; exact List.getElem?_eq_none_iff.1 hnone) hj

/-! ## The formals of an arrival -/

/-- What an agreeing formal gives of the arrival itself. -/
theorem formal_frame {st : State σ} {a : ArrivalAt σ} {u : SValuation} (hc : CoversUnder σ st a u)
    (hr : st.formalsRooted = true) {r ver : String} (hm : (r, ver) ∈ st.roots) {d : FormalReads}
    (hf : st.formal? r = some d) {now : Store} {p : Place} {c : Held} {ty : σ.Ty}
    (F : FormalParts st d (evalAll σ u st) a.entry now r ver p c ty) :
    a.capture d = some c ∧ frozenIndex st a.entry (a.inputs d) d = frozenIndex st a.entry (evalAll σ u st) d := by
  have hpar := parameters_held hc hr hm hf
  exact ⟨(hpar d.parameter List.mem_cons_self).2.trans F.parameter,
    frozenIndex_eq (st := st) (st' := st) (d := d) a.entry fun x hx => ⟨rfl,
      StateProof.inputs_content (fun y hy => (hpar y (List.mem_cons_of_mem _ hy)).2) x hx⟩⟩

theorem mem_observed {st : State σ} {d : FormalReads} {memo memo' : List (String × Option Held)} {entry : Store}
    {ty : σ.Ty} {w : Option Owned} (hi : frozenIndex st entry memo' d = frozenIndex st entry memo d)
    {o : ObservationPath} (ho : o ∈ d.regions σ (frozenIndex st entry memo d) false) {part : ObservedPart}
    (hp : part ∈ observePath σ (fun x => frozenIndex st entry memo d (.name x)) o [] ty w d.mode.isSome) :
    part ∈ observed st d memo' entry ty w := by
  unfold observed observedEach
  rw [hi]
  exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨o, ho, rfl⟩, hp⟩

/-- A formal with a region observes something of each content. -/
theorem observed_some {st : State σ} {d : FormalReads} {memo : List (String × Option Held)} {entry : Store} {ty : σ.Ty}
    {w : Option Owned} (h : d.regions σ (frozenIndex st entry memo d) false ≠ []) :
    observedEach st d memo entry ty w ≠ [] := by
  intro h0
  unfold observedEach at h0
  dsimp only at h0
  rw [List.map_eq_nil_iff] at h0
  exact h h0

/-- A place apart from what a formal observes is apart from each part, at a
call from each that is no length an element is looked up by. -/
theorem protected_parts {st : State σ} {b : ArrivalAt σ} {d : FormalReads} {ver : String} {q : Place} {c : Held}
    {ty : σ.Ty} {k : Bool} (h : protectedApart st b d ver q false k = true) (hc : b.capture d = some c) (ht : st.tyOf ver = some ty) :
    ∀ part ∈ observed st d (b.inputs d) b.entry ty (captureContents b.store c), ∀ z, placeOf c part.path = some z →
      (k = true → part.lookup = none) → PartApart q z part := by
  intro part hp z hz hl
  unfold protectedApart at h
  rw [hc, ht] at h
  have h1 := List.all_eq_true.1 h part hp
  rw [Bool.and_eq_true] at h1
  have h2 := h1.2
  have hk : (k && part.lookup.isSome) = false := by
    cases k with
    | false => rfl
    | true =>
      rw [hl rfl]
      rfl
  rw [hk, Bool.false_or, physical_placeOf, hz] at h2
  have h3 : (if part.prefixOnly = true then !q.covers z else !z.overlaps q) = true := h2
  unfold PartApart
  split
  · rename_i hpre
    rw [ite_eq_left hpre] at h3
    simpa using h3
  · rename_i hpre
    rw [ite_eq_right hpre] at h3
    rw [overlaps_comm]
    simpa using h3

theorem placeApart_ordinary {st : State σ} {b : ArrivalAt σ} {root r ver : String} {q p : Place} {k : Bool}
    (h : PlaceApart st b root q k) (hm : (r, ver) ∈ st.roots) (hne : root ≠ r) (hf : st.formal? r = none)
    (hp : b.place r = some p) : q.overlaps p = false := by
  have h1 := List.all_eq_true.1 (show st.roots.all _ = true from h) (r, ver) hm
  have hb : (r == root) = false := by simpa using fun he : r = root => hne he.symm
  dsimp only at h1
  rw [hb, Bool.false_or, hf] at h1
  dsimp only at h1
  rw [hp] at h1
  rw [overlaps_comm]
  simpa using h1

theorem placeApart_formal {st : State σ} {b : ArrivalAt σ} {root r ver : String} {q : Place} {d : FormalReads}
    {k : Bool} (h : PlaceApart st b root q k) (hm : (r, ver) ∈ st.roots) (hne : root ≠ r) (hf : st.formal? r = some d) :
    protectedApart st b d ver q false k = true := by
  have h1 := List.all_eq_true.1 (show st.roots.all _ = true from h) (r, ver) hm
  have hb : (r == root) = false := by simpa using fun he : r = root => hne he.symm
  dsimp only at h1
  rw [hb, Bool.false_or, hf] at h1
  exact h1

/-- The physical comparisons of a call, before typing the parts the callee
left. Lookup words have a separate comparison of index admission. -/
structure PhysicalApart (st : State σ) (a : ArrivalAt σ) (root : String) (q : Place) : Prop where
  ordinary : ∀ {r ver p}, (r, ver) ∈ st.roots → root ≠ r → st.formal? r = none →
    a.place r = some p → q.overlaps p = false
  formal : ∀ {r ver d c ty}, (r, ver) ∈ st.roots → root ≠ r → st.formal? r = some d →
    a.capture d = some c → st.tyOf ver = some ty →
    ∀ part ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store c), ∀ z,
      placeOf c part.path = some z → part.lookup = none → PartApart q z part

theorem PhysicalApart.of_place {st : State σ} {a : ArrivalAt σ} {root : String} {q : Place}
    (apart : PlaceApart st a root q true) : PhysicalApart st a root q where
  ordinary mem ne hd hp := placeApart_ordinary apart mem ne hd hp
  formal mem ne hd cap ty part seen z at_ none_ :=
    protected_parts (placeApart_formal apart mem ne hd) cap ty part seen z at_ fun _ => none_

/-- Putting typing back gives the original check even for a lookup word
whose physical location the call was allowed to change. -/
theorem PhysicalApart.place {st : State σ} {a : ArrivalAt σ} {root : String} {q : Place}
    (apart : PhysicalApart st a root q) (typed : StoreTyped σ st a) : PlaceApart st a root q true := by
  unfold PlaceApart placeApart
  refine List.all_eq_true.2 fun ⟨r, ver⟩ mem => ?_
  dsimp only
  by_cases eq : r = root
  · simp only [eq, beq_self_eq_true, Bool.true_or]
  have ne := Ne.symm eq
  rw [show (r == root) = false by simpa using eq, Bool.false_or]
  cases hd : st.formal? r with
  | none =>
    cases hp : a.place r with
    | none => rfl
    | some p => simp only [Option.all_some, overlaps_comm p q, apart.ordinary mem ne hd hp, Bool.not_false]
  | some d =>
    unfold StoreTyped storeTyped at typed
    have good := List.all_eq_true.1 typed (r, ver) mem
    dsimp only at good
    rw [Bool.and_eq_true, hd] at good
    have all := good.2
    dsimp only at all ⊢
    unfold protectedApart
    cases cap : a.capture d <;> cases ty : st.tyOf ver <;> rw [cap, ty] at all
    · cases all
    · cases all
    · cases all
    rename_i c t
    dsimp only at all ⊢
    refine List.all_eq_true.2 fun part seen => ?_
    have ok : part.typed = true := List.all_eq_true.1 (Bool.and_eq_true_iff.mp all).2 part seen
    rw [ok, Bool.true_and, Bool.true_and, physical_placeOf]
    cases hl : part.lookup with
    | some _ => rfl
    | none =>
      cases hz : placeOf c part.path with
      | none => rfl
      | some z =>
        have sep := apart.formal mem ne hd cap ty part seen z hz hl
        change (if part.prefixOnly then !q.covers z else !z.overlaps q) = true
        cases pre : part.prefixOnly with
        | true => simp only [↓reduceIte, partApart_covers sep, Bool.not_false]
        | false =>
          rw [overlaps_comm z q]
          simp only [Bool.false_eq_true, ↓reduceIte, partApart_overlaps sep pre, Bool.not_false]

theorem Changed.ordinary {W : Place → Prop} {s t : Store} (C : Changed W s t) {z : Place}
    (h : ∀ q, W q → q.covers z = false) : ordinaryNode (ownedAt t z) = ordinaryNode (ownedAt s z) := by
  by_cases hit : ∃ q, W q ∧ z.covers q = true
  · obtain ⟨q, hw, hc⟩ := hit
    have ne : z ≠ q := by
      rintro rfl
      exact Bool.false_ne_true ((h _ hw).symm.trans (covers_self _))
    rcases C.above q hw z hc ne h with ⟨_, _, _, _, hs, ht, _⟩ | ⟨_, _, hs, ht, _⟩ <;>
      rw [hs, ht] <;> rfl
  · rw [C.value fun q hw => ?_]
    unfold Place.overlaps
    rw [h q hw, Bool.false_or]
    exact Bool.eq_false_iff.mpr fun hz => hit ⟨q, hw, hz⟩

theorem lookupParents_iff {s t : Store} {z : Place} :
    lookupParents s t z = true ↔ ∀ q : Place, q.covers z = true → q ≠ z →
      ordinaryNode (ownedAt t q) = ordinaryNode (ownedAt s q) := by
  unfold lookupParents
  rw [List.all_eq_true]
  constructor
  · intro all q cov ne
    obtain ⟨root, pre⟩ := covers_iff.mp cov
    have eq : (⟨z.root, z.path.take q.path.length⟩ : Place) = q := by
      rw [root, ← List.prefix_iff_eq_take.mp pre]
    have lt : q.path.length < z.path.length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [List.take_of_length_le h] at eq
      exact ne eq.symm
    have same := all _ (List.mem_range.mpr lt)
    dsimp only at same
    rw [eq] at same
    exact beq_iff_eq.mp same
  · intro keep i hi
    apply beq_iff_eq.mpr
    refine keep _ (covers_iff.mpr ⟨rfl, List.take_prefix _ _⟩) ?_
    intro eq
    have len := congrArg (fun p : Place => p.path.length) eq
    simp only [List.length_take] at len
    have := List.mem_range.mp hi
    omega

/-- An element a formal looks up is found after a call where it was before, but
where the call writes the length through the formal's own root. -/
theorem lookup_kept {st : State σ} {a a' : ArrivalAt σ} {written : List (String × Place)}
    (h : lookupsKept st a a' written = true) {r ver : String} (hm : (r, ver) ∈ st.roots) {d : FormalReads}
    (hf : st.formal? r = some d) {c : Held} {ty : σ.Ty} (hcap : a.capture d = some c) (hty : st.tyOf ver = some ty)
    {part : ObservedPart} (hp : part ∈ observed st d (a.inputs d) a.entry ty (captureContents a'.store c)) {z : Place}
    (hz : placeOf c part.path = some z) (hl : part.lookup.isSome = true) :
    (∃ y, (r, y) ∈ written ∧ y.covers z = true) ∨
      (Alike (captureContents a.store c) (captureContents a'.store c) part ∧ lookupParents a.store a'.store z = true) := by
  have h1 := List.all_eq_true.1 (show st.roots.all _ = true from h) (r, ver) hm
  dsimp only at h1
  rw [hf, Option.all_some, hcap, hty] at h1
  have h2 := List.all_eq_true.1 (show (observed st d (a.inputs d) a.entry ty (captureContents a'.store c)).all _ = true
    from h1) part hp
  have hn : part.lookup.isNone = false := by
    cases hk : part.lookup with
    | none => exact not_marked hk hl
    | some _ => rfl
  rw [hn, Bool.false_or, physical_placeOf, hz, Option.all_some, Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · obtain ⟨⟨r', y⟩, hy, h3⟩ := List.any_eq_true.1 h2
    rw [Bool.and_eq_true, beq_iff_eq] at h3
    have h4 : r' = r := h3.1
    exact .inl ⟨y, h4 ▸ hy, h3.2⟩
  · obtain ⟨alike, parents⟩ := Bool.and_eq_true_iff.mp h2
    exact .inr ⟨alike_of_partAlike alike, parents⟩

/-! ## A root no place is written through -/

/-- A root every written place is apart from reads what it read, where its
elements are found as they were. -/
theorem reads_kept (laws : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ} {u : SValuation} (hc : CoversUnder σ st a u)
    (hr : st.formalsRooted = true) {W : Place → Prop} (C : Changed W a.store a'.store) {r ver : String}
    (hs : a.sameBut a') {written : List (String × Place)} (hk : lookupsKept st a a' written = true)
    (hno : ∀ y, (r, y) ∉ written)
    (hm : (r, ver) ∈ st.roots) (hf : ∀ q, W q → ∃ root, root ≠ r ∧ PhysicalApart st a' root q) {p : Place}
    (hp : a.place r = some p) :
    match st.formal? r with
    | none => a'.store.get? p = a.store.get? p
    | some d => ∀ h ty, contentIn (evalAll σ u st) d.capture = some h → st.tyOf (entryVerName r) = some ty →
        observedEach st d (evalAll σ u st) a.entry ty (captureContents a'.store h) =
          observedEach st d (evalAll σ u st) a.entry ty (captureContents a.store h) ∧
        ordinaryParents (captureContents a'.store h) (observedEach st d (evalAll σ u st) a.entry ty (captureContents a.store h)) =
          ordinaryParents (captureContents a.store h) (observedEach st d (evalAll σ u st) a.entry ty (captureContents a.store h)) ∧
        ((∀ b es ks, h ≠ .range b es ks) → observedEach st d (evalAll σ u st) a.entry ty (captureContents a.store h) ≠ [] →
          (captureContents a'.store h).isSome = (captureContents a.store h).isSome ∧
          ∀ t : σ.Ty, (captureContents a'.store h).all (fun w => inTypeRange σ (.owned w) t) =
            (captureContents a.store h).all (fun w => inTypeRange σ (.owned w) t)) := by
  obtain ⟨p1, hp1, hag⟩ := hc.2.2.2.1 (r, ver) hm
  have hp1' : a.place r = some p1 := hp1
  rw [hp] at hp1'
  cases hp1'
  unfold RootAgreement at hag
  cases hfo : st.formal? r with
  | none =>
    dsimp only
    refine C.frame p fun q hq => ?_
    obtain ⟨root, hne, h⟩ := hf q hq
    exact h.ordinary hm hne hfo (by rw [hs.2.1]; exact hp)
  | some d =>
    rw [hfo] at hag
    dsimp only at hag ⊢
    intro h ty hcap hty
    obtain ⟨c, ty', F⟩ := formalParts_of laws hag
    rw [F.capture] at hcap
    cases hcap
    rw [F.entryTy] at hty
    cases hty
    obtain ⟨hacap, hidx⟩ := formal_frame hc hr hm hfo F
    have hacap' : a'.capture d = some h := by
      unfold ArrivalAt.capture at hacap ⊢
      rw [hs.1, hs.2.1]
      exact hacap
    have hin' : a'.inputs d = a.inputs d := by
      unfold ArrivalAt.inputs
      rw [hs.1, hs.2.1]
    have hapart : ∀ q, W q → ∀ part ∈ observed st d (a.inputs d) a.entry ty (captureContents a'.store h), ∀ z,
        placeOf h part.path = some z → part.lookup = none → PartApart q z part := by
      intro q hq part hpart z hz hl
      obtain ⟨root, hne, hap⟩ := hf q hq
      refine hap.formal hm hne hfo hacap' F.verTy part ?_ z hz hl
      rw [hin', hs.1]
      exact hpart
    have same : observedEach st d (evalAll σ u st) a.entry ty (captureContents a'.store h) =
        observedEach st d (evalAll σ u st) a.entry ty (captureContents a.store h) := by
      unfold observedEach
      dsimp only
      apply List.map_congr_left
      intro o ho
      refine (region_alike laws F.held _ o (fun b es ks he => ?_) fun part hpart z hz => ?_).symm
      · subst he
        exact ⟨_, _, rfl, rfl, by
          show some (false, 0, (projectSlots a'.store es).length) = some (false, 0, (projectSlots a.store es).length)
          rw [projectSlots_length, projectSlots_length], rfl, projectRange_count _ _⟩
      · have hpart' := mem_observed hidx ho hpart
        cases hl : part.lookup with
        | none => exact (alike_kept C hz hl fun q hq => hapart q hq part hpart' z hz hl).symm
        | some k =>
          rcases lookup_kept hk hm hfo hacap F.verTy hpart' hz (by rw [hl]; rfl) with ⟨y, hy, _⟩ | h
          · exact absurd hy (hno y)
          · exact h.1.symm
    refine ⟨same, ?_, fun hnr hne => ?_⟩
    · refine ordinaryParents_store fun ps hp part mem z hz q cov ne => ?_
      rw [← same] at hp
      have seen : part ∈ observed st d (a.inputs d) a.entry ty (captureContents a'.store h) := by
        unfold observed observedEach
        rw [hidx]
        exact List.mem_flatten.mpr ⟨ps, hp, mem⟩
      rw [physical_placeOf] at hz
      cases hl : part.lookup with
      | none =>
        refine C.ordinary fun w hw => Bool.eq_false_iff.mpr fun over => ?_
        obtain ⟨r1, p1⟩ := covers_iff.mp over
        obtain ⟨r2, p2⟩ := covers_iff.mp cov
        have off := partApart_covers (hapart w hw part seen z hz hl)
        exact Bool.false_ne_true (off.symm.trans (covers_iff.mpr ⟨r2.trans r1, p1.trans p2⟩))
      | some _ =>
        rcases lookup_kept hk hm hfo hacap F.verTy seen hz (by rw [hl]; rfl) with ⟨y, hy, _⟩ | kept
        · exact absurd hy (hno y)
        · exact lookupParents_iff.mp kept.2 q cov ne
    · cases h with
      | owned _ =>
        have hheld := F.held
        cases hheld
      | range b es ks => exact absurd rfl (hnr b es ks)
      | ref q ks =>
        have hmode : d.mode.isSome = false := (capture_mode F.held).symm
        obtain ⟨parts, hparts⟩ := List.exists_mem_of_ne_nil _ hne
        unfold observedEach at hparts
        dsimp only at hparts
        obtain ⟨o, ho, _⟩ := List.mem_map.1 hparts
        obtain ⟨part, hpart, hl, _⟩ := observe_head
          (fun x => frozenIndex st a.entry (evalAll σ u st) d (.name x)) o [] ty (captureContents a'.store (.ref q ks))
        refine C.ranged (σ := σ) (z := q) fun w hw => ?_
        have h1 := hapart w hw part (mem_observed hidx ho (by rw [hmode]; exact hpart))
          ⟨q.root, q.path ++ part.path⟩ rfl hl
        have h2 := partApart_covers h1
        cases hcq : w.covers q with
        | false => rfl
        | true =>
          obtain ⟨a1, a2⟩ := covers_iff.1 hcq
          have h3 : w.covers ⟨q.root, q.path ++ part.path⟩ = true :=
            covers_iff.2 ⟨a1, a2.trans (List.prefix_append _ _)⟩
          rw [h2] at h3
          cases h3


/-! ## A root after the call -/

theorem owned_of_some {h : Option Held} {p : Owned} (e : ownedOf h = some p) : h = some (.owned p) := by
  cases h with
  | none => cases e
  | some x =>
    cases x with
    | owned w => exact congrArg (fun o : Option Owned => o.map Held.owned) e
    | ref _ => cases e
    | range _ _ => cases e

/-- An ordinary root agrees with the store after the call where its version
holds what the store holds at its place. -/
theorem ordinary_after {st S : State σ} {a a' : ArrivalAt σ} {u : SValuation} (hs : a.sameBut a')
    (hc : CoversUnder σ st a u) (C : Same st S u u)
    (hent : ∀ x, S.has (entryVerName x) = true → st.has (entryVerName x) = true) {r o n : String} {p : Place}
    (hm : (r, o) ∈ st.roots) (hf : st.formal? r = none) (hfS : S.formal? r = none) (hp : a.place r = some p)
    (htyped : StoreTyped σ st a') (hoh : st.has o = true) (ht : S.tyOf n = S.tyOf o)
    (hcon : a'.store.get? p = contentIn (evalAll σ u S) n) :
    RootAgreement S (evalAll σ u S) a'.entry a'.store r n p := by
  obtain ⟨e1, e2, _, _⟩ := hs
  obtain ⟨p1, hp1, hag⟩ := hc.2.2.2.1 (r, o) hm
  have hp1' : a.place r = some p1 := hp1
  rw [hp] at hp1'
  cases hp1'
  unfold RootAgreement at hag ⊢
  rw [hf] at hag
  rw [hfS]
  dsimp only at hag ⊢
  refine ⟨hcon, fun h ty hg hty => ?_, fun hh => ?_⟩
  · rw [ht, C.types o hoh] at hty
    exact typed_of_storeTyped htyped hm hf (by rw [e2]; exact hp) hg hty
  · have hh' := hent r hh
    obtain ⟨h4, h5⟩ := hag.2.2 hh'
    rw [e1, C.content _ hh', C.types _ hh']
    exact ⟨h4, h5⟩

/-- The store check uses the same capture and frozen inputs after the call. -/
theorem parents_after {st : State σ} {a a' : ArrivalAt σ} (hs : a.sameBut a')
    {r o : String} {d : FormalReads} {c : Held} {ty : σ.Ty} (hm : (r, o) ∈ st.roots) (hf : st.formal? r = some d)
    (hcap : a.capture d = some c) (hty : st.tyOf o = some ty) (htyped : StoreTyped σ st a') :
    ordinaryParents (captureContents a'.store c)
      (observedEach st d (a.inputs d) a.entry ty (captureContents a'.store c)) = true := by
  have all := List.all_eq_true.mp (show st.roots.all _ = true from htyped) (r, o) hm
  have cap : a'.capture d = some c := by
    unfold ArrivalAt.capture at hcap ⊢
    rw [hs.1, hs.2.1]
    exact hcap
  have inputs : a'.inputs d = a.inputs d := by
    unfold ArrivalAt.inputs
    rw [hs.1, hs.2.1]
  simp only [hf, cap, hty, Bool.and_eq_true] at all
  have actual := all.2.1
  rw [inputs, hs.1] at actual
  exact actual

/-- The parts a formal observes after the call are values of their types. -/
theorem typed_after {st : State σ} {a a' : ArrivalAt σ} {memo : List (String × Option Held)} (hs : a.sameBut a')
    {r o : String} {d : FormalReads} {c : Held} {ty : σ.Ty} (hm : (r, o) ∈ st.roots) (hf : st.formal? r = some d)
    (hcap : a.capture d = some c) (hidx : frozenIndex st a.entry (a.inputs d) d = frozenIndex st a.entry memo d)
    (hty : st.tyOf o = some ty) (htyped : StoreTyped σ st a') {reg : ObservationPath}
    (hreg : reg ∈ d.regions σ (frozenIndex st a.entry memo d) false) {part : ObservedPart}
    (hp : part ∈ observePath σ (fun x => frozenIndex st a.entry memo d (.name x)) reg [] ty
      (captureContents a'.store c) d.mode.isSome) : part.typed = true := by
  obtain ⟨e1, e2, _, _⟩ := hs
  have h1 := List.all_eq_true.1 (show st.roots.all _ = true from htyped) (r, o) hm
  have hcap' : a'.capture d = some c := by
    unfold ArrivalAt.capture at hcap ⊢
    rw [e1, e2]
    exact hcap
  have hin' : a'.inputs d = a.inputs d := by
    unfold ArrivalAt.inputs
    rw [e1, e2]
  simp only [hf, hcap', hty, Bool.and_eq_true] at h1
  rw [hin', e1] at h1
  exact List.all_eq_true.1 h1.2.2 part (mem_observed hidx hreg hp)

/-- An entry that names the whole referent names no window part. -/
theorem reached_whole {r : RowRegion} {ev : Term → Option Int} (h : r.reached.region ev = []) : r.reached = r := by
  unfold RowRegion.reached at h ⊢
  split at h
  · simp [RowRegion.region] at h
  · rfl

/-- A referent the row writes whole holds a value of its type's range after
the call: the declared write above it is of contents, since no measure is a
whole value, and the function observes what it declares it writes. -/
theorem whole_range (laws : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ} {u : SValuation}
    (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (hs : a.sameBut a') {r o : String}
    (hm : (r, o) ∈ st.roots) {d : FormalReads} (hf : st.formal? r = some d) {p0 : Place} {c : Held} {ty : σ.Ty}
    (F : FormalParts st d (evalAll σ u st) a.entry a.store r o p0 c ty) (hnr : ∀ b es ks, c ≠ .range b es ks) {z : Place}
    (hz : placeOf c [] = some z) (hat : attributedWrite st a r z = true) (htyped : StoreTyped σ st a') {p : Owned}
    (hp : captureContents a'.store c = some p) : inTypeRange σ (.owned p) ty = true := by
  obtain ⟨hcap, hidx⟩ := formal_frame hc hr hm hf F
  cases c with
  | owned _ =>
    have hheld := F.held
    cases hheld
  | range b es ks => exact absurd rfl (hnr b es ks)
  | ref q ks =>
    have hmode : d.mode.isSome = false := (capture_mode F.held).symm
    have hz' : z = ⟨q.root, q.path ++ []⟩ := (Option.some.inj hz).symm
    rw [hz'] at hat
    unfold attributedWrite at hat
    cases hrv : st.rootVer r with
    | none => simp [hf, hcap, hrv] at hat
    | some o1 =>
      obtain ⟨p1, _, hag⟩ := hc.2.2.2.1 (r, o1) (mem_of_lookup _ hrv)
      unfold RootAgreement at hag
      rw [hf] at hag
      dsimp only at hag
      obtain ⟨c1, ty1, F1⟩ := formalParts_of laws hag
      have hty1 : ty1 = ty := Option.some.inj (F1.entryTy.symm.trans F.entryTy)
      have ht1 : st.tyOf o1 = some ty := by
        rw [← hty1]
        exact F1.verTy
      simp only [hf, hcap, hrv, Option.bind_some, ht1, hidx, Bool.false_eq_true, ite_false] at hat
      obtain ⟨row, hrow, h1⟩ := List.any_eq_true.1 hat
      rw [Bool.and_eq_true] at h1
      have h2 := h1.2
      cases hpl : row.reached.places σ (fun x => frozenIndex st a.entry (evalAll σ u st) d (.name x)) ty (.ref q ks)
          (captureContents a.store (.ref q ks)) with
      | none =>
        rw [hpl] at h2
        simp at h2
      | some ps =>
        rw [hpl] at h2
        obtain ⟨y, hy, hcov⟩ := List.any_eq_true.1
          (show ps.any (fun y => y.covers ⟨q.root, q.path ++ []⟩) = true from h2)
        have hpl' : ((guard ((row.reached.parts σ (fun x => frozenIndex st a.entry (evalAll σ u st) d (.name x)) ty
            (captureContents a.store (.ref q ks)) false).all (fun part => part.typed && part.backed) = true) :
              Option Unit).bind fun _ => ((row.reached.parts σ (fun x => frozenIndex st a.entry (evalAll σ u st) d (.name x)) ty
            (captureContents a.store (.ref q ks)) false).filter fun part => !part.support).mapM
              (physicalObservation (.ref q ks))) = some ps := hpl
        obtain ⟨_, _, hmap⟩ := Option.bind_eq_some_iff.1 hpl'
        obtain ⟨part, hpart, hphys⟩ := Extend.mapM_mem _ hmap y hy
        obtain ⟨hin, hsup⟩ := List.mem_filter.1 hpart
        rw [physical_placeOf] at hphys
        have hy' : y = ⟨q.root, q.path ++ part.path⟩ := (Option.some.inj hphys).symm
        have hpath : part.path = [] := by
          rw [hy'] at hcov
          exact List.prefix_nil.1 ((List.prefix_append_right_inj q.path).1 (covers_iff.1 hcov).2)
        have hwhole : row.reached.region (frozenIndex st a.entry (evalAll σ u st) d) = [] :=
          terminal_whole laws (fun x => frozenIndex st a.entry (evalAll σ u st) d (.name x)) _ [] ty _ part hin
            (by simpa using hsup) hpath
        rw [reached_whole hwhole] at hwhole
        have hreg : row.region (frozenIndex st a.entry (evalAll σ u st) d) ∈
            d.regions σ (frozenIndex st a.entry (evalAll σ u st) d) false := by
          unfold FormalReads.regions
          dsimp only
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨row, ?_, rfl⟩))
          exact List.mem_append_right _ hrow
        rw [hwhole] at hreg
        have h3 : (captureContents a'.store (.ref q ks)).all (fun x => typedHeld σ (.owned x) ty) = true :=
          typed_after hs hm hf hcap hidx F.verTy htyped hreg (part :=
            { path := [], value := captureContents a'.store (.ref q ks),
              typed := (captureContents a'.store (.ref q ks)).all fun x => typedHeld σ (.owned x) ty })
            (by rw [hmode, observe_nil]; exact List.mem_cons_self)
        rw [hp] at h3
        exact inTypeRange_of_typedHeld h3

/-- A formal root agrees with the store after the call where its version is
observed as the store is. -/
theorem formal_after (laws : StateLaws σ) {st S : State σ} {a a' : ArrivalAt σ} {u : SValuation}
    (hw : st.WellFormed = true) (hs : a.sameBut a') (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true)
    (C : Same st S u u) {r o n : String} {p : Place} {d : FormalReads} {c : Held} {ty : σ.Ty} (hm : (r, o) ∈ st.roots)
    (hf : st.formal? r = some d) (hfS : S.formal? r = some d)
    (F : FormalParts st d (evalAll σ u st) a.entry a.store r o p c ty) (hnv : S.isVer n = true)
    (hnt : S.tyOf n = some ty) (htyped : StoreTyped σ st a')
    (hcount : ∀ b es ks, c = .range b es ks → ∃ w, contentValue (evalAll σ u S) n = some w ∧ w.partCount = es.length)
    (hplain : (∀ b es ks, c ≠ .range b es ks) → d.regions σ (frozenIndex st a.entry (evalAll σ u st) d) false ≠ [] →
      (contentValue (evalAll σ u S) n).isSome = (captureContents a'.store c).isSome ∧
        (contentValue (evalAll σ u S) n).all (fun w => inTypeRange σ (.owned w) ty) = true ∧
        (captureContents a'.store c).all (fun w => inTypeRange σ (.owned w) ty) = true)
    (parents : ordinaryParents (contentValue (evalAll σ u S) n)
      (observedEach st d (a.inputs d) a.entry ty (captureContents a'.store c)) = true)
    (hobs : ∀ reg ∈ d.regions σ (frozenIndex st a.entry (evalAll σ u st) d) false,
      observePath σ (fun x => frozenIndex st a.entry (evalAll σ u st) d (.name x)) reg [] ty
          (captureContents a'.store c) d.mode.isSome =
        observePath σ (fun x => frozenIndex st a.entry (evalAll σ u st) d (.name x)) reg [] ty
          (contentValue (evalAll σ u S) n) d.mode.isSome) :
    RootAgreement S (evalAll σ u S) a'.entry a'.store r n p := by
  have e1 := hs.1
  have hpar := parameters_held hc hr hm hf
  obtain ⟨hcap, hidx⟩ := formal_frame hc hr hm hf F
  obtain ⟨hent, hcapv⟩ := wf_known hw (r, d) (known_of_formal hf)
  have hentH : st.has (entryVerName r) = true := has_of_isVer hent
  have hcapH : st.has d.capture = true := has_of_isVal hcapv
  have hidxS : frozenIndex S a.entry (evalAll σ u S) d = frozenIndex st a.entry (evalAll σ u st) d :=
    frozenIndex_eq (st := S) (st' := st) (d := d) a.entry fun x hx =>
      ⟨C.types _ (hpar x (List.mem_cons_of_mem _ hx)).1, C.content _ (hpar x (List.mem_cons_of_mem _ hx)).1⟩
  have hobsS : ∀ w, observedEach S d (evalAll σ u S) a.entry ty w = observedEach st d (evalAll σ u st) a.entry ty w :=
    fun w => by simp only [observedEach, hidxS]
  unfold RootAgreement
  rw [hfS]
  dsimp only
  refine FormalParts.agreement laws (c := c) (ty := ty) ⟨?_, ?_, hnt, ?_, hnv, ?_, ?_, ?_, hcount,
    fun hnr hne => hplain hnr fun h0 => hne ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.content _ hcapH]
    exact F.capture
  · rw [C.types _ hentH]
    exact F.entryTy
  · exact C.isVer _ hent
  · rw [C.content _ (hpar d.parameter List.mem_cons_self).1]
    exact F.parameter
  · rw [e1]
    exact F.held
  · rw [e1, C.value hentH]
    exact F.snapshot
  · rw [e1, hobsS]
    simp only [observedEach, h0, List.map_nil]
  · intro ps hps part hp
    rw [e1, hobsS] at hps
    unfold observedEach at hps
    dsimp only at hps
    obtain ⟨reg, hreg, he⟩ := List.mem_map.1 hps
    rw [← he] at hp
    exact typed_after hs hm hf hcap hidx F.verTy htyped hreg hp
  · rw [e1, hobsS, hobsS]
    exact List.map_congr_left hobs
  · have actual := parents_after hs hm hf hcap F.verTy htyped
    rw [e1, hobsS]
    unfold observedEach at actual
    rw [hidx] at actual
    exact actual
  · rw [e1, hobsS]
    have same : observedEach st d (evalAll σ u st) a.entry ty (captureContents a'.store c) =
        observedEach st d (evalAll σ u st) a.entry ty (contentValue (evalAll σ u S) n) :=
      List.map_congr_left hobs
    rw [← same]
    unfold observedEach at parents
    rw [hidx] at parents
    exact parents

/-! ## The coverage after the call -/

/-- `CoversUnder` after a change of the store, where each root of the new
state keeps a content it had and its reads, or agrees with the store after
the change by itself. -/
theorem covers_after {st S : State σ} {a a' : ArrivalAt σ} {u : SValuation} (hw : st.WellFormed = true)
    (R : Rooted st S) (hS : WF S) (facts : S.facts = st.facts)
    (hent : ∀ x, S.has (entryVerName x) = true → st.has (entryVerName x) = true) (hc : CoversUnder σ st a u)
    (hsame : a.sameBut a') (except : String → Bool) (hread : ReadsKept st (evalAll σ u st) a a' except)
    (each : ∀ rv ∈ S.roots, (except rv.1 = false ∧ ∃ o, (rv.1, o) ∈ st.roots ∧
        contentIn (evalAll σ u S) rv.2 = contentIn (evalAll σ u S) o ∧ S.tyOf rv.2 = S.tyOf o) ∨
      ∃ p0, a'.place rv.1 = some p0 ∧ RootAgreement S (evalAll σ u S) a'.entry a'.store rv.1 rv.2 p0) :
    CoversUnder σ S a' u := by
  obtain ⟨e1, e2, e3, e4⟩ := hsame
  have hwS := hS.wellFormed
  obtain ⟨x1, x2, x3, x4, x5⟩ := storeChange σ st a a' u u except hw hc rfl (hc.2.1.trans e2.symm) rfl e1 e3
    (fun r _ => by rw [e2]) e4 hread
  refine ⟨x1, x2, ?_, ?_, factsHold_grow u hw hwS R.adds.nodes x5 fun f hf => Or.inl (by rw [← facts]; exact hf)⟩
  · intro e he
    rw [R.adds.joins] at he
    exact x3 e he
  · intro rv hrv
    rcases each rv hrv with ⟨hr, o, hm, h1, h2⟩ | h
    · obtain ⟨p, hp, hag⟩ := x4 (rv.1, o) hm hr
      refine ⟨p, hp, ?_⟩
      have g := rootAgreement_grow u hw hwS R.adds.nodes hent (formal?_of_eq R.known R.names rv.1) hm hag
      exact rootAgreement_version h1 h2
        ((hS.rootsVer rv hrv).trans (R.adds.kept.isVer (wf_rootVer hw (rv.1, o) hm)).symm) g
    · exact h

end CallWrites
end StateProof
end Kernel
