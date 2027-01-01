module

public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.DescribeProof.HeldReferences.Resolved

/-!
# What others do while an activation stands at a point

Another strand changes no place the activation's state covers (`Untouched`), and makes no
reference of the activation valid (`Reader.ValidFrom`). A target's path and what a part is
taken of are walked from such places (`target_shared`), so each reference keeps its target
(`alive_settled`). A valuation that covers the later arrival covers the earlier one too,
as what a referent's place was at entry is no valuation's to say (`covers_before`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing ReferencesSelect

variable {σ : StateSetting}

/-! ## Stores alike at what a state covers -/

/-- Two stores hold the same at each of the places and below them. -/
def Shared (cov : List Place) (s t : Store) : Prop :=
  ∀ y ∈ cov, ∀ x : Place, y.covers x = true → ownedAt t x = ownedAt s x

theorem Shared.symm {cov : List Place} {s t : Store} (h : Shared cov s t) : Shared cov t s :=
  fun y mem x over => (h y mem x over).symm

theorem shared_of_get {cov : List Place} {s t : Store} (same : ∀ y ∈ cov, s.get? y = t.get? y) : Shared cov s t := by
  intro y mem x over
  obtain ⟨root, d, eq⟩ := covers_iff.1 over
  obtain ⟨yr, yp⟩ := y
  obtain ⟨xr, xp⟩ := x
  dsimp only at root eq
  subst root
  subst eq
  unfold ownedAt
  rw [PlaceFrame.get?_below (same _ mem) d]

/-- What a root's paths start from is covered. -/
theorem parent_inside {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {r ver : String}
    {p : Place} {parent : Held} (hr : st.rootVer r = some ver) (hp : v.place r = some p)
    (hb : parentIn (evalAll σ v st) (st.projectionOf r) p = some parent) :
    ∀ y ∈ heldPlaces parent, y ∈ coverPlaces σ st v a := by
  have mem := mem_of_lookup _ hr
  have at_ : a.place r = some p := by rw [← cover.2.1]; exact hp
  intro y my
  refine cover_mem.2 ⟨r, ver, mem, ?_⟩
  cases formal : st.formal? r with
  | none =>
    have proj : st.projectionOf r = none := by
      unfold State.projectionOf
      rw [formal]
      rfl
    rw [proj] at hb
    obtain rfl := Option.some.inj hb
    rw [List.mem_singleton.1 my]
    exact .inl ⟨rfl, at_⟩
  | some d =>
    obtain ⟨p', h, ty, place, content, _, typed⟩ := formal_captured cover mem formal
    obtain rfl := Option.some.inj (at_.symm.trans place)
    refine .inr ⟨d, h, rfl, content, ?_⟩
    have proj := projection_of_formal formal
    cases mode : d.mode with
    | some m =>
      rw [mode] at proj
      rw [proj] at hb
      have hb : contentIn (evalAll σ v st) d.capture = some parent := hb
      obtain rfl := Option.some.inj (content.symm.trans hb)
      exact my
    | none =>
      rw [mode] at proj typed
      rw [proj] at hb
      obtain rfl := Option.some.inj hb
      cases h with
      | owned _ => cases typed
      | range _ _ _ => simp [captureTyped] at typed
      | ref q ks =>
        simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
        rw [← typed.1.2]
        exact my

theorem inside_covered {st : State σ} {v : SValuation} {tg : RefTarget} {p q : Place} {parent : Held}
    (hb : parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent) (inside : Inside st tg p parent q) :
    ∃ y ∈ heldPlaces parent, y.covers q = true := by
  obtain ⟨k, path⟩ := Option.isSome_iff_exists.1 inside
  have lands : LandsFrom (st.projectionOf tg.root) (some p) (some parent) q k := versionPath_lands path
  cases proj : st.projectionOf tg.root with
  | none =>
    rw [proj] at hb lands
    obtain rfl := Option.some.inj hb
    obtain ⟨b, eq, rfl⟩ := lands
    cases eq
    exact ⟨p, List.mem_cons_self, covers_append p k⟩
  | some c =>
    rw [proj] at lands
    obtain ⟨b, es, ks, i, e, tail, eq, at_, _, rfl⟩ := lands
    obtain rfl := Option.some.inj eq
    exact ⟨e, List.mem_of_getElem? at_, covers_append e tail⟩

theorem selected_shared {s t : Store} {g : Held} (same : ∀ y ∈ heldPlaces g, ownedAt t y = ownedAt s y)
    {idx : String → Option Int} {ty : σ.Ty} {path : SPath} :
    selectedPlace σ t idx ty g path = selectedPlace σ s idx ty g path := by
  have one : ∀ (y : Place) (ks : List Place) (ty : σ.Ty) (path : SPath), ownedAt t y = ownedAt s y →
      selectedPlace σ t idx ty (.ref y ks) path = selectedPlace σ s idx ty (.ref y ks) path := by
    intro y ks ty path eq
    unfold selectedPlace
    dsimp only
    rw [eq]
  cases g with
  | owned w => simp [selectedPlace]
  | ref y ks => exact one y ks ty path (same y List.mem_cons_self)
  | range b es ks =>
    refine Option.ext fun q => selected_run.trans (Iff.trans ?_ selected_run.symm)
    constructor
    · rintro ⟨i, rest, z, el, e, h1, h2, h3, h4, h5, h6⟩
      exact ⟨i, rest, z, el, e, h1, h2, h3, h4, h5, (one e [] el rest (same e (List.mem_of_getElem? h5))).symm.trans h6⟩
    · rintro ⟨i, rest, z, el, e, h1, h2, h3, h4, h5, h6⟩
      exact ⟨i, rest, z, el, e, h1, h2, h3, h4, h5, (one e [] el rest (same e (List.mem_of_getElem? h5))).trans h6⟩

/-- A target is walked from places the state covers. -/
theorem target_shared {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {s t : Store}
    (same : Shared (coverPlaces σ st v a) s t) {tg : RefTarget} {h : Held} {ty : σ.Ty}
    (at_ : targetAt σ st v s tg h ty = true) (noLength : tg.entriesLength = false) :
    targetAt σ st v t tg h ty = true := by
  obtain ⟨p, ver, baseTy, parent, hp, hr, hv, hty, hb, way⟩ := targetAt_open at_ noLength
  refine (targetAt_iff hp hr hv hty hb noLength).2 ?_
  have roots := parent_inside cover hr hp hb
  have parents : ∀ y ∈ heldPlaces parent, ownedAt t y = ownedAt s y := fun y my => same y (roots y my) y (covers_self y)
  have paths : pathPlace σ st v t tg p baseTy parent = pathPlace σ st v s tg p baseTy parent := by
    unfold pathPlace
    rw [selected_shared parents]
  have runs : ∀ (b : Place) (es : List Place) (ty : σ.Ty), RunThere σ st v s tg p baseTy parent b es ty →
      RunThere σ st v t tg p baseTy parent b es ty := by
    intro b es ty run
    obtain ⟨q1, named, leads⟩ := run.leads
    refine ⟨run.nodup, run.element, ⟨q1, paths.trans named, leads⟩, ?_, run.each⟩
    by_cases whole : tg.path = [] ∧ (st.projectionOf tg.root).isSome = true
    · exact .inl whole
    have there := run.array.resolve_left whole
    refine .inr ?_
    have under : ∃ y ∈ heldPlaces parent, y.covers q1 = true := by
      unfold pathPlace at named
      by_cases nil : tg.path = []
      · have proj : st.projectionOf tg.root = none := by
          cases e : st.projectionOf tg.root with
          | none => rfl
          | some c => exact absurd ⟨nil, by rw [e]; rfl⟩ whole
        rw [proj] at hb
        rw [ite_eq_left (List.isEmpty_iff.2 nil)] at named
        obtain rfl := Option.some.inj named
        rw [← Option.some.inj hb]
        exact ⟨p, List.mem_cons_self, covers_self p⟩
      · rw [ite_eq_right fun e => nil (List.isEmpty_iff.1 e)] at named
        obtain ⟨y, my, over⟩ := source_covers named
        exact ⟨y.1, places_held my, over⟩
    obtain ⟨y, my, over⟩ := under
    rw [same y (roots y my) b (covers_through over (leadsTo_covers leads))]
    exact there
  cases h with
  | owned _ => exact way
  | range b es ks => exact ⟨way.1, runs _ _ _ way.2⟩
  | ref q ks =>
    rcases way with ⟨c, typed, sel⟩ | ⟨c, r, ⟨q1, named, over⟩, inside⟩ | ⟨par, below, sourceTy, g, c, hrt, hg, typed, sel, rest⟩
    · exact .inl ⟨c, typed, (selected_shared parents).trans sel⟩
    · exact .inr (.inl ⟨c, r, ⟨q1, paths.trans named, over⟩, inside⟩)
    · have held : ∀ y ∈ heldPlaces g, ownedAt t y = ownedAt s y := by
        intro y my
        have inside : Inside st tg p parent y := by
          rcases rest with ⟨b, es, ks', rfl, run, _⟩ | ⟨q', ks', rfl, _, inside⟩
          · exact (run.each y my).2
          · rw [List.mem_singleton.1 my]
            exact inside
        obtain ⟨z, mz, over⟩ := inside_covered hb inside
        exact same z (roots z mz) y over
      refine .inr (.inr ⟨par, below, sourceTy, g, c, hrt, hg, typed, (selected_shared held).trans sel, ?_⟩)
      rcases rest with ⟨b, es, ks', eq, run, ne⟩ | ⟨q', ks', eq, ⟨q1, named, over⟩, inside⟩
      · exact .inl ⟨b, es, ks', eq, runs _ _ _ run, ne⟩
      · exact .inr ⟨q', ks', eq, ⟨q1, paths.trans named, over⟩, inside⟩

/-! ## References alike -/

theorem ledFrom_shared {cov : List Place} {s t : Store} (same : Shared cov s t) {u x : Place} {tu tx : σ.Ty}
    (under : ∃ y ∈ cov, y.covers u = true) (way : LedFrom σ s u tu x tx) : LedFrom σ t u tu x tx := by
  obtain ⟨y, my, over⟩ := under
  obtain ⟨q, rfl, way⟩ := way
  refine ⟨q, rfl, leads_congr way fun d _ _ => ?_⟩
  show tagAt t (u.below d) = tagAt s (u.below d)
  unfold tagAt
  rw [same y my (u.below d) (covers_through over (covers_iff.2 ⟨rfl, List.prefix_append u.path d⟩))]

theorem wordlike_shared {cov : List Place} {s t : Store} (same : Shared cov s t) {A : Place → σ.Ty → Prop}
    (inside : ∀ x tx, A x tx → ∃ y ∈ cov, y.covers x = true) {x : Place} (word : Wordlike σ s A x) : Wordlike σ t A x := by
  rintro y ty ⟨u, tu, one, way⟩
  exact word y ty ⟨u, tu, one, ledFrom_shared same.symm (inside u tu one) way⟩

theorem settled_shared {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {s t : Store}
    (same : Shared (coverPlaces σ st v a) s t) {A : Place → σ.Ty → Prop}
    (inside : ∀ x tx, A x tx → ∃ y ∈ coverPlaces σ st v a, y.covers x = true) {tg : RefTarget} {h : Held} {ty : σ.Ty}
    (settled : Settled σ st v s A tg h ty) : Settled σ st v t A tg h ty := by
  have placed : ∀ y, Placed σ s A y → Placed σ t A y := fun y one =>
    one.imp id (WordBeside.map fun _ _ => wordlike_shared same inside)
  exact ⟨target_shared cover same settled.at_ settled.fixed.noLength, fun x m => placed x (settled.places x m),
    fun x m word => settled.word x m (wordlike_shared same.symm inside word),
    fun ne p ver b par hp hr hty hb y hy over => placed y (settled.base ne p ver b par hp hr hty hb y hy over),
    fun par way sourceTy g hc hrt hg y hy over => placed y (settled.source par way sourceTy g hc hrt hg y hy over),
    settled.fixed⟩

theorem tracked_shared {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {s t : Store}
    (same : Shared (coverPlaces σ st v a) s t) {A : Place → σ.Ty → Prop}
    (inside : ∀ x tx, A x tx → ∃ y ∈ coverPlaces σ st v a, y.covers x = true) {x : String}
    (was : Tracked σ st v s A x) : Tracked σ st v t A x := by
  intro h t' ty content typed ref known
  obtain ⟨tg, one, settled⟩ := was h t' ty content typed ref known
  exact ⟨tg, one, settled_shared cover same inside settled⟩

/-! ## The later arrival -/

/-- The places a state covers are the same at arrivals that place its roots alike. -/
theorem cover_places {st : State σ} {v : SValuation} {a b : ArrivalAt σ} (place : b.place = a.place) {y : Place} :
    y ∈ coverPlaces σ st v b ↔ y ∈ coverPlaces σ st v a := by
  rw [cover_mem, cover_mem, place]

theorem aliveWith_settled {st : State σ} {v : SValuation} {a b : ArrivalAt σ} (unmarked : b.saved = none)
    (entry : b.entry = a.entry) (place : b.place = a.place) (same : Shared (coverPlaces σ st v a) a.store b.store)
    (valid : ∀ r ver p, (r, ver) ∈ st.roots → referentBinding r = none → a.place r = some p →
      σ.refValid b.history p.root = true → σ.refValid a.history p.root = true)
    {A : Place → σ.Ty → Prop} {before after : String → Prop} (al : AliveWith σ st v a A before)
    (clean : ∀ r ver, (r, ver) ∈ st.roots → (referentBinding r).isSome = true → after ver)
    (move : ∀ r ver p, (r, ver) ∈ st.roots → a.place r = some p → σ.refValid b.history p.root = true →
      before ver → after ver) : AliveWith σ st v b A after := by
  have capture : ∀ d, b.capture d = a.capture d := fun d => by
    unfold ArrivalAt.capture
    rw [place, entry]
  refine ⟨fun u tu x tx hu hx over => ledFrom_shared same (al.inside u tu hu) (al.aligned u tu x tx hu hx over),
    fun x tx one => ?_, fun r ver p ty mem formal at_ typed => al.root r ver p ty mem formal (by rw [← place]; exact at_) typed,
    fun r ver d p h ty mem formal entered at_ still captured typed x hx => ?_, fun r ver p mem at_ still => ?_, al.refers,
    al.clean, al.plain, al.own, fun r ver t r' ver' p p' mem formal typed ref mem' formal' at_ at' =>
      al.apart r ver t r' ver' p p' mem formal typed ref mem' formal' (by rw [← place]; exact at_) (by rw [← place]; exact at'),
    al.filled, fun _ _ eq => by rw [unmarked] at eq; cases eq⟩
  · obtain ⟨y, mem, over⟩ := al.inside x tx one
    exact ⟨y, (cover_places place).2 mem, over⟩
  · rw [place] at at_
    rw [capture] at captured
    have was := valid d.parameter _ p (mem_of_lookup _ entered) (al.own r d formal).2 at_ still
    obtain ⟨one, word⟩ := al.passed r ver d p h ty mem formal entered at_ was captured typed x hx
    exact ⟨one.imp id (WordBeside.map fun _ _ => wordlike_shared same al.inside), fun w => word (wordlike_shared same.symm al.inside w)⟩
  · rw [place] at at_
    cases referent : referentBinding r with
    | some x => exact clean r ver mem (by rw [referent]; rfl)
    | none => exact move r ver p mem at_ still (al.held r ver p mem at_ (valid r ver p mem referent at_ still))

theorem alive_settled {st : State σ} {v : SValuation} {a b : ArrivalAt σ} (unmarked : b.saved = none) (cover : CoversUnder σ st b v)
    (entry : b.entry = a.entry) (place : b.place = a.place) (same : Shared (coverPlaces σ st v a) a.store b.store)
    (valid : ∀ r ver p, (r, ver) ∈ st.roots → referentBinding r = none → a.place r = some p →
      σ.refValid b.history p.root = true → σ.refValid a.history p.root = true)
    {A : Place → σ.Ty → Prop} (al : Alive σ st v a A) : Alive σ st v b A := by
  refine aliveWith_settled unmarked entry place same valid al ?_ ?_
  · intro r ver mem referent h t ty _ typed ref known
    rw [al.clean r ver t mem (.inr referent) typed (by rw [ref]; rfl)] at known
    cases known
  · intro r ver p mem at_ still tracked
    refine tracked_shared cover (fun y hy => same y ((cover_places place).1 hy)) ?_ tracked
    intro x tx one
    obtain ⟨y, hy, over⟩ := al.inside x tx one
    exact ⟨y, (cover_places place).2 hy, over⟩

/-- What a referent root was captured at is in the arrival. -/
theorem capture_held {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true) {r ver : String} {d : FormalReads} (mem : (r, ver) ∈ st.roots)
    (formal : st.formal? r = some d) : contentIn (evalAll σ v st) d.capture = a.capture d := by
  obtain ⟨_, h, _, _, content, entered, _⟩ := formal_captured cover mem formal
  exact content.trans (entered.symm.trans (Writes.parameters_held cover rooted mem formal d.parameter List.mem_cons_self).2.symm)

/-- A valuation that covers an arrival others brought about covers the one before it, and
the stores are alike at what it covers. -/
theorem covers_before {st : State σ} (wf : st.WellFormed = true) (rooted : st.formalsRooted = true) {a b : ArrivalAt σ}
    (entry : b.entry = a.entry) (place : b.place = a.place) (took : b.took = a.took) {v0 v : SValuation}
    (before : CoversUnder σ st a v0) (kept : Untouched σ st v0 a b) (cover : CoversUnder σ st b v) :
    CoversUnder σ st a v ∧ Shared (coverPlaces σ st v a) a.store b.store := by
  have alike : ∀ y ∈ coverPlaces σ st v a, y ∈ coverPlaces σ st v0 a := by
    intro y mem
    obtain ⟨r, ver, root, at_⟩ := cover_mem.1 mem
    refine cover_mem.2 ⟨r, ver, root, at_.imp id ?_⟩
    rintro ⟨d, h, formal, content, my⟩
    refine ⟨d, h, formal, ?_, my⟩
    have one := capture_held before rooted root formal
    have two := capture_held cover rooted root formal
    have same : b.capture d = a.capture d := by
      unfold ArrivalAt.capture
      rw [place, entry]
    rw [one, ← same, ← two]
    exact content
  have gets : ∀ q ∈ coverPlaces σ st v a, a.store.get? q = b.store.get? q := fun q mem =>
    sameHeld_eq (List.all_eq_true.1 kept.1 q (alike q mem))
  obtain ⟨vt, vp, chooses, roots, facts⟩ := id cover
  refine ⟨⟨vt.trans took, vp.trans place, chooses, fun r mem => ?_, ?_⟩, shared_of_get gets⟩
  · obtain ⟨p, at_, agree⟩ := roots r mem
    refine ⟨p, by rw [← place]; exact at_, ?_⟩
    rw [← entry]
    exact rootAgreement_untouched mem at_ (fun q here => (gets q ((cover_places place).1 here)).symm) agree
  · exact factsHold_of_agreement wf (fun _ _ => rfl) (fun _ _ h => h) (by rw [entry]; exact fun _ _ _ _ => rfl)
      (fun x ty k h => (kept.2 x ty k h).symm) facts

end HeldReferences
end DescribeProof
end Kernel
