module

public import Whitefoot.DescribeProof.HeldReferences.Continuation
public import Whitefoot.RowActsStatements.Storage

/-!
# Paths from the selected root to the places of a write

The target identifies the enclosing root even for a saved range. The
alignment of the live places then recovers the type of each physical
step, independently of the operation that will write the element.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

theorem write_target {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : Alive σ S v a A) {ref : String}
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves σ S v a ref)
    (known : S.placesKnown ref = true) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    {h : Held} {ty : σ.Ty} (content : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind σ.referent = some ty) :
    targetAt σ S v a.store t h ty = true ∧
      ∀ x ∈ h.typedPlaces ty, Reached σ a.store A x.1 x.2 ∨ (Wordlike σ a.store A x.1 ∧ Barred S t.root x.1) := by
  obtain ⟨tr, ht, refers⟩ := Option.bind_eq_some_iff.1 typed
  have has := has_of_tyOf ht
  refine ⟨?_, reference_spots laws wf cover al has valid resolves known one content ht refers⟩
  by_cases empty : S.holdersOf ref = []
  · obtain ⟨tg, selected, at_, _⟩ := resolves empty h tr ty content ht refers
    obtain rfl : t = tg := (List.cons.inj (one.symm.trans selected)).1
    exact at_
  have tracked := tracked_ref laws wf cover al (referenceValid_held valid empty) empty
  obtain ⟨tg, selected, settled⟩ := tracked_name (canon_of_has wf has) tracked content ht refers known
  obtain rfl : t = tg := (List.cons.inj (one.symm.trans selected)).1
  exact settled.at_

theorem ordinary_from_target {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S v a A track)
    {t : RefTarget} {h : Held} {ty : σ.Ty} (target : targetAt σ S v a.store t h ty = true)
    (spots : ∀ x ∈ h.typedPlaces ty, Reached σ a.store A x.1 x.2 ∨
      (Wordlike σ a.store A x.1 ∧ Barred S t.root x.1))
    (ordinary : S.formal? t.root = none)
    (noLength : t.entriesLength = false) :
    ∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ u ∈ rootPlaces S a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2 := by
  obtain ⟨p, ver, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open target noLength
  have stand := stand_of cover hp hr ht hb
  have place : a.place t.root = some p := by rw [← cover.2.1, hp]
  have spot := (al.root t.root ver p base (mem_of_lookup _ hr) ordinary place ht).2
  intro x hx plain
  refine ⟨(p, base), by simp [rootPlaces, hr, ht, ordinary, place], ?_⟩
  rcases spots x hx with reached | ⟨_, ⟨d, formal, _⟩ | constant⟩
  · have inside : Inside S t p parent x.1 := by
      cases h with
      | owned _ => cases hx
      | ref q ks =>
        rw [List.mem_singleton.1 hx]
        exact way_inside stand way
      | range b es ks => exact (way.2.each x.1 (places_held hx)).2
    obtain ⟨y, mem, above⟩ := (inside_iff stand).1 inside
    have proj : S.projectionOf t.root = none := by unfold State.projectionOf; rw [ordinary]; rfl
    rw [proj] at hb
    obtain rfl : Held.ref p = parent := Option.some.inj hb
    rw [List.mem_singleton.1 mem] at above
    have spot := spot.resolve_right (Bool.eq_false_iff.1 (by rw [← (covers_iff.1 above).1]; exact plain))
    exact aligned_leads laws al.aligned spot reached above
  · rw [ordinary] at formal
    cases formal
  · exact absurd constant (Bool.eq_false_iff.1 plain)

theorem ordinary_write_paths {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : Alive σ S v a A) {ref : String}
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves σ S v a ref)
    (known : S.placesKnown ref = true) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    {h : Held} {ty : σ.Ty} (content : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind σ.referent = some ty) (ordinary : S.formal? t.root = none)
    (noLength : t.entriesLength = false) :
    ∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ u ∈ rootPlaces S a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2 := by
  obtain ⟨target, spots⟩ := write_target laws wf cover al valid resolves known one content typed
  exact ordinary_from_target laws cover al target spots ordinary noLength

/-- A captured range has an element type even when it names no places. -/
theorem held_place_type {s : Store} {h : Held} {ty : σ.Ty} (there : ReferentThere σ s ty h)
    {p : Place} (mem : p ∈ heldPlaces h) : ∃ el, (p, el) ∈ h.typedPlaces ty := by
  cases h with
  | owned _ => cases mem
  | ref q ks =>
    rw [List.mem_singleton.1 mem]
    exact ⟨ty, List.mem_cons_self⟩
  | range b es ks =>
    obtain ⟨_, _, _, _, el, he, _⟩ := there
    refine ⟨el, List.mem_flatMap.2 ⟨el, ?_, List.mem_map.2 ⟨p, mem, rfl⟩⟩⟩
    rw [he]
    exact List.mem_cons_self

private theorem single_snapshot {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ S a v) (rooted : S.formalsRooted = true)
    {root ver : String} {d : FormalReads} (formal : S.formal? root = some d)
    (mode : d.mode = none)
    {p : Place} {parent : Held} (hp : v.place root = some p) (hr : S.rootVer root = some ver)
    (hb : parentIn (evalAll σ v S) (S.projectionOf root) p = some parent) :
    parent = Held.ref p ∧ ∃ ks, a.capture d = some (.ref p ks) := by
  rw [projection_of_formal formal, mode] at hb
  refine ⟨(Option.some.inj (show some (Held.ref p) = some parent from hb)).symm, ?_⟩
  obtain ⟨q, h, ty, place, content, _, typed⟩ := formal_captured cover (mem_of_lookup _ hr) formal
  rw [cover.2.1, place] at hp
  obtain rfl := Option.some.inj hp
  have cap : a.capture d = some h := (capture_held cover rooted (mem_of_lookup _ hr) formal).symm.trans content
  rw [mode] at typed
  cases h with
  | owned _ => cases typed
  | range _ _ _ => simp [captureTyped] at typed
  | ref z ks =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
    exact ⟨ks, by rw [typed.1.2]; exact cap⟩

/-- Selecting the entire original reference also types its entry capture
in the present store, even when the two lists of selector keys differ. -/
theorem whole_copy_paths {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (cover : CoversUnder σ S a v)
    (rooted : S.formalsRooted = true)
    {t : RefTarget} {h : Held} {ty : σ.Ty} (target : targetAt σ S v a.store t h ty = true)
    {d : FormalReads} (formal : S.formal? t.root = some d) (mode : d.mode = none)
    (ordinary : t.entriesLength = false) (empty : t.path = []) (plain : t.capture = .plain)
    (there : ReferentThere σ a.store ty h) :
    (∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ y ∈ rootPlaces S a t.root, LedFrom σ a.store y.1 y.2 x.1 x.2) ∧
    ∀ c base, a.capture d = some c → (S.rootVer t.root).bind S.tyOf = some base →
      ReferentThere σ a.store base c := by
  obtain ⟨p, ver, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open target ordinary
  obtain ⟨rfl, keys, cap⟩ := single_snapshot cover rooted formal mode hp hr hb
  cases h with
  | owned _ => cases way
  | range b es ks =>
    have run := way.1
    rw [plain] at run
    cases run
  | ref q ks =>
    rcases way with ⟨_, same, selected⟩ | ⟨saved, _⟩ | ⟨par, path, source, g, element, _⟩
    · rw [empty] at same selected
      have eq : some base = some ty := sameTy_some laws same
      have types := Option.some.inj eq
      subst ty
      have places := Option.some.inj (show some p = some q from selected)
      subst q
      constructor
      · intro x hx _
        rw [List.mem_singleton.1 hx]
        refine ⟨(p, base), ?_, ledFrom_self a.store p base⟩
        simp [rootPlaces, hr, ht, formal, cap, Held.typedPlaces]
      · intro c b hc hty
        obtain rfl := Option.some.inj (cap.symm.trans hc)
        rw [hr, Option.bind_some, ht] at hty
        obtain rfl := Option.some.inj hty
        exact there
    · rw [plain] at saved
      cases saved
    · rw [plain] at element
      cases element

/-- A range's element type determines the types at all its places.
Its base covers the elements by entry formation. Their values are
taken from the copy in the current store, including after rebinding. -/
theorem range_copy {entry now : Store} {base ty : σ.Ty} {mode : Option RangeMode} {p : Place}
    {b b' : RunBase} {es keys selectors : List Place}
    (entered : captureTyped σ base mode entry p (.range b es keys) = true)
    (same : σ.element base = σ.element ty)
    (there : ReferentThere σ now ty (.range b' es selectors)) :
    (Held.range b es keys).typedPlaces base = (Held.range b' es selectors).typedPlaces ty ∧
      ReferentThere σ now base (.range b es keys) := by
  constructor
  · simp only [Held.typedPlaces, same]
  obtain ⟨_, _, nodup, _, el, element, values⟩ := there
  refine ⟨projectRange now es, rfl, nodup, ?_, el, same.trans element, values⟩
  simp only [captureTyped, Bool.and_eq_true] at entered
  obtain ⟨_, _, all⟩ := (Option.any_eq_true _ _).1 entered.2
  intro z hz
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all z hz)).1

theorem entry_capture_typed {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (cover : CoversUnder σ S a v) (rooted : S.formalsRooted = true)
    {root ver : String} {d : FormalReads} (formal : S.formal? root = some d)
    {base : σ.Ty} (hr : S.rootVer root = some ver) (ht : S.tyOf ver = some base) :
    ∃ p c, contentIn (evalAll σ v S) d.capture = some c ∧ a.capture d = some c ∧
      captureTyped σ base d.mode a.entry p c = true := by
  have mem := mem_of_lookup _ hr
  obtain ⟨q, _, agree⟩ := cover.2.2.2.1 (root, ver) mem
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  dsimp only at agree
  obtain ⟨c, ty, parts⟩ := Iterations.formalParts_of laws agree
  have eq := Option.some.inj (parts.verTy.symm.trans ht)
  subst ty
  exact ⟨q, c, parts.capture, (capture_held cover rooted mem formal).symm.trans parts.capture, parts.held⟩

def EmptyCapture (a : ArrivalAt σ) (d : FormalReads) : Prop :=
  ∃ b keys, a.capture d = some (.range b [] keys)

/-- Entry formation fixes the element type even for an empty run. -/
theorem empty_range_there {entry now : Store} {base : σ.Ty} {mode : Option RangeMode}
    {p : Place} {b : RunBase} {keys : List Place}
    (typed : captureTyped σ base mode entry p (.range b [] keys) = true) :
    ReferentThere σ now base (.range b [] keys) := by
  simp only [captureTyped, Bool.and_eq_true] at typed
  obtain ⟨el, he, _⟩ := (Option.any_eq_true _ _).1 typed.2
  exact ⟨projectRange now [], rfl, List.nodup_nil, by simp, el, he, by simp⟩

/-- An empty parent offers no ancestor to any selected slot. This
also covers targets which select no slots after a nonempty path. -/
theorem empty_capture_paths {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (cover : CoversUnder σ S a v) (rooted : S.formalsRooted = true)
    {t : RefTarget} {h : Held} {ty : σ.Ty} (target : targetAt σ S v a.store t h ty = true)
    (ordinary : t.entriesLength = false) {d : FormalReads} (formal : S.formal? t.root = some d)
    (empty : EmptyCapture a d) :
    (∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ y ∈ rootPlaces S a t.root, LedFrom σ a.store y.1 y.2 x.1 x.2) ∧
    ∀ c base, a.capture d = some c → (S.rootVer t.root).bind S.tyOf = some base →
      ReferentThere σ a.store base c := by
  obtain ⟨b, keys, cap⟩ := empty
  obtain ⟨p, ver, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open target ordinary
  obtain ⟨_, c, content, captured, typed⟩ := entry_capture_typed laws cover rooted formal hr ht
  obtain rfl := Option.some.inj (captured.symm.trans cap)
  have mode : d.mode.isSome = true := (Writes.capture_mode typed).symm
  have same : parent = Held.range b [] keys := by
    rw [projection_of_formal formal, mode] at hb
    exact Option.some.inj (hb.symm.trans content)
  subst parent
  have stand := stand_of cover hp hr ht hb
  constructor
  · intro x hx _
    have inside : Inside S t p (.range b [] keys) x.1 := by
      cases h with
      | owned _ => cases hx
      | ref q ks =>
        rw [List.mem_singleton.1 hx]
        exact way_inside stand way
      | range _ _ _ => exact (way.2.each x.1 (places_held hx)).2
    obtain ⟨_, mem, _⟩ := (inside_iff stand).1 inside
    cases mem
  · intro g u hg hu
    obtain rfl := Option.some.inj (cap.symm.trans hg)
    obtain rfl := Option.some.inj (stand.typed.symm.trans hu)
    exact empty_range_there typed

/-- A copy of all the elements, with the same element type. The two
references may carry different selector keys. -/
def CopiedRun (S : State σ) (a : ArrivalAt σ) (d : FormalReads) (root : String) (h : Held) (ty : σ.Ty) : Prop :=
  ∃ base b es keys b' selectors, (S.rootVer root).bind S.tyOf = some base ∧
    σ.element base = σ.element ty ∧ a.capture d = some (.range b es keys) ∧ h = .range b' es selectors

theorem copied_run_paths {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (cover : CoversUnder σ S a v) (rooted : S.formalsRooted = true)
    {root : String} {d : FormalReads} {h : Held} {ty : σ.Ty} (formal : S.formal? root = some d)
    (copy : CopiedRun S a d root h ty) (there : ReferentThere σ a.store ty h) :
    (∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ y ∈ rootPlaces S a root, LedFrom σ a.store y.1 y.2 x.1 x.2) ∧
    ∀ c base, a.capture d = some c → (S.rootVer root).bind S.tyOf = some base →
      ReferentThere σ a.store base c := by
  obtain ⟨base, b, es, keys, other, selectors, type, same, cap, rfl⟩ := copy
  obtain ⟨ver, hr, ht⟩ := Option.bind_eq_some_iff.mp type
  obtain ⟨_, c, _, captured, typed⟩ := entry_capture_typed laws cover rooted formal hr ht
  obtain rfl := Option.some.inj (captured.symm.trans cap)
  obtain ⟨places, current⟩ := range_copy typed same there
  constructor
  · intro x hx _
    refine ⟨x, ?_, ledFrom_self a.store _ _⟩
    have roots : rootPlaces S a root = (Held.range b es keys).typedPlaces base := by
      simp [rootPlaces, type, formal, cap]
    rwa [roots, places]
  · intro g t hg hty
    obtain rfl := Option.some.inj (cap.symm.trans hg)
    obtain rfl := Option.some.inj (type.symm.trans hty)
    exact current

/-- Recover the typed places of the target's parent from the entry
capture. Only the element type is needed from the entry store. -/
theorem parent_places {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (cover : CoversUnder σ S a v) (rooted : S.formalsRooted = true)
    {root ver : String} {d : FormalReads} (formal : S.formal? root = some d)
    {p : Place} {parent : Held} {base : σ.Ty}
    (hp : v.place root = some p) (hr : S.rootVer root = some ver) (ht : S.tyOf ver = some base)
    (hb : parentIn (evalAll σ v S) (S.projectionOf root) p = some parent) :
    rootPlaces S a root = parent.typedPlaces base ∧
      ∀ z ∈ heldPlaces parent, ∃ el, (z, el) ∈ parent.typedPlaces base := by
  cases mode : d.mode with
  | none =>
    obtain ⟨rfl, keys, cap⟩ := single_snapshot cover rooted formal mode hp hr hb
    refine ⟨by simp [rootPlaces, hr, ht, formal, cap, Held.typedPlaces], ?_⟩
    intro z hz
    rw [List.mem_singleton.1 hz]
    exact ⟨base, List.mem_cons_self⟩
  | some m =>
    obtain ⟨_, c, content, cap, typed⟩ := entry_capture_typed laws cover rooted formal hr ht
    rw [projection_of_formal formal, mode] at hb
    have same : c = parent := Option.some.inj (content.symm.trans hb)
    subst c
    refine ⟨by simp [rootPlaces, hr, ht, formal, cap], ?_⟩
    intro z hz
    cases parent with
    | owned _ => cases hz
    | ref _ _ =>
      rw [List.mem_singleton.1 hz]
      exact ⟨base, List.mem_cons_self⟩
    | range b es ks =>
      simp only [captureTyped, Bool.and_eq_true] at typed
      obtain ⟨el, he, _⟩ := (Option.any_eq_true _ _).1 typed.2
      refine ⟨el, List.mem_flatMap.2 ⟨el, ?_, List.mem_map.2 ⟨z, hz, rfl⟩⟩⟩
      rw [he]
      exact List.mem_cons_self

/-- A nonempty path preserves its base in the aligned set. A word
cannot cover a reached slot. For a range use its anchor to recover the
base, and each element separately to derive the type paths. -/
theorem projected_copy_paths {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S v a A track)
    {t : RefTarget} {h : Held} {ty : σ.Ty} (settled : Settled σ S v a.store A t h ty)
    {d : FormalReads} (formal : S.formal? t.root = some d)
    (rooted : S.formalsRooted = true)
    (writes : d.writes ≠ []) (ne : t.path ≠ []) :
    ∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ y ∈ rootPlaces S a t.root, LedFrom σ a.store y.1 y.2 x.1 x.2 := by
  obtain ⟨p, ver, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
  obtain ⟨roots, types⟩ := parent_places laws cover rooted formal hp hr ht hb
  have stand := stand_of cover hp hr ht hb
  intro x hx plain
  have reached : Reached σ a.store A x.1 x.2 := by
    rcases settled.places x hx with place | word
    · exact reached_mem place
    rcases settled.word x hx word.beside with ⟨other, found, empty⟩ | constant
    · obtain rfl := Option.some.inj (formal.symm.trans found)
      exact False.elim (writes empty)
    · exact absurd constant (Bool.eq_false_iff.1 plain)
  have both : ∃ y ∈ parent.typedPlaces base, (∃ z ∈ anchors h, y.1.covers z = true) ∧
      y.1.covers x.1 = true := by
    cases h with
    | owned _ => cases hx
    | ref q ks =>
      obtain ⟨z, mem, above⟩ := (inside_iff stand).1 (way_inside stand way)
      obtain ⟨el, typed⟩ := types z mem
      rw [List.mem_singleton.1 hx]
      exact ⟨(z, el), typed, ⟨q, List.mem_cons_self, above⟩, above⟩
    | range b es ks =>
      obtain ⟨q, selected, leads⟩ := way.2.leads
      unfold pathPlace at selected
      rw [ite_eq_right fun e => ne (List.isEmpty_iff.1 e)] at selected
      obtain ⟨y, mem, over⟩ := source_covers selected
      have above := covers_through over (leadsTo_covers leads)
      exact ⟨y, mem, ⟨b.toPlace, List.mem_cons_self, above⟩, covers_through above (way.2.each _ (places_held hx)).1⟩
  obtain ⟨y, mem, anchor, above⟩ := both
  refine ⟨y, by rw [roots]; exact mem, ?_⟩
  rcases settled.base ne p ver base parent hp hr ht hb y mem anchor with place | word
  · exact aligned_leads laws al.aligned place reached above
  exact False.elim (Bool.eq_false_iff.1 (word.beside _ _ reached) above)

/-- Recover the actual capture behind the parent used by targetAt.
A single-place parent may omit the selectors of the captured value. -/
theorem capture_places {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S v a A track)
    {root ver : String} {p : Place} {parent cap : Held} {d : FormalReads}
    (hr : S.rootVer root = some ver) (formal : S.formal? root = some d)
    (hp : v.place root = some p) (hb : parentIn (evalAll σ v S) (S.projectionOf root) p = some parent)
    (entered : S.rootVer d.parameter = some (entryVerName d.parameter))
    {q : Place} (place : a.place d.parameter = some q) (captured : a.capture d = some cap) :
    heldPlaces parent = heldPlaces cap := by
  obtain ⟨p', h, ty, at_, content, entry, typed⟩ := formal_captured cover (mem_of_lookup _ hr) formal
  rw [cover.2.1, at_] at hp
  have eqp : p = p' := (Option.some.inj hp).symm
  subst p
  have mem := mem_of_lookup _ entered
  have same : a.capture d = some h := by
    unfold ArrivalAt.capture
    rw [place]
    exact ((ordinary_held cover mem (al.own root d formal).1 place).2 (has_of_isVer (Growing.wf_rootVer wf _ mem))).trans entry
  have eqc := Option.some.inj (same.symm.trans captured)
  subst cap
  rw [projection_of_formal formal] at hb
  cases mode : d.mode with
  | some m =>
    rw [mode] at hb
    have eq : h = parent := Option.some.inj (content.symm.trans hb)
    rw [eq]
  | none =>
    rw [mode] at hb typed
    have eq : Held.ref p' = parent := Option.some.inj hb
    rw [← eq]
    cases h with
    | owned _ => cases typed
    | range _ _ _ => simp [captureTyped] at typed
    | ref z ks =>
      simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
      rw [typed.1.2]
      rfl

/-- A writable formal supplies the paths and the last clause of WritesLed
when its parameter still holds its valid entry reference. -/
theorem formal_from_target {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S v a A track) (params : FormalTypes S) (was : TypedAt S v a)
    {t : RefTarget} {h : Held} {ty : σ.Ty} (target : targetAt σ S v a.store t h ty = true)
    (spots : ∀ x ∈ h.typedPlaces ty, Reached σ a.store A x.1 x.2 ∨
      (Wordlike σ a.store A x.1 ∧ Barred S t.root x.1))
    {d : FormalReads} (formal : S.formal? t.root = some d) (writes : d.writes ≠ [])
    (live : formalValid S a t.root = true) (kept : S.passedKept t.root = true)
    (noLength : t.entriesLength = false) :
    (∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ u ∈ rootPlaces S a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2) ∧
    ∀ cap base, a.capture d = some cap → (S.rootVer t.root).bind S.tyOf = some base →
      ReferentThere σ a.store base cap := by
  obtain ⟨p, ver, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open target noLength
  have stand := stand_of cover hp hr ht hb
  obtain ⟨cap, captured, there⟩ := typed_capture wf cover al params was hr formal ht live kept
  unfold State.passedKept at kept
  rw [formal] at kept
  have entered : S.rootVer d.parameter = some (entryVerName d.parameter) := beq_iff_eq.1 kept
  unfold formalValid at live
  rw [formal] at live
  obtain ⟨q, place, still⟩ := (Option.any_eq_true _ _).1 live
  have same := capture_places wf cover al hr formal hp hb entered place captured
  constructor
  · intro x hx plain
    have inside : Inside S t p parent x.1 := by
      cases h with
      | owned _ => cases hx
      | ref z ks =>
        rw [List.mem_singleton.1 hx]
        exact way_inside stand way
      | range b es ks => exact (way.2.each x.1 (places_held hx)).2
    obtain ⟨y, mem, above⟩ := (inside_iff stand).1 inside
    rw [same] at mem
    obtain ⟨el, hy⟩ := held_place_type there mem
    have roots : rootPlaces S a t.root = cap.typedPlaces base := by
      simp [rootPlaces, hr, ht, formal, captured]
    refine ⟨(y, el), by rw [roots]; exact hy, ?_⟩
    obtain ⟨placed, word⟩ := al.passed _ _ _ _ _ _ (mem_of_lookup _ hr) formal entered place still captured ht _ hy
    rcases placed with spot | off
    · rcases spots x hx with reached | ⟨_, ⟨d', other, empty⟩ | constant⟩
      · exact aligned_leads laws al.aligned spot reached above
      · obtain rfl := Option.some.inj (formal.symm.trans other)
        exact False.elim (writes empty)
      · exact absurd constant (Bool.eq_false_iff.1 plain)
    rcases word off.beside with empty | constant
    · exact False.elim (writes empty)
    · refine absurd ?_ (Bool.eq_false_iff.1 plain)
      rw [(covers_iff.1 above).1]
      exact constant
  · intro g b hg hty
    obtain rfl := Option.some.inj (captured.symm.trans hg)
    obtain rfl := Option.some.inj (stand.typed.symm.trans hty)
    exact there

theorem formal_write_paths {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : Alive σ S v a A) (params : FormalTypes S) (was : TypedAt S v a)
    {ref : String} (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves σ S v a ref)
    (known : S.placesKnown ref = true) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    {h : Held} {ty : σ.Ty} (content : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind σ.referent = some ty)
    {d : FormalReads} (formal : S.formal? t.root = some d) (writes : d.writes ≠ [])
    (live : formalValid S a t.root = true) (kept : S.passedKept t.root = true)
    (noLength : t.entriesLength = false) :
    (∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ u ∈ rootPlaces S a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2) ∧
    ∀ cap base, a.capture d = some cap → (S.rootVer t.root).bind S.tyOf = some base →
      ReferentThere σ a.store base cap := by
  obtain ⟨target, spots⟩ := write_target laws wf cover al valid resolves known one content typed
  exact formal_from_target laws wf cover al params was target spots formal writes live kept noLength

/-- A write through a reference goes to no length of selected entries. -/
theorem through_ordinary {S : State σ} {v : SValuation} {ref ver : String} {path : SPath} {what : WriteKind}
    (formed : (Act.through ref path what ver : Act σ).formedIn S = true) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t]) :
    t.entriesLength = false := by
  have mem : t ∈ S.targetsOf S.nodes.length ref :=
    (List.mem_filter.1 (show t ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) by
      rw [one]; exact List.mem_cons_self)).1
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨_, each⟩, _⟩, _⟩, _⟩ := formed
  have both := List.all_eq_true.1 each t mem
  simp only [Bool.and_eq_true] at both
  exact writable_ordinary (RefTarget.written_writable both.2.2)

/-- The path clause of WritesLed for an ordinary target, from either
edge origin. Only the prefix before the write has to have run. -/
theorem Ordinary.ordinary_paths_on_edge {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (env : Env) (start : EntryStart)
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ s (f : Frame SourcePt) inputs,
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src (fun S v a => ∃ A, Alive (R.setting src) S v a A)
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    {s : StrandId} {f : Frame SourcePt} {ref ver : String} {path : SPath} {what : WriteKind}
    {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : OnEdge R src m prior s f [.through ref path what ver] S a held)
    {v : SValuation} (given : held v) (cover : CoversUnder (R.setting src) S a v)
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves (R.setting src) S v a ref)
    {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v S)) = [t])
    {h : Held} {ty : (R.setting src).Ty} (content : contentIn (evalAll (R.setting src) v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind (R.setting src).referent = some ty) (ordinary : S.formal? t.root = none) :
    ∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ u ∈ rootPlaces S a t.root, LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2 := by
  obtain ⟨T, b, pre, post, inputs, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc] at listed
  obtain ⟨wf, _, _, _, _, _, initial⟩ := Ordinary.edge_origin env start know accepts plain trace point listed origin
  obtain ⟨made, kept, _⟩ := Ordinary.transfer_kept know accepts plain listed
  obtain ⟨ok, tail⟩ := actsKept_append (xs := pre) kept
  have formed : (Act.through ref path what ver).formedIn (T.applyAll pre) = true := tail.1
  have noLength := through_ordinary formed one
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨A, al⟩ := Ordinary.transfer_alive know accepts plain (pre := pre) (post := [.through ref path what ver] ++ post)
    listed wf taken (fun u hu cv => (initial u hu cv).2.1) given cover
  exact ordinary_write_paths know.laws (kept_wf know.laws wf ok) cover al valid resolves formed.2 one
    content typed ordinary noLength

end Kernel.DescribeProof.HeldReferences
