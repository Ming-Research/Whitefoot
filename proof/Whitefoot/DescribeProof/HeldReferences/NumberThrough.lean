module

public import Whitefoot.DescribeProof.HeldReferences.NumberQuiet
public import Whitefoot.DescribeProof.HeldReferences.WritePaths

/-! # A write through a temporary cannot start at the scalar -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

theorem number_reference_paths (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {v : SValuation}
    {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {A : Place → σ.Ty → Prop} (al : AliveNumbers st v a A) {ref : String}
    (has : st.has (st.canon ref) = true) (valid : referenceValid st a v ref = true)
    (resolves : TemporaryResolves σ st v a ref) (known : st.placesKnown ref = true) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) {h : Held}
    {tr ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (ref' : σ.referent tr = some ty) :
    t.entriesLength = false → ∀ y ∈ h.typedPlaces ty, (Reached σ a.store A y.1 y.2 ∧
      (∀ d, st.formal? t.root = some d → st.formalsRooted = true → d.writes ≠ [] →
        ∃ z ∈ rootPlaces st a t.root, LedFrom σ a.store z.1 z.2 y.1 y.2)) ∨ (Wordlike σ a.store A y.1 ∧ ReadOnly st t.root) := by
  have canon := canon_of_has wf has
  intro unmarked y mem
  by_cases held : st.holdersOf ref = []
  · obtain ⟨t', one', target, _, led⟩ := resolves held h tr ty content typed ref'
    obtain rfl : t = t' := (List.cons.inj (one.symm.trans one')).1
    obtain ⟨_, u, spot, way⟩ := led y mem
    suffices up : (A u.1 u.2 ∧
        (∀ d, st.formal? t.root = some d → st.formalsRooted = true → d.writes ≠ [] →
          ∃ z ∈ rootPlaces st a t.root, LedFrom σ a.store z.1 z.2 u.1 u.2)) ∨ (Wordlike σ a.store A u.1 ∧ ReadOnly st t.root) by
      rcases up with up | ⟨word, only⟩
      · refine .inl ⟨⟨u.1, u.2, up.1, way⟩, ?_⟩
        intro d formal rooted writes
        obtain ⟨z, hz, there⟩ := up.2 d formal rooted writes
        exact ⟨z, hz, ledFrom_trans there way⟩
      · exact .inr ⟨wordlike_below word (ledFrom_covers way), only⟩
    unfold rootSpots at spot
    rcases List.mem_append.1 spot with spot | spot
    · cases formal : st.formal? t.root with
      | some d => simp [formal] at spot
      | none =>
        cases at_ : a.place t.root with
        | none => simp [formal, at_] at spot
        | some p =>
          cases typedV : (st.rootVer t.root).bind st.tyOf with
          | none => simp [formal, at_, typedV] at spot
          | some b =>
            have eq : u = (p, b) := by simpa [formal, at_, typedV] using spot
            obtain ⟨ver, hv, typedV⟩ := Option.bind_eq_some_iff.1 typedV
            rw [eq]
            refine .inl ⟨(al.root t.root ver p b (mem_of_lookup _ hv) formal at_ typedV).2, ?_⟩
            intro d found
            rw [formal] at found
            cases found
    · obtain ⟨⟨r, ver⟩, root, spot⟩ := List.mem_flatMap.1 spot
      dsimp only at spot
      cases contentV : contentIn (evalAll σ v st) ver with
      | none => simp [contentV] at spot
      | some h' =>
        cases typedV : (st.tyOf ver).bind σ.referent with
        | none => simp [contentV, typedV] at spot
        | some ty' =>
          obtain ⟨tv, typedV', refV⟩ := Option.bind_eq_some_iff.1 typedV
          rw [contentV, typedV] at spot
          cases oneV : (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) with
          | nil =>
            rw [oneV] at spot
            cases spot
          | cons t'' more =>
          cases more with
          | cons _ _ =>
            rw [oneV] at spot
            cases spot
          | nil =>
            rw [oneV] at spot
            dsimp only at spot
            split at spot
            · next cond =>
              rw [Bool.and_eq_true, Bool.and_eq_true] at cond
              obtain ⟨p, at_, still⟩ := (Option.any_eq_true _ _).1 cond.1.1
              have track := al.held r ver p root at_ still
              have ordinary : Tracked σ st v a.store A ver := by
                rcases track with ⟨ordinary, _⟩ | ⟨q, ks, value, number⟩
                · exact ordinary
                obtain rfl := Option.some.inj (contentV.symm.trans value)
                have info := (number tv ty' typedV' refV cond.1.2).2 t''
                  (by rw [oneV]; exact List.mem_cons_self)
                obtain ⟨_, _, c, g, proj, capture, apart⟩ := info.1
                have same : t''.root = t.root := eq_of_beq cond.2
                rw [same] at proj
                obtain ⟨base, k, bt, par, hp, hr, _, ht, hb, to_⟩ := targetAt_open target unmarked
                have stand := stand_of cover hp hr ht hb
                have inside : Inside st t base par y.1 := by
                  cases h with
                  | owned => cases mem
                  | ref =>
                    rw [List.mem_singleton.mp mem]
                    exact way_inside stand to_
                  | range => exact (to_.2.each y.1 (places_held mem)).2
                obtain ⟨z, hz, above⟩ := (inside_iff stand).mp inside
                rw [proj] at hb
                obtain rfl := Option.some.inj (capture.symm.trans hb)
                have down := ledFrom_covers way
                rw [List.mem_singleton.mp spot] at down
                have clash : z.overlaps q = true := Bool.or_eq_true_iff.mpr (covers_comparable above down)
                cases (apart z hz).symm.trans clash
              obtain ⟨tg, oneV', settled⟩ := ordinary h' tv ty' contentV typedV' refV cond.1.2
              have eq : t'' = tg := (List.cons.inj (oneV.symm.trans oneV')).1
              have same : tg.root = t.root := by
                rw [← eq]
                exact eq_of_beq cond.2
              rcases settled.places u spot with up | word
              · refine .inl ⟨up, ?_⟩
                intro d formal rooted writes
                rw [← same] at formal ⊢
                exact projected_copy_paths laws cover al settled formal rooted writes u spot
              · exact .inr ⟨word.beside, by rw [← same]; exact settled.word u spot word.beside⟩
            · cases spot
  · have track := numbers_ref laws wf cover al (referenceValid_held valid held) held
    have tracked := track.ordinary (fun tg eq => by
      rw [targetsOf_canon _ canon, one] at eq
      cases eq
      exact unmarked)
    obtain ⟨tg, one', settled⟩ := tracked_name canon tracked content typed ref' known
    obtain rfl : t = tg := (List.cons.inj (one.symm.trans one')).1
    rcases settled.places y mem with up | word
    · refine .inl ⟨⟨y.1, y.2, up, ledFrom_self _ _ _⟩, ?_⟩
      exact fun _ formal rooted writes => projected_copy_paths laws cover al settled formal rooted writes y mem
    · exact .inr ⟨word.beside, settled.word y mem word.beside⟩

theorem number_reference_spots (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {v : SValuation}
    {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {A : Place → σ.Ty → Prop} (al : AliveNumbers st v a A) {ref : String}
    (has : st.has (st.canon ref) = true) (valid : referenceValid st a v ref = true)
    (resolves : TemporaryResolves σ st v a ref) (known : st.placesKnown ref = true) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) {h : Held}
    {tr ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (ref' : σ.referent tr = some ty) :
    t.entriesLength = false → ∀ y ∈ h.typedPlaces ty, Reached σ a.store A y.1 y.2 ∨ (Wordlike σ a.store A y.1 ∧ ReadOnly st t.root) := by
  intro unmarked y mem
  exact (number_reference_paths laws wf cover al has valid resolves known one content typed ref' unmarked y mem).imp
    And.left id

theorem number_through_led (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) {A : Place → σ.Ty → Prop} (al : AliveNumbers st v a A) {ref : String}
    (has : st.has (st.canon ref) = true) (valid : referenceValid st a v ref = true)
    (resolves : TemporaryResolves σ st v a ref) (known : st.placesKnown ref = true) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) {place : SPath}
    {p : Place} (at_ : throughPlace σ st v a.store ref t place = some p)
    (unmarked : t.entriesLength = false) (attributed : attributedWrite st a t.root p true = true) : ∃ tp, Reached σ a.store A p tp := by
  obtain ⟨h, tr, ty, content, typed, ref', sel⟩ := through_parts at_
  obtain ⟨y, mem, el, way⟩ := source_led sel
  rcases number_reference_spots laws wf cover al has valid resolves known one content typed ref' unmarked y mem with
    ⟨u, tu, spot, way'⟩ | ⟨_, only⟩
  · exact ⟨el, u, tu, spot, ledFrom_trans way' way⟩
  · rw [readOnly_attributes only] at attributed
    cases attributed

theorem number_through (laws : StateLaws σ) {S : State σ} {ref ver : String} {place : SPath}
    {wk : WriteKind} : NumberAct S (.through ref place wk ver) := by
  intro made wf formed coded kept u w a b A cover al tracked there taken output after
  suffices next : ∃ B, AfterWith TracksEither S u a A (.through ref place wk ver) w b B by
    obtain ⟨B, next⟩ := next
    exact ⟨B, next, fun _ eq => nomatch eq⟩
  refine aliveWith_through (write_numbers laws) laws wf formed coded.1 cover al taken output after ?_
  intro t p one valid resolves known under attributed
  have ordinary := through_ordinary formed one
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  exact number_through_led laws wf cover al (has_of_isVal h1) valid resolves known one under ordinary attributed

end Kernel.DescribeProof.HeldReferences
