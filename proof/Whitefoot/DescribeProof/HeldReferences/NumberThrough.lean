module

public import Whitefoot.DescribeProof.HeldReferences.NumberQuiet
public import Whitefoot.DescribeProof.HeldReferences.WritePaths

/-! # A write through a temporary cannot start at the scalar -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

theorem number_reference_spots (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {v : SValuation}
    {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {A : Place → σ.Ty → Prop} (al : AliveNumbers st v a A) {ref : String}
    (has : st.has (st.canon ref) = true) (valid : referenceValid st a v ref = true)
    (resolves : TemporaryResolves σ st v a ref) (known : st.placesKnown ref = true) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) {h : Held}
    {tr ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (ref' : σ.referent tr = some ty) :
    t.writable = true → ∀ y ∈ h.typedPlaces ty, Reached σ a.store A y.1 y.2 ∨ (Wordlike σ a.store A y.1 ∧ ReadOnly st t.root) := by
  have canon := canon_of_has wf has
  intro writes y mem
  have unmarked := writable_ordinary writes
  by_cases held : st.holdersOf ref = []
  · obtain ⟨t', one', _, _, led⟩ := resolves held h tr ty content typed ref'
    obtain rfl : t = t' := (List.cons.inj (one.symm.trans one')).1
    obtain ⟨_, u, spot, way⟩ := led y mem
    suffices up : A u.1 u.2 ∨ (Wordlike σ a.store A u.1 ∧ ReadOnly st t.root) by
      rcases up with up | ⟨word, only⟩
      · exact .inl ⟨u.1, u.2, up, way⟩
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
            exact .inl (al.root t.root ver p b (mem_of_lookup _ hv) formal at_ typedV).2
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
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at cond
              obtain ⟨cond, marks⟩ := cond
              have free : t''.writable = true := by
                rcases Bool.or_eq_true_iff.1 (Bool.and_eq_true_iff.1 marks).2 with one | one
                · exact one
                · simp [writes] at one
              obtain ⟨p, at_, still⟩ := (Option.any_eq_true _ _).1 cond.1.1
              have track := al.held r ver p root at_ still
              have ordinary : Tracked σ st v a.store A ver := track.ordinary fun tg eq => by
                rw [oneV] at eq
                cases eq
                exact writable_ordinary free
              obtain ⟨tg, oneV', settled⟩ := ordinary h' tv ty' contentV typedV' refV cond.1.2
              have eq : t'' = tg := (List.cons.inj (oneV.symm.trans oneV')).1
              have same : tg.root = t.root := by
                rw [← eq]
                exact eq_of_beq cond.2
              rcases settled.places u spot with up | word
              · exact .inl up
              · exact .inr ⟨word.beside, by
                  rw [← same]
                  exact (settled.word u spot word.beside).readOnly (by rw [← eq]; exact free)⟩
            · cases spot
  · have track := numbers_ref laws wf cover al (referenceValid_held valid held) held
    have tracked := track.ordinary (fun tg eq => by
      rw [targetsOf_canon _ canon, one] at eq
      cases eq
      exact unmarked)
    obtain ⟨tg, one', settled⟩ := tracked_name canon tracked content typed ref' known
    obtain rfl : t = tg := (List.cons.inj (one.symm.trans one')).1
    rcases settled.places y mem with up | word
    · exact .inl ⟨y.1, y.2, up, ledFrom_self _ _ _⟩
    · exact .inr ⟨word.beside, (settled.word y mem word.beside).readOnly writes⟩

theorem saved_number_spots {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {a : ArrivalAt σ}
    {A : Place → σ.Ty → Prop} (al : AliveNumbers st v a A) {ref : String} (has : st.has (st.canon ref) = true)
    (saved : SavedTarget st a v ref) (known : st.placesKnown ref = true) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) {h : Held}
    {tr ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (ref' : σ.referent tr = some ty) (writes : t.writable = true) :
    ∀ y ∈ h.typedPlaces ty, Reached σ a.store A y.1 y.2 ∨ (Wordlike σ a.store A y.1 ∧ ReadOnly st t.root) := by
  have track : TracksEither st v a.store A (st.canon ref) :=
    savedTarget_tracked al saved fun _ _ was targets known types content => was.copy targets known types content
  refine tracked_spots wf has (track.ordinary fun tg eq => ?_) known one content typed ref' writes
  rw [targetsOf_canon _ (canon_of_has wf has), one] at eq
  cases eq
  exact writable_ordinary writes

theorem number_through_led (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) {A : Place → σ.Ty → Prop} (al : AliveNumbers st v a A) {ref : String}
    (has : st.has (st.canon ref) = true)
    (resolves : TemporaryResolves σ st v a ref) (known : st.placesKnown ref = true) {t : RefTarget}
    (valid : referenceValid st a v ref = true ∨ SavedTarget st a v ref)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) {place : SPath}
    {p : Place} (at_ : throughPlace σ st v a.store ref t place = some p)
    (writes : t.writable = true) (attributed : attributedWrite st a t.root p true = true) : ∃ tp, Reached σ a.store A p tp := by
  obtain ⟨h, tr, ty, content, typed, ref', sel⟩ := through_parts at_
  obtain ⟨y, mem, el, way⟩ := source_led sel
  have spots := valid.elim
    (fun valid => number_reference_spots laws wf cover al has valid resolves known one content typed ref' writes)
    fun saved => saved_number_spots wf al has saved known one content typed ref' writes
  rcases spots y mem with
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
  have writes := through_writable formed one
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  exact number_through_led laws wf cover al (has_of_isVal h1) resolves known valid one under writes attributed

end Kernel.DescribeProof.HeldReferences
