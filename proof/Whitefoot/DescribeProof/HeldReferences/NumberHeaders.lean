module

public import Whitefoot.DescribeProof.HeldReferences.NumberSummary

/-! # Entry and back edge of a loop with saved numbers -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences.WithNumbers

open StateProof StateProof.Growing StateProof.Extend ClauseReads

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}

theorem summary_target (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    {v w : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ I a v)
    (keeps : KeepsInputs E v w) (place : w.place = v.place)
    {l : HeaderLoc} {tg : RefTarget} (fits : l.describes tg = true)
    {P : Place → σ.Ty → Prop} {g : Held} {ty : σ.Ty} (old : AtTarget I v a.store P tg g ty)
    (precise : l.plain = false → tg.entriesLength = true → tg.path = [] →
      (I.projectionOf tg.root).isSome = true → l.entriesLength = true ∧ l.path = [])
    {r : String} (good : targetAt σ (headerSummaries E h) w a.store (h.target (headerBases E h) r l) g ty = true)
    (counts : CountedPath σ (headerSummaries E h) w (h.target (headerBases E h) r l).path) :
    AtTarget (headerSummaries E h) w a.store P (h.target (headerBases E h) r l) g ty := by
  have made := headerSummaries_made laws (wellFormed_iff.mp A.wE) (headerOk_of formed)
  have bases := headerBases_made (wellFormed_iff.mp A.wE) (headerOk_of formed)
  have wf := made.wf.wellFormed
  let new := h.target (headerBases E h) r l
  obtain ⟨root, _, _, path, same, _⟩ := SavedPaths.described_path
    (i := fun _ => none) (j := fun _ => none) fits (SavedPaths.nameBase h r l.root) fun _ _ _ => rfl
  rw [← SavedPaths.indexPath_named] at same
  have empty : tg.path = [] → new.path = [] := by
    intro nil
    rw [nil] at path
    have len := SavedPaths.same_length same
    rw [(List.append_eq_nil_iff.mp path.symm).1] at len
    exact List.length_eq_zero_iff.mp len
  have eq : new.root = tg.root := root
  have proj : new.projection = (headerSummaries E h).projectionOf new.root :=
    (HeaderArrived.projection_known A.wE bases.wf.wellFormed bases.rooted.known l.root).trans
      (HeaderArrived.projection_known A.wE wf made.rooted.known l.root).symm
  have heq : (headerSummaries E h).projectionOf new.root = I.projectionOf tg.root := by
    rw [eq, HeaderArrived.projection_known A.wI wf (made.rooted.known.trans A.known.symm)]
  have parent : ∀ c, I.projectionOf tg.root = some c →
      contentIn (evalAll σ w (headerSummaries E h)) c = contentIn (evalAll σ v I) c := by
    intro c hc
    rw [HeaderArrived.projection_known A.wE A.wI A.known] at hc
    obtain ⟨d, formal, _, rfl⟩ := projection_formal hc
    exact content_shared A.wE A.wI wf A.sub made.rooted.adds.nodes keeps
      (has_of_isVal (wf_known A.wE _ (known_of_formal formal)).2)
  rcases old with ⟨was, runs⟩ | ⟨q, ks, value, mark, other, hit, info, safe⟩ | own
  · refine .inl ⟨settled_summary laws A formed keeps place fits was good
      (fixed_summary laws A formed cover keeps place fits was good counts), fun m es ks held => ?_⟩
    obtain ⟨⟨nil, addr, c, xs, zs, hc, cap, slots⟩ | own, safe⟩ := runs m es ks held
    · exact ⟨.inl ⟨empty nil, by change w.place new.root = _; rw [place, eq, addr],
        c, xs, zs, heq.trans hc, (parent c hc).trans cap, slots⟩, safe⟩
    · subst held
      refine ⟨.inr ⟨fun _ c hc => ?_, proj, fun el q past => ?_⟩, safe⟩
      · obtain ⟨g, cap, holds⟩ := run_within cover was own.outside c (heq.symm.trans hc)
        exact ⟨g, (parent c (heq.symm.trans hc)).trans cap, holds⟩
      · exact ((fixed_summary_anchors laws A formed cover keeps place fits was good counts).2 m
          (List.mem_singleton.2 rfl) el q past).elim (own.sunk el q) And.right
  rotate_left
  · -- Below a cover the length is one of the places the cover has. At its own location
    -- it stays exact, and its path is kept as the cover of that location would keep it.
    have single := own.single
    have marked := own.mark
    have other := own.other
    obtain ⟨q, ks, rfl⟩ := own.ref
    obtain ⟨l0, none_, settled⟩ := own.saved
    have plain : l.plain = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      unfold HeaderLoc.describes at fits
      rw [yes, ite_eq_left rfl] at fits
      exact other (eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).2).1)
    have parts := fits
    unfold HeaderLoc.describes at parts
    rw [plain, ite_eq_right Bool.false_ne_true] at parts
    obtain ⟨at_, parts⟩ := Bool.and_eq_true_iff.mp parts
    obtain ⟨kind, allowed⟩ := Bool.and_eq_true_iff.mp parts
    obtain ⟨mode, shape⟩ := Bool.and_eq_true_iff.mp kind
    have mode : l.mode = none := (eq_of_beq mode).symm.trans single
    cases wide : l.cover with
    | true =>
      have lengths : l.lengths = true := by
        rw [wide, ite_eq_left rfl] at allowed
        simpa [RefTarget.writable, marked] using allowed
      have fits' : l.describes (underLengths tg l0) = true := by
        unfold HeaderLoc.describes
        rw [plain, ite_eq_right Bool.false_ne_true, wide, ite_eq_left rfl]
        exact Bool.and_eq_true_iff.mpr ⟨at_, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨beq_iff_eq.mpr (none_.trans mode.symm), shape⟩, Bool.or_eq_true_iff.mpr (.inl lengths)⟩⟩
      exact .inl ⟨settled_summary laws A formed keeps place fits' settled good
        (fixed_summary laws A formed cover keeps place fits' settled good counts), fun _ _ _ eq => nomatch eq⟩
    | false =>
      rw [wide, ite_eq_right Bool.false_ne_true] at allowed
      obtain ⟨allowed, _⟩ := Bool.and_eq_true_iff.mp allowed
      obtain ⟨exact_, long⟩ := Bool.and_eq_true_iff.mp allowed
      have exact_ : l.entriesLength = true := (eq_of_beq exact_).trans marked
      have long : l.path.length = tg.path.length := by
        rw [marked] at long
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at long
        exact eq_of_beq long.2
      have back : new.path = [] → tg.path = [] := by
        intro nil
        have named : new.path.length = l.path.length := by
          change (h.indexPath r l.root l.path).length = _
          rw [SavedPaths.indexPath_named]
          exact SavedPaths.named_length _ _
        rw [nil] at named
        exact List.length_eq_zero_iff.mp (long.symm.trans named.symm)
      have outside : ∀ z : EntriesWord, z.held = .ref q ks → Outside (headerSummaries E h) w new z.map := by
        intro z same nil c hc
        obtain ⟨g, cap, holds⟩ := own.outside z same (back nil) c (heq.symm.trans hc)
        exact ⟨g, (parent c (heq.symm.trans hc)).trans cap, holds⟩
      have otherNew : new.capture ≠ .plain := by simp [new, HeaderInfo.target, plain]
      let wider : HeaderLoc := { l with cover := true, lengths := true }
      have fits' : wider.describes (underLengths tg l0) = true := by
        unfold HeaderLoc.describes
        rw [show wider.plain = false from rfl, ite_eq_right Bool.false_ne_true, show wider.cover = true from rfl,
          ite_eq_left rfl]
        exact Bool.and_eq_true_iff.mpr ⟨at_, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨beq_iff_eq.mpr (none_.trans mode.symm), shape⟩, Bool.or_eq_true_iff.mpr (.inl rfl)⟩⟩
      have good' : targetAt σ (headerSummaries E h) w a.store (h.target (headerBases E h) r wider) (.ref q ks) ty = true :=
        under_hit outside exact_ otherNew good wider mode
      exact .inr (.inr ⟨exact_, otherNew, good, outside, proj, own.table, wider, mode,
        (settled_summary laws A formed keeps place fits' settled good'
          (fixed_summary laws A formed cover keeps place fits' settled good' counts)).rechosen
          (some (h.choiceName r l.root l.numbered))⟩)
  obtain ⟨nil, _, c, par, hc, val, sep⟩ := info
  have plain : l.plain = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    unfold HeaderLoc.describes at fits
    rw [yes, ite_eq_left rfl] at fits
    exact other (eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).2).1)
  have marked := (precise plain mark nil (by rw [hc]; rfl)).1
  exact .inr (.inl ⟨q, ks, value, marked, by simp [HeaderInfo.target, plain], good,
    ⟨empty nil, proj, c, par, heq.trans hc, (parent c hc).trans val, sep⟩, safe⟩)

theorem tracked_summaries (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    {v w : SValuation} {a : ArrivalAt σ} {P : Place → σ.Ty → Prop}
    (cover : CoversUnder σ I a v) (al : AliveNumbers I v a P) (keeps : KeepsInputs E v w)
    (took : w.took = v.took) (place : w.place = v.place) (from_ : SummaryFrom σ E I h v w a)
    {r x : String} {p : Place} (mem : (r, x) ∈ (headerSummaries E h).roots)
    (at_ : a.place r = some p) (valid : σ.refValid a.history p.root = true) :
    TracksEither (headerSummaries E h) w a.store P x := by
  cases hs : h.summaries.any (·.1 == r) with
  | false => exact tracked_unchanged laws A formed retained keeps took place al mem hs at_ valid
  | true =>
    obtain ⟨⟨r', ls⟩, hr, he⟩ := List.any_eq_true.1 hs
    have eq : r' = r := beq_iff_eq.1 he
    subst r'
    have wf := (headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)).wf.wellFormed
    obtain ⟨_, _, D⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of formed)).done r ls hr
    have name : x = HeaderSummary.versionName h r := D.root (r, x) mem rfl
    subst x
    have content : contentIn (evalAll σ w (headerSummaries E h)) (HeaderSummary.versionName h r) =
        contentIn (evalAll σ w (headerSummaries E h)) (h.summaryName r) :=
      node_content wf w (node?_mem D.version).1
    obtain ⟨q, g, hq, hg, value⟩ := HeaderSummary.summary_stored from_.1 hr
    obtain rfl := Option.some.inj (at_.symm.trans hq)
    apply tracks_of_target
    intro held t ty actual typed ref _
    obtain rfl := Option.some.inj (actual.symm.trans (content.trans value))
    obtain ⟨l, _, tg, _, fits, old, precise, selected, good, counts⟩ :=
      summary_pair laws A formed described from_ cover al hr mem at_ valid hg typed ref
    exact ⟨_, selected, summary_target laws A formed cover keeps place fits old precise good counts⟩

theorem tracked_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    {v w : SValuation} {a : ArrivalAt σ} {P : Place → σ.Ty → Prop}
    (cover : CoversUnder σ I a v) (al : AliveNumbers I v a P) (keeps : KeepsInputs E v w)
    (from_ : SummaryFrom σ E I h v w a) (after : CoversUnder σ (header σ derives E h).readMeasures a w)
    {r x : String} {p : Place} (mem : (r, x) ∈ (header σ derives E h).readMeasures.roots)
    (at_ : a.place r = some p) (valid : σ.refValid a.history p.root = true) :
    TracksEither (header σ derives E h).readMeasures w a.store P x := by
  apply tracks_of_target
  intro g t ty actual typed ref known
  have old := header_reference_mem laws derives A formed own mem typed ref
  have H := headerReads laws derives A.wE formed
  have final := FormsProof.header_made laws derives A.wE formed
  have tracked := tracked_summaries laws A formed described retained cover al keeps
    (after.1.trans cover.1.symm) (after.2.1.trans cover.2.1.symm) from_ old at_ valid
  have has := has_of_isVer (wf_rootVer H.wfs (r, x) old)
  have moved := tracked.extend H.wfs final.wf final.sub
    (JoinCovered.formal_same H.wfs final.wf (final.known.trans H.knowns.symm))
    (fun _ _ => rfl) rfl (fun _ _ => rfl) has
    (fun _ _ _ _ _ _ _ hr ht => header_target_root laws derives A.wE formed hr ht)
  exact moved.atTarget actual typed ref known

theorem alive_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    {a : ArrivalAt σ} (unmarked : a.saved = none) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    (shares : Iterations.SharesRoots E I) (stay : h.keptByNexts E nexts = true)
    {v w : SValuation} {P : Place → σ.Ty → Prop}
    (cover : CoversUnder σ I a v) (al : AliveNumbers I v a P) (keeps : KeepsInputs E v w)
    (from_ : SummaryFrom σ E I h v w a) (after : CoversUnder σ (header σ derives E h).readMeasures a w)
    (apart : FormalsApart.Separate I a)
    (entered : ∀ r d, I.formal? r = some d →
      (header σ derives E h).readMeasures.rootVer d.parameter = some (entryVerName d.parameter) →
      I.rootVer d.parameter = some (entryVerName d.parameter)) :
    AliveNumbers (header σ derives E h).readMeasures w a (retainedPlaces (header σ derives E h).readMeasures a P) := by
  have final := FormsProof.header_made laws derives A.wE formed
  have formal := JoinCovered.formal_same A.wI final.wf (final.known.trans A.known.symm)
  have whole : ∀ r x p, (r, x) ∈ I.roots → I.formal? r = none → a.place r = some p → p.path = [] := by
    intro r x p mem ordinary place
    obtain ⟨n, hn, name⟩ := node_of_has (has_of_isVer (wf_rootVer A.wI (r, x) mem))
    have typed := tyOf_of_mem (wf_parts A.wI).1 hn
    rw [name] at typed
    exact (al.root r x p _ mem ordinary place typed).1
  refine ⟨fun u tu x tx hu hx => al.aligned u tu x tx hu.1 hx.1,
    ?_, ?_, ?_, ?_, ?_, ?_, header_plain laws derives A.wE formed (entered_plain stay), ?_, ?_, ?_,
    fun _ _ eq => by rw [unmarked] at eq; cases eq⟩
  · intro x tx spot
    obtain ⟨y, mem, covers⟩ := al.inside x tx spot.1
    exact ⟨y, header_covers laws derives A formed stay keeps apart
      (by rw [← (covers_iff.1 covers).1]; exact spot.2) shares whole mem, covers⟩
  · intro r x p t mem ordinary place typed
    obtain ⟨y, old, yt⟩ := header_input_type laws derives A formed shares stay mem typed
    obtain ⟨empty, one⟩ := al.root r y p t old ((formal r).symm.trans ordinary) place yt
    exact ⟨empty, one, r, x, p, mem, place, rfl⟩
  · intro r x d p g t mem projection entry place valid capture typed
    obtain ⟨y, old, yt⟩ := header_input_type laws derives A formed shares stay mem typed
    intro z hz
    have prior := (formal r).symm.trans projection
    have keep := passed_retained final.wf after mem projection entry
      ((formal d.parameter).trans (al.own r d prior).1) place capture (places_held hz)
    obtain ⟨one, word⟩ := al.passed r y d p g t old prior (entered r d prior entry) place valid capture yt z hz
    exact ⟨placed_retained keep one, fun w => word ((word_retained keep).1 w)⟩
  · intro r x p mem place valid
    apply tracks_of_target
    intro g t ty content typed ref known
    have track := tracked_header laws derives A formed own described retained cover al keeps from_
      after mem place valid
    obtain ⟨tg, one, was⟩ := track.atTarget content typed ref known
    refine ⟨tg, one, ?_⟩
    rcases was with ⟨old, runs⟩ | ⟨q, ks, value, mark, other, hit, info, safe⟩ | length
    · refine .inl ⟨settled_retained after old, fun m es ks eq => ?_⟩
      obtain ⟨key, map⟩ := runs m es ks eq
      exact ⟨key, map.sub (fun _ _ h => h.1)⟩
    rotate_left
    · exact .inr (.inr (length.within (fun _ _ h => h.1) fun _ => settled_retained after))
    refine .inr (.inl ⟨q, ks, value, mark, other, hit, info, fun z eq => ?_⟩)
    rintro y ty ⟨x, tx, spot, way⟩
    exact safe z eq y ty ⟨x, tx, spot.1, way⟩
  · intro r x t mem typed ref known o
    obtain ⟨ty, refers⟩ := Option.isSome_iff_exists.1 ref
    obtain ⟨y, old, yt, ky, same⟩ := header_binding laws derives A formed own described retained cover al after
      mem typed refers known
    rw [same]
    exact al.refers r y t old yt ref ky o
  · intro r x t mem other typed ref
    obtain ⟨ty, refers⟩ := Option.isSome_iff_exists.1 ref
    rw [formal] at other
    refine Bool.eq_false_iff.2 fun known => ?_
    obtain ⟨y, old, yt, ky⟩ := header_prior laws derives A formed own described retained mem typed refers known
    exact absurd ky (by rw [al.clean r y t old other yt ref]; decide)
  · intro r d projection
    rw [formal] at projection ⊢
    exact al.own r d projection
  · intro r x t r' x' p p' mem ordinary typed ref mem' other place place'
    obtain ⟨y, old, yt⟩ := header_input_type laws derives A formed shares stay mem typed
    obtain ⟨n, hn, name⟩ := node_of_has (has_of_isVer (wf_rootVer final.wf (r', x') mem'))
    have typed' := tyOf_of_mem (wf_parts final.wf).1 hn
    rw [name] at typed'
    obtain ⟨z, old', _⟩ := header_input_type laws derives A formed shares stay mem' typed'
    rw [formal] at ordinary other
    exact al.apart r y t r' z p p' old ordinary yt ref old' other place place'
  · intro r x mem t typed ref known
    obtain ⟨ty, refers⟩ := Option.isSome_iff_exists.1 ref
    obtain ⟨y, old, yt, ky, same⟩ := header_binding laws derives A formed own described retained cover al after
      mem typed refers known
    rw [same]
    exact al.filled r y old t yt ref ky

/-- The first arrival needs only the references carried by the entering
acts. The same valuation supplies both parts of the invariant. -/
theorem entering_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {a : ArrivalAt σ}
    (unmarked : a.saved = none)
    (wf : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput E = true) (stay : h.keptByNexts E nexts = true)
    {prior : SValuation → Prop} {w : SValuation} {P : Prop}
    (apart : FormalsApart.Separate E a)
    (before : ∀ v, prior v → CoversUnder σ E a v → (∃ A, AliveNumbers E v a A) ∧ (P → TypedAt E v a))
    (from_ : FromHeader E E h a prior w) (after : CoversUnder σ (header σ derives E h).readMeasures a w) :
    (∃ A, AliveNumbers (header σ derives E h).readMeasures w a A) ∧
      (P → TypedAt (header σ derives E h).readMeasures w a) := by
  obtain ⟨v, hv, cover, keeps, summary, _⟩ := from_
  obtain ⟨⟨A, al⟩, typed⟩ := before v hv cover
  have arrived := Arrived.self wf h
  have shares : Iterations.SharesRoots E E :=
    ⟨wf, rfl, fun rv mem => ⟨rv.2, mem, rfl⟩, fun _ _ _ _ => rfl⟩
  refine ⟨⟨_, alive_header laws derives unmarked arrived formed own described (.inl rfl) shares stay cover al keeps
    summary after apart ?_⟩, fun hp =>
      typed_header laws derives arrived formed own described (.inl rfl) cover al (typed hp) after⟩
  · exact fun _ _ _ entry => (header_entry laws derives wf formed entry).1

/-- The next iteration takes its binding contents from the back edge,
but its version names and formal types from the entering state. -/
theorem returning_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {a : ArrivalAt σ}
    (unmarked : a.saved = none)
    (origin : HasEntry E) (wi : I.WellFormed = true) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (mem : I ∈ nexts) (kept : h.keptBy E I = true) (described : h.describesInput I = true)
    (stay : h.keptByNexts E nexts = true)
    {prior : SValuation → Prop} {w : SValuation} {P : Prop}
    (apart : FormalsApart.Separate I a)
    (before : ∀ v, prior v → CoversUnder σ I a v → (∃ A, AliveNumbers I v a A) ∧ (P → TypedAt I v a))
    (from_ : FromHeader E I h a prior w) (after : CoversUnder σ (header σ derives E h).readMeasures a w) :
    (∃ A, AliveNumbers (header σ derives E h).readMeasures w a A) ∧
      (P → TypedAt (header σ derives E h).readMeasures w a) := by
  obtain ⟨v, hv, cover, keeps, summary, _⟩ := from_
  obtain ⟨⟨A, al⟩, typed⟩ := before v hv cover
  have arrived := Arrived.next laws origin.1 wi formed mem kept stay
  have parts := Iterations.headerParts_of laws formed
  have shares : Iterations.SharesRoots E I :=
    ⟨wi, arrived.known, parts.roots _ mem, fun e he x hx => (parts.params e he x hx).2.2 _ mem⟩
  exact ⟨⟨_, alive_header laws derives unmarked arrived formed own described (.inr kept) shares stay cover al keeps
    summary after apart (fun _ _ hd => parameter_on_return laws derives arrived formed origin hd)⟩,
    fun hp => typed_header laws derives arrived formed own described (.inr kept) cover al (typed hp) after⟩

end Kernel.DescribeProof.HeldReferences.WithNumbers
