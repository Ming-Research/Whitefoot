module

public import Whitefoot.DescribeProof.HeldReferences.Retained
public import Whitefoot.DescribeProof.HeldReferences.HeaderPaths
public import Whitefoot.DescribeProof.HeldReferences.Parameters

/-!
# The roots at a loop's header

A version inherited from the entering state need only be a member of
the root list. For a new version, the summary or overlay records the
type of the root looked up in that state [STATE-5].
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ClauseReads

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}

theorem summary_input_type (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (shares : Iterations.SharesRoots E I) {r x : String} {t : σ.Ty}
    (mem : (r, x) ∈ (headerSummaries E h).roots) (typed : (headerSummaries E h).tyOf x = some t) :
    ∃ y, (r, y) ∈ I.roots ∧ I.tyOf y = some t := by
  have made := headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)
  have wf := made.wf.wellFormed
  cases hs : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨⟨r', ls⟩, hr, eq⟩ := List.any_eq_true.1 hs
    have same : r' = r := beq_iff_eq.1 eq
    subst r'
    obtain ⟨u, hu, D⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of formed)).done r ls hr
    obtain ⟨e, he, ht⟩ := HeaderSummary.version_of_type hu
    have name : x = HeaderSummary.versionName h r := D.root (r, x) mem rfl
    subst x
    rw [tyOf_of_node? D.version] at typed
    obtain ⟨y, hy, yt⟩ := A.typed r e u he ht
    exact ⟨y, mem_of_lookup _ hy, yt.trans typed⟩
  | false =>
    rcases Iterations.root_cases A.wE (Iterations.headerParts_of laws formed) mem hs with
      ⟨old, _⟩ | ⟨_, e, u, he, ht, eq, node⟩
    · obtain ⟨y, hy, yt⟩ := shares.roots (r, x) old
      have has := has_of_isVer (wf_rootVer A.wE (r, x) old)
      rw [tyOf_cases A.wE wf made.rooted.adds.nodes (.inl has)] at typed
      exact ⟨y, hy, yt.trans typed⟩
    · have name : x = HeaderSummary.versionName h r := eq
      have xt : (headerSummaries E h).tyOf x = some u := by
        rw [name]
        exact tyOf_of_mem (wf_parts wf).1 node
      obtain ⟨y, hy, yt⟩ := A.typed r e u he ht
      exact ⟨y, mem_of_lookup _ hy, yt.trans (xt.symm.trans typed)⟩

theorem header_input_type (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (shares : Iterations.SharesRoots E I) (stay : h.keptByNexts E nexts = true)
    {r x : String} {t : σ.Ty} (mem : (r, x) ∈ (header σ derives E h).readMeasures.roots)
    (typed : (header σ derives E h).readMeasures.tyOf x = some t) :
    ∃ y, (r, y) ∈ I.roots ∧ I.tyOf y = some t := by
  have H := headerReads laws derives A.wE formed
  have final := FormsProof.header_made laws derives A.wE formed
  have quiet := FormsProof.header_quiet laws derives (wellFormed_iff.1 H.wf)
  have more := readMeasures_more laws (header_wf laws derives (wellFormed_iff.1 H.wf)).2
  rw [more.quiet.roots, quiet.roots] at mem
  rcases Classical.em (∃ b, h.counted = some b ∧ r = b.root) with ⟨b, hc, eq⟩ | no
  · subst r
    obtain ⟨tl, C, _, _, _, _, ok⟩ := H.counter b hc
    have same := C.unique x mem
    subst x
    have has := has_of_isVer (wf_rootVer H.wf (b.root, b.ver) mem)
    rw [tyOf_cases H.wf final.wf (quiet.trans more.quiet).adds.nodes (.inl has), C.type] at typed
    unfold HeaderInfo.keptByNexts at stay
    have binder := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 stay).1).2).1
    rw [hc, Option.all_some] at binder
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 binder
    obtain ⟨u, hu⟩ := HeaderInvariants.root_typed (wellFormed_iff.1 A.wE) he
    have eq := ok.root u (HeaderBinder.type_of_version (wellFormed_iff.1 A.wE) he hu)
    obtain ⟨y, hy, yt⟩ := A.typed _ _ _ he hu
    exact ⟨y, mem_of_lookup _ hy, yt.trans ((congrArg some eq).trans typed)⟩
  · have old := ((FormsProof.headerValues_kept laws derives (wellFormed_iff.1 H.wfs) (r := r)
      (other := True) fun _ b hc eq => no ⟨b, hc, eq⟩).2 trivial x).1 mem
    have has := has_of_isVer (wf_rootVer H.wfs (r, x) old)
    rw [tyOf_cases H.wfs final.wf final.sub (.inl has)] at typed
    exact summary_input_type laws A formed shares old typed

/-- A whole value a root has as the loop is entered is its version's own. -/
theorem entered_plain (stay : h.keptByNexts E nexts = true) :
    ∀ r ver n old y, (r, ver) ∈ E.roots → E.node? ver = some n → n.kind ≠ .ver (.write old [] (.value y)) := by
  intro r ver n old y mem found kind
  unfold HeaderInfo.keptByNexts at stay
  have whole := (Bool.and_eq_true_iff.1
    (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 stay).1).2).2).1
  have one := List.all_eq_true.1 whole (r, ver) mem
  dsimp only at one
  rw [found, Option.all_some, kind] at one
  cases one

/-- At a header, a whole value comes from a counter, a summary, or
the entering version. An overlay has its own version kind. -/
theorem header_plain (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (wE : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    (plain : ∀ r ver n old y, (r, ver) ∈ E.roots →
      E.node? ver = some n → n.kind ≠ .ver (.write old [] (.value y))) :
    ∀ r ver n old y, (r, ver) ∈ (header σ derives E h).readMeasures.roots →
      (header σ derives E h).readMeasures.node? ver = some n → n.kind ≠ .ver (.write old [] (.value y)) := by
  intro r x n old y mem found kind
  have H := headerReads laws derives wE formed
  have final := FormsProof.header_made laws derives wE formed
  have quiet := FormsProof.header_quiet laws derives (wellFormed_iff.1 H.wf)
  have more := readMeasures_more laws (header_wf laws derives (wellFormed_iff.1 H.wf)).2
  rw [more.quiet.roots, quiet.roots] at mem
  rcases Classical.em (∃ b, h.counted = some b ∧ r = b.root) with ⟨b, hc, eq⟩ | no
  · subst r
    obtain ⟨tl, C, _⟩ := H.counter b hc
    have same := C.unique x mem
    subst x
    have has := has_of_isVer (wf_rootVer H.wf (b.root, b.ver) mem)
    rw [node?_cases H.wf final.wf (quiet.trans more.quiet).adds.nodes (.inl has), C.node] at found
    cases Option.some.inj found
    cases kind
  have prior := ((FormsProof.headerValues_kept laws derives (wellFormed_iff.1 H.wfs) (r := r)
    (other := True) fun _ b hc eq => no ⟨b, hc, eq⟩).2 trivial x).1 mem
  have has := has_of_isVer (wf_rootVer H.wfs (r, x) prior)
  rw [node?_cases H.wfs final.wf final.sub (.inl has)] at found
  cases hs : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨⟨r', ls⟩, hr, eq⟩ := List.any_eq_true.1 hs
    have same : r' = r := beq_iff_eq.1 eq
    subst r'
    obtain ⟨_, _, D⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of formed)).done r ls hr
    have name : x = HeaderSummary.versionName h r := D.root (r, x) prior rfl
    rw [name, D.version] at found
    cases Option.some.inj found
    cases kind
  | false =>
    rcases Iterations.root_cases wE (Iterations.headerParts_of laws formed) prior hs with
      ⟨orig, _⟩ | ⟨_, e, u, _, _, eq, node⟩
    · have made := headerSummaries_made laws (wellFormed_iff.1 wE) (headerOk_of formed)
      have base := has_of_isVer (wf_rootVer wE (r, x) orig)
      rw [node?_cases wE H.wfs made.rooted.adds.nodes (.inl base)] at found
      exact plain r x n old y orig found kind
    · have name : x = HeaderSummary.versionName h r := eq
      have atName := node?_of_mem (wf_parts H.wfs).1 node
      dsimp only at atName
      rw [name, atName] at found
      cases Option.some.inj found
      cases kind

/-- A formal's capture is read from an entering node on both edges.
An ordinary binding uses its place in the arrival, independently of
the version the header gives it. -/
theorem header_covers (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true) (stay : h.keptByNexts E nexts = true)
    {v w : SValuation} (keeps : KeepsInputs E v w) {a : ArrivalAt σ} {y : Place}
    (apart : FormalsApart.Separate I a)
    (retained : Retains (header σ derives E h).readMeasures a y.root)
    (shares : Iterations.SharesRoots E I) (from_ : I = E ∨ h.keptBy E I = true)
    (whole : ∀ r x p, (r, x) ∈ I.roots → I.formal? r = none → a.place r = some p → p.path = [])
    (mem : y ∈ coverPlaces σ I v a) : y ∈ coverPlaces σ (header σ derives E h).readMeasures w a := by
  obtain ⟨r, x, root, at_⟩ := cover_mem.1 mem
  have final := FormsProof.header_made laws derives A.wE formed
  have formal := JoinCovered.formal_same A.wI final.wf (final.known.trans A.known.symm) r
  have still : (E.rootVer r).isSome = true → ∃ z, (header σ derives E h).readMeasures.rootVer r = some z := by
    intro present
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 present
    obtain ⟨t, ht⟩ := HeaderInvariants.root_typed (wellFormed_iff.1 A.wE) he
    obtain ⟨s, hs, st⟩ := HeaderBinder.summaries_typed laws A.wE formed he ht
    obtain ⟨z, hz, _⟩ := header_target_root laws derives A.wE formed hs st
    exact ⟨z, hz⟩
  rcases at_ with ⟨none_, place⟩ | ⟨d, g, hd, content, held⟩
  · cases constant : constantOfRoot r with
    | some c =>
      have present : (E.rootVer r).isSome = true := by
        rcases from_ with rfl | kept
        · exact Option.isSome_iff_ne_none.2 (lookup_ne_none _ root)
        · unfold HeaderInfo.keptBy at kept
          have one := List.all_eq_true.1 (Bool.and_eq_true_iff.1 kept).2 (r, x) root
          dsimp only at one
          rw [constant] at one
          exact one
      obtain ⟨z, hz⟩ := still present
      exact cover_mem.2 ⟨r, z, mem_of_lookup _ hz, .inl ⟨formal.trans none_, place⟩⟩
    | none =>
    obtain ⟨s, k, p, hk, hp, eq⟩ := retained
    obtain ⟨n, hn, name⟩ := node_of_has (has_of_isVer (wf_rootVer final.wf (s, k) hk))
    have typed := tyOf_of_mem (wf_parts final.wf).1 hn
    rw [name] at typed
    obtain ⟨z, old, _⟩ := header_input_type laws derives A formed shares stay hk typed
    cases hs : I.formal? s with
    | some f =>
      rw [Iterations.formal?_known A.wI] at none_ hs
      exact absurd eq.symm (apart.roots r ⟨x, root⟩ none_ constant y place s ⟨z, old⟩ (by rw [hs]; rfl) p hp)
    | none =>
      have same : p = y := by
        have py := whole r x y root none_ place
        have pp := whole s z p old hs hp
        cases p
        cases y
        simp only at eq py pp
        rw [eq, py, pp]
      exact cover_mem.2 ⟨s, k, hk, .inl ⟨(JoinCovered.formal_same A.wI final.wf
        (final.known.trans A.known.symm) s).trans hs, same ▸ hp⟩⟩
  have present : (E.rootVer r).isSome = true := by
    have known := known_of_formal hd
    rw [A.known] at known
    unfold HeaderInfo.keptByNexts at stay
    have rooted := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 stay).1).1
    exact List.all_eq_true.1 rooted (r, d) known
  obtain ⟨z, hz⟩ := still present
  have entry := (JoinCovered.formal_same A.wE A.wI A.known r).symm.trans hd
  have has := has_of_isVal (wf_known A.wE _ (known_of_formal entry)).2
  exact cover_mem.2 ⟨r, z, mem_of_lookup _ hz, .inr ⟨d, g, formal.trans hd,
    (content_shared A.wE A.wI final.wf A.sub final.enters keeps has).trans content, held⟩⟩

/-- A parameter still at its entry version at the header was neither
summarized nor overlaid. No version made by the loop can be an entry name. -/
theorem header_entry (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (wf : E.WellFormed = true) (formed : h.formedIn E nexts = true) {r : String}
    (entry : (header σ derives E h).readMeasures.rootVer r = some (entryVerName r)) :
    E.rootVer r = some (entryVerName r) ∧ h.summaries.any (·.1 == r) = false ∧ r ∉ h.overlayRoots := by
  have H := headerReads laws derives wf formed
  have quiet := FormsProof.header_quiet laws derives (wellFormed_iff.1 H.wf)
  have more := readMeasures_more laws (header_wf laws derives (wellFormed_iff.1 H.wf)).2
  rw [(quiet.trans more.quiet).rootVer] at entry
  have apart : ∀ b, h.counted = some b → r ≠ b.root := by
    intro b hc eq
    subst r
    obtain ⟨_, C, _⟩ := H.counter b hc
    have fresh := (HeaderBinder.binder_new laws wf formed hc).2.1.1
    exact ne_entry_of_made (fresh_parts fresh).2.2.1 _ (Option.some.inj (C.root.symm.trans entry))
  rw [H.roots r apart] at entry
  have mem := mem_of_lookup _ entry
  have parts := Iterations.headerParts_of laws formed
  have avoid := (parts.avoids r).version r
  cases hs : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨⟨r', ls⟩, hm, he⟩ := List.any_eq_true.1 hs
    have same : r' = r := beq_iff_eq.1 he
    subst r'
    obtain ⟨_, _, D⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of formed)).done r ls hm
    exact absurd (D.root (r, entryVerName r) mem rfl).symm
      (avoid (.inr (List.mem_map.2 ⟨(r, ls), hm, rfl⟩)))
  | false =>
    rcases Iterations.root_cases wf parts (rv := (r, entryVerName r)) mem hs with
      ⟨_, empty⟩ | ⟨overlay, _, _, _, _, name, _⟩
    · have off : ∀ x ∈ h.writes, x.1 ≠ r := by
        intro x hx eq
        have hit : x ∈ h.writes.filter (·.1 == r) := List.mem_filter.2 ⟨hx, beq_iff_eq.2 eq⟩
        rw [List.map_eq_nil_iff.1 empty] at hit
        cases hit
      rw [HeaderBinder.headerSummaries_rootVer hs off] at entry
      refine ⟨entry, rfl, fun hr => ?_⟩
      unfold HeaderInfo.overlayRoots at hr
      obtain ⟨x, hx, eq⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 hr).1)
      exact off x hx eq
    · exact absurd name.symm (avoid (.inl overlay))

/-- Selection uses the input binding even if a summary has replaced
its version. Root coverage also needs the surviving roots, and the
entry version of each parameter still used as a place. -/
theorem alive_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    (shares : Iterations.SharesRoots E I) (stay : h.keptByNexts E nexts = true)
    {v w : SValuation} {a : ArrivalAt σ} {P : Place → σ.Ty → Prop}
    (cover : CoversUnder σ I a v) (al : Alive σ I v a P) (keeps : KeepsInputs E v w)
    (from_ : SummaryFrom σ E I h v w a) (after : CoversUnder σ (header σ derives E h).readMeasures a w)
    (apart : FormalsApart.Separate I a)
    (entered : ∀ r d, I.formal? r = some d →
      (header σ derives E h).readMeasures.rootVer d.parameter = some (entryVerName d.parameter) →
      I.rootVer d.parameter = some (entryVerName d.parameter)) :
    Alive σ (header σ derives E h).readMeasures w a (retainedPlaces (header σ derives E h).readMeasures a P) := by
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
    fun x tx one => al.constants x tx one.1⟩
  · intro x tx spot
    obtain ⟨y, mem, covers⟩ := al.inside x tx spot.1
    exact ⟨y, header_covers laws derives A formed stay keeps apart
      (by rw [← (covers_iff.1 covers).1]; exact spot.2) shares retained whole mem, covers⟩
  · intro r x p t mem ordinary place typed
    obtain ⟨y, old, yt⟩ := header_input_type laws derives A formed shares stay mem typed
    obtain ⟨empty, one⟩ := al.root r y p t old ((formal r).symm.trans ordinary) place yt
    exact ⟨empty, one.imp (fun one => ⟨one, r, x, p, mem, place, rfl⟩) id⟩
  · intro r x d p g t mem projection entry place valid capture typed
    obtain ⟨y, old, yt⟩ := header_input_type laws derives A formed shares stay mem typed
    intro z hz
    have prior := (formal r).symm.trans projection
    have keep := passed_retained final.wf after mem projection entry
      ((formal d.parameter).trans (al.own r d prior).1) place capture (places_held hz)
    obtain ⟨one, word⟩ := al.passed r y d p g t old prior (entered r d prior entry) place valid capture yt z hz
    exact ⟨placed_retained keep one, fun w => word ((word_retained keep).1 w)⟩
  · intro r x p mem place valid
    intro g t ty content typed ref known
    obtain ⟨tg, one, was⟩ := tracked_header laws derives A formed own described retained cover al keeps from_
      after mem place valid g t ty content typed ref known
    exact ⟨tg, one, settled_retained after was⟩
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
  · intro r x t r' x' p p' mem ordinary typed ref mem' other place place' plain
    obtain ⟨y, old, yt⟩ := header_input_type laws derives A formed shares stay mem typed
    obtain ⟨n, hn, name⟩ := node_of_has (has_of_isVer (wf_rootVer final.wf (r', x') mem'))
    have typed' := tyOf_of_mem (wf_parts final.wf).1 hn
    rw [name] at typed'
    obtain ⟨z, old', _⟩ := header_input_type laws derives A formed shares stay mem' typed'
    rw [formal] at ordinary other
    exact al.apart r y t r' z p p' old ordinary yt ref old' other place place' plain
  · intro r x mem t typed ref known
    obtain ⟨ty, refers⟩ := Option.isSome_iff_exists.1 ref
    obtain ⟨y, old, yt, ky, same⟩ := header_binding laws derives A formed own described retained cover al after
      mem typed refers known
    rw [same]
    exact al.filled r y old t yt ref ky

/-- The first arrival needs only the references carried by the entering
acts. The same valuation supplies both parts of the invariant. -/
theorem entering_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (wf : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput E = true) (stay : h.keptByNexts E nexts = true)
    {a : ArrivalAt σ} {prior : SValuation → Prop} {w : SValuation} {P : Prop}
    (apart : FormalsApart.Separate E a)
    (before : ∀ v, prior v → CoversUnder σ E a v → (∃ A, Alive σ E v a A) ∧ (P → TypedAt E v a))
    (from_ : FromHeader E E h a prior w) (after : CoversUnder σ (header σ derives E h).readMeasures a w) :
    (∃ A, Alive σ (header σ derives E h).readMeasures w a A) ∧
      (P → TypedAt (header σ derives E h).readMeasures w a) := by
  obtain ⟨v, hv, cover, keeps, summary, _⟩ := from_
  obtain ⟨⟨A, al⟩, typed⟩ := before v hv cover
  have arrived := Arrived.self wf h
  have shares : Iterations.SharesRoots E E :=
    ⟨wf, rfl, fun rv mem => ⟨rv.2, mem, rfl⟩, fun _ _ _ _ => rfl⟩
  refine ⟨⟨_, alive_header laws derives arrived formed own described (.inl rfl) shares stay cover al keeps
    summary after apart ?_⟩, fun hp =>
      typed_header laws derives arrived formed own described (.inl rfl) cover al (typed hp) after⟩
  · exact fun _ _ _ entry => (header_entry laws derives wf formed entry).1

/-- The parameter of a formal still read at its entry version has
reference type. Since the header neither summarizes nor overlays it,
the check on the back edge keeps that very version. -/
theorem parameter_on_return (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (origin : HasEntry E) {r : String} {d : FormalReads} (formal : I.formal? r = some d)
    (entry : (header σ derives E h).readMeasures.rootVer d.parameter = some (entryVerName d.parameter)) :
    I.rootVer d.parameter = some (entryVerName d.parameter) := by
  obtain ⟨he, hs, ho⟩ := header_entry laws derives A.wE formed entry
  have hd := (JoinCovered.formal_same A.wE A.wI A.known r).symm.trans formal
  obtain ⟨t, typed, refers⟩ := origin.parameter hd
  exact (A.kept _ _ _ he typed refers hs ho).1

/-- The next iteration takes its binding contents from the back edge,
but its version names and formal types from the entering state. -/
theorem returning_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (origin : HasEntry E) (wi : I.WellFormed = true) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (mem : I ∈ nexts) (kept : h.keptBy E I = true) (described : h.describesInput I = true)
    (stay : h.keptByNexts E nexts = true)
    {a : ArrivalAt σ} {prior : SValuation → Prop} {w : SValuation} {P : Prop}
    (apart : FormalsApart.Separate I a)
    (before : ∀ v, prior v → CoversUnder σ I a v → (∃ A, Alive σ I v a A) ∧ (P → TypedAt I v a))
    (from_ : FromHeader E I h a prior w) (after : CoversUnder σ (header σ derives E h).readMeasures a w) :
    (∃ A, Alive σ (header σ derives E h).readMeasures w a A) ∧
      (P → TypedAt (header σ derives E h).readMeasures w a) := by
  obtain ⟨v, hv, cover, keeps, summary, _⟩ := from_
  obtain ⟨⟨A, al⟩, typed⟩ := before v hv cover
  have arrived := Arrived.next laws origin.1 wi formed mem kept stay
  have parts := Iterations.headerParts_of laws formed
  have shares : Iterations.SharesRoots E I :=
    ⟨wi, arrived.known, parts.roots _ mem, fun e he x hx => (parts.params e he x hx).2.2 _ mem⟩
  exact ⟨⟨_, alive_header laws derives arrived formed own described (.inr kept) shares stay cover al keeps
    summary after apart (fun _ _ hd => parameter_on_return laws derives arrived formed origin hd)⟩,
    fun hp => typed_header laws derives arrived formed own described (.inr kept) cover al (typed hp) after⟩

end Kernel.DescribeProof.HeldReferences
