module

public import Whitefoot.DescribeProof.HeldReferences.NumberHeaders
public import Whitefoot.DescribeProof.SavedPlaces.Slots
public import Whitefoot.DescribeProof.SavedPlaces.Sources
public import Whitefoot.DescribeProof.HeldReferences.HeaderPaths
public import Whitefoot.StateProof.Header.SummaryPlaces
public import Whitefoot.DescribeProof.SavedPlaces.Further

/-!
# A header passed earlier in the run [STATE-5]

At an earlier visit the full header covers the arrival. This determines
an ordinary root even when the binder has changed its version. A formal
cannot be the binder, so its version still comes from the overlay.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderArrived
open StateProof.HeaderPlaces StateProof.Iterations StateProof.SavedInput

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v w : SValuation}

theorem covered_reference (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true)
    (cover : CoversUnder σ I a v) (inputs : HeaderInputs σ E h a v w)
    (visit : I = E ∨ (h.keptByNexts E nexts = true ∧ I ∈ nexts))
    (after : CoversUnder σ (header σ derives E h).readMeasures a w)
    {root x y ev : String} {g : Held} {locs : List HeaderLoc}
    (first : E.rootVer root = some ev)
    (type : (header σ derives E h).readMeasures.tyOf y = I.tyOf x)
    (ref : NamedReference I v a x root g locs) :
    NamedReference (header σ derives E h).readMeasures w a y root g locs := by
  let T := (header σ derives E h).readMeasures
  have made := FormsProof.header_made laws derives wf formed
  have reads := ClauseReads.headerReads laws derives wf formed
  have known : I.known = E.known ∧ ∀ k ∈ E.nodes, k ∈ I.nodes := by
    rcases visit with rfl | ⟨kept, next⟩
    · exact ⟨rfl, fun _ h => h⟩
    exact ⟨(headerParts_of laws formed).known I next, backedge_nodes laws kept next⟩
  obtain ⟨ty, typed⟩ := HeaderInvariants.root_typed (wellFormed_iff.1 wf) first
  obtain ⟨bv, summed, bt⟩ := HeaderBinder.summaries_typed laws wf formed first typed
  obtain ⟨z, ver, zt⟩ := HeldReferences.header_target_root laws derives wf formed summed bt
  have same := formal_known wf made.wf made.known root
  have store : rootContent T a root = rootContent I a root := by
    unfold rootContent
    rw [same, formal_known wf wi known.1]
  have proj := projection_known wf made.wf made.known root
  have parent : (E.projectionOf root).bind (contentIn (evalAll σ w T)) =
      (E.projectionOf root).bind (contentIn (evalAll σ v I)) := by
    cases hh : E.projectionOf root with
    | none => rfl
    | some c =>
      obtain ⟨d, formal, _, rfl⟩ := projection_formal hh
      exact ClauseReads.content_shared wf wi made.wf known.2 made.enters inputs.1
        (has_of_isVal (wf_known wf (root, d) (known_of_formal formal)).2)
  have shared_value : ∀ other, (headerSummaries E h).rootVer root = some other →
      (E.formal? root).isSome = true →
      contentValue (evalAll σ w T) z = contentValue (evalAll σ w (headerSummaries E h)) other := by
    intro other found shared
    have away : ∀ b, h.counted = some b → root ≠ b.root := by
      intro b hb eq
      rw [eq, counter_plain formed hb] at shared
      cases shared
    have quiet := FormsProof.header_quiet laws derives (wellFormed_iff.1 reads.wf)
    have more := readMeasures_more laws (header_wf laws derives (wellFormed_iff.1 reads.wf)).2
    have eq := Option.some.inj (ver.symm.trans (((quiet.trans more.quiet).rootVer root).trans
      ((reads.roots root away).trans found)))
    subst other
    rw [Writes.contentValue_eq, Writes.contentValue_eq,
      content_cases w reads.wfs made.wf made.sub (.inl (has_of_isVer
        (wf_rootVer reads.wfs (root, z) (mem_of_lookup _ found))))]
  refine ⟨z, ver, ?_⟩
  rw [type, zt, proj, parent, store, inputs.2.2.1.trans cover.2.1.symm]
  rcases visit with entry | ⟨kept, next⟩
  · subst I
    obtain ⟨old, found, names⟩ := ref
    have eq := Option.some.inj (found.symm.trans first)
    subst old
    rw [typed] at names
    cases formal : E.formal? root with
    | none =>
      rw [ordinary_content after ver (same.trans formal), store]
      apply names.weaken (fun _ hm => hm)
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hc
      exact List.mem_cons_of_mem _ (List.mem_cons.2 (.inl hc))
    | some d =>
      have outside : root ∉ h.summaries.map (·.1) := by
        intro mem
        obtain ⟨⟨r, ls⟩, hr, eq⟩ := List.mem_map.1 mem
        change r = root at eq
        subst r
        rw [((HeaderSummary.headerFormed_of formed).typed root ls hr).2] at formal
        cases formal
      have base := ((HeaderSummary.summariesShape (HeaderSummary.headerFormed_of formed)).others root outside).symm.trans summed
      have mix := entering_mix laws wf formed inputs first typed base (fun _ => summed)
      rw [shared_value bv summed (by rw [formal]; rfl)]
      have mixed := names.mixed List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) mix
      apply mixed.weaken (fun _ hm => hm)
      intro c hc
      rcases List.mem_cons.1 hc with eq | tail
      · exact List.mem_cons.2 (.inl eq)
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
  · have moved := next_named laws wf wi formed kept next cover inputs first ref
      (z := contentValue (evalAll σ w T) z)
      (fun _ _ ordinary _ => (ordinary_content after ver (same.trans ordinary)).trans (congrArg ownedOf store))
      shared_value
    rw [projection_known wf wi known.1, first, Option.bind_some, typed] at moved
    exact moved

/-- The header leaves the places and the captures the values above a place are found from. -/
theorem covered_under (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (wf : E.WellFormed = true) (wi : I.WellFormed = true) (formed : h.formedIn E nexts = true)
    (cover : CoversUnder σ I a v) (inputs : HeaderInputs σ E h a v w)
    (visit : I = E ∨ (h.keptByNexts E nexts = true ∧ I ∈ nexts)) {root : String} {k g : Held}
    (under : SourceUnder I v root k g) : SourceUnder (header σ derives E h).readMeasures w root k g := by
  have made := FormsProof.header_made laws derives wf formed
  have known : I.known = E.known ∧ ∀ k ∈ E.nodes, k ∈ I.nodes := by
    rcases visit with rfl | ⟨kept, next⟩
    · exact ⟨rfl, fun _ h => h⟩
    exact ⟨(headerParts_of laws formed).known I next, backedge_nodes laws kept next⟩
  have parent : (E.projectionOf root).bind (contentIn (evalAll σ w (header σ derives E h).readMeasures)) =
      (E.projectionOf root).bind (contentIn (evalAll σ v I)) := by
    cases hh : E.projectionOf root with
    | none => rfl
    | some c =>
      obtain ⟨d, formal, _, rfl⟩ := projection_formal hh
      exact ClauseReads.content_shared wf wi made.wf known.2 made.enters inputs.1
        (has_of_isVal (wf_known wf (root, d) (known_of_formal formal)).2)
  unfold SourceUnder at under ⊢
  rw [projection_known wf wi known.1 root] at under
  rw [projection_known wf made.wf made.known root, parent, inputs.2.2.1.trans cover.2.1.symm]
  exact under

/-- A binding without a summary keeps its version name. Selection and
the filtered locations both read only nodes already present on entry. -/
theorem covered_unchanged (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : ClauseReads.Arrived E I h) (formed : h.formedIn E nexts = true)
    (retained : I = E ∨ h.keptBy E I = true)
    (cover : CoversUnder σ I a v) (inputs : HeaderInputs σ E h a v w)
    (visit : I = E ∨ (h.keptByNexts E nexts = true ∧ I ∈ nexts))
    (after : CoversUnder σ (header σ derives E h).readMeasures a w)
    (named : PlacesNamed I v a)
    {r x : String} {ty el : σ.Ty} {p : Place} {t : RefTarget} {g : Held}
    (mem : (r, x) ∈ (headerSummaries E h).roots)
    (hs : h.summaries.any (·.1 == r) = false)
    (typed : (headerSummaries E h).tyOf x = some ty) (ref : σ.referent ty = some el)
    (known : (headerSummaries E h).placesKnown x = true)
    (pos : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    (one : ((header σ derives E h).readMeasures.targetsOf
      (header σ derives E h).readMeasures.nodes.length x).filter
        (RefTarget.selected w (evalAll σ w (header σ derives E h).readMeasures)) = [t])
    (value : a.store.get? p = some g) :
    NamedCase (header σ derives E h).readMeasures w a x t g := by
  obtain ⟨has, old, roots⟩ := HeldReferences.unchanged_version laws A formed retained mem hs typed ref known
  have made := FormsProof.header_made laws derives A.wE formed
  have reads := ClauseReads.headerReads laws derives A.wE formed
  have sub := (headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)).rooted.adds.nodes
  rw [HeldReferences.known_in A.wE reads.wfs sub has,
    ← HeldReferences.known_in A.wE A.wI A.sub has] at known
  rw [tyOf_cases A.wE reads.wfs sub (.inl has), ← tyOf_cases A.wE A.wI A.sub (.inl has)] at typed
  rw [ClauseReads.targets_in A.wE made.wf made.enters has] at one
  have among : t ∈ E.targetsOf E.nodes.length x := by
    exact (List.mem_filter.1 (show t ∈ (E.targetsOf E.nodes.length x).filter
      (RefTarget.selected w (evalAll σ w (header σ derives E h).readMeasures)) by
        rw [one]; exact List.mem_cons_self)).1
  have selected : (I.targetsOf I.nodes.length x).filter (RefTarget.selected v (evalAll σ v I)) = [t] := by
    rw [ClauseReads.targets_in A.wE A.wI A.sub has, ← one]
    exact List.filter_congr fun u hu => (ClauseReads.selected_alike A.wE A.wI made.wf A.sub made.enters
      inputs.1 (after.1.trans cover.1.symm) (targetsOf_ok (wellFormed_iff.1 A.wE) _ _ u hu)).symm
  have prior := named r x old known (by rw [typed, Option.bind_some, ref]; rfl) p pos valid t selected g value
  refine prior.map ((tyOf_cases A.wE made.wf made.enters (.inl has)).trans
    (tyOf_cases A.wE A.wI A.sub (.inl has)).symm) ?_
  rintro ⟨⟨k, hk, names⟩, level, source⟩
  obtain ⟨ev, first⟩ := roots t among k hk
  have move : ∀ {y : String} {c : Held}, E.has y = true → NamedReference I v a y t.root c (I.locationsOf t y) →
      NamedReference (header σ derives E h).readMeasures w a y t.root c
        ((header σ derives E h).readMeasures.locationsOf t y) := by
    intro y c hy was
    rw [Locations.locations_in t A.wE made.wf made.enters hy, ← Locations.locations_in t A.wE A.wI A.sub hy]
    exact covered_reference laws derives A.wE A.wI formed cover inputs visit after first
      ((tyOf_cases A.wE made.wf made.enters (.inl hy)).trans
        (tyOf_cases A.wE A.wI A.sub (.inl hy)).symm) was
  refine ⟨move has ⟨k, hk, names⟩, covered_under laws derives A.wE A.wI formed cover inputs visit level,
    fun y below cap => ?_⟩
  obtain ⟨c, _, content, some_, under, own⟩ := source y below cap
  have hy : E.has y = true := (targetsOf_ok (wellFormed_iff.1 A.wE) E.nodes.length x t among).operands y (by
    unfold RefTarget.operands
    rw [cap]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
  exact ⟨c, has_of_sub made.enters hy,
    (ClauseReads.content_shared A.wE A.wI made.wf A.sub made.enters inputs.1 hy).trans content, some_,
    covered_under laws derives A.wE A.wI formed cover inputs visit under, move hy own⟩

/-- At a covered visit the choice in the summary identifies the root
of the selected input. Move both contents first, then replace the
input locations by the locations of the summary for that root. -/
theorem covered_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : ClauseReads.Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (empty : NoSuffix h) (described : h.describesInput I = true)
    (retained : I = E ∨ h.keptBy E I = true)
    (cover : CoversUnder σ I a v) (inputs : HeaderInputs σ E h a v w)
    (visit : I = E ∨ (h.keptByNexts E nexts = true ∧ I ∈ nexts))
    (from_ : SummaryFrom σ E I h v w a)
    (after : CoversUnder σ (header σ derives E h).readMeasures a w)
    {P : Place → σ.Ty → Prop} (alive : HeldReferences.AliveNumbers I v a P)
    (named : PlacesNamed I v a) :
    PlacesNamed (header σ derives E h).readMeasures w a := by
  intro r x mem known refers p pos valid t one g value
  let T := (header σ derives E h).readMeasures
  obtain ⟨el, hel⟩ := Option.isSome_iff_exists.1 refers
  obtain ⟨ty, typed, ref⟩ := Option.bind_eq_some_iff.1 hel
  have old := HeldReferences.header_reference_mem laws derives A formed own mem typed ref
  have reads := ClauseReads.headerReads laws derives A.wE formed
  have made := FormsProof.header_made laws derives A.wE formed
  have has := has_of_isVer (wf_rootVer reads.wfs (r, x) old)
  have eq := tyOf_cases reads.wfs made.wf made.sub (.inl has)
  rw [eq] at typed
  rw [HeldReferences.known_in reads.wfs made.wf made.sub has] at known
  cases hs : h.summaries.any (·.1 == r) with
  | false =>
    exact covered_unchanged laws derives A formed retained cover inputs visit after named
      old hs typed ref known pos valid one value
  | true =>
    obtain ⟨⟨r', ls⟩, hr, he⟩ := List.any_eq_true.1 hs
    have same : r' = r := beq_iff_eq.1 he
    subst r'
    obtain ⟨l, hl, selectedInput, inputOne, fits, _, _, selected, _⟩ :=
      HeldReferences.WithNumbers.summary_pair laws A formed described from_ cover alive hr old pos valid value typed ref
    have one' := (selected_shared reads.wfs made.wf made.sub
      (u := w) (w := w) (fun _ _ => rfl) rfl has).trans selected
    have et := List.singleton_inj.1 (one.symm.trans one')
    subst t
    have hit := List.mem_filter.1 (show h.target (headerBases E h) r l ∈
        (T.targetsOf T.nodes.length x).filter (RefTarget.selected w (evalAll σ w T)) by
      unfold T
      rw [one']; exact List.mem_cons_self)
    have chosen := List.mem_filter.1 (show h.target (headerBases E h) r l ∈
        ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x).filter
          (RefTarget.selected w (evalAll σ w (headerSummaries E h))) by
      rw [selected]; exact List.mem_cons_self)
    have ok := HeaderSummary.headerFormed_of formed
    obtain ⟨_, _, D⟩ := (HeaderSummary.summariesShape ok).done r ls hr
    have existsVer : (headerSummaries E h).rootVer r ≠ none := lookup_ne_none (x := r) (b := x) _ old
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 existsVer
    have zx : z = x := (D.root (r, z) (mem_of_lookup _ hz) rfl).trans (D.root (r, x) old rfl).symm
    subst z
    obtain ⟨e, u, he, hu, ht⟩ := ClauseReads.summary_root laws A.wE formed hz
    obtain rfl := Option.some.inj (typed.symm.trans ht)
    obtain ⟨y, hy, yt⟩ := A.typed _ _ _ he hu
    have input := List.all_eq_true.1 described (r, ls) hr
    dsimp only at input
    simp only [hy, Option.any_some, Bool.and_eq_true] at input
    have member : (r, y) ∈ I.roots := mem_of_lookup _ hy
    have ordinary := (JoinCovered.formal_same A.wE A.wI A.known r).trans (ok.typed r ls hr).2
    have content := (HeldReferences.ordinary_held cover member ordinary pos).1.symm.trans value
    obtain ⟨tg, only, status⟩ := (alive.held r y p member pos valid).atTarget content yt ref input.1.1.1
    have sameInput : selectedInput = tg := List.singleton_inj.mp (inputOne.symm.trans (incoming_one hy only))
    rw [sameInput] at fits
    have length : ∀ q ks, g = .ref q ks → tg.entriesLength = true → tg.capture ≠ .plain →
        targetAt σ I v a.store tg g el = true →
        NamedCase (header σ derives E h).readMeasures w a x (h.target (headerBases E h) r l) g := by
      rintro q ks rfl mark other there
      obtain ⟨number, word, same, bound, _⟩ := HeldReferences.length_word laws mark other there
      have target := HeldReferences.describes_unwritable (h := h) (B := headerBases E h) (r := r) fits
        (by simp [RefTarget.writable, mark]) other
      exact .inr ⟨target.1, target.2, by rw [eq, typed, Option.bind_some, ref, number], word, same.symm, bound⟩
    have root := HeldReferences.choice_root formed reads.wfs hr hl from_ pos valid (incoming_one hy only) chosen.2
    have prior := named r y member input.1.1.1 (by rw [yt, Option.bind_some, ref]; rfl)
      p pos valid _ only g value
    rcases status with ⟨settled, _⟩ | ⟨q, ks, same, mark, other, there, _⟩ | local_
    case inr.inl => exact length q ks same mark other there
    case inr.inr =>
      obtain ⟨q, ks, same⟩ := local_.ref
      exact length q ks same local_.mark local_.other local_.hit
    rcases prior with ⟨⟨k, hk, names⟩, level, _⟩ | ⟨unwritten, other, refty, word, rfl, bound⟩
    case inr =>
      have target := HeldReferences.describes_unwritable (h := h) (B := headerBases E h) (r := r) fits unwritten other
      rw [yt] at refty
      exact .inr ⟨target.1, target.2, by rw [eq, typed]; exact refty, word, rfl, bound⟩
    left
    rw [← root.1] at hk names level
    obtain ⟨ev, first⟩ := ok.located r ls hr l hl
    have hy' := has_of_isVer (wf_rootVer A.wI (r, y) member)
    obtain ⟨z, ver, moved⟩ := covered_reference laws derives A.wE A.wI formed cover inputs visit after
      first (x := y) (locs := I.allLocations y) (eq.trans (typed.trans yt.symm))
      (g := g) ⟨k, hk, names.weaken (Locations.target_all A.wI hy' _) (fun _ h => h)⟩
    refine ⟨⟨z, ver, moved.summary described hr hl hy (empty r ls hr l hl)
      (SavedPaths.numbered_none (HeldReferences.describes_noLength fits settled.fixed.noLength)) made.wf
      (has_of_isVer (wf_rootVer made.wf (r, x) mem)) hit.1⟩,
      sourced_level ?_ (covered_under laws derives A.wE A.wI formed cover inputs visit level)⟩
    intro _ _ eq
    change (if l.plain = true then Capture.plain else Capture.saved l) = _ at eq
    split at eq <;> cases eq

end Kernel.DescribeProof.SavedPlaces
