module

public import Whitefoot.DescribeProof.ClauseReads.AtHeader
public import Whitefoot.DescribeProof.HeldReferences.Join
public import Whitefoot.StateProof.Header.SummaryInputs

/-!
# The referent of a binding at a loop header

A summary can change the version name. The input and the header both
read the binding from the same store, so the type proof needs only the
input version's type and known places [STATE-5].
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ClauseReads

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}

/-- An unsummarized reference with known places retains its version.
On a back edge each target root present there was also present on entry.
This works for membership in the root list, even without a lookup of x. -/
theorem unchanged_version (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (retained : I = E ∨ h.keptBy E I = true)
    {r x : String} {t ty : σ.Ty} (mem : (r, x) ∈ (headerSummaries E h).roots)
    (hs : h.summaries.any (·.1 == r) = false)
    (typed : (headerSummaries E h).tyOf x = some t) (ref : σ.referent t = some ty)
    (known : (headerSummaries E h).placesKnown x = true) :
    E.has x = true ∧ (r, x) ∈ I.roots ∧ ∀ tg ∈ E.targetsOf E.nodes.length x, ∀ k,
      I.rootVer tg.root = some k → ∃ e, E.rootVer tg.root = some e := by
  have made := headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)
  have wf := made.wf.wellFormed
  rcases Iterations.root_cases A.wE (Iterations.headerParts_of laws formed) mem hs with
    ⟨old, empty⟩ | ⟨_, _, _, _, _, eq, node⟩
  · have has : E.has x = true := has_of_isVer (wf_rootVer A.wE (r, x) old)
    rw [tyOf_cases A.wE wf made.rooted.adds.nodes (.inl has)] at typed
    refine ⟨has, ?_⟩
    rcases retained with same | kept
    · subst I
      exact ⟨old, fun _ _ k hk => ⟨k, hk⟩⟩
    have absent : r ∉ h.overlayRoots := by
      intro hr
      unfold HeaderInfo.overlayRoots at hr
      obtain ⟨w, hw, eq⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 hr).1)
      have hit : w ∈ h.writes.filter (·.1 == r) := List.mem_filter.2 ⟨hw, beq_iff_eq.2 eq⟩
      rw [List.map_eq_nil_iff.1 empty] at hit
      cases hit
    have noOverlay : h.overlayRoots.contains r = false := by simpa using absent
    unfold HeaderInfo.keptBy at kept
    have one := List.all_eq_true.1 kept (r, x) old
    dsimp only at one
    simp only [typed, Option.bind_some, ref, Option.isNone_some, hs, noOverlay, Bool.false_or,
      Bool.and_eq_true] at one
    have here : I.rootVer r = some x := beq_iff_eq.1 one.1
    refine ⟨mem_of_lookup _ here, fun tg ht k hk => ?_⟩
    have two := List.all_eq_true.1 one.2 tg ht
    rw [hk] at two
    exact Option.isSome_iff_exists.1 two
  · have name : x = HeaderSummary.versionName h r := eq
    have no : (headerSummaries E h).placesKnown x = false := by
      rw [name]
      exact unknown_of_kind wf node trivial
    exact absurd known (by rw [no]; decide)

/-- A summary describes the input version. An overlay alone records no
targets. Every remaining reference keeps its entering version. -/
theorem summary_prior (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    {r x : String} {t ty : σ.Ty} (mem : (r, x) ∈ (headerSummaries E h).roots)
    (typed : (headerSummaries E h).tyOf x = some t) (ref : σ.referent t = some ty)
    (known : (headerSummaries E h).placesKnown x = true) :
    ∃ y, (r, y) ∈ I.roots ∧ I.tyOf y = some t ∧ I.placesKnown y = true := by
  have made := headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)
  have wf := made.wf.wellFormed
  cases hs : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨⟨r', ls⟩, hm, he⟩ := List.any_eq_true.1 hs
    have eq : r' = r := beq_iff_eq.1 he
    subst r'
    obtain ⟨_, _, D⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of formed)).done _ _ hm
    have existsVer : (headerSummaries E h).rootVer r ≠ none := lookup_ne_none (x := r) (b := x) _ mem
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 existsVer
    have same : z = x := (D.root (r, z) (mem_of_lookup _ hz) rfl).trans (D.root (r, x) mem rfl).symm
    subst z
    obtain ⟨e, u, he, hu, ht⟩ := summary_root laws A.wE formed hz
    obtain rfl := Option.some.inj (typed.symm.trans ht)
    obtain ⟨y, hy, yt⟩ := A.typed _ _ _ he hu
    unfold HeaderInfo.describesInput at described
    have one := List.all_eq_true.1 described (r, ls) hm
    dsimp only at one
    simp only [hy, Option.any_some, Bool.and_eq_true] at one
    exact ⟨y, mem_of_lookup _ hy, yt, one.1.1.1⟩
  | false =>
    obtain ⟨has, old, _⟩ := unchanged_version laws A formed retained mem hs typed ref known
    rw [tyOf_cases A.wE wf made.rooted.adds.nodes (.inl has)] at typed
    rw [known_in A.wE wf made.rooted.adds.nodes has] at known
    exact ⟨x, old, (tyOf_cases A.wE A.wI A.sub (.inl has)).trans typed,
      (known_in A.wE A.wI A.sub has).trans known⟩

/-- The counter cannot supply a reference. Facts and measure reads
after adding the counter preserve every version. -/
theorem header_reference_mem (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    {r x : String} {t ty : σ.Ty} (mem : (r, x) ∈ (header σ derives E h).readMeasures.roots)
    (typed : (header σ derives E h).readMeasures.tyOf x = some t) (ref : σ.referent t = some ty) :
    (r, x) ∈ (headerSummaries E h).roots := by
  have H := headerReads laws derives A.wE formed
  have final := FormsProof.header_made laws derives A.wE formed
  have quiet := FormsProof.header_quiet laws derives (wellFormed_iff.1 H.wf)
  have more := readMeasures_more laws (header_wf laws derives (wellFormed_iff.1 H.wf)).2
  rw [more.quiet.roots, quiet.roots] at mem
  have apart : ∀ b, h.counted = some b → r ≠ b.root := by
    intro b hc eq
    subst r
    obtain ⟨tl, C, _, _, _, _, ok⟩ := H.counter b hc
    have same := C.unique x mem
    subst x
    have has := has_of_isVer (wf_rootVer H.wf (b.root, b.ver) mem)
    have sub := (quiet.trans more.quiet).adds.nodes
    rw [tyOf_cases H.wf final.wf sub (.inl has), C.type] at typed
    obtain rfl := Option.some.inj typed
    rw [counter_plain A.wE own hc ok] at ref
    cases ref
  exact ((FormsProof.headerValues_kept laws derives (wellFormed_iff.1 H.wfs)
    (other := True) fun _ => apart).2 trivial x).1 mem

theorem header_prior (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    {r x : String} {t ty : σ.Ty} (mem : (r, x) ∈ (header σ derives E h).readMeasures.roots)
    (typed : (header σ derives E h).readMeasures.tyOf x = some t) (ref : σ.referent t = some ty)
    (known : (header σ derives E h).readMeasures.placesKnown x = true) :
    ∃ y, (r, y) ∈ I.roots ∧ I.tyOf y = some t ∧ I.placesKnown y = true := by
  have old := header_reference_mem laws derives A formed own mem typed ref
  have H := headerReads laws derives A.wE formed
  have final := FormsProof.header_made laws derives A.wE formed
  have has := has_of_isVer (wf_rootVer H.wfs (r, x) old)
  rw [tyOf_cases H.wfs final.wf final.sub (.inl has)] at typed
  rw [known_in H.wfs final.wf final.sub has] at known
  exact summary_prior laws A formed described retained old typed ref known

/-- The two versions have the same content even when validity has
ended. Both read the same ordinary binding in the arrival's store. -/
theorem header_binding (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    {v w : SValuation} {a : ArrivalAt σ} {P : Place → σ.Ty → Prop}
    (cover : CoversUnder σ I a v) {track : String → Prop} (al : AliveWith σ I v a P track)
    (after : CoversUnder σ (header σ derives E h).readMeasures a w)
    {r x : String} {t ty : σ.Ty} (mem : (r, x) ∈ (header σ derives E h).readMeasures.roots)
    (typed : (header σ derives E h).readMeasures.tyOf x = some t) (ref : σ.referent t = some ty)
    (known : (header σ derives E h).readMeasures.placesKnown x = true) :
    ∃ y, (r, y) ∈ I.roots ∧ I.tyOf y = some t ∧ I.placesKnown y = true ∧
      contentIn (evalAll σ w (header σ derives E h).readMeasures) x = contentIn (evalAll σ v I) y := by
  obtain ⟨y, old, yt, ky⟩ := header_prior laws derives A formed own described retained mem typed ref known
  have ordinary : I.formal? r = none := by
    cases eq : I.formal? r with
    | none => rfl
    | some d =>
      have no := al.clean r y t old (.inl (by rw [eq]; rfl)) yt (by rw [ref]; rfl)
      exact absurd ky (by rw [no]; decide)
  have final := FormsProof.header_made laws derives A.wE formed
  have same := JoinCovered.formal_same A.wI final.wf (final.known.trans A.known.symm) r
  obtain ⟨p, place, _⟩ := cover.2.2.2.1 (r, y) old
  exact ⟨y, old, yt, ky, (ordinary_held after mem (same.trans ordinary) place).1.symm.trans
    (ordinary_held cover old ordinary place).1⟩

theorem typed_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    {v w : SValuation} {a : ArrivalAt σ} {P : Place → σ.Ty → Prop}
    (cover : CoversUnder σ I a v) {track : String → Prop} (al : AliveWith σ I v a P track) (was : TypedAt I v a)
    (after : CoversUnder σ (header σ derives E h).readMeasures a w) :
    TypedAt (header σ derives E h).readMeasures w a := by
  intro r x p g t ty mem place valid content typed ref known
  obtain ⟨y, old, yt, ky, same⟩ := header_binding laws derives A formed own described retained cover al after
    mem typed ref known
  exact was r y p g t ty old place valid (same.symm.trans content) yt ref ky

/-- An unchanged binding has the same selection on entering and on
the back edge. Only the entering nodes need to be shared by the two
states, and only the selected target needs a root of the same type. -/
theorem tracked_unchanged (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (retained : I = E ∨ h.keptBy E I = true)
    {v w : SValuation} {a : ArrivalAt σ} {P : Place → σ.Ty → Prop}
    (keeps : KeepsInputs E v w) (took : w.took = v.took) (place : w.place = v.place)
    (al : Alive σ I v a P) {r x : String} {p : Place}
    (mem : (r, x) ∈ (headerSummaries E h).roots) (hs : h.summaries.any (·.1 == r) = false)
    (at_ : a.place r = some p) (valid : σ.refValid a.history p.root = true) :
    Tracked σ (headerSummaries E h) w a.store P x := by
  intro g t ty content typed ref known
  obtain ⟨has, old, roots⟩ := unchanged_version laws A formed retained mem hs typed ref known
  have made := headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)
  have wf := made.wf.wellFormed
  have sub := made.rooted.adds.nodes
  rw [content_shared A.wE A.wI wf A.sub sub keeps has] at content
  rw [tyOf_cases A.wE wf sub (.inl has), ← tyOf_cases A.wE A.wI A.sub (.inl has)] at typed
  rw [known_in A.wE wf sub has, ← known_in A.wE A.wI A.sub has] at known
  obtain ⟨tg, one, settled⟩ := al.held r x p old at_ valid g t ty content typed ref known
  have among : tg ∈ E.targetsOf E.nodes.length x := by
    rw [← targets_in A.wE A.wI A.sub has]
    exact (List.mem_filter.1 (show tg ∈ (I.targetsOf I.nodes.length x).filter
      (RefTarget.selected v (evalAll σ v I)) by rw [one]; exact List.mem_cons_self)).1
  have same : ∀ k b, I.rootVer tg.root = some k → I.tyOf k = some b →
      ∃ z, (headerSummaries E h).rootVer tg.root = some z ∧ (headerSummaries E h).tyOf z = some b := by
    intro k b hk hb
    obtain ⟨e, he⟩ := roots tg among k hk
    obtain ⟨u, hu⟩ := HeaderInvariants.root_typed (wellFormed_iff.1 A.wE) he
    obtain ⟨i, hi, hit⟩ := A.typed _ _ _ he hu
    obtain rfl := Option.some.inj (hk.symm.trans hi)
    obtain rfl := Option.some.inj (hb.symm.trans hit)
    exact HeaderBinder.summaries_typed laws A.wE formed he hu
  obtain ⟨selected, alike⟩ := target_move A.wE A.wI wf A.sub sub
    (JoinCovered.formal_same A.wE A.wI A.known) (JoinCovered.formal_same A.wE wf made.rooted.known)
    keeps took (fun _ => by rw [place]) has same one settled.at_
  exact ⟨tg, selected, settled_move alike settled⟩

/-- The choice key, rather than equality of places, identifies the incoming
root. Distinct parameters may have captured the same place. -/
theorem choice_root (formed : h.formedIn E nexts = true)
    (wf : (headerSummaries E h).WellFormed = true)
    {r : String} {ls : List HeaderLoc} (hr : (r, ls) ∈ h.summaries) {l : HeaderLoc} (hl : l ∈ ls)
    {a : ArrivalAt σ} {v w : SValuation} (from_ : SummaryFrom σ E I h v w a)
    {p : Place} (at_ : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    {tg : RefTarget} (one : incomingTargets I v r = [tg])
    (selected : (h.target (headerBases E h) r l).selected w (evalAll σ w (headerSummaries E h)) = true) :
    l.root = tg.root ∧ l.numbered = tg.numbered := by
  have ok := HeaderSummary.headerFormed_of formed
  obtain ⟨t, ht⟩ := (ok.typed r ls hr).1
  have key : h.choiceName r l.root l.numbered ∈ h.choiceNames r ls := List.mem_map.2 ⟨l, hl, rfl⟩
  have node := (HeaderSummary.summariesShape ok).choices r ls hr _ key t ht
  have live : ((a.place r).any fun q => σ.refValid a.history q.root) = true := by
    rw [at_]
    exact valid
  rw [HeaderArrived.Arrived.target_selected, HeaderArrived.own_content wf w node,
    from_.2 r ls hr _ key, HeaderArrived.withSummaries_choice ok.apart hr hl,
    HeaderArrived.Arrived.choice_taken one live] at selected
  by_cases eq : tg.root = l.root ∧ tg.numbered = l.numbered
  · exact ⟨eq.1.symm, eq.2.symm⟩
  rw [ite_eq_right eq] at selected
  cases selected

theorem of_not_not_true {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b with
  | true => rfl
  | false => exact absurd rfl h

/-- The one target the summary of a live holder selects has values of `u64` at the
subscripts of its path. -/
theorem summary_counts {st : State σ} {h : HeaderInfo} {w : SValuation} {a : ArrivalAt σ}
    (hs : SummaryHolds σ st h w a) {r : String} {ls : List HeaderLoc} (hp : (r, ls) ∈ h.summaries) {p : Place}
    (hpl : a.place r = some p) (hlive : σ.refValid a.history p.root = true) {t : RefTarget}
    (one : ((headerSummaries st h).targetsOf (headerSummaries st h).nodes.length (h.summaryName r)).filter
      (RefTarget.selected w (evalAll σ w (headerSummaries st h))) = [t]) :
    CountedPath σ (headerSummaries st h) w t.path := by
  obtain ⟨x, refTy, ty, hst, hty, hrf, t', one', _⟩ := ClauseReads.summary_agrees hs hp hpl hlive
  obtain rfl := (List.cons.inj (one.symm.trans one')).1
  unfold SummaryHolds summaryAgreement at hs
  have h1 := List.all_eq_true.1 hs (r, ls) hp
  dsimp only [Id.run, pure, bind] at h1
  cases hsame : sameHeld (some x) (contentIn (evalAll σ w (headerSummaries st h)) (h.summaryName r)) with
  | false => simp [hpl, hst, hty, hrf, hsame] at h1
  | true =>
  generalize hsel : ((headerSummaries st h).targetsOf (headerSummaries st h).nodes.length
      (h.summaryName r)).filter (RefTarget.selected w (evalAll σ w (headerSummaries st h))) = sel at h1
  obtain rfl := hsel.symm.trans one
  cases hch : t.choice with
  | none => simp [hpl, hst, hty, hrf, hsame, hlive, hch] at h1
  | some key =>
  cases hsv : contentIn (evalAll σ w (headerSummaries st h)) key with
  | none => simp [hpl, hst, hty, hrf, hsame, hlive, hch, hsv] at h1
  | some saved =>
  cases hsx : saved.same x with
  | false => simp [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hsx] at h1
  | true =>
  simp only [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hsx, Bool.not_true, Bool.false_eq_true, ite_false] at h1
  split at h1
  · cases h1
  · next ok =>
    have all := of_not_not_true ok
    intro y mem
    have each := List.all_eq_true.1 all y mem
    split at each
    · next z eq => exact ⟨z, eq, each⟩
    · cases each

/-- Pair the unique target selected by the summary with the settled
input target it describes. The incoming binding supplies the location
facts even if the header has shortened its path. -/
theorem summary_pair (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (described : h.describesInput I = true) {a : ArrivalAt σ} {v w : SValuation}
    (from_ : SummaryFrom σ E I h v w a) (cover : CoversUnder σ I a v)
    {P : Place → σ.Ty → Prop} (al : Alive σ I v a P)
    {r x : String} {ls : List HeaderLoc} (hr : (r, ls) ∈ h.summaries)
    (mem : (r, x) ∈ (headerSummaries E h).roots)
    {p : Place} (at_ : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    {g : Held} (held : a.store.get? p = some g)
    {t ty : σ.Ty} (typed : (headerSummaries E h).tyOf x = some t) (ref : σ.referent t = some ty) :
    ∃ l ∈ ls, ∃ tg, l.describes tg = true ∧ Settled σ I v a.store P tg g ty ∧
      ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x).filter
        (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = [h.target (headerBases E h) r l] ∧
      targetAt σ (headerSummaries E h) w a.store (h.target (headerBases E h) r l) g ty = true ∧
      CountedPath σ (headerSummaries E h) w (h.target (headerBases E h) r l).path := by
  have ok := HeaderSummary.headerFormed_of formed
  have wf := (headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)).wf.wellFormed
  obtain ⟨_, _, D⟩ := (HeaderSummary.summariesShape ok).done r ls hr
  have existsVer : (headerSummaries E h).rootVer r ≠ none := lookup_ne_none (x := r) (b := x) _ mem
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 existsVer
  have same : z = x := (D.root (r, z) (mem_of_lookup _ hz) rfl).trans (D.root (r, x) mem rfl).symm
  subst z
  obtain ⟨e, u, he, hu, ht⟩ := summary_root laws A.wE formed hz
  obtain rfl := Option.some.inj (typed.symm.trans ht)
  obtain ⟨y, hy, yt⟩ := A.typed _ _ _ he hu
  have old : (r, y) ∈ I.roots := mem_of_lookup _ hy
  have ordinary := (JoinCovered.formal_same A.wE A.wI A.known r).trans (ok.typed r ls hr).2
  have content := (ordinary_held cover old ordinary at_).1.symm.trans held
  unfold HeaderInfo.describesInput at described
  have input := List.all_eq_true.1 described (r, ls) hr
  dsimp only at input
  simp only [hy, Option.any_some, Bool.and_eq_true] at input
  obtain ⟨tg, one, settled⟩ := al.held r y p old at_ valid g _ ty content yt ref input.1.1.1
  have member : tg ∈ I.targetsOf I.nodes.length y :=
    (List.mem_filter.1 (show tg ∈ (I.targetsOf I.nodes.length y).filter (RefTarget.selected v (evalAll σ v I))
      by rw [one]; exact List.mem_cons_self)).1
  obtain ⟨l, hl, both⟩ := List.any_eq_true.1 (List.all_eq_true.1 input.1.2 tg member)
  have fits : l.describes tg = true := (Bool.and_eq_true_iff.1 both).1
  have number : l.numbered = tg.numbered := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 both).2).2
  have root : l.root = tg.root := by
    unfold HeaderLoc.describes at fits
    exact beq_iff_eq.1 ((Bool.and_eq_true _ _).mp fits).1
  have summed : h.summaries.any (·.1 == r) = true := List.any_eq_true.2 ⟨(r, ls), hr, by simp⟩
  obtain ⟨target, selected, good⟩ := summary_selected wf formed from_.1 hz summed typed ref at_ held valid
  have shared : (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x =
      (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName r) := by
    have name : x = HeaderSummary.versionName h r := D.root (r, x) mem rfl
    rw [name]
    exact ReadKey.targetsOf_node wf (node?_mem D.version).1
  have targets : (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x =
      ls.map (h.target (headerBases E h) r) :=
    shared.trans (ReadKey.targetsOf_node wf (node?_mem D.value).1)
  have counts := summary_counts from_.1 hr at_ valid (shared ▸ selected)
  have hit : target ∈ ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length x).filter
      (RefTarget.selected w (evalAll σ w (headerSummaries E h))) := by rw [selected]; exact List.mem_cons_self
  rw [targets] at hit
  obtain ⟨listed, chosen⟩ := List.mem_filter.1 hit
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 listed
  have root' := choice_root formed wf hr hl' from_ at_ valid (HeaderArrived.incoming_one hy one) chosen
  have equal := SavedPaths.one_location ok hr hl' hl (root'.1.trans root.symm) (root'.2.trans number.symm)
  subst l'
  exact ⟨l, hl, tg, fits, settled, selected, good, counts⟩

/-- A location that describes a target saved where a length may lie is a cover that says so. -/
theorem describes_lengths {l : HeaderLoc} {tg : RefTarget} (fits : l.describes tg = true)
    (mark : tg.lengths = true) (other : tg.capture ≠ .plain) : l.lengths = true ∧ l.plain = false := by
  unfold HeaderLoc.describes at fits
  have rest := (Bool.and_eq_true_iff.1 fits).2
  cases plain : l.plain with
  | true =>
    rw [plain, ite_eq_left rfl] at rest
    exact absurd (eq_of_beq (Bool.and_eq_true_iff.1 rest).1) other
  | false =>
    rw [plain, ite_eq_right Bool.false_ne_true] at rest
    have rest := (Bool.and_eq_true_iff.1 rest).2
    cases cover : l.cover with
    | true =>
      rw [cover, ite_eq_left rfl] at rest
      simpa [RefTarget.writable, mark] using rest
    | false =>
      rw [cover, ite_eq_right Bool.false_ne_true] at rest
      simp [mark] at rest

/-- Shortening a path never introduces a step. A nonempty path in the
summary therefore has the same parent location in the input. -/
theorem settled_summary (laws : StateLaws σ) (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    {v w : SValuation} (keeps : KeepsInputs E v w) (place : w.place = v.place)
    {l : HeaderLoc} {tg : RefTarget} (fits : l.describes tg = true) {s : Store}
    {P : Place → σ.Ty → Prop} {g : Held} {ty : σ.Ty} (old : Settled σ I v s P tg g ty)
    {r : String} (good : targetAt σ (headerSummaries E h) w s (h.target (headerBases E h) r l) g ty = true)
    (fixed : Fixed σ (headerSummaries E h) w (h.target (headerBases E h) r l) g ty) :
    Settled σ (headerSummaries E h) w s P (h.target (headerBases E h) r l) g ty := by
  have made := headerSummaries_made laws (wellFormed_iff.1 A.wE) (headerOk_of formed)
  have wf := made.wf.wellFormed
  obtain ⟨root, p1, p2, path, same, _⟩ := SavedPaths.described_path
    (i := fun _ => none) (j := fun _ => none) fits (SavedPaths.nameBase h r l.root) fun _ _ _ => rfl
  rw [← SavedPaths.indexPath_named] at same
  refine ⟨good, old.places, ?_, ?_, ?_, fixed⟩
  · intro x mem word
    rcases old.word x mem word with ⟨d, formal, writes⟩ | ⟨mark, other, one⟩
    case inr =>
      obtain ⟨lengths, plain⟩ := describes_lengths fits mark other
      exact .inr ⟨lengths, by simp [HeaderInfo.target, plain], one⟩
    refine .inl ⟨d, ?_, writes⟩
    change (headerSummaries E h).formal? l.root = some d
    rw [root, JoinCovered.formal_same A.wI wf (made.rooted.known.trans A.known.symm)]
    exact formal
  · intro nonempty p ver baseTy parent hp hv ht hp'
    have before : tg.path ≠ [] := by
      intro empty
      rw [empty] at path
      have nil := (List.append_eq_nil_iff.mp path.symm).1
      apply nonempty
      have length := SavedPaths.same_length same
      rw [nil] at length
      exact List.length_eq_zero_iff.mp length
    change w.place l.root = some p at hp
    change (headerSummaries E h).rootVer l.root = some ver at hv
    change parentIn _ ((headerSummaries E h).projectionOf l.root) p = some parent at hp'
    rw [root, place] at hp
    rw [root] at hv
    obtain ⟨ev, t, he, et, st⟩ := summary_root laws A.wE formed hv
    obtain rfl := Option.some.inj (ht.symm.trans st)
    obtain ⟨iv, hi, it⟩ := A.typed _ _ _ he et
    refine old.base before p iv _ parent hp hi it ?_
    rw [root, HeaderArrived.projection_known A.wE wf made.rooted.known] at hp'
    rw [HeaderArrived.projection_known A.wE A.wI A.known]
    cases hc : E.projectionOf tg.root with
    | none => rw [hc] at hp'; exact hp'
    | some c =>
      rw [hc] at hp'
      obtain ⟨d, formal, _, rfl⟩ := projection_formal hc
      have has := has_of_isVal (wf_known A.wE _ (known_of_formal formal)).2
      exact (content_shared A.wE A.wI wf A.sub made.rooted.adds.nodes keeps has).symm.trans hp'
  · intro par way sourceTy source capture
    simp only [HeaderInfo.target] at capture
    split at capture <;> cases capture

end Kernel.DescribeProof.HeldReferences
