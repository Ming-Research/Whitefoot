import Whitefoot.DescribeProof.ClauseReads.AtHeader
import Whitefoot.DescribeProof.HeldReferences.Join

/-!
# The referent of a binding at a loop header

A summary can change the version name. The input and the header both
read the binding from the same store, so the type proof needs only the
input version's type and known places [STATE-5].
-/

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
theorem header_prior (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    {r x : String} {t ty : σ.Ty} (mem : (r, x) ∈ (header σ derives E h).readMeasures.roots)
    (typed : (header σ derives E h).readMeasures.tyOf x = some t) (ref : σ.referent t = some ty)
    (known : (header σ derives E h).readMeasures.placesKnown x = true) :
    ∃ y, (r, y) ∈ I.roots ∧ I.tyOf y = some t ∧ I.placesKnown y = true := by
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
  have old := ((FormsProof.headerValues_kept laws derives (wellFormed_iff.1 H.wfs)
    (other := True) fun _ => apart).2 trivial x).1 mem
  have has := has_of_isVer (wf_rootVer H.wfs (r, x) old)
  rw [tyOf_cases H.wfs final.wf final.sub (.inl has)] at typed
  rw [known_in H.wfs final.wf final.sub has] at known
  exact summary_prior laws A formed described retained old typed ref known

theorem typed_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool)
    (A : Arrived E I h) (formed : h.formedIn E nexts = true)
    (own : h.binderOwn E (HeaderInvariants.clauseNames h) = true)
    (described : h.describesInput I = true) (retained : I = E ∨ h.keptBy E I = true)
    {v w : SValuation} {a : ArrivalAt σ} {P : Place → σ.Ty → Prop}
    (cover : CoversUnder σ I a v) (al : Alive σ I v a P) (was : TypedAt I v a)
    (after : CoversUnder σ (header σ derives E h).readMeasures a w) :
    TypedAt (header σ derives E h).readMeasures w a := by
  intro r x p g t ty mem place valid content typed ref known
  obtain ⟨y, old, yt, ky⟩ := header_prior laws derives A formed own described retained mem typed ref known
  have ordinary : I.formal? r = none := by
    cases eq : I.formal? r with
    | none => rfl
    | some d =>
      have no := al.clean r y t old (.inl (by rw [eq]; rfl)) yt (by rw [ref]; rfl)
      exact absurd ky (by rw [no]; decide)
  have final := FormsProof.header_made laws derives A.wE formed
  have same := JoinCovered.formal_same A.wI final.wf (final.known.trans A.known.symm) r
  have held := (ordinary_held after mem (same.trans ordinary) place).1.trans content
  exact was r y p g t ty old place valid ((ordinary_held cover old ordinary place).1.symm.trans held) yt ref ky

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

end Kernel.DescribeProof.HeldReferences
