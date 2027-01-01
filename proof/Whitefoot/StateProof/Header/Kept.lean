module

public import Whitefoot.StateProof.Header.Backedge
public import Whitefoot.StateProof.Header.Followed

/-!
# The header's versions follow every arrival (STATE-5, #1743, #2265)

`headerIterationsKept`: at every arrival at a loop's header, each root that no
summary gives agrees with the version the header's state gives it.

An iteration keeps the places of the roots and what holds a value (`FromFirst`).
What the contents are comes from the input's state, which covers the arrival. The
header's list says where its version of a root may differ from the entering one
(`backedge_differs`), so the entering content, with the listed places taken from the
store, is what the store holds: of an ordinary root the content itself
(`owned_settled`), and of a formal's referent what is observed of it
(`observed_settled`). The earlier iterations have no part in this.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Iterations

open Growing HeaderPlaces

variable {σ : StateSetting} {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a0 a : ArrivalAt σ} {v0 v : SValuation} {r : String}

/-- The header lists the binder of a counted loop whole. -/
theorem counted_listed (kept : h.keptByNexts entering nexts = true) (next : input ∈ nexts) {b : Counted}
    (counted : h.counted = some b) : (patterns h b.root).any (·.whole) = true := by
  have one := List.all_eq_true.1 (Bool.and_eq_true_iff.1 kept).2 _ next
  have counts := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 one).1).1).1
  unfold HeaderInfo.countsIn at counts
  rw [counted, Option.all_some, Bool.and_eq_true, Bool.and_eq_true] at counts
  obtain ⟨w, mem, is⟩ := List.any_eq_true.1 counts.1.2
  obtain ⟨name, whole⟩ := Bool.and_eq_true_iff.1 is
  exact List.any_eq_true.2 ⟨w.2, List.mem_map.2 ⟨w, List.mem_filter.2 ⟨mem, name⟩, rfl⟩, whole⟩

theorem takes_part (kept : h.keptByNexts entering nexts = true) (next : input ∈ nexts)
    (alone : h.summaries.any (·.1 == r) = false) (part : (patterns h r).any (·.whole) = false) :
    h.takesPart r = true := by
  unfold HeaderInfo.takesPart
  rw [alone, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, bne_iff_ne.2 fun is => ?_⟩, ?_⟩
  · obtain ⟨b, counted, rfl⟩ := Option.map_eq_some_iff.1 is
    rw [counted_listed kept next counted] at part
    cases part
  · rw [Bool.not_eq_true', List.any_eq_false]
    intro w mem is
    obtain ⟨name, whole⟩ := Bool.and_eq_true_iff.1 is
    exact List.any_eq_false.1 part w.2 (List.mem_map.2 ⟨w, List.mem_filter.2 ⟨mem, name⟩, rfl⟩) whole

/-- The entering state's versions hold at each arrival what they held at the first. -/
theorem FromFirst.content (F : FromFirst entering h a0 v0 a v) {x : String} (has : entering.has x = true) :
    contentIn (evalAll σ v entering) x = contentIn (evalAll σ v0 entering) x := by
  obtain ⟨n, mem, rfl⟩ := node_of_has has
  exact (F.inputs n mem).symm

theorem version_there {st : State σ} {ver : String} (mem : (r, ver) ∈ st.roots) : ∃ x, st.rootVer r = some x :=
  Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 (lookup_ne_none _ mem))

/-- An ordinary root's content on entering the loop, with the listed places taken
from the store, is what the store holds. -/
theorem owned_settled (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (formed : h.formedIn entering nexts = true) (kept : h.keptByNexts entering nexts = true)
    (source : input = entering ∨ input ∈ nexts) (shares : SharesRoots entering input) (cover : CoversUnder σ input a v)
    (F : FromFirst entering h a0 v0 a v) (alone : h.summaries.any (·.1 == r) = false)
    (part : (patterns h r).any (·.whole) = false) (plain : entering.formal? r = none) {ev : String}
    (mem : (r, ev) ∈ entering.roots) {ty : σ.Ty} (type : entering.tyOf ev = some ty) {p : Place}
    (place : a0.place r = some p) {o x : Owned} (was : a0.store.get? p = some (.owned o))
    (is : a.store.get? p = some (.owned x)) : over entering h r ty o x = x := by
  have place' : a.place r = some p := (F.place r ⟨ev, mem⟩).trans place
  obtain ⟨old, first⟩ := version_there mem
  have oldMem : (r, old) ∈ entering.roots := mem_of_lookup _ first
  have has : entering.has old = true := has_of_isVer ((Extend.wellFormed_iff.1 wf).rootsVer _ oldMem)
  have start : contentIn (evalAll σ v entering) old = some (.owned o) := by
    obtain ⟨q, at_, agree⟩ := F.covers.2.2.2.1 (r, old) oldMem
    unfold RootAgreement at agree
    dsimp only at agree
    rw [plain] at agree
    have same : p = q := Option.some.inj (place.symm.trans at_)
    subst same
    rw [F.content has, ← agree.1, was]
  have covered : ∀ now, (r, now) ∈ input.roots → contentIn (evalAll σ v input) now = some (.owned x) := by
    intro now there
    obtain ⟨q, at_, agree⟩ := cover.2.2.2.1 (r, now) there
    unfold RootAgreement at agree
    dsimp only at agree
    rw [formal?_known shares.wf, shares.known, ← formal?_known wf, plain] at agree
    have same : p = q := Option.some.inj (place'.symm.trans at_)
    subst same
    rw [← agree.1, is]
  rcases source with rfl | next
  · have same := start.symm.trans (covered old oldMem)
    cases same
    exact headerOverlay_self _ _ _ _
  · have incoming := (HeaderSummary.headerFormed_of formed).incoming _ next r
    obtain ⟨now, t1, t2, last, e1, e2, s1⟩ := incoming ev mem
    obtain ⟨now', t3, t4, last', e3, e4, s2⟩ := incoming old oldMem
    obtain rfl := Option.some.inj (last.symm.trans last')
    obtain rfl := Option.some.inj (e2.symm.trans e4)
    obtain rfl := Option.some.inj (type.symm.trans e1)
    have typed : entering.tyOf old = some ty := by rw [e3, laws.same_ty _ _ s1, laws.same_ty _ _ s2]
    have takes := takes_part kept next alone part
    exact overlay_whole laws (backedge_listed kept next takes first last).1
      (backedge_differs laws wf shares.wf formed kept next cover takes first last typed (contentValue_of start)
        (contentValue_of (covered now (mem_of_lookup _ last))))

/-- An ordinary root of which the header lists nothing holds what it held on entering
the loop. -/
theorem unwritten_held (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (formed : h.formedIn entering nexts = true) (kept : h.keptByNexts entering nexts = true)
    (source : input = entering ∨ input ∈ nexts) (shares : SharesRoots entering input) (cover : CoversUnder σ input a v)
    (F : FromFirst entering h a0 v0 a v) (alone : h.summaries.any (·.1 == r) = false) (unlisted : patterns h r = [])
    (plain : entering.formal? r = none) {ev : String} (mem : (r, ev) ∈ entering.roots) {p : Place}
    (place : a0.place r = some p) : a.store.get? p = a0.store.get? p := by
  rcases F.owned _ mem alone plain p place with same | replaced | ⟨o, x, was, is⟩
  · exact same.symm
  · have listed := nil_mem_of_replaced alone replaced
    rw [unlisted] at listed
    cases listed
  · obtain ⟨ty, type⟩ := tyOf_of_has (has_of_isVer ((Extend.wellFormed_iff.1 wf).rootsVer _ mem))
    have settled := owned_settled laws wf formed kept source shares cover F alone (by rw [unlisted]; rfl) plain mem type
      place was is
    have first : over entering h r ty o x = o := by
      unfold over
      rw [unlisted]
      rfl
    rw [is, was, ← settled, first]

/-- What `formalAgreement` says of a formal's content `V` in a state and `C` in the
store, through the observations `see`: they are observed alike, both are there where
something is observed, and a range's have one number of parts. -/
structure SeenAlike (see : Option Owned → List (List ObservedPart)) (d : FormalReads) (V C : Option Owned) : Prop where
  agree : see C = see V
  actualParents : ordinaryParents C (see C) = true
  versionParents : ordinaryParents V (see V) = true
  there : see C ≠ [] → V.isSome = C.isSome
  count : d.mode.isSome = true → ∀ y x, V = some y → C = some x → y.partCount = x.partCount

theorem seenAlike_of {st : State σ} {d : FormalReads} {memo : List (String × Option Held)} {now : Store}
    {ver : String} {p : Place} {c : Held} {ty : σ.Ty} (A : FormalParts st d memo a0.entry now r ver p c ty)
    (index : frozenIndex st a0.entry memo d = frozenIndex entering a0.entry (a0.inputs d) d) :
    SeenAlike (seen entering a0 d ty) d (contentValue memo ver) (captureContents now c) := by
  refine ⟨?_, ?_, ?_, fun some_ => ?_, fun mode y x hy hx => ?_⟩
  · have agree := A.agree
    rw [observedEach_of_index index, observedEach_of_index index] at agree
    exact agree
  · have actual := A.actualParents
    rw [observedEach_of_index index] at actual
    exact actual
  · have version := A.versionParents
    rw [observedEach_of_index index] at version
    exact version
  · by_cases range : ∃ b es ks, c = .range b es ks
    · obtain ⟨b, es, ks, rfl⟩ := range
      obtain ⟨w, is, _⟩ := A.count b es ks rfl
      rw [is]
      rfl
    · exact (A.plain (fun b es ks is => range ⟨b, es, ks, is⟩)
        fun none_ => some_ ((observedEach_of_index index _ _).symm.trans none_)).1
  · obtain ⟨b, es, ks, rfl, _⟩ := range_of_mode A.held mode
    obtain ⟨w, is, parts⟩ := A.count b es ks rfl
    rw [hy] at is
    cases is
    have there : projectRange now es = x := Option.some.inj hx
    rw [parts, ← there]
    exact (projectSlots_length now es).symm

/-- A formal's content on entering the loop, with the listed places taken from the
store, is observed as what the store holds. -/
theorem observed_settled (laws : StateLaws σ) (wf : entering.WellFormed = true)
    (formed : h.formedIn entering nexts = true) (kept : h.keptByNexts entering nexts = true)
    (source : input = entering ∨ input ∈ nexts) (shares : SharesRoots entering input) (cover : CoversUnder σ input a v)
    (F : FromFirst entering h a0 v0 a v) (alone : h.summaries.any (·.1 == r) = false)
    (part : (patterns h r).any (·.whole) = false) {d : FormalReads} (formal : entering.formal? r = some d)
    {old now : String} (first : entering.rootVer r = some old) {ty : σ.Ty} (type : entering.tyOf old = some ty)
    (last : input.rootVer r = some now) {C : Option Owned}
    (follows : SeenAlike (seen entering a0 d ty) d (contentValue (evalAll σ v input) now) C)
    (element : d.mode.isSome = true → (σ.element ty).isSome = true) {o x : Owned}
    (was : contentValue (evalAll σ v0 entering) old = some o) (is : C = some x) :
    seen entering a0 d ty (some (over entering h r ty o x)) = seen entering a0 d ty (some x) ∧
    ordinaryParents (some (over entering h r ty o x)) (seen entering a0 d ty (some x)) = true := by
  subst is
  by_cases nothing : seen entering a0 d ty (some x) = []
  · exact ⟨(seen_nil entering a0 d ty _ _ nothing).trans nothing.symm, by rw [nothing]; rfl⟩
  have start : contentValue (evalAll σ v entering) old = some o := by
    unfold contentValue at was ⊢
    rw [F.content (has_of_tyOf type)]
    exact was
  obtain ⟨y, finish⟩ := Option.isSome_iff_exists.1 (follows.there nothing)
  have alike := follows.agree
  rw [finish] at alike
  have projected := projection_mode formal
  have count : d.mode.isSome = true → (σ.element ty).isSome = true ∧ y.partCount = x.partCount :=
    fun mode => ⟨element mode, follows.count mode y x finish rfl⟩
  have parents := follows.versionParents
  rw [finish, ← alike] at parents
  unfold over
  rcases source with rfl | next
  · obtain rfl := Option.some.inj (first.symm.trans last)
    obtain rfl := Option.some.inj (start.symm.trans finish)
    rw [projected]
    exact ⟨headerOverlayObserved σ _ d (a0.inputs d) a0.entry ty _ x (patterns h r) laws count alike.symm,
      (headerOverlay_mix (σ := σ) d.mode.isSome o x ty (patterns h r)).ordinaryParents parents follows.actualParents⟩
  · have takes := takes_part kept next alone part
    have ends := backedge_differs laws wf shares.wf formed kept next cover takes first last type start finish
    rw [projected] at ends ⊢
    have listed := (backedge_listed kept next takes first last).1
    constructor
    case right =>
      refine ordinaryParents_iff.2 fun ps mem item hi => ?_
      have hy := ordinaryParents_iff.1 parents ps mem item hi
      have hx := ordinaryParents_iff.1 follows.actualParents ps mem item hi
      unfold seen observedEach at mem
      obtain ⟨path, _, rfl⟩ := List.mem_map.1 mem
      exact overlay_clear laws listed ends
        (observed_above laws _ x path [] ty x d.mode.isSome (by simp [Owned.at?]) item hi) hy hx
    unfold seen observedEach at alike ⊢
    dsimp only at alike ⊢
    refine List.map_congr_left fun path mem => ?_
    refine overlay_observed laws (backedge_listed kept next takes first last).1 x ends _ (regions_divide d _ _ path mem)
      [] count (List.map_inj_left.1 alike.symm path mem) ?_
    have clear := follows.versionParents
    rw [finish] at clear
    unfold seen observedEach at clear
    dsimp only at clear
    rintro _ w hw part hp p eq
    obtain rfl := Option.some.inj hw
    have good := ordinaryParents_iff.1 clear _ (List.mem_map_of_mem mem) part hp
    rw [eq] at good
    exact good

end Iterations
end StateProof

open StateProof StateProof.Growing StateProof.Iterations
open StateProof.HeaderSummary (headerArrival_source versionName)

/-- The versions of a header's state follow an arrival that keeps what the loop
leaves in place (`FromFirst`), where its input's state covers it, the header lists
what the input wrote and each overlaid root's own value is what the store holds. -/
theorem StateProof.Iterations.kept_from
    {σ : StateSetting} {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a0 a : ArrivalAt σ} {v0 v w : SValuation} (hl : StateLaws σ) (hw : entering.WellFormed = true)
    (hformed : h.formedIn entering nexts = true) (hlist : h.keptByNexts entering nexts = true)
    (hsource : input = entering ∨ input ∈ nexts) (hshare : SharesRoots entering input)
    (hcover : CoversUnder σ input a v) (F : FromFirst entering h a0 v0 a v) (hkeeps : KeepsInputs entering v w)
    (hin : ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2) {r : String × String}
    (hr : r ∈ (headerSummaries entering h).roots) (hs : h.summaries.any (·.1 == r.1) = false) :
    ∃ p, a.place r.1 = some p ∧
      RootAgreement (headerSummaries entering h) (evalAll σ w (headerSummaries entering h))
        a.entry a.store r.1 r.2 p := by
  obtain ⟨_, hwS, _⟩ := headerExtends σ (fun _ _ => false) hl entering h nexts hw hformed
  have hparts := headerParts_of hl hformed
  have hsub := (header_grows (hparts.avoids "")).nodes
  have hent : ∀ x, entering.has (entryVerName x) = true ∨
      (headerSummaries entering h).has (entryVerName x) = false := by
    intro x
    rw [(header_grows (hparts.avoids x)).has]
    cases entering.has (entryVerName x)
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hcont : ∀ y, (entering.has y = true ∨ (headerSummaries entering h).has y = false) →
      contentIn (evalAll σ w (headerSummaries entering h)) y = contentIn (evalAll σ v0 entering) y := by
    intro y hy
    rw [content_cases w hw hwS hsub hy]
    cases hh : entering.has y with
    | false => rw [contentIn_of_not_has hh, contentIn_of_not_has hh]
    | true =>
      obtain ⟨n, hn, rfl⟩ := node_of_has hh
      exact ((F.inputs n hn).trans (hkeeps n hn)).symm
  have hvalue : ∀ y, (entering.has y = true ∨ (headerSummaries entering h).has y = false) →
      contentValue (evalAll σ w (headerSummaries entering h)) y = contentValue (evalAll σ v0 entering) y := by
    intro y hy
    unfold contentValue
    rw [hcont y hy]
  have hknown : (headerSummaries entering h).known = entering.known :=
    headerSummaries_keeps State.known Extend.addNode_known
      (fun st id c s src => addFact_known st id c s src) (fun _ _ _ => rfl) entering h
  have hformalS : (headerSummaries entering h).formal? r.1 = entering.formal? r.1 := by
    rw [formal?_known hwS, formal?_known hw, hknown]
  have hformalI : ∀ x, input.formal? x = entering.formal? x := by
    intro x
    rw [formal?_known hshare.wf, formal?_known hw, hshare.known]
  -- The version the entering state gives the root, and how the header's reads it.
  obtain ⟨ev, hev, hcase⟩ : ∃ ev, (r.1, ev) ∈ entering.roots ∧
      ((r.2 = ev ∧ patterns h r.1 = []) ∨ (r.2 = versionName h r.1 ∧ r.1 ∈ h.overlayRoots ∧
        entering.rootVer r.1 = some ev ∧ ∃ ty, entering.tyOf ev = some ty ∧
        (⟨versionName h r.1, .ver (.header ev (patterns h r.1) (entering.projectionOf r.1).isSome), ty⟩ : SNode σ) ∈
          (headerSummaries entering h).nodes)) := by
    rcases root_cases hw hparts hr hs with ⟨h1, h2⟩ | ⟨h1, ev, ty, h2, h3, h4, h5⟩
    · exact ⟨r.2, h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨ev, mem_of_lookup _ h2, Or.inr ⟨h4, h1, h2, ty, h3, h5⟩⟩
  have hevHas : entering.has ev = true := has_of_isVer ((Extend.wellFormed_iff.1 hw).rootsVer _ hev)
  obtain ⟨ty, hty⟩ := tyOf_of_has hevHas
  obtain ⟨p, hp, hag⟩ := F.covers.2.2.2.1 (r.1, ev) hev
  have hp0 : a0.place r.1 = some p := hp
  have hpa : a.place r.1 = some p := (F.place r.1 ⟨ev, hev⟩).trans hp0
  obtain ⟨ver', hver', htyI⟩ := hshare.roots _ hev
  obtain ⟨p', hp', hagI⟩ := hcover.2.2.2.1 _ hver'
  have hpp : p' = p := Option.some.inj (hp'.symm.trans hpa)
  subst hpp
  dsimp only at hag hagI
  have hrTy : (headerSummaries entering h).tyOf r.2 = some ty := by
    rcases hcase with ⟨he, _⟩ | ⟨he, _, _, ty', ht', hn⟩
    · rw [he, tyOf_cases hw hwS hsub (Or.inl hevHas)]
      exact hty
    · rw [he]
      exact ((tyOf_of_mem (wf_parts hwS).1 hn).trans ht'.symm).trans hty
  have hempty : patterns h r.1 = [] → h.replacesBinding r.1 = false := by
    intro he
    cases hb : h.replacesBinding r.1 with
    | false => rfl
    | true =>
      have h1 := nil_mem_of_replaced hs hb
      rw [he] at h1
      cases h1
  have hplain : ¬ (patterns h r.1).any (·.whole) = true → h.replacesBinding r.1 = false := by
    intro he
    cases hb : h.replacesBinding r.1 with
    | false => rfl
    | true => exact absurd (List.any_eq_true.2 ⟨{ path := [] }, nil_mem_of_replaced hs hb, rfl⟩) he
  refine ⟨p', hpa, ?_⟩
  cases hfm : entering.formal? r.1 with
  | none =>
    unfold RootAgreement at hag hagI ⊢
    rw [hfm] at hag
    rw [hformalI, hfm] at hagI
    rw [hformalS, hfm]
    dsimp only at hag hagI ⊢
    have hkept := F.owned _ hev hs hfm p' hp0
    have hnow : a.store.get? p' = contentIn (evalAll σ w (headerSummaries entering h)) r.2 := by
      rcases hcase with ⟨he, hpat⟩ | ⟨he, hover, hrv, ty', ht', hn⟩
      · rw [he, hcont ev (Or.inl hevHas), ← hag.1]
        exact unwritten_held hl hw hformed hlist hsource hshare hcover F hs hpat hfm hev hp0
      · have hown : w.own (versionName h r.1) = a.store.get? p' := by
          rw [own_value hin hover hrv, hfm]
          simp only [hpa, Option.bind_some]
        rw [he]
        by_cases hany : (patterns h r.1).any (·.whole) = true
        · rw [header_own hwS w hn hany, hown]
        · have h0c : contentIn (evalAll σ w (headerSummaries entering h)) ev = a0.store.get? p' := by
            rw [hcont ev (Or.inl hevHas), hag.1]
          -- Where a content is no owned one, the loop kept it.
          have hsame : (∀ o, a0.store.get? p' ≠ some (.owned o)) ∨ (∀ x, a.store.get? p' ≠ some (.owned x)) →
              a0.store.get? p' = a.store.get? p' := by
            intro hno
            rcases hkept with h1 | h1 | ⟨o, x, h1, h2⟩
            · exact h1
            · rw [hplain hany] at h1
              cases h1
            · rcases hno with hno | hno
              · exact absurd h1 (hno o)
              · exact absurd h2 (hno x)
          cases hc : contentValue (evalAll σ w (headerSummaries entering h)) ev with
          | none =>
            rw [header_entering hwS w hn hany (Or.inl hc), h0c]
            refine (hsame (Or.inl fun o h1 => ?_)).symm
            rw [contentValue_of (h0c.trans h1)] at hc
            cases hc
          | some o =>
            by_cases hx : ∃ x, a.store.get? p' = some (.owned x)
            · obtain ⟨x, hx⟩ := hx
              have h0 : a0.store.get? p' = some (.owned o) := by
                rw [hag.1]
                rw [hvalue ev (Or.inl hevHas)] at hc
                exact contentValue_some hc
              have h1 := owned_settled hl hw hformed hlist hsource hshare hcover F hs (Bool.eq_false_iff.2 hany) hfm hev
                hty hp0 h0 hx
              rw [header_over hwS w hn hany hc
                ((tyOf_cases hw hwS hsub (Or.inl hevHas)).trans hty) (hown.trans hx), hx]
              exact congrArg (fun z => some (Held.owned z)) h1.symm
            · rw [header_entering hwS w hn hany (Or.inr fun x hx' => hx ⟨x, hown.symm.trans hx'⟩), h0c]
              exact (hsame (Or.inr fun x hx' => hx ⟨x, hx'⟩)).symm
    refine ⟨hnow, fun g ty' hg hty' => ?_, fun hh => ?_⟩
    · rw [hrTy] at hty'
      exact hagI.2.1 g ty' hg (htyI.trans (hty.trans hty'))
    · have hhe : entering.has (entryVerName r.1) = true := by
        rcases hent r.1 with h1 | h1
        · exact h1
        · rw [h1] at hh; cases hh
      obtain ⟨h1, h2⟩ := hag.2.2 hhe
      rw [F.entry, hcont _ (Or.inl hhe), tyOf_cases hw hwS hsub (Or.inl hhe)]
      exact ⟨h1, h2⟩
  | some d =>
    unfold RootAgreement at hag hagI ⊢
    rw [hfm] at hag
    rw [hformalI, hfm] at hagI
    rw [hformalS, hfm]
    dsimp only at hag hagI ⊢
    have hmem := known_of_formal hfm
    have hpar := hparts.params _ hmem
    obtain ⟨c, ty0, FE⟩ := formalParts_of hl hag
    have hty0 : ty0 = ty := Option.some.inj (FE.verTy.symm.trans hty)
    subst hty0
    obtain ⟨c', tyI, FI⟩ := formalParts_of hl hagI
    have htyI' : tyI = ty0 := Option.some.inj (FI.verTy.symm.trans (htyI.trans hty))
    subst htyI'
    -- The capture is the parameter's at entry, in both states and in the arrival.
    have hentE : ∀ x ∈ d.parameter :: d.params, entering.has (entryVerName x) = true →
        contentIn (evalAll σ v0 entering) (entryVerName x) = (a0.place x).bind a0.entry.get? := by
      intro x hx hh
      obtain ⟨⟨ver, hm⟩, hf, _⟩ := hpar x hx
      exact entry_held F.covers hm hf hh
    have hentI : ∀ x ∈ d.parameter :: d.params, input.has (entryVerName x) = true →
        contentIn (evalAll σ v input) (entryVerName x) = (a0.place x).bind a0.entry.get? := by
      intro x hx hh
      obtain ⟨⟨ver, hm⟩, hf, _⟩ := hpar x hx
      obtain ⟨ver'', hm', _⟩ := hshare.roots _ hm
      rw [entry_held hcover hm' ((hformalI x).trans hf) hh, F.place x ⟨ver, hm⟩, F.entry]
    have hcap0 : a0.capture d = some c :=
      (hentE _ List.mem_cons_self (has_of_content FE.parameter)).symm.trans FE.parameter
    have hcc : c' = c := by
      have h1 := (hentI _ List.mem_cons_self (has_of_content FI.parameter)).symm.trans FI.parameter
      exact Option.some.inj (h1.symm.trans hcap0)
    subst hcc
    have hiE : frozenIndex entering a0.entry (evalAll σ v0 entering) d =
        frozenIndex entering a0.entry (a0.inputs d) d :=
      frozenIndex_typed _ fun x hx => ⟨rfl, fun _ ht =>
        (hentE x (List.mem_cons_of_mem _ hx) (has_of_tyOf ht)).trans (inputs_content a0 d hx).symm⟩
    have hiS : frozenIndex (headerSummaries entering h) a0.entry (evalAll σ w (headerSummaries entering h)) d =
        frozenIndex entering a0.entry (a0.inputs d) d :=
      (frozenIndex_typed _ fun x _ => ⟨tyOf_cases hw hwS hsub (hent x), fun _ _ => hcont _ (hent x)⟩).trans hiE
    have hiI : frozenIndex input a0.entry (evalAll σ v input) d = frozenIndex entering a0.entry (a0.inputs d) d :=
      frozenIndex_typed _ fun x hx => ⟨hshare.params _ hmem x (List.mem_cons_of_mem _ hx), fun _ ht =>
        (hentI x (List.mem_cons_of_mem _ hx) (has_of_tyOf ht)).trans (inputs_content a0 d hx).symm⟩
    have hagree0 : seen entering a0 d tyI (captureContents a0.store c') =
        seen entering a0 d tyI (contentValue (evalAll σ v0 entering) ev) := by
      have h1 := FE.agree
      rw [observedEach_of_index hiE, observedEach_of_index hiE] at h1
      exact h1
    have hkept := F.formal _ hev hs d hfm p' tyI c' hp0 hty hcap0
    have hover0 : ∀ {old : String}, entering.rootVer r.1 = some old → (patterns h r.1).any (·.whole) = false →
        ∀ {o x : Owned}, contentValue (evalAll σ v0 entering) old = some o → captureContents a.store c' = some x →
          seen entering a0 d tyI (some (over entering h r.1 tyI o x)) = seen entering a0 d tyI (some x) ∧
          ordinaryParents (some (over entering h r.1 tyI o x)) (seen entering a0 d tyI (some x)) = true := by
      intro old first part o x was is
      obtain ⟨p1, hp1, hag1⟩ := F.covers.2.2.2.1 (r.1, old) (mem_of_lookup _ first)
      unfold RootAgreement at hag1
      dsimp only at hag1
      rw [hfm] at hag1
      dsimp only at hag1
      obtain ⟨c1, ty1, F1⟩ := formalParts_of hl hag1
      have type : entering.tyOf old = some tyI := F1.verTy.trans (F1.entryTy.symm.trans FE.entryTy)
      obtain ⟨now, last⟩ := version_there hver'
      obtain ⟨p2, hp2, hag2⟩ := hcover.2.2.2.1 (r.1, now) (mem_of_lookup _ last)
      unfold RootAgreement at hag2
      dsimp only at hag2
      rw [hformalI, hfm] at hag2
      dsimp only at hag2
      obtain ⟨c2, ty2, F2⟩ := formalParts_of hl hag2
      obtain rfl := Option.some.inj (F2.capture.symm.trans FI.capture)
      obtain rfl := Option.some.inj (F2.entryTy.symm.trans FI.entryTy)
      rw [F.entry] at F2
      exact observed_settled hl hw hformed hlist hsource hshare hcover F hs part hfm first type last
        (seenAlike_of F2 hiI) (fun hm => (range_of_mode FE.held hm).elim fun _ ⟨_, _, _, h1⟩ => h1) was is
    have hver : (headerSummaries entering h).isVer r.2 = true := by
      rcases hcase with ⟨he, _⟩ | ⟨he, _, _, _, _, hn⟩
      · rw [he, isVer_cases hw hwS hsub (Or.inl hevHas)]
        exact FE.isVer
      · rw [he]
        exact Extend.isVer_iff.2 ⟨_, _, node?_of_mem (wf_parts hwS).1 hn, rfl⟩
    have hentHas : entering.has (entryVerName r.1) = true := has_of_tyOf FE.entryTy
    have hcapHas : entering.has d.capture = true := has_of_content FE.capture
    rw [F.entry] at FI
    have hactual : (∀ b es ks, c' ≠ .range b es ks) → seen entering a0 d tyI (captureContents a.store c') ≠ [] →
        (captureContents a.store c').all (fun w => inTypeRange σ (.owned w) tyI) = true := fun hnr hne =>
      (FI.plain hnr fun h0 => hne ((observedEach_of_index hiI _ _).symm.trans h0)).2.2
    have hfirst := fun (hnr : ∀ b es ks, c' ≠ .range b es ks)
        (hne : seen entering a0 d tyI (captureContents a.store c') ≠ []) =>
      FE.plain hnr fun h0 => hne (observedEach_nil ((observedEach_of_index hiE _ _).symm.trans h0))
    have oldParents := (seenAlike_of FE hiE).versionParents
    have nowParents := (seenAlike_of FI hiI).actualParents
    have hcurrent : ordinaryParents (contentValue (evalAll σ w (headerSummaries entering h)) r.2)
          (seen entering a0 d tyI (captureContents a.store c')) = true ∧
        seen entering a0 d tyI (captureContents a.store c') =
          seen entering a0 d tyI (contentValue (evalAll σ w (headerSummaries entering h)) r.2) ∧
        (∀ b es ks, c' = .range b es ks → ∃ x, contentValue (evalAll σ w (headerSummaries entering h)) r.2 = some x ∧
          x.partCount = es.length) ∧
        ((∀ b es ks, c' ≠ .range b es ks) → seen entering a0 d tyI (captureContents a.store c') ≠ [] →
          (contentValue (evalAll σ w (headerSummaries entering h)) r.2).isSome =
            (captureContents a.store c').isSome ∧
          (contentValue (evalAll σ w (headerSummaries entering h)) r.2).all
            (fun w => inTypeRange σ (.owned w) tyI) = true ∧
          (captureContents a.store c').all (fun w => inTypeRange σ (.owned w) tyI) = true) := by
      have hnowCount : ∀ b es ks, c' = .range b es ks → ∃ x, captureContents a.store c' = some x ∧
          x.partCount = es.length := by
        rintro b es ks rfl
        exact ⟨_, rfl, projectSlots_length a.store es⟩
      rcases hcase with ⟨he, hpat⟩ | ⟨he, hover, hrv, ty', ht', hn⟩
      · rw [he, hvalue ev (Or.inl hevHas)]
        have hpresent : seen entering a0 d tyI (captureContents a.store c') ≠ [] →
            (captureContents a0.store c').isSome = (captureContents a.store c').isSome := by
          intro hne
          rcases hkept with h1 | h1 | h1
          · exact h1
          · rw [hempty hpat] at h1; cases h1
          · exact absurd h1 hne
        have hsame : seen entering a0 d tyI (captureContents a.store c') =
            seen entering a0 d tyI (captureContents a0.store c') := by
          by_cases hnone : seen entering a0 d tyI (captureContents a.store c') = []
          · exact hnone.trans (seen_nil entering a0 d tyI _ _ hnone).symm
          have hthere := hpresent hnone
          cases hx : captureContents a.store c' with
          | none =>
            rw [hx] at hthere
            have h0 : captureContents a0.store c' = none :=
              Option.not_isSome_iff_eq_none.1 (by rw [hthere]; exact Bool.false_ne_true)
            rw [h0]
          | some x =>
            obtain ⟨old, first⟩ := version_there hev
            obtain ⟨p1, hp1, hag1⟩ := F.covers.2.2.2.1 (r.1, old) (mem_of_lookup _ first)
            unfold RootAgreement at hag1
            dsimp only at hag1
            rw [hfm] at hag1
            dsimp only at hag1
            obtain ⟨c1, ty1, F1⟩ := formalParts_of hl hag1
            obtain rfl := Option.some.inj (F1.capture.symm.trans FE.capture)
            obtain rfl := Option.some.inj (F1.entryTy.symm.trans FE.entryTy)
            have G := seenAlike_of F1 hiE
            have hold := (G.there fun h0 => hnone (seen_nil entering a0 d _ _ _ h0)).trans hthere
            rw [hx] at hold
            obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hold
            have h1 := hover0 first (by rw [hpat]; rfl) ho hx
            have h2 : ∀ t, over entering h r.1 t o x = o := by
              intro t
              unfold over
              rw [hpat]
              rfl
            rw [h2, ← ho] at h1
            exact h1.1.symm.trans G.agree.symm
        refine ⟨by rw [hsame, hagree0]; exact oldParents, hsame.trans hagree0, FE.count, fun hnr hne => ?_⟩
        obtain ⟨h1, h2, _⟩ := hfirst hnr hne
        exact ⟨h1.trans (hpresent hne), h2, hactual hnr hne⟩
      · have hown : w.own (versionName h r.1) = (captureContents a.store c').map Held.owned := by
          have hcapA : a.capture d = some c' := by
            rw [← hcap0]
            exact capture_of_places (F.place _ (hpar _ List.mem_cons_self).1) F.entry
          rw [own_value hin hover hrv, hfm]
          simp only [hcapA, Option.bind_some]
        rw [he]
        by_cases hany : (patterns h r.1).any (·.whole) = true
        · rw [contentValue_map ((header_own hwS w hn hany).trans hown)]
          exact ⟨nowParents, rfl, hnowCount, fun hnr hne => ⟨rfl, hactual hnr hne, hactual hnr hne⟩⟩
        · by_cases hsee : seen entering a0 d tyI (captureContents a.store c') = [] ∧ ∀ b es ks, c' ≠ .range b es ks
          · have empty : ∀ v, ordinaryParents v (seen entering a0 d tyI (captureContents a.store c')) = true := by
              rw [hsee.1]
              intro v
              cases v <;> rfl
            exact ⟨empty _, hsee.1.trans (seen_nil entering a0 d tyI _ _ hsee.1).symm,
              fun b es ks he' => absurd he' (hsee.2 b es ks), fun _ hne => absurd hsee.1 hne⟩
          have hpresent : (captureContents a0.store c').isSome = (captureContents a.store c').isSome := by
            rcases hkept with h1 | h1 | h1
            · exact h1
            · rw [hplain hany] at h1; cases h1
            · refine Classical.byContradiction fun hdiffers => hsee ⟨h1, fun b es ks he' => hdiffers ?_⟩
              rw [he']
              rfl
          cases hc : contentValue (evalAll σ w (headerSummaries entering h)) ev with
          | none =>
            have hc0 : contentValue (evalAll σ v0 entering) ev = none := by
              rw [← hvalue ev (Or.inl hevHas)]
              exact hc
            have hval : contentValue (evalAll σ w (headerSummaries entering h)) (versionName h r.1) = none := by
              have h1 := header_entering hwS w hn hany (Or.inl hc)
              unfold contentValue at hc ⊢
              rw [h1]
              exact hc
            have hnr : ∀ b es ks, c' ≠ .range b es ks := by
              intro b es ks he'
              obtain ⟨o1, h1, _⟩ := FE.count b es ks he'
              rw [hc0] at h1
              cases h1
            rw [hval]
            cases hx : captureContents a.store c' with
            | none => exact ⟨rfl, rfl, fun b es ks he' => absurd he' (hnr b es ks), fun _ _ => ⟨rfl, rfl, rfl⟩⟩
            | some x =>
              -- The entering state observes nothing of a content it does not have.
              have hnil : seen entering a0 d tyI (some x) = [] := by
                refine Classical.byContradiction fun hne => ?_
                obtain ⟨h1, _⟩ := hfirst hnr (by rw [hx]; exact hne)
                rw [hc0, hpresent, hx] at h1
                cases h1
              refine ⟨rfl, ?_, fun b es ks he' => absurd he' (hnr b es ks), fun _ hne => absurd hnil hne⟩
              rw [hnil]
              exact (observedEach_nil hnil).symm
          | some o =>
            have hc0 : contentValue (evalAll σ v0 entering) ev = some o := by
              rw [← hvalue ev (Or.inl hevHas)]
              exact hc
            cases hx : captureContents a.store c' with
            | none =>
              have hno : ∀ x, w.own (versionName h r.1) ≠ some (.owned x) := by
                intro x hx'
                simp [hown, hx] at hx'
              have hval : contentValue (evalAll σ w (headerSummaries entering h)) (versionName h r.1) = some o := by
                have h1 := header_entering hwS w hn hany (Or.inr hno)
                unfold contentValue at hc ⊢
                rw [h1]
                exact hc
              have h0 : captureContents a0.store c' = none := by
                rw [hx] at hpresent
                exact Option.not_isSome_iff_eq_none.1 (by rw [hpresent]; exact Bool.false_ne_true)
              rw [h0, hc0] at hagree0
              rw [hval]
              refine ⟨by rw [hagree0, ← hc0]; exact oldParents, hagree0, fun b es ks he' => ?_, fun hnr hne => ?_⟩
              · obtain ⟨x, h1, _⟩ := hnowCount b es ks he'
                rw [hx] at h1
                cases h1
              · obtain ⟨h1, _⟩ := hfirst hnr (by rw [hx]; exact hne)
                rw [hc0, h0] at h1
                cases h1
            | some x =>
              have hstep := hover0 hrv (Bool.eq_false_iff.2 hany) hc0 hx
              have hval : contentValue (evalAll σ w (headerSummaries entering h)) (versionName h r.1) =
                  some (over entering h r.1 tyI o x) :=
                contentValue_of (header_over hwS w hn hany hc
                  ((tyOf_cases hw hwS hsub (Or.inl hevHas)).trans hty) (hown.trans (by simp only [hx, Option.map_some])))
              rw [hval]
              refine ⟨hstep.2, hstep.1.symm, fun b es ks he' => ⟨_, rfl, ?_⟩, fun hnr hne => ?_⟩
              case refine_2 =>
                have h1 := hactual hnr (by rw [hx]; exact hne)
                obtain ⟨_, h2, _⟩ := hfirst hnr (by rw [hx]; exact hne)
                rw [hx] at h1
                rw [hc0] at h2
                exact ⟨rfl, headerOverlay_inRange _ x tyI h1 _ o h2, h1⟩
              obtain ⟨o1, h1, h2⟩ := FE.count b es ks he'
              rw [hc0] at h1
              cases h1
              obtain ⟨x1, h3, h4⟩ := hnowCount b es ks he'
              rw [hx] at h3
              cases h3
              exact headerOverlay_count _ x tyI h4 _ o h2
    rw [F.entry]
    refine FormalParts.agreement hl (c := c') (ty := tyI) ⟨?_, ?_, hrTy, ?_, hver, ?_, FE.held, ?_, hcurrent.2.2.1,
      fun hnr hne => hcurrent.2.2.2 hnr fun h0 => hne ((observedEach_of_index hiS _ _).trans h0), ?_, ?_, ?_, ?_⟩
    · rw [hcont _ (Or.inl hcapHas)]
      exact FE.capture
    · rw [tyOf_cases hw hwS hsub (Or.inl hentHas)]
      exact FE.entryTy
    · rw [isVer_cases hw hwS hsub (Or.inl hentHas)]
      exact FE.isEntry
    · rw [hcont _ (hent _)]
      exact FE.parameter
    · rw [hvalue _ (Or.inl hentHas)]
      exact FE.snapshot
    · have h1 := FI.typed
      rw [observedEach_of_index hiI] at h1
      rw [observedEach_of_index hiS]
      exact h1
    · rw [observedEach_of_index hiS, observedEach_of_index hiS]
      exact hcurrent.2.1
    · rw [observedEach_of_index hiS]
      exact nowParents
    · rw [observedEach_of_index hiS]
      have good := hcurrent.1
      rw [hcurrent.2.1] at good
      exact good

/-- STATE-5's header versions agree with every arrival at the header. -/
theorem headerIterationsKept : HeaderIterationsKept := by
  intro σ entering h nexts input a v w ha hin r hr hs
  obtain ⟨hl, hw, hnexts, hformed, hlist, harr⟩ := ha
  have hparts := headerParts_of hl hformed
  obtain ⟨a0, v0, F⟩ := fromFirst (fun e he x hx => (hparts.params e he x hx).1) harr
  exact kept_from hl hw hformed hlist (headerArrival_source harr) (sharesRoots_of hw hnexts hparts harr)
    (headerArrival_covers harr) F hin.1 hin.2.2.2 hr hs

end Kernel
