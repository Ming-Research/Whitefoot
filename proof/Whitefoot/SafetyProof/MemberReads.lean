module

public import Whitefoot.DescribeProof.ClauseReads.Visits
public import Whitefoot.SafetyProof.MemberTurns
public import Whitefoot.StateProof.Header.SummaryInputs

/-!
# What a visit of any loop's header in a site's member reads [STATE-5, REL-6, PAR-1]

`judged_visit` takes what the judgment of a member says of the header of a loop
inside it. `enter_reads` and `again_reads` then give `VisitReads` of an arrival
there, on entering the loop and for a further iteration, from the roots and
references the run has at that arrival: the roots the invariants and endpoints
read are live, each reference selects the target the state records, and the
followed parameters have what `HeaderCuts` asks. Nothing names a loop.

`FirstSeen` keeps the first visit of each loop a run is in, which a later
visit's summaries are compared with. -/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend StateProof.Iterations DescribeProof.Formed SiteSteps
open StateProof.HeaderArrived (InputSelects summaryInputs_of)
open DescribeProof (FormedHeader visit_entering visit_again)
open ClauseReads (Selecting)

/-! ## The judgment of a header -/

section Facts

variable {σ : StateSetting} {s t u w : State σ}

theorem Alike.places (h : Alike s t) : t.placesKnown = s.placesKnown := by
  have node : t.node? = s.node? := by obtain ⟨F, rfl⟩ := h; rfl
  have canon : t.canon = s.canon := by obtain ⟨F, rfl⟩ := h; rfl
  have nodes : t.nodes = s.nodes := by obtain ⟨F, rfl⟩ := h; rfl
  have targets : ∀ n, t.targetsKnown n = s.targetsKnown n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      simp only [State.targetsKnown, node, canon, ih]
  funext x
  unfold State.placesKnown
  rw [nodes, targets]

theorem Alike.known (h : Alike s t) (names : List String) : t.namedPlacesKnown names = s.namedPlacesKnown names := by
  have places := h.places
  have named : t.names = s.names := by obtain ⟨F, rfl⟩ := h; rfl
  have rootVer : t.rootVer = s.rootVer := by obtain ⟨F, rfl⟩ := h; rfl
  have tyOf : t.tyOf = s.tyOf := by obtain ⟨F, rfl⟩ := h; rfl
  simp only [State.namedPlacesKnown, places, named, rootVer, tyOf]

theorem described_beside (h : FactsDiffer s t) (info : HeaderInfo) : info.describesInput t = info.describesInput s := by
  simp only [HeaderInfo.describesInput, State.readsTarget, State.singleTarget, State.hasAlternatives,
    State.allLocations, h.rootVer, h.placesKnown, h.targetsOf, h.nodes, h.projectionOf, h.locationsIn]

theorem binder_beside (h : FactsDiffer s t) (info : HeaderInfo) (names : List String) :
    info.binderOwn t names = info.binderOwn s names := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  rfl

theorem references_beside (h : FactsDiffer s t) (h' : FactsDiffer u w) (info : HeaderInfo) :
    info.keptBy t w = info.keptBy s u := by
  simp only [HeaderInfo.keptBy, h.roots, h.tyOf, h.rootVer, h.targetsOf, h.nodes, h'.rootVer]

/-- Each reference an arrival brings selects its target where its state says so of the version. -/
theorem selecting_of {a : ArrivalAt σ} {v : SValuation} (K : InputSelects s a v) (covers : CoversUnder σ s a v) :
    Selecting s a v := by
  intro r ver q hd ty rty hr formal hq valid hg ht referent reads known
  obtain ⟨q', hq', content, _⟩ := StateProof.HeaderBinder.plain_agrees covers formal hr
  obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
  exact (K.live r ver q hd ty rty hr hq valid (content.symm.trans hg) ht referent known reads).source

end Facts

variable {src : Source} {prm : RowParams} {f : SourceFn}

/-- **The judgment of a member says of each header inside it what a visit asks**, where the
invariants' relations are formed over the names the header gives. -/
theorem judged_visit {bound : List (String × Owned)} (reads : SiteReads src prm bound)
    (laws : StateLaws (siteStateSetting src)) {m : SoloMember} {ms : List SoloMember} {q e : SPt} {info : HeaderInfo}
    {acts : List (Act (siteStateSetting src))} {st : SiteState src}
    (ok : m.owesNothing prm src f (soloCode prm src f ms) = true) (to : m.holds f.name q = true)
    (inside : q ∈ (soloCode prm src f ms).order) (from_ : m.holds f.name e = true)
    (froms : ∀ x ∈ SymCode.nextInputs (soloCode prm src f ms) q, m.holds f.name x.1 = true)
    (into : SymCode.into (soloCode prm src f ms) q = Into.header e acts info)
    (at_ : SiteSteps.siteAt (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) e = some st)
    (derive : SiteState src → Obligation → Bool) (wf : (siteActs st acts).WellFormed = true) {scope : List String}
    (stated : ∀ s ∈ info.stated,
      statedFailure (siteStateSetting src).toRelSetting
        ((headerValues _ derive (siteActs st acts) info).placeCtx s) .headerInvariant s = none ∧
      (headerValues _ derive (siteActs st acts) info).shadowed s scope = []) :
    let nexts := nextStates (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) q
    FormedHeader _ derive (siteActs st acts) info nexts ∧
      ∀ s ∈ siteActs st acts :: nexts, info.describesInput s = true := by
  intro nexts
  obtain ⟨formed, stay, _⟩ := judged_header ok to inside from_ froms into at_ derive
  have here := formed_of_owes ok to inside
  have enter := (judged_edge ok from_ to inside (acts := acts)
    (List.mem_append_left _ (by rw [into]; exact List.mem_singleton.2 rfl)) at_).beside
  have same := nexts_beside (edges := SymCode.nextInputs (soloCode prm src f ms) q) fun x mem t found =>
    (judged_edge ok (froms x mem) to inside (List.mem_append_right _ mem) found).beside
  unfold SymCode.formedAt at here
  dsimp only at here
  rw [into] at here
  simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at here
  have last := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 here).2
  have rest := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 last.2).1
  have known := List.all_eq_true.1 (Bool.and_eq_true_iff.1 rest.1).1
  have owned := Bool.and_eq_true_iff.1 rest.2
  have pairs := Bool.and_eq_true_iff.1 owned.2
  have kept := List.all_eq_true.1 pairs.1
  have described := List.all_eq_true.1 pairs.2
  have alike := enter.differ.facts
  refine ⟨⟨wf, formed, fun s mem => ?_, ?_, fun t mem => ?_, stay, fun s mem => ⟨_, _, (stated s mem).1⟩,
    fun s mem => ClauseReads.judged_uses laws (fun x ty k is => (reads.constants x ty k is).1) (.inl rfl)
      (stated s mem).1 (stated s mem).2⟩, fun s mem => ?_⟩
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact ((values_alike enter.differ _ derive info).known _).trans (known _ List.mem_cons_self)
    rcases List.mem_cons.1 mem with rfl | mem
    · exact (Alike.known alike.1 _).trans (known _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · obtain ⟨t, among, beside⟩ := same.source s mem
      exact (Alike.known beside.differ.facts.1 _).trans
        (known _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ among)))
  · exact (binder_beside alike info _).trans owned.1
  · obtain ⟨s, among, beside⟩ := same.source t mem
    exact (references_beside alike beside.differ.facts info).trans (kept s among)
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact (described_beside alike info).trans (described _ List.mem_cons_self)
    · obtain ⟨t, among, beside⟩ := same.source s mem
      exact (described_beside beside.differ.facts info).trans (described _ (List.mem_cons_of_mem _ among))

/-! ## A visit -/

theorem no_constants (x : String) : (siteStateSetting src).constant x = none := rfl

theorem constants_stand (a : ArrivalAt (siteStateSetting src)) (x : String)
    (is : ((siteStateSetting src).constant x).isSome = true) : (a.store.get? ⟨.constant x, []⟩).isSome = true :=
  absurd (show false = true from is) Bool.false_ne_true

theorem constants_kept (a : ArrivalAt (siteStateSetting src)) :
    ConstantsKept (siteStateSetting src).toRelSetting a.entry a.store := fun x _ _ is =>
  absurd (is.symm.trans (no_constants x)) (Option.some_ne_none _)

section Visit

variable {bound : List (String × Owned)} (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src))
  {row : List RowEntry} {alive : String → Prop} {derive : SiteState src → Obligation → Bool}
  {enter input : SiteState src} {info : HeaderInfo} {nexts : List (SiteState src)}
  {b prev : ArrivalAt (siteStateSetting src)} {out : SValuation → Prop}
  (H : FormedHeader _ derive enter info nexts)
include reads laws H

/-- The run enters the loop. -/
theorem enter_reads (described : info.describesInput enter = true) (binder : BinderHolds _ info enter b false)
    (uses : UsesLive _ enter b info.stated (info.counted.map (·.name))) (ends : EndpointsLive _ enter b info)
    (selects : ∀ v, out v → CoversUnder _ enter b v → InputSelects enter b v)
    (led : ∀ v, out v → CoversUnder _ enter b v → HeaderLed _ enter enter info v b)
    (placed : ∀ v, out v → CoversUnder _ enter b v → HeaderPlaced _ enter enter info v b)
    (cuts : ∀ v, out v → CoversUnder _ enter b v →
      ReferentVersions.HeaderCuts row alive enter enter info nexts b v)
    (tracked : ClauseSelections (headerValues _ derive enter info) (HeaderInvariants.clauseNames info)
      (info.stated.flatMap Stated.readUses) (TracksSelection row alive (headerValues _ derive enter info))) :
    ReadsHeld _ enter b (enter.valueReads info.endpoints) ∧
      VisitReads row alive derive enter enter (baseBatchState enter info) info nexts b out
        ((baseBatchState enter info).readsFor info.stated) := by
  obtain ⟨available, endpoints, held, sources⟩ := visit_entering laws reads.counts H (constants_stand b)
    (constants_kept b) (fun v hv cov => selecting_of (selects v hv cov) cov) uses ends binder
  refine ⟨endpoints, fun v hv cov => ?_, available, held, sources, cuts, tracked⟩
  exact summaryInputs_of
    { laws := laws, wf := H.wf, formed := H.formed, listed := H.stay, source := .inl rfl
      shares := ⟨H.wf, rfl, fun rv mem => ⟨rv.2, mem, rfl⟩, fun _ _ _ _ => rfl⟩
      roots := fun _ ev _ root type => ⟨ev, root, type⟩
      covers := cov, first := FromFirst.first info cov, describes := described, values := rfl }
    (selects v hv cov) (led v hv cov) (placed v hv cov)

/-- The run visits the header again. -/
theorem again_reads (mem : input ∈ nexts) (wf : input.WellFormed = true)
    (described : info.describesInput input = true) (unwritten : UnwrittenKept _ enter info prev b)
    (back : ∀ v, out v → CoversUnder _ input b v →
      ∃ u a0 v0, FromFirst enter info a0 v0 prev u ∧ KeepsInputs enter u v)
    (binder : BinderHolds _ info enter b true)
    (uses : UsesLive _ input b info.stated (info.counted.map (·.name))) (ends : EndpointsLive _ input b info)
    (live : ∀ c, info.counted = some c → RootLive _ input b c.next false)
    (selects : ∀ v, out v → CoversUnder _ input b v → InputSelects input b v)
    (led : ∀ v, out v → CoversUnder _ input b v → HeaderLed _ enter input info v b)
    (placed : ∀ v, out v → CoversUnder _ input b v → HeaderPlaced _ enter input info v b)
    (cuts : ∀ v, out v → CoversUnder _ input b v →
      ReferentVersions.HeaderCuts row alive enter input info nexts b v)
    (tracked : ClauseSelections (headerValues _ derive enter info) (HeaderInvariants.clauseNames info)
      (info.stated.flatMap Stated.readUses) (TracksSelection row alive (headerValues _ derive enter info))) :
    VisitReads row alive derive enter input (nextBatchState input info) info nexts b out
      ((nextBatchState input info).readsFor info.stated ++ (nextBatchState input info).valueReads info.endpoints) := by
  obtain ⟨available, held, sources⟩ := visit_again laws reads.counts H mem wf (constants_stand b) (constants_kept b)
    (fun v hv cov => selecting_of (selects v hv cov) cov) uses ends live binder
  have parts := headerParts_of laws H.formed
  refine ⟨fun v hv cov => ?_, available, held, sources, cuts, tracked⟩
  obtain ⟨u, a0, v0, first, keeps⟩ := back v hv cov
  exact summaryInputs_of
    { laws := laws, wf := H.wf, formed := H.formed, listed := H.stay, source := .inr mem
      shares := ⟨wf, parts.known _ mem, parts.roots _ mem, fun e he x hx => (parts.params e he x hx).2.2 _ mem⟩
      roots := by
        intro r ev ty root type
        obtain ⟨ver, ty1, ty2, h1, h2, h3, same⟩ :=
          (HeaderSummary.headerFormed_of H.formed).incoming _ mem r ev (StateProof.mem_of_lookup _ root)
        obtain rfl := Option.some.inj (type.symm.trans h2)
        exact ⟨ver, h1, by rw [h3, laws.same_ty _ _ same]⟩
      covers := cov, first := first.next (fun e he x hx => (parts.params e he x hx).1) keeps unwritten
      describes := described, values := rfl }
    (selects v hv cov) (led v hv cov) (placed v hv cov)

end Visit

/-! ## The first visit of a loop -/

/-- Each valuation of a loop's last visit is compared with the loop's first one. -/
def FirstSeen (loop : OpenLoop src) : Prop :=
  ∀ u, loop.last u → ∃ a0 v0, FromFirst loop.enter loop.info a0 v0 loop.at_ u

theorem FirstSeen.enter (q : SPt) (enter : SiteState src) (info : HeaderInfo) (b : ArrivalAt (siteStateSetting src))
    (out : SValuation → Prop) : FirstSeen ⟨q, enter, info, b, FromHeader enter enter info b out⟩ := by
  rintro u ⟨v, _, cov, keeps, _⟩
  exact ⟨b, v, (FromFirst.first info cov).under keeps⟩

theorem FirstSeen.next {loop : OpenLoop src} {input : SiteState src} {b : ArrivalAt (siteStateSetting src)}
    {out : SValuation → Prop} (rooted : ∀ e ∈ loop.enter.known, ∀ x ∈ e.2.parameter :: e.2.params,
      ∃ ver, (x, ver) ∈ loop.enter.roots)
    (unwritten : UnwrittenKept _ loop.enter loop.info loop.at_ b)
    (back : ∀ v, out v → CoversUnder _ input b v →
      ∃ u a0 v0, FromFirst loop.enter loop.info a0 v0 loop.at_ u ∧ KeepsInputs loop.enter u v) :
    FirstSeen { loop with at_ := b, last := FromHeader loop.enter input loop.info b out } := by
  rintro w ⟨v, hv, cov, keeps, _⟩
  obtain ⟨u, a0, v0, first, same⟩ := back v hv cov
  exact ⟨a0, v0, (first.next rooted same unwritten).under keeps⟩

/-- **Each valuation an edge back to a loop's header leaves comes of one of the last visit**, which the
first visit is compared with. -/
theorem LoopsKeep.first_back {ms : List SoloMember} {derive : SiteState src → Obligation → Bool} {D : SPt → Prop}
    {loop : OpenLoop src} {loops : List (OpenLoop src)} {p : SPt} {a b : ArrivalAt (siteStateSetting src)}
    {prior out : SValuation → Prop} {st : SiteState src} {acts : List (Act (siteStateSetting src))}
    (h : LoopsKeep prm src f ms derive D (loop :: loops) p a prior) (laws : StateLaws (siteStateSetting src))
    (F : PointsFormed (soloCode prm src f ms) derive D) (first : FirstSeen loop)
    (look : codeAt prm src f ms derive p = some st) (wf : WF st) (run : Performs st acts a b prior out) :
    ∀ w, out w → CoversUnder _ (siteActs st acts) b w →
      ∃ u a0 v0, FromFirst loop.enter loop.info a0 v0 loop.at_ u ∧ KeepsInputs loop.enter u w := by
  intro w hw cov
  obtain ⟨v, hv, keeps, covers⟩ := performs_back laws run wf w hw
  obtain ⟨here, H, L, _⟩ := h.stay loop List.mem_cons_self
  obtain ⟨u, hu, _, back⟩ := h.back loop List.mem_cons_self H st L.state look v hv (covers cov)
  obtain ⟨a0, v0, F0⟩ := first u hu
  have wfH := (L.wf laws F).wellFormed
  exact ⟨u, a0, v0, F0, Identities.keeps_down (L.start laws F).1.wellFormed wfH
    (L.enters laws F L.state (.inl rfl)).nodes (Identities.keeps_trans back
      (Identities.keeps_down wfH wf.wellFormed (L.carries laws F look here).nodes keeps))⟩

end Kernel.SiteEdges
