module

public import Whitefoot.DescribeProof.Expressions.ListedRuns
public import Whitefoot.DescribeProof.Expressions.OwnNames
public import Whitefoot.SafetyProof.SiteTyping

/-!
# The reference parameters in a site's own states [STATE-1, REF-1]

The states of a site's code know what the parameters refer to as the states of
the accepted program do. The walk that says so of an accepted program reads the
acts of the function's edges, its headers and its calls, and no fact; a member's
own header writes less. So it says it of the site's states at the points judged
(`site_good`) and of the states on the way along each of its edges (`edge_good`,
`after_good`). With the types of the roots it gives that an ordinary range
parameter's referent lists its elements there (`edge_runs`, `after_runs`).
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend DescribeProof DescribeProof.KnownReferents
open DescribeProof.RootTypes (EnteredCode)

variable {src : Source} {prm : RowParams} {bound : List (String × Owned)} {f : SourceFn} {ms : List SoloMember}
  {derive : SiteState src → Obligation → Bool} {D : SPt → Prop}

/-- What the source fixes of the references of the site's code. -/
abbrev siteFixes (src : Source) (prm : RowParams) (f : SourceFn) : KnownReferents.Fixes := sourceFixes (siteSourceParams src prm) f

/-- The site's states at the points judged know the referents the source fixes, and the
lists of acts of the site's code keep what they know. -/
theorem site_good (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) derive D) :
    (siteFixes src prm f).Sound ∧
      (∀ p st, siteTable (soloCode prm src f ms) derive D p = some st → p.fn = f.name →
        WF st ∧ KnownReferents.Good (siteFixes src prm f) st) ∧
      ∃ T N A, EnteredCode T N A f.name (soloCode prm src f ms) ∧
        (∀ t ∈ T, KnownReferents.IntoWalks (siteFixes src prm f) f.name t.2) ∧
        ∀ n ∈ N, ∀ x ∈ n.2, x.1.fn = f.name ∧ KnownReferents.Walks (siteFixes src prm f) x.2 := by
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have formed : sig.formed = true := starts sig entry
  have W := fn_walks reads hf (KnownReferents.known_param reads hf entry formed) (statement_walks reads hf entry formed)
  have S := fixes_sound reads hf entry formed
  obtain ⟨settled, all, table, nexts, begins⟩ := settled_walks W entry (stepBound f)
  obtain ⟨sameTable, sameNexts, sameStarts⟩ := siteSym_source prm src f
  have E := DescribeProof.RootTypes.solo_entered (prm := prm) (src := src) (f := f) ms
    (sameTable.symm.trans table) (sameNexts.symm.trans nexts) (sameStarts.symm.trans begins)
  obtain ⟨inTable, inNexts, _⟩ := table_walks W entry all
  exact ⟨S, table_good laws S (site_table laws (solo_named prm src f ms) F entry E) inTable, _, _, _, E, inTable, inNexts⟩

/-- An edge of the site's code starts at a point of the function and keeps what the states know. -/
theorem edge_walks {T : List (SPt × Into (siteStateSetting src) SPt)}
    {N : List (SPt × List (SPt × List (Act (siteStateSetting src))))}
    {A : List (SPt × List (Act (siteStateSetting src)) × CallInfo (siteStateSetting src))}
    (E : EnteredCode T N A f.name (soloCode prm src f ms)) (listed : SoloTable.Listed (soloCode prm src f ms))
    {G : KnownReferents.Fixes} (inTable : ∀ t ∈ T, KnownReferents.IntoWalks G f.name t.2)
    (inNexts : ∀ n ∈ N, ∀ x ∈ n.2, x.1.fn = f.name ∧ KnownReferents.Walks G x.2) {p q : SPt}
    {acts : List (Act (siteStateSetting src))} (inside : q ∈ (soloCode prm src f ms).order)
    (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) q) : p.fn = f.name ∧ KnownReferents.Walks G acts := by
  rcases List.mem_append.1 edge with edge | edge
  · have kind := E.into (listed.known q inside)
    generalize SymCode.into (soloCode prm src f ms) q = i at edge kind
    cases kind with
    | same in_ =>
      have I := inTable _ in_
      cases i with
      | entry sig => cases edge
      | join j fork inputs => exact I (p, acts) edge
      | continuation d before info after =>
        cases List.mem_singleton.1 edge
        exact ⟨I.1, I.2.1⟩
      | step d as =>
        cases List.mem_singleton.1 edge
        exact I
      | header d as h =>
        cases List.mem_singleton.1 edge
        exact I.1
      | invariant d as inv site =>
        cases List.mem_singleton.1 edge
        exact I
    | header in_ _ =>
      cases List.mem_singleton.1 edge
      exact (inTable _ in_).1
    | redirect here first =>
      cases List.mem_singleton.1 edge
      exact ⟨rfl, .nil⟩
  · have edge : (p, acts) ∈ ((soloCode prm src f ms).nexts.lookup q).getD [] := edge
    cases found : (soloCode prm src f ms).nexts.lookup q with
    | none =>
      rw [found] at edge
      cases edge
    | some xs =>
      rw [found] at edge
      exact inNexts _ (E.nexts _ (DescribeProof.Formed.mem_of_lookup q xs _ found)) (p, acts) edge

/-- A state that knows what the source fixes of the parameters has formals of referents alone. -/
theorem referents_of (reads : SiteReads src prm bound) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true) {st : SiteState src}
    (good : KnownReferents.Good (siteFixes src prm f) st) : Referents st := by
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have names := KnownReferents.known_param reads hf entry (starts sig entry)
  intro e mem
  rw [good.known] at mem
  exact ⟨_, (names e mem).2⟩

/-- **What the states along an edge of the site know of the parameters.** -/
theorem edge_good (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) derive D) {p q : SPt} {acts : List (Act (siteStateSetting src))}
    (inside : q ∈ (soloCode prm src f ms).order)
    (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) q)
    (judged : D p) {st : SiteState src} (look : (siteStatesOf (soloCode prm src f ms) derive).lookup p = some st)
    (formed : st.actsFormed acts = true) {pre post : List (Act (siteStateSetting src))} (split_ : acts = pre ++ post) :
    WF (st.applyAll pre) ∧ KnownReferents.Good (siteFixes src prm f) (st.applyAll pre) := by
  obtain ⟨S, states, _, _, _, E, inTable, inNexts⟩ := site_good reads laws hf starts F
  obtain ⟨fn, walks⟩ := edge_walks E F.listed inTable inNexts inside edge
  obtain ⟨wf, good⟩ := states p st (siteTable_some.2 ⟨judged, look⟩) fn
  exact walks.good laws S wf good formed pre post split_

/-- The same of the acts that take a call's result, from the state the site's call leaves. -/
theorem after_good (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) derive D) {p q : SPt} {before after : List (Act (siteStateSetting src))}
    {info : CallInfo (siteStateSetting src)} (inside : q ∈ (soloCode prm src f ms).order)
    (into : SymCode.into (soloCode prm src f ms) q = Into.continuation p before info after)
    (judged : D q) {st : SiteState src} (look : (siteStatesOf (soloCode prm src f ms) derive).lookup p = some st)
    {pre post : List (Act (siteStateSetting src))} (split_ : after = pre ++ post) :
    WF ((callContinuation _ (siteActs st before) info).applyAll pre) ∧
      KnownReferents.Good (siteFixes src prm f) ((callContinuation _ (siteActs st before) info).applyAll pre) := by
  obtain ⟨S, states, _, _, _, E, inTable, _⟩ := site_good reads laws hf starts F
  have formed := F.each q inside judged
  have shaped := ((solo_named prm src f ms).into q).1
  have kind := E.into (F.listed.known q inside)
  rw [into] at formed shaped kind
  cases kind with
  | same in_ =>
    have I := inTable _ in_
    obtain ⟨wf, good⟩ := states p st (siteTable_some.2 ⟨formed.1, look⟩) I.1
    obtain ⟨edge, asked, rest⟩ := formed.2 st look
    obtain ⟨ok, apart⟩ := edge_apart laws edge (fun act mem => shaped act (List.mem_append_left _ mem)) wf
    have g := I.2.1.done laws S wf good ok
    have g := good_apart apart g.1 g.2
    have g := good_call laws S g.1 g.2 asked
    obtain ⟨last, _⟩ := edge_apart laws rest (fun act mem => shaped act (List.mem_append_right _ mem)) g.1
    exact I.2.2.good laws S g.1 g.2 last pre post split_

/-- **An ordinary range parameter's referent lists its elements along an edge of the site.** -/
theorem edge_runs (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) derive D) {p q : SPt} {acts : List (Act (siteStateSetting src))}
    (inside : q ∈ (soloCode prm src f ms).order)
    (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) q)
    (judged : D p) {st : SiteState src} (look : (siteStatesOf (soloCode prm src f ms) derive).lookup p = some st)
    (formed : st.actsFormed acts = true) {pre post : List (Act (siteStateSetting src))} (split_ : acts = pre ++ post) :
    FormsProof.RunsListed (siteStateSetting src) (st.applyAll pre) := by
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  obtain ⟨wf, good⟩ := edge_good reads laws hf starts F inside edge judged look formed split_
  exact runs_listed_of reads hf entry (starts sig entry) wf good
    (edge_typed reads laws hf starts F inside edge judged look formed split_).2.2

theorem after_runs (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) derive D) {p q : SPt} {before after : List (Act (siteStateSetting src))}
    {info : CallInfo (siteStateSetting src)} (inside : q ∈ (soloCode prm src f ms).order)
    (into : SymCode.into (soloCode prm src f ms) q = Into.continuation p before info after)
    (judged : D q) {st : SiteState src} (look : (siteStatesOf (soloCode prm src f ms) derive).lookup p = some st)
    {pre post : List (Act (siteStateSetting src))} (split_ : after = pre ++ post) :
    FormsProof.RunsListed (siteStateSetting src) ((callContinuation _ (siteActs st before) info).applyAll pre) := by
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  obtain ⟨wf, good⟩ := after_good reads laws hf starts F inside into judged look split_
  exact runs_listed_of reads hf entry (starts sig entry) wf good
    (after_typed reads laws hf starts F inside into judged look split_).2.2

#print axioms site_good
#print axioms edge_runs
#print axioms after_runs

end Kernel.SiteEdges
