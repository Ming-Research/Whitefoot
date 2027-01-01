module

public import Whitefoot.DescribeProof.Headers.Along
public import Whitefoot.DescribeProof.Headers.Stretch
public import Whitefoot.SafetyProof.MemberStays
public import Whitefoot.SafetyProof.SiteReferents

/-!
# What holds of a member's run since each loop's last visit [STATE-5, PAR-1]

A further iteration compares the values chosen at its edge with those chosen at the
last visit of the header. Each valuation the run admits now comes of one it admitted
there, with the values of the state at the header (`LoopsKeep.back`), and a version
the header lists has parts where the version on entering the loop has them
(`LoopsKeep.present`). The latter is asked at the last visit of each inner loop too
(`LoopsKeep.nested`), since a further iteration of that loop goes on from there.

`LoopsKeep` says so of every loop a run is in, for each kind of edge a run takes:
the acts of a step, a join, an invariant, a call that returned, a header entered or
visited again, the end of a loop, and the steps of other strands.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend StateProof.HeaderPlaces DescribeProof.Formed SiteSteps
open DescribeProof.Headers
open DescribeProof.AtomicPoints (Flat)

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember}
  {derive : SiteState src → Obligation → Bool} {D : SPt → Prop}

/-! ## The site's steps, back and forth -/

section Performed

variable {st : SiteState src} {acts : List (Act (siteStateSetting src))} {a b : ArrivalAt (siteStateSetting src)}
  {prior out : SValuation → Prop}

/-- Each valuation the steps leave comes of one they were reached with, which covers the
arrival before them where the last one covers that after them. -/
theorem performs_back (laws : StateLaws (siteStateSetting src)) (run : Performs st acts a b prior out) :
    WF st → ∀ w, out w → ∃ v, prior v ∧ KeepsInputs st v w ∧
      (CoversUnder _ (siteActs st acts) b w → CoversUnder _ st a v) := by
  induction run with
  | nil => exact fun _ w hw => ⟨w, hw, fun _ _ => rfl, fun h => h⟩
  | cons s act acts a b c prior out formed _ _ _ _ ih =>
    intro wf w hw
    have one := perform_addsWF laws wf (taken s act) formed
    obtain ⟨two, next⟩ := siteAct_more laws wf formed
    obtain ⟨u, from_, keep, _⟩ := ih next w hw
    obtain ⟨v, hv, covers, first⟩ := FormsProof.fromAct_keeps from_
    exact ⟨v, hv, Identities.keeps_trans first (Identities.keeps_down wf.wellFormed next.wellFormed
      (one.1.trans two).nodes keep), fun _ => covers⟩
  | known s act acts a b c prior x h out formed _ _ _ _ _ ih =>
    intro wf w hw
    have one := perform_addsWF laws wf (taken s act) formed
    obtain ⟨two, next⟩ := siteAct_more laws wf formed
    obtain ⟨u, from_, keep, _⟩ := ih next w hw
    obtain ⟨v, hv, covers, first⟩ := FormsProof.fromAct_keeps from_.1
    exact ⟨v, hv, Identities.keeps_trans first (Identities.keeps_down wf.wellFormed next.wellFormed
      (one.1.trans two).nodes keep), fun _ => covers⟩

/-- The steps add no reference parameter to what a state knows. -/
theorem performs_know (laws : StateLaws (siteStateSetting src)) (run : Performs st acts a b prior out) :
    WF st → ∀ x ∈ (siteActs st acts).known, x ∈ st.known := by
  have step : ∀ (s : SiteState src) (act : Act (siteStateSetting src)), WF s → (taken s act).formedIn s = true →
      ∀ x ∈ (siteAct s act).known, x ∈ s.known := by
    intro s act wf formed x mem
    obtain ⟨_, eq⟩ := (siteAct_adds s act).shape
    rw [eq] at mem
    exact FormsProof.perform_known laws wf formed x mem
  induction run with
  | nil => exact fun _ _ mem => mem
  | cons s act acts a b c prior out formed _ _ _ _ ih =>
    exact fun wf x mem => step s act wf formed x (ih (siteAct_more laws wf formed).2 x mem)
  | known s act acts a b c prior x h out formed _ _ _ _ _ ih =>
    exact fun wf x mem => step s act wf formed x (ih (siteAct_more laws wf formed).2 x mem)

/-- An operation whose domain is withheld writes no effect either. -/
theorem taken_effect {s : SiteState src} {act : Act (siteStateSetting src)} (h : writesEffect act = false) :
    writesEffect (taken s act) = false := by
  cases act with
  | row name r args ty =>
    unfold taken
    dsimp only
    repeat' split
    all_goals rfl
  | _ => exact h

/-- **The site's steps keep presence at a listed version.** -/
theorem performs_good (laws : StateLaws (siteStateSetting src)) {r old : String} {pj : Option String}
    {cs : List ChangedPlace} {plain : Prop} (parts : PartsOnly cs) (run : Performs st acts a b prior out) :
    WF st → st.has old = true → (∀ act ∈ acts, writesEffect act = false) →
      DescribeProof.Headers.Good r pj cs old plain st a prior →
      DescribeProof.Headers.Good r pj cs old plain (siteActs st acts) b out := by
  have step : ∀ (s : SiteState src) (act : Act (siteStateSetting src)) (a b : ArrivalAt (siteStateSetting src))
      (prior next : SValuation → Prop), WF s → (taken s act).formedIn s = true → s.has old = true →
      writesEffect act = false → DescribeProof.Headers.Good r pj cs old plain s a prior →
      (∀ w, next w → FromAct s (taken s act) a b prior w) →
      (siteAct s act).has old = true ∧ DescribeProof.Headers.Good r pj cs old plain (siteAct s act) b next := by
    intro s act a b prior next wf formed hold shut good from_
    have one := perform_addsWF laws wf (taken s act) formed
    obtain ⟨two, after⟩ := siteAct_more laws wf formed
    obtain ⟨_, eq⟩ := (siteAct_adds s act).shape
    have held := one.1.kept.has hold
    have acted : DescribeProof.Headers.Good r pj cs old plain (s.perform (taken s act)) b next := fun w h =>
      act_good laws wf formed hold (taken_effect shut) parts good w (from_ w h)
    refine ⟨two.kept.has held, grown_good one.2 after held two.nodes (fun o h => ?_)
      (fun w h ht hp => ⟨w, h, ht, hp, fun _ _ => rfl⟩) acted⟩
    rw [eq] at h
    exact h
  induction run with
  | nil => exact fun _ _ _ good => good
  | cons s act acts a b c prior out formed _ _ _ _ ih =>
    intro wf hold values good
    obtain ⟨held, next⟩ := step s act a b prior _ wf formed hold (values act List.mem_cons_self) good fun _ h => h
    exact ih (siteAct_more laws wf formed).2 held (fun x mem => values x (List.mem_cons_of_mem _ mem)) next
  | known s act acts a b c prior x h out formed _ _ _ _ _ ih =>
    intro wf hold values good
    obtain ⟨held, next⟩ := step s act a b prior (FromKnown s (taken s act) a b prior x h) wf formed hold
      (values act List.mem_cons_self) good fun _ from_ => from_.1
    exact ih (siteAct_more laws wf formed).2 held (fun x mem => values x (List.mem_cons_of_mem _ mem)) next

/-- The arrival after an edge a covered arrival takes is covered too, and the steps are those of
one valuation. -/
theorem edge_ran (laws : StateLaws (siteStateSetting src)) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {v : SValuation} (point : SitePoint row alive st a prior v)
    (edge : SiteSteps.SiteEdge row id st acts a b prior out) :
    ∃ w, out w ∧ KeepsInputs st v w ∧ WF (siteActs st acts) ∧ CoversUnder _ (siteActs st acts) b w ∧
      SiteSteps.Steps st acts a b v w := by
  obtain ⟨w, holds, keeps, wf, _, covers, _, steps⟩ := performs_covered laws edge.run point.measured.wf.wellFormed
    point.typed point.measured.input point.measured.covered point.measured.stores
  exact ⟨w, holds, keeps, wellFormed_iff.1 wf, covers, steps⟩

end Performed

/-! ## The acts of the member's code -/

/-- No act of an edge of the code writes a call's effect. -/
theorem member_effects {bound : List (String × Owned)} (reads : SiteReads src prm bound) (hf : f ∈ src.fns)
    (flat : Flat f.body) {p r : SPt} {acts : List (Act (siteStateSetting src))}
    (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) r) : ∀ act ∈ acts, writesEffect act = false := by
  obtain ⟨settled, table, nexts⟩ := site_built prm src f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have entry : (siteStateParams src prm).entry f = some sig := entry
  rcases List.mem_append.1 edge with edge | edge
  · have opens : OpensAt f p.pos acts := by
      refine (solo_opens (ms := ms) flat entry table (r := r) rfl).1 (p, acts) ?_
      generalize (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt) = i at edge ⊢
      cases i <;> exact edge
    exact fun act mem => (opens act mem).1
  · obtain ⟨ins, mem, taken⟩ := solo_next edge
    rw [nexts] at mem
    exact fun act there => ((nexts_open flat entry mem taken).2 act there).1

/-- And none of those after a call does. -/
theorem after_effects {bound : List (String × Owned)} (reads : SiteReads src prm bound) (hf : f ∈ src.fns)
    (flat : Flat f.body) {p r : SPt} {before after : List (Act (siteStateSetting src))}
    {info : CallInfo (siteStateSetting src)}
    (into : (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt) =
      .continuation p before info after) : ∀ act ∈ after, writesEffect act = false := by
  obtain ⟨settled, table, nexts⟩ := site_built prm src f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have entry : (siteStateParams src prm).entry f = some sig := entry
  exact fun act mem => ((solo_opens flat entry table into).2 p before info after rfl act mem).1

/-! ## A loop of the code -/

/-- The state the code has at a point. -/
abbrev codeAt (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (p : SPt) : Option (SiteState src) :=
  SiteSteps.siteAt (soloCode prm src f ms) derive p

namespace LoopAt

variable {loop : OpenLoop src} {H : SiteState src}

/-- The state at the header is the one the header makes of the state entering the loop. -/
theorem start (at_ : LoopAt prm src f ms derive D loop H) (laws : StateLaws (siteStateSetting src))
    (F : PointsFormed (soloCode prm src f ms) derive D) : WF loop.enter ∧
      H = (Kernel.header _ derive loop.enter loop.info).readMeasures ∧
        ∃ nexts, loop.info.formedIn loop.enter nexts = true := by
  obtain ⟨e, eacts, est, headed, entering, eq⟩ := at_.headed
  obtain ⟨wf, same, formed⟩ := header_at laws F headed (at_.judged _ (.inl rfl)) entering at_.state
  rw [eq]
  exact ⟨wellFormed_iff.1 wf, same, formed⟩

theorem wf (at_ : LoopAt prm src f ms derive D loop H) (laws : StateLaws (siteStateSetting src))
    (F : PointsFormed (soloCode prm src f ms) derive D) : WF H :=
  siteTable_wf laws (solo_named prm src f ms) F (siteTable_some.2 ⟨at_.judged _ (.inl rfl), at_.state⟩)

/-- A state of the body has what the state at the header has. -/
theorem carries (at_ : LoopAt prm src f ms derive D loop H) (laws : StateLaws (siteStateSetting src))
    (F : PointsFormed (soloCode prm src f ms) derive D) {x : SPt} {st : SiteState src}
    (look : codeAt prm src f ms derive x = some st) (here : x = loop.point ∨ BodyOf prm src f loop.point x) :
    Carries H st := by
  obtain ⟨e, eacts, est, headed, _, _⟩ := at_.headed
  refine body_from laws F headed at_.clear at_.judged (fun S at_' => ?_) x st look here
  obtain rfl := Option.some.inj (at_.state.symm.trans at_')
  exact .refl (at_.wf laws F)

/-- And what the state entering the loop has. -/
theorem enters (at_ : LoopAt prm src f ms derive D loop H) (laws : StateLaws (siteStateSetting src))
    (F : PointsFormed (soloCode prm src f ms) derive D) {x : SPt} {st : SiteState src}
    (look : codeAt prm src f ms derive x = some st) (here : x = loop.point ∨ BodyOf prm src f loop.point x) :
    Carries loop.enter st := by
  obtain ⟨e, eacts, est, headed, entering, eq⟩ := at_.headed
  rw [eq]
  exact body_carries laws F headed at_.clear at_.judged entering x st look here

/-- The state entering an inner loop has what every state of the outer one has. -/
theorem inner (at_ : LoopAt prm src f ms derive D loop H) (laws : StateLaws (siteStateSetting src))
    (F : PointsFormed (soloCode prm src f ms) derive D) {outer : OpenLoop src} {O : SiteState src}
    (out : LoopAt prm src f ms derive D outer O) (within : BodyOf prm src f outer.point loop.point) {B : SiteState src}
    (each : ∀ x st, codeAt prm src f ms derive x = some st →
      x = outer.point ∨ BodyOf prm src f outer.point x → Carries B st) : Carries B loop.enter := by
  obtain ⟨e, eacts, est, headed, entering, eq⟩ := at_.headed
  obtain ⟨_, _, _, headedO, _, _⟩ := out.headed
  have from_ := member_body_edge headedO out.clear (r := loop.point) (p := e) (acts := eacts)
    (List.mem_append_left _ (by rw [headed]; exact List.mem_singleton.2 rfl)) within
  have formed := F.each loop.point at_.inside (at_.judged _ (.inl rfl))
  rw [headed] at formed
  have ok := (formed.2 est entering).1
  have base := each e est entering from_
  rw [eq]
  exact base.adds (siteActs_more laws ok base.wf) (edge_wf laws ok base.wf)

/-- The header is a loop statement of the function. -/
theorem fn (at_ : LoopAt prm src f ms derive D loop H) : loop.point.fn = f.name := by
  obtain ⟨_, _, _, headed, _, _⟩ := at_.headed
  obtain ⟨pos, _, _, _, eq, _⟩ := solo_header headed
  rw [eq]

end LoopAt

/-! ## What the run knows since the last visits -/

/-- At an arrival at `x`, a version the header lists has parts where the one on entering
the loop has them. -/
def PresentAt (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (loop : OpenLoop src) (x : SPt) (a : ArrivalAt (siteStateSetting src))
    (prior : SValuation → Prop) : Prop :=
  ∀ r pj cs old plain, PartsOnly cs → loop.enter.rootVer r = some old → Visible loop.enter loop.at_ r plain →
    ∀ st, codeAt prm src f ms derive x = some st → DescribeProof.Headers.Good r pj cs old plain st a prior

/-- What a run knows, at an arrival at `p`, of the loops it is in, the innermost first. -/
structure LoopsKeep (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (loops : List (OpenLoop src)) (p : SPt)
    (a : ArrivalAt (siteStateSetting src)) (prior : SValuation → Prop) : Prop where
  stay : LoopsStay prm src f ms derive D loops p a
  ordered : loops.Pairwise fun inner outer => BodyOf prm src f outer.point inner.point
  back : ∀ loop ∈ loops, ∀ H st, codeAt prm src f ms derive loop.point = some H →
    codeAt prm src f ms derive p = some st → ∀ w, prior w → CoversUnder _ st a w →
      ∃ u, loop.last u ∧ CoversUnder _ H loop.at_ u ∧ KeepsInputs H u w
  present : ∀ loop ∈ loops, PresentAt prm src f ms derive loop p a prior
  nested : loops.Pairwise fun inner outer => PresentAt prm src f ms derive outer inner.point inner.at_ inner.last

namespace LoopsKeep

variable {loops : List (OpenLoop src)} {p r : SPt} {a b : ArrivalAt (siteStateSetting src)}
  {prior out : SValuation → Prop}

/-- A run that begins is in no loop. -/
theorem begin_ : LoopsKeep prm src f ms derive D [] p a prior :=
  ⟨fun _ mem => (List.not_mem_nil mem).elim, .nil, fun _ mem => (List.not_mem_nil mem).elim,
    fun _ mem => (List.not_mem_nil mem).elim, .nil⟩

/-- The run leaves the innermost loop. -/
theorem leave {loop : OpenLoop src} (h : LoopsKeep prm src f ms derive D (loop :: loops) p a prior) :
    LoopsKeep prm src f ms derive D loops p a prior :=
  ⟨h.stay.leave, (List.pairwise_cons.1 h.ordered).2, fun old mem => h.back old (List.mem_cons_of_mem _ mem),
    fun old mem => h.present old (List.mem_cons_of_mem _ mem), (List.pairwise_cons.1 h.nested).2⟩

/-- The state at the point has what the state at each header has. -/
theorem holds (h : LoopsKeep prm src f ms derive D loops p a prior) (laws : StateLaws (siteStateSetting src))
    (F : PointsFormed (soloCode prm src f ms) derive D) {st : SiteState src}
    (look : codeAt prm src f ms derive p = some st) : ∀ loop ∈ loops, ∀ H,
      codeAt prm src f ms derive loop.point = some H → ∀ n ∈ H.nodes, n ∈ st.nodes := by
  intro loop mem H at_
  obtain ⟨here, H', L, _⟩ := h.stay loop mem
  obtain rfl := Option.some.inj (at_.symm.trans L.state)
  exact (L.carries laws F look here).nodes

/-- An edge carries it on, where each valuation after it comes of one before it with the values
of a state that has those at the headers. -/
theorem cross (h : LoopsKeep prm src f ms derive D loops p a prior) (laws : StateLaws (siteStateSetting src))
    (F : PointsFormed (soloCode prm src f ms) derive D) (stay : LoopsStay prm src f ms derive D loops r b)
    {M : SiteState src} (wfM : WF M) (sub : ∀ loop ∈ loops, ∀ H,
      codeAt prm src f ms derive loop.point = some H → ∀ n ∈ H.nodes, n ∈ M.nodes)
    {st : SiteState src} (look : codeAt prm src f ms derive p = some st)
    (back : ∀ T, codeAt prm src f ms derive r = some T → ∀ w, out w → CoversUnder _ T b w →
      ∃ v, prior v ∧ CoversUnder _ st a v ∧ KeepsInputs M v w)
    (present : ∀ loop ∈ loops, PresentAt prm src f ms derive loop r b out) :
    LoopsKeep prm src f ms derive D loops r b out := by
  refine ⟨stay, h.ordered, fun loop mem H T atH atT w hw cov => ?_, present, h.nested⟩
  obtain ⟨v, hv, cov, keeps⟩ := back T atT w hw cov
  obtain ⟨u, hu, covU, first⟩ := h.back loop mem H st atH look v hv cov
  obtain ⟨_, H', L, _⟩ := h.stay loop mem
  obtain rfl := Option.some.inj (atH.symm.trans L.state)
  exact ⟨u, hu, covU, Identities.keeps_trans first
    (Identities.keeps_down (L.wf laws F).wellFormed wfM.wellFormed (sub loop mem H atH) keeps)⟩

section Acts

variable {row : List RowEntry} {alive : String → Prop} {id : ActId} {st : SiteState src}
  {acts : List (Act (siteStateSetting src))} {v : SValuation}

/-- The acts of an edge keep presence in the state they leave, before any transfer there. -/
theorem acted (h : LoopsKeep prm src f ms derive D loops p a prior) (laws : StateLaws (siteStateSetting src))
    (F : PointsFormed (soloCode prm src f ms) derive D)
    (look : codeAt prm src f ms derive p = some st) (wf : WF st)
    (run : Performs st acts a b prior out)
    (values : ∀ act ∈ acts, writesEffect act = false) {loop : OpenLoop src} (mem : loop ∈ loops) {x old : String}
    {pj : Option String} {cs : List ChangedPlace} {plain : Prop} (parts : PartsOnly cs)
    (root : loop.enter.rootVer x = some old) (visible : Visible loop.enter loop.at_ x plain) :
    (siteActs st acts).has old = true ∧ DescribeProof.Headers.Good x pj cs old plain (siteActs st acts) b out := by
  obtain ⟨here, H, L, _⟩ := h.stay loop mem
  have start := (L.start laws F).1
  have hold : st.has old = true :=
    (nodes_kept wf (L.enters laws F look here).nodes).has (DescribeProof.RootKeys.version_has start root)
  have sub := performs_nodes laws run wf.wellFormed
  have good := performs_good laws parts run wf hold values
    (h.present loop mem x pj cs old plain parts root visible st look)
  refine ⟨?_, good⟩
  obtain ⟨n, inside, name⟩ := node_of_has hold
  rw [← name]
  exact has_of_mem (sub n inside)

end Acts

section Edges

variable {bound : List (String × Owned)} {row : List RowEntry} {alive : String → Prop} {id : ActId}
  {st : SiteState src} {acts : List (Act (siteStateSetting src))} {v : SValuation}

/-- What the loops keep is so of the same state with the measures its relations read. -/
private theorem measured_at (laws : StateLaws (siteStateSetting src)) {U : SiteState src} (wf : WF U)
    (made : ∀ T, codeAt prm src f ms derive r = some T → T = U.readMeasures)
    {loop : OpenLoop src} (good : ∀ x pj cs old plain, PartsOnly cs → loop.enter.rootVer x = some old →
      Visible loop.enter loop.at_ x plain → U.has old = true ∧ DescribeProof.Headers.Good x pj cs old plain U b out) :
    PresentAt prm src f ms derive loop r b out := by
  intro x pj cs old plain parts root visible T look
  obtain ⟨has, good⟩ := good x pj cs old plain parts root visible
  rw [made T look]
  exact measured_good laws wf.wellFormed has good

variable (reads : SiteReads src prm bound) (rules : SiteRules src) (hf : f ∈ src.fns) (flat : Flat f.body)
  (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true) (runs : Runs ms)
  (F : PointsFormed (soloCode prm src f ms) derive D)

include reads rules hf flat starts runs F

/-- A step of the code. -/
theorem step (h : LoopsKeep prm src f ms derive D loops p a prior)
    (into : SymCode.into (soloCode prm src f ms) r = .step p acts) (look : codeAt prm src f ms derive p = some st)
    (point : SitePoint row alive st a prior v) (edge : SiteSteps.SiteEdge row id st acts a b prior out)
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) : LoopsKeep prm src f ms derive D loops r b out := by
  have laws := rules.laws
  have wf := point.measured.wf
  obtain ⟨_, _, _, wf', _, steps⟩ := edge_ran laws point edge
  have listed : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) r :=
    List.mem_append_left _ (by rw [into]; exact List.mem_singleton.2 rfl)
  have made : ∀ T, codeAt prm src f ms derive r = some T → T = (siteActs st acts).readMeasures := fun T at_ =>
    made_at F.listed.once at_ into (raw := siteActs st acts) (by
      change (codeAt prm src f ms derive p).map (fun st => siteActs st acts) = _
      rw [look]
      rfl)
  refine h.cross laws F ((LoopsStay.acts reads laws hf flat starts runs F h.stay steps listed).to_point
    fun loop mem => .inr (within loop mem)) wf (h.holds laws F look) look (fun T at_ w hw cov => ?_)
    fun loop mem => measured_at laws wf' made fun _ pj _ _ _ parts root visible =>
      h.acted laws F look wf edge.run (member_effects reads hf flat listed) mem (pj := pj) parts root visible
  rw [made T at_] at cov
  obtain ⟨u, hu, keeps, covers⟩ := performs_back laws edge.run wf w hw
  exact ⟨u, hu, covers (FormsProof.covers_down laws wf'.wellFormed cov), keeps⟩

/-- An invariant statement. -/
theorem invariant (h : LoopsKeep prm src f ms derive D loops p a prior) {inv : LocalInvariant} {site : String}
    (into : SymCode.into (soloCode prm src f ms) r = .invariant p acts inv site)
    (look : codeAt prm src f ms derive p = some st) (point : SitePoint row alive st a prior v)
    (edge : SiteSteps.SiteEdge row id st acts a b prior out)
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
    LoopsKeep prm src f ms derive D loops r b (FromInput (siteActs st acts) b out) := by
  have laws := rules.laws
  have wf := point.measured.wf
  obtain ⟨_, _, _, wf', _, steps⟩ := edge_ran laws point edge
  have listed : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) r :=
    List.mem_append_left _ (by rw [into]; exact List.mem_singleton.2 rfl)
  have quiet := DescribeProof.RootTypes.invariant_quiet laws derive wf' inv site
  have made : ∀ T, codeAt prm src f ms derive r = some T →
      T = (State.localInvariant derive (siteActs st acts) inv site).readMeasures := fun T at_ =>
    made_at F.listed.once at_ into (raw := State.localInvariant derive (siteActs st acts) inv site) (by
      change ((codeAt prm src f ms derive p).map (fun st => siteActs st acts)).map _ = _
      rw [look]
      rfl)
  refine h.cross laws F ((LoopsStay.acts reads laws hf flat starts runs F h.stay steps listed).to_point
    fun loop mem => .inr (within loop mem)) wf (h.holds laws F look) look (fun _ _ w hw _ => ?_)
    fun loop mem => measured_at laws quiet.2 made fun x pj _ _ _ parts root visible => ?_
  · obtain ⟨y, hy, cov, last⟩ := hw
    obtain ⟨u, hu, keeps, covers⟩ := performs_back laws edge.run wf y hy
    exact ⟨u, hu, covers cov, Identities.keeps_trans keeps (Identities.keeps_down wf.wellFormed wf'.wellFormed
      (performs_nodes laws edge.run wf.wellFormed) last)⟩
  · obtain ⟨has, good⟩ := h.acted laws F look wf edge.run (member_effects reads hf flat listed) mem
      (pj := pj) parts root visible
    refine ⟨quiet.1.adds.kept.has has, grown_good wf' quiet.2 has quiet.1.adds.nodes
      (fun _ at_ => (quiet.1.rootVer x).symm.trans at_) ?_ good⟩
    rintro _ ⟨y, hy, cov, keeps⟩ _ _
    exact ⟨y, hy, cov.1, cov.2.1, keeps⟩

/-- A join, by the input the run took. -/
theorem join (h : LoopsKeep prm src f ms derive D loops p a prior) {j : String} {fork : SPt} {fs : SiteState src}
    {inputs : List (SPt × List (Act (siteStateSetting src)))} {sts : List (SiteState src)} {i : Nat}
    (inside : r ∈ (soloCode prm src f ms).order) (into : SymCode.into (soloCode prm src f ms) r = .join j fork inputs)
    (atFork : codeAt prm src f ms derive fork = some fs)
    (states : edgeStates (soloCode prm src f ms) derive inputs = some sts) (formed : joinFormed j fs sts = true)
    (wfs : ∀ s ∈ sts, s.WellFormed = true) (rooted : ∀ s ∈ sts, s.knownRooted = true)
    (selected : inputs[i]? = some (p, acts)) (look : codeAt prm src f ms derive p = some st)
    (free : (siteActs st acts).namesJoin j = false) (point : SitePoint row alive st a prior v)
    (edge : SiteSteps.SiteEdge row id st acts a b prior out)
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
    LoopsKeep prm src f ms derive D loops r (joinArrival b j i)
      (fun w => ∃ v, out v ∧ CoversUnder _ (siteActs st acts) b v ∧ w = v.atJoin (siteActs st acts) b j i) := by
  have laws := rules.laws
  have wf := point.measured.wf
  obtain ⟨_, _, _, wf', _, steps⟩ := edge_ran laws point edge
  obtain ⟨_, next, _, _⟩ := point.acts rules edge
  have arm := List.mem_of_getElem? selected
  have listed : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) r := List.mem_append_left _ (by rw [into]; exact arm)
  obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts states i _ selected
  change (codeAt prm src f ms derive p).map (fun st => siteActs st acts) = some t at eq
  rw [look, Option.map_some,
    Option.some.injEq] at eq
  subst t
  have made : ∀ T, codeAt prm src f ms derive r = some T → T = (Kernel.join _ j fs sts).readMeasures := fun T at_ =>
    made_at F.listed.once at_ into (raw := Kernel.join _ j fs sts) (by
      change ((codeAt prm src f ms derive fork).bind fun g =>
        (edgeStates (soloCode prm src f ms) derive inputs).bind fun xs => some (Kernel.join _ j g xs)) = _
      rw [atFork, states]
      rfl)
  have stay := LoopsStay.join laws F (LoopsStay.acts reads laws hf flat starts runs F h.stay steps listed) inside into
    arm look free i fun loop mem => .inr (within loop mem)
  refine h.cross laws F stay wf (h.holds laws F look) look (fun _ _ w hw _ => ?_) fun loop mem => ?_
  · obtain ⟨y, hy, cov, rfl⟩ := hw
    obtain ⟨u, hu, keeps, covers⟩ := performs_back laws edge.run wf y hy
    exact ⟨u, hu, covers cov, Identities.keeps_trans keeps (Identities.keeps_down wf.wellFormed wf'.wellFormed
      (performs_nodes laws edge.run wf.wellFormed) (Identities.keeps_atJoin free y b i))⟩
  · intro _ pj _ _ _ parts root visible T at_
    obtain ⟨has, good⟩ := h.acted laws F look wf edge.run (member_effects reads hf flat listed) mem
      (pj := pj) parts root visible
    rw [made T at_]
    obtain ⟨done, _, _⟩ := next.join rules formed wfs rooted place free
    refine join_good laws formed wfs place (by simp [joinArrival]) ?_ has ?_ good
    · intro u took
      have same := took.trans done.measured.covered.1.symm
      have chooses := done.measured.covered.2.2.1
      unfold SValuation.choosesIn SValuation.holds at chooses ⊢
      rw [same]
      exact chooses
    · rintro _ ⟨y, hy, cov, rfl⟩ _ _
      exact ⟨y, hy, cov.1, cov.2.1, Identities.keeps_atJoin free y b i⟩

/-- A call that returned. -/
theorem returned (h : LoopsKeep prm src f ms derive D loops p a prior) {a1 a2 : ArrivalAt (siteStateSetting src)}
    {args : SValuation → Prop} {before after : List (Act (siteStateSetting src))}
    {info : CallInfo (siteStateSetting src)} {params : List (RootEntry (siteRelSetting src))}
    {result : RootEntry (siteRelSetting src)}
    (into : SymCode.into (soloCode prm src f ms) r = .continuation p before info after)
    (look : codeAt prm src f ms derive p = some st) (point : SitePoint row alive st a prior v)
    (edge : SiteSteps.SiteEdge row id st before a a1 prior args) (formed : info.formedIn (siteActs st before) = true)
    (back : ∀ v, args v → CoversUnder _ (siteActs st before) a1 v →
      CallReturned _ (siteActs st before) info v a1 a2 params result ∧
      ReturnArgs _ (siteActs st before) info v params ∧ ReturnCuts row alive (siteActs st before) info v a1 a2)
    (res : ResultEntry _ info result)
    (posts : PostconditionsAtReturn _ info (returnFrame _ params result a1.store a2.store a2.history))
    (invs : InvariantsAtReturn _ info (returnFrame _ params result a1.store a2.store a2.history))
    (finish : SiteSteps.SiteEdge row id (callContinuation _ (siteActs st before) info) after a2 b
      (FromCall (siteActs st before) info a1 a2 result.held args) out)
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) : LoopsKeep prm src f ms derive D loops r b out := by
  have laws := rules.laws
  have wf := point.measured.wf
  obtain ⟨_, _, _, wf', _, steps⟩ := edge_ran laws point edge
  obtain ⟨y, called, _, _⟩ := point.acts rules edge
  obtain ⟨done, passed, cuts⟩ := back y called.measured.input called.measured.covered
  obtain ⟨_, resumed, _, _⟩ := called.returned rules formed done passed res posts invs cuts
  obtain ⟨_, _, _, wf'', _, steps'⟩ := edge_ran laws resumed finish
  have call := callContinuation_wf laws wf' formed
  have listed : (p, before) ∈ (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) r :=
    List.mem_append_left _ (by rw [into]; exact List.mem_singleton.2 rfl)
  have made : ∀ T, codeAt prm src f ms derive r = some T →
      T = (siteActs (callContinuation _ (siteActs st before) info) after).readMeasures := fun T at_ =>
    made_at F.listed.once at_ into (raw := siteActs (callContinuation _ (siteActs st before) info) after) (by
      change ((codeAt prm src f ms derive p).map (fun st => siteActs st before)).map _ = _
      rw [look]
      rfl)
  have stay := LoopsStay.after reads laws hf flat starts runs F
    ((LoopsStay.acts reads laws hf flat starts runs F h.stay steps listed).called done.1) steps' into
  refine h.cross laws F (stay.to_point fun loop mem => .inr (within loop mem)) wf (h.holds laws F look) look
    (fun _ _ w hw _ => ?_)
    fun loop mem => measured_at laws wf'' made fun x pj _ _ plain parts root visible => ?_
  · obtain ⟨u, ⟨⟨y, hy, cov, kept⟩, _⟩, last, _⟩ := performs_back laws finish.run call.2 w hw
    obtain ⟨z, hz, first, covers⟩ := performs_back laws edge.run wf y hy
    exact ⟨z, hz, covers cov, Identities.keeps_trans first (Identities.keeps_down wf.wellFormed wf'.wellFormed
      (performs_nodes laws edge.run wf.wellFormed) (Identities.keeps_trans kept
        (Identities.keeps_down wf'.wellFormed call.2.wellFormed call.1.nodes last)))⟩
  · obtain ⟨has, good⟩ := h.acted laws F look wf edge.run (member_effects reads hf flat listed) mem
      (pj := pj) parts root visible
    obtain ⟨here, H, L, _⟩ := h.stay loop mem
    obtain ⟨wfE, is, nexts, formedE⟩ := L.start laws F
    have fine := (site_good reads laws hf starts F).2.1
    have atP := (fine p st (siteTable_some.2 ⟨L.judged p here, look⟩)
      (here.elim (fun eq => eq ▸ L.fn) fun body => body.1.1.trans L.fn)).2.known
    have atH := (fine loop.point H (siteTable_some.2 ⟨L.judged _ (.inl rfl), L.state⟩) L.fn).2.known
    have known : st.known = loop.enter.known := by
      rw [atP, ← atH, is]
      exact (DescribeProof.RootsLive.header_keeps laws derive wfE.wellFormed formedE).1.known
    have seen : Visible (siteActs st before) a1 x plain := visible.of_subset wfE.wellFormed fun k there => by
      rw [← known]
      exact performs_know laws edge.run wf k there
    have next := call_good laws wf' formed parts has seen (fun v hv cov => (back v hv cov).1) good
    have held := call.1.kept.has has
    have sub := performs_nodes laws finish.run call.2.wellFormed
    exact ⟨(nodes_kept wf'' sub).has held,
      performs_good laws parts finish.run call.2 held (after_effects reads hf flat into) next⟩

omit reads hf flat starts runs in
/-- The run is at one more loop's header, for the first time or again. -/
theorem push {q : SPt} {enter : SiteState src} {info : HeaderInfo} {H : SiteState src}
    (h : LoopsKeep prm src f ms derive D loops q b out)
    (new : LoopAt prm src f ms derive D ⟨q, enter, info, b, out⟩ H)
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point q) :
    LoopsKeep prm src f ms derive D (⟨q, enter, info, b, out⟩ :: loops) q b out := by
  have laws := rules.laws
  refine ⟨h.stay.enter new rfl fun loop mem => .inr (within loop mem), List.pairwise_cons.2 ⟨within, h.ordered⟩, ?_, ?_,
    List.pairwise_cons.2 ⟨h.present, h.nested⟩⟩
  · intro loop mem
    rcases List.mem_cons.1 mem with rfl | mem
    · intro K T atK atT w hw cov
      obtain rfl := Option.some.inj (atK.symm.trans atT)
      exact ⟨w, hw, cov, fun _ _ => rfl⟩
    · exact h.back loop mem
  · intro loop mem
    rcases List.mem_cons.1 mem with rfl | mem
    · intro x pj cs old plain parts root _ T look v _ _ _ G kept n at_ listed
      obtain ⟨wfE, is, nexts, formed⟩ := new.start laws F
      obtain rfl := Option.some.inj (new.state.symm.trans look)
      rw [is] at kept at_ ⊢
      rcases header_split laws derive parts wfE.wellFormed formed kept at_ listed (plain := plain) with
        rfl | ⟨ev, found, _, stay⟩
      · exact .refl _
      · obtain rfl := Option.some.inj (root.symm.trans found)
        exact stay v
    · exact h.present loop mem

/-- The run enters a loop. -/
theorem enter (h : LoopsKeep prm src f ms derive D loops p a prior) {info : HeaderInfo} {H : SiteState src}
    (inside : r ∈ (soloCode prm src f ms).order) (into : SymCode.into (soloCode prm src f ms) r = .header p acts info)
    (clear : Clear f.name ms r) (judged : ∀ x, x = r ∨ BodyOf prm src f r x → D x)
    (look : codeAt prm src f ms derive p = some st) (at_ : codeAt prm src f ms derive r = some H)
    (point : SitePoint row alive st a prior v) (edge : SiteSteps.SiteEdge row id st acts a b prior out)
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
    LoopsKeep prm src f ms derive D (⟨r, siteActs st acts, info, b,
      FromHeader (siteActs st acts) (siteActs st acts) info b out⟩ :: loops) r b
      (FromHeader (siteActs st acts) (siteActs st acts) info b out) := by
  have laws := rules.laws
  have wf := point.measured.wf
  obtain ⟨_, _, _, wf', _, steps⟩ := edge_ran laws point edge
  have listed : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) r : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) r :=
    List.mem_append_left _ (by rw [into]; exact List.mem_singleton.2 rfl)
  have new : LoopAt prm src f ms derive D ⟨r, siteActs st acts, info, b,
      FromHeader (siteActs st acts) (siteActs st acts) info b out⟩ H :=
    ⟨⟨p, acts, st, into, look, rfl⟩, clear, inside, judged, at_⟩
  obtain ⟨_, is, nexts, formed⟩ := new.start laws F
  refine push rules F (h.cross laws F ((LoopsStay.acts reads laws hf flat starts runs F h.stay steps listed).to_point
    fun loop mem => .inr (within loop mem)) wf (h.holds laws F look) look (fun _ _ w hw _ => ?_) ?_) new within
  · obtain ⟨y, hy, cov, last, _⟩ := hw
    obtain ⟨u, hu, keeps, covers⟩ := performs_back laws edge.run wf y hy
    exact ⟨u, hu, covers cov, Identities.keeps_trans keeps (Identities.keeps_down wf.wellFormed wf'.wellFormed
      (performs_nodes laws edge.run wf.wellFormed) last)⟩
  · intro loop mem _ pj _ _ _ parts root visible T found
    obtain ⟨has, good⟩ := h.acted laws F look wf edge.run (member_effects reads hf flat listed) mem
      (pj := pj) parts root visible
    obtain rfl := Option.some.inj (at_.symm.trans found)
    rw [is]
    exact enter_good laws derive parts wf'.wellFormed formed has good

/-- The run visits the header of the innermost loop again. -/
theorem next {loop : OpenLoop src} (h : LoopsKeep prm src f ms derive D (loop :: loops) p a prior)
    (mem : (p, acts) ∈ SymCode.nextInputs (soloCode prm src f ms) loop.point)
    (look : codeAt prm src f ms derive p = some st) (point : SitePoint row alive st a prior v)
    (edge : SiteSteps.SiteEdge row id st acts a b prior out) :
    LoopsKeep prm src f ms derive D ({ loop with
      at_ := b
      last := FromHeader loop.enter (siteActs st acts) loop.info b out } :: loops) loop.point b
      (FromHeader loop.enter (siteActs st acts) loop.info b out) := by
  have laws := rules.laws
  have wf := point.measured.wf
  obtain ⟨_, _, _, wf', _, steps⟩ := edge_ran laws point edge
  have listed : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) loop.point :
      Into (siteStateSetting src) SPt).edges ++ SymCode.nextInputs (soloCode prm src f ms) loop.point :=
    List.mem_append_right _ mem
  obtain ⟨here, H, L, _⟩ := h.stay loop List.mem_cons_self
  obtain ⟨wfE, is, nexts, formed⟩ := L.start laws F
  have within := (List.pairwise_cons.1 h.ordered).1
  have toH := L.carries laws F look here
  have toE := L.enters laws F look here
  have atH := L.enters laws F L.state (.inl rfl)
  have outer : ∀ old ∈ loops, ∃ O, LoopAt prm src f ms derive D old O := fun old there =>
    (h.stay old (List.mem_cons_of_mem _ there)).2.imp fun _ x => x.1
  have rest := h.leave
  refine push rules F (rest.cross laws F
    ((LoopsStay.acts reads laws hf flat starts runs F rest.stay steps listed).to_point
      fun old there => .inr (within old there)) wfE (fun old there O at_ => ?_) look (fun _ _ w hw _ => ?_) ?_)
    (H := H) ⟨L.headed, L.clear, L.inside, L.judged, L.state⟩ within
  · obtain ⟨O', out⟩ := outer old there
    obtain rfl := Option.some.inj (at_.symm.trans out.state)
    exact (L.inner laws F out (within old there) fun x s found at_ => out.carries laws F found at_).nodes
  · obtain ⟨y, hy, cov, last, _⟩ := hw
    obtain ⟨u, hu, keeps, covers⟩ := performs_back laws edge.run wf y hy
    exact ⟨u, hu, covers cov,
      Identities.keeps_trans (Identities.keeps_down wfE.wellFormed wf.wellFormed toE.nodes keeps) last⟩
  · intro old there x pj cs ver plain parts root visible T found
    obtain ⟨O, out⟩ := outer old there
    obtain rfl := Option.some.inj (L.state.symm.trans found)
    have known := L.inner laws F out (within old there) fun x s found at_ => out.enters laws F found at_
    have has : loop.enter.has ver = true := (nodes_kept wfE known.nodes).has
      (DescribeProof.RootKeys.version_has (out.start laws F).1 root)
    have was := (List.pairwise_cons.1 h.nested).1 old there x pj cs ver plain parts root visible H L.state
    rw [is] at was ⊢
    refine next_good laws derive parts wfE.wellFormed formed has (fun y hy cov => ?_) was
    obtain ⟨u, hu, keeps, covers⟩ := performs_back laws edge.run wf y hy
    obtain ⟨z, hz, covered, first⟩ := h.back loop List.mem_cons_self H st L.state look u hu (covers cov)
    exact ⟨z, hz, covered.1, covered.2.1, Identities.keeps_trans
      (Identities.keeps_down wfE.wellFormed (L.wf laws F).wellFormed atH.nodes first)
      (Identities.keeps_down wfE.wellFormed wf.wellFormed toE.nodes keeps)⟩

omit reads hf flat starts runs in
/-- Other strands take steps that keep the activation's entry, places and joins, and the constants. -/
theorem others (h : LoopsKeep prm src f ms derive D loops p a prior)
    (look : codeAt prm src f ms derive p = some st) (wf : WF st) (entry : b.entry = a.entry) (place : b.place = a.place)
    (took : b.took = a.took) (constants : ConstantsKept (siteStateSetting src).toRelSetting a.store b.store) :
    LoopsKeep prm src f ms derive D loops p b
      (fun v => prior v ∧ ∀ st, codeAt prm src f ms derive p = some st → CoversUnder _ st a v) :=
  h.cross rules.laws F (h.stay.others entry place took constants) wf (h.holds rules.laws F look) look
    (fun _ _ w hw _ => ⟨w, hw.1, hw.2 st look, fun _ _ => rfl⟩)
    fun loop mem x pj cs old plain parts root visible T at_ v hv ht hp =>
      h.present loop mem x pj cs old plain parts root visible T at_ v hv.1 (ht.trans took) (hp.trans place)

end Edges

end LoopsKeep

#print axioms performs_back
#print axioms performs_good
#print axioms LoopsKeep.returned
#print axioms LoopsKeep.next

end Kernel.SiteEdges
