module

public import Whitefoot.HeaderBatches
public import Whitefoot.SafetyProof.MemberReads
public import Whitefoot.SafetyProof.MemberReturns
public import Whitefoot.SafetyProof.SiteSource

/-!
# A member's own run, edge by edge [STATE-1, STATE-5, PAR-1]

`MemberRun` is a run from where a member begins (`RunFrom`) with what the loops it
is in keep: `LoopsKeep` of each, and its first visit (`FirstSeen`). Each kind of edge
carries it on. What an edge takes is what the run itself shows there: the acts it
took, the values it read and the places it wrote. That a further iteration has the
loop's roots, binder and joins is concluded (`MemberRun.next`), and so is the state's
cover of each arrival (`MemberRun.point`).

`judged_formed` gives what the form of a header asks from the member's judgment. -/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend StateProof.Iterations DescribeProof.Formed SiteSteps
open DescribeProof.AtomicPoints (Flat)

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember}

/-- **The judgment of a member gives the form of each header inside it**, where it
rejects no invariant of the header. -/
theorem judged_formed (laws : StateLaws (siteStateSetting src)) {D : SPt → Prop} {m : SoloMember} {q e : SPt}
    {info : HeaderInfo} {acts : List (Act (siteStateSetting src))} {st : SiteState src}
    (ok : m.owesNothing prm src f (soloCode prm src f ms) = true) (to : m.holds f.name q = true)
    (inside : q ∈ (soloCode prm src f ms).order) (from_ : m.holds f.name e = true)
    (froms : ∀ x ∈ SymCode.nextInputs (soloCode prm src f ms) q, m.holds f.name x.1 = true)
    (into : SymCode.into (soloCode prm src f ms) q = Into.header e acts info)
    (at_ : codeAt prm src f ms (siteJudge prm src f ms) e = some st)
    (F : PointsFormed (soloCode prm src f ms) (siteJudge prm src f ms) D)
    (mine : ∀ p, m.holds f.name p = true → D p)
    (accepted : headerRejection (siteJudge prm src f ms) info (siteActs st acts)
      (nextStates (soloCode prm src f ms) (siteJudge prm src f ms) q) = none) :
    HeaderFormed (siteJudge prm src f ms) (siteActs st acts) info
      (nextStates (soloCode prm src f ms) (siteJudge prm src f ms) q) := by
  obtain ⟨formed, kept, apart⟩ := judged_header ok to inside from_ froms into at_ (siteJudge prm src f ms)
  refine ⟨formed, kept, fun t mem => ?_, apart, accepted⟩
  obtain ⟨⟨p, back⟩, listed, found⟩ := List.mem_filterMap.1 mem
  change (codeAt prm src f ms (siteJudge prm src f ms) p).map (fun st => siteActs st back) = some t at found
  obtain ⟨s, look, rfl⟩ := Option.map_eq_some_iff.1 found
  have edge := (judged_edge ok (froms _ listed) to inside (List.mem_append_right _ listed) look).edge
  exact (edge_wf laws edge (siteTable_wf laws (solo_named prm src f ms) F
    (siteTable_some.2 ⟨mine _ (froms _ listed), look⟩))).wellFormed

/-! ## The run -/

variable {derive : SiteState src → Obligation → Bool} {D : SPt → Prop}

/-- What a run of a member needs of its code and of where it begins. None of it
speaks of an edge of the run. -/
structure RunGround (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (row : List RowEntry) (alive : String → Prop)
    (base : Option (Entered src)) (bound : List (String × Owned)) : Prop where
  reads : SiteReads src prm bound
  rules : SiteRules src
  listed : f ∈ src.fns
  flat : Flat f.body
  starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true
  runs : Runs ms
  formed : PointsFormed (soloCode prm src f ms) derive D
  checks : RunChecks (soloCode prm src f ms) derive
  begun : ∀ m, base = some m → codeAt prm src f ms derive m.point = some m.state ∧
    SitePoint row alive m.state m.at_ m.prior m.value

/-- A run of a member, with what its loops keep since their last visits. -/
structure MemberRun (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (row : List RowEntry) (alive : String → Prop)
    (id : ActId) (base : Option (Entered src)) (p : SPt) (a : ArrivalAt (siteStateSetting src))
    (prior : SValuation → Prop) (loops : List (OpenLoop src)) : Prop where
  run : RunFrom (soloCode prm src f ms) derive row alive id base p a prior loops
  keep : LoopsKeep prm src f ms derive D loops p a prior
  first : ∀ loop ∈ loops, FirstSeen loop

namespace MemberRun

variable {row : List RowEntry} {alive : String → Prop} {id : ActId} {base : Option (Entered src)}
  {bound : List (String × Owned)} {loops : List (OpenLoop src)} {p r : SPt}
  {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {st : SiteState src}
  {acts : List (Act (siteStateSetting src))}

/-- The run stands where the member begins. -/
theorem begin_ {m : Entered src} (is : base = some m) :
    MemberRun prm src f ms derive D row alive id base m.point m.at_ m.prior [] :=
  ⟨.member m is, .begin_, fun _ mem => (List.not_mem_nil mem).elim⟩

/-- The run leaves the innermost loop. -/
theorem leave {loop : OpenLoop src}
    (h : MemberRun prm src f ms derive D row alive id base p a prior (loop :: loops)) :
    MemberRun prm src f ms derive D row alive id base p a prior loops :=
  ⟨.leave p a prior loop loops h.run, h.keep.leave, fun old mem => h.first old (List.mem_cons_of_mem _ mem)⟩

private theorem adds_name {s t : SiteState src} (more : Adds s t) {x : String}
    (used : s.namesJoin x = true) : t.namesJoin x = true :=
  DescribeProof.Headers.names_join more.nodes ((DescribeProof.Headers.Records.refl _).adds more) used

theorem edge_name (laws : StateLaws (siteStateSetting src)) (run : Performs st acts a b prior out)
    (wf : WF st) {x : String} (used : st.namesJoin x = true) :
    WF (siteActs st acts) ∧ (siteActs st acts).namesJoin x = true := by
  induction run with
  | nil => exact ⟨wf, used⟩
  | cons s act _ _ _ _ _ _ formed _ _ _ _ ih
  | known s act _ _ _ _ _ _ _ _ formed _ _ _ _ _ ih =>
    obtain ⟨more, next⟩ := siteAct_more laws wf formed
    exact ih next (adds_name ((perform_addsWF laws wf (taken s act) formed).1.trans more) used)

/-- Keep the name at each open header separately. A back edge restores
that header's state, which need not include facts made later in the body. -/
theorem table_names {c : SrcCode (siteStateSetting src)}
    (rules : SiteRules src) (once : c.order.Nodup) (checks : RunChecks c derive)
    (begun : ∀ e, base = some e → SiteSteps.siteAt c derive e.point = some e.state ∧
      SitePoint row alive e.state e.at_ e.prior e.value)
    (run : RunFrom c derive row alive id base p a prior loops)
    {m : Entered src} (start : base = some m) (x : String) (named : m.state.namesJoin x = true)
    (done : ∃ v, prior v) :
    a.took x = m.at_.took x ∧
    (∀ s, SiteSteps.siteAt c derive p = some s → s.namesJoin x = true) ∧
    ∀ l ∈ loops, ∀ s, SiteSteps.siteAt c derive l.point = some s → s.namesJoin x = true := by
  have laws := rules.laws
  have measured : ∀ {s : SiteState src}, WF s → s.namesJoin x = true → s.readMeasures.namesJoin x = true :=
    fun wf => adds_name (readMeasures_more laws wf).quiet.adds
  induction run with
  | entry _ _ _ _ _ _ whole => simp [whole] at start
  | member e eq =>
    have equal := Option.some.inj (eq.symm.trans start)
    subst m
    refine ⟨rfl, ?_, by simp⟩
    intro s look
    rw [← Option.some.inj ((begun e eq).1.symm.trans look)]
    exact named
  | step p q acts st a b prior out loops _ edge look before taken ih =>
    obtain ⟨same, prev⟩ := taken.run.choices done
    obtain ⟨old, present, rest⟩ := ih prev
    refine ⟨by rw [same, old], ?_, rest⟩
    intro s here
    obtain ⟨_, point, _⟩ := run_covered_at rules once checks before begun st look
    obtain ⟨wf, kept⟩ := edge_name laws taken.run point.measured.wf (present st look)
    obtain rfl := made_at once here edge (raw := siteActs st acts) (by
      change (SiteSteps.siteAt c derive p).map (fun t => siteActs t acts) = _
      rw [look]
      rfl)
    exact measured wf kept
  | join q j fork fs inputs sts i p acts st a b prior out loops _ edge atFork states formed wfs _ selected
      look fresh _ before taken ih =>
    obtain ⟨_, v, input, _⟩ := done
    obtain ⟨same, prev⟩ := taken.run.choices ⟨v, input⟩
    obtain ⟨old, present, rest⟩ := ih prev
    obtain ⟨_, point, _⟩ := run_covered_at rules once checks before begun st look
    have kept := (edge_name laws taken.run point.measured.wf (present st look)).2
    have ne : x ≠ j := fun eq => Bool.false_ne_true (fresh.symm.trans (eq ▸ kept))
    refine ⟨?_, ?_, rest⟩
    · change (if x == j then some i else b.took x) = _
      rw [ite_eq_right (show ¬ (x == j) = true from fun eq => ne (beq_iff_eq.1 eq)), same, old]
    intro s here
    obtain ⟨_, next, _⟩ := point.acts rules taken
    obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts states i _ selected
    change (SiteSteps.siteAt c derive p).map (fun u => siteActs u acts) = some t at eq
    rw [look, Option.map_some, Option.some.injEq] at eq
    subst t
    obtain rfl := made_at once here edge (raw := Kernel.join _ j fs sts) (by
      change ((SiteSteps.siteAt c derive fork).bind fun forkState =>
        (edgeStates c derive inputs).bind fun xs => some (Kernel.join _ j forkState xs)) = _
      rw [atFork, states]
      rfl)
    exact joined_names rules next formed wfs place fresh kept
  | invariant p q acts inv site st a b prior out loops _ edge look before taken _ _ _ _ ih =>
    obtain ⟨_, v, input, _⟩ := done
    obtain ⟨same, prev⟩ := taken.run.choices ⟨v, input⟩
    obtain ⟨old, present, rest⟩ := ih prev
    refine ⟨by rw [same, old], ?_, rest⟩
    intro s here
    obtain ⟨_, point, _⟩ := run_covered_at rules once checks before begun st look
    obtain ⟨wf, kept⟩ := edge_name laws taken.run point.measured.wf (present st look)
    have more := DescribeProof.RootTypes.invariant_quiet laws derive wf inv site
    obtain rfl := made_at once here edge (raw := State.localInvariant derive (siteActs st acts) inv site) (by
      change ((SiteSteps.siteAt c derive p).map (fun t => siteActs t acts)).map _ = _
      rw [look]
      rfl)
    exact measured more.2 (adds_name more.1.adds kept)
  | returned p q before info after st a a1 a2 b prior args out params result loops _ edge look earlier taken formed
      back _ _ _ finish ih =>
    obtain ⟨last, _, fromInput, _⟩ := finish.run.choices done
    obtain ⟨v, input, covered, _⟩ := fromInput
    obtain ⟨same, prev⟩ := taken.run.choices ⟨v, input⟩
    obtain ⟨old, present, rest⟩ := ih prev
    have middle := (back v input covered).1.1.2.2.1
    refine ⟨by rw [last, middle, same, old], ?_, rest⟩
    intro s here
    obtain ⟨_, point, _⟩ := run_covered_at rules once checks earlier begun st look
    obtain ⟨wf, kept⟩ := edge_name laws taken.run point.measured.wf (present st look)
    have call := callContinuation_wf laws wf formed
    obtain ⟨afterWF, afterName⟩ := edge_name laws finish.run call.2 (adds_name call.1 kept)
    obtain rfl := made_at once here edge (raw := siteActs (callContinuation _ (siteActs st before) info) after) (by
      change ((SiteSteps.siteAt c derive p).map (fun t => siteActs t before)).map _ = _
      rw [look]
      rfl)
    exact measured afterWF afterName
  | enter p q acts info st a b prior out loops _ edge look before taken formed _ _ _ ih =>
    obtain ⟨_, v, input, _⟩ := done
    obtain ⟨same, prev⟩ := taken.run.choices ⟨v, input⟩
    obtain ⟨old, present, rest⟩ := ih prev
    have headerName : ∀ s, SiteSteps.siteAt c derive q = some s → s.namesJoin x = true := by
      intro s here
      obtain ⟨_, point, _⟩ := run_covered_at rules once checks before begun st look
      obtain ⟨wf, kept⟩ := edge_name laws taken.run point.measured.wf (present st look)
      have carry := (Carries.refl wf).header laws derive formed.formed
      obtain rfl := made_at once here edge (raw := Kernel.header _ derive (siteActs st acts) info) (by
        change ((SiteSteps.siteAt c derive p).map (fun t => siteActs t acts)).map _ = _
        rw [look]
        rfl)
      exact measured carry.wf (DescribeProof.Headers.names_join carry.nodes carry.records kept)
    refine ⟨by rw [same, old], headerName, ?_⟩
    intro l mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact headerName
    · exact rest l mem
  | next _ _ _ _ _ _ _ loop _ _ _ _ taken _ _ _ _ _ ih =>
    obtain ⟨_, v, input, _⟩ := done
    obtain ⟨same, prev⟩ := taken.run.choices ⟨v, input⟩
    obtain ⟨old, _, rest⟩ := ih prev
    have saved := rest loop List.mem_cons_self
    refine ⟨by rw [same, old], saved, ?_⟩
    intro l mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact saved
    · exact rest l (List.mem_cons_of_mem _ mem)
  | leave _ _ _ _ _ _ ih =>
    obtain ⟨old, present, rest⟩ := ih done
    exact ⟨old, present, fun l mem => rest l (List.mem_cons_of_mem _ mem)⟩
  | others _ _ _ _ _ _ _ _ same _ ih =>
    obtain ⟨v, input, _⟩ := done
    rw [same]
    exact ih ⟨v, input⟩

theorem named_run (G : RunGround prm src f ms derive D row alive base bound)
    (run : RunFrom (soloCode prm src f ms) derive row alive id base p a prior loops)
    {m : Entered src} (start : base = some m) (x : String) (named : m.state.namesJoin x = true)
    (done : ∃ v, prior v) :
    a.took x = m.at_.took x ∧
    (∀ s, codeAt prm src f ms derive p = some s → s.namesJoin x = true) ∧
    ∀ l ∈ loops, ∀ s, codeAt prm src f ms derive l.point = some s → s.namesJoin x = true :=
  table_names G.rules G.formed.listed.once G.checks G.begun run start x named done

#print axioms table_names
#print axioms edge_name
#print axioms named_run

section Edges

variable (G : RunGround prm src f ms derive D row alive base bound)
  (h : MemberRun prm src f ms derive D row alive id base p a prior loops)
include G h

/-- **The state the code has at a point covers each arrival of the run there.** -/
theorem point (look : codeAt prm src f ms derive p = some st) : ∃ v, SitePoint row alive st a prior v ∧
    Visited (soloCode prm src f ms) derive row alive base loops st v :=
  run_covered_at G.rules G.formed.listed.once G.checks h.run G.begun st look

/-- Compare the selected valuation with the entry valuation without
choosing another witness at this point. -/
theorem choice {m : Entered src} (start : base = some m) {v : SValuation}
    (atPoint : SitePoint row alive st a prior v)
    (x : String) (named : ∃ node ∈ m.state.nodes, node.namesJoin x = true) :
    v.took x = m.value.took x := by
  have same := h.run.choice ⟨v, atPoint.measured.input⟩ m start x named
    G.rules G.formed.listed.once G.checks G.begun
  rw [atPoint.measured.covered.1, (G.begun m start).2.measured.covered.1]
  exact same

/-- This includes choices mentioned only by facts or join records. -/
theorem state_choice {m : Entered src} (start : base = some m) {v : SValuation}
    (look : codeAt prm src f ms derive p = some st) (atPoint : SitePoint row alive st a prior v)
    (x : String) (named : m.state.namesJoin x = true) :
    v.took x = m.value.took x ∧ st.namesJoin x = true := by
  obtain ⟨same, present, _⟩ := named_run G h.run start x named ⟨v, atPoint.measured.input⟩
  rw [atPoint.measured.covered.1, (G.begun m start).2.measured.covered.1]
  exact ⟨same, present st look⟩

#print axioms state_choice
#print axioms choice

/-- A step of the code. -/
theorem step (inside : r ∈ (soloCode prm src f ms).order)
    (into : SymCode.into (soloCode prm src f ms) r = .step p acts) (look : codeAt prm src f ms derive p = some st)
    (edge : SiteSteps.SiteEdge row id st acts a b prior out)
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
    MemberRun prm src f ms derive D row alive id base r b out loops := by
  obtain ⟨_, point, _⟩ := h.point G look
  exact ⟨.step p r acts st a b prior out loops inside into look h.run edge,
    h.keep.step G.reads G.rules G.listed G.flat G.starts G.runs G.formed into look point edge within, h.first⟩

/-- An invariant statement. -/
theorem invariant {inv : LocalInvariant} {site : String} (inside : r ∈ (soloCode prm src f ms).order)
    (into : SymCode.into (soloCode prm src f ms) r = .invariant p acts inv site)
    (look : codeAt prm src f ms derive p = some st) (edge : SiteSteps.SiteEdge row id st acts a b prior out)
    (apart : (siteActs st acts).bindingsApart (Stated.rel inv.rel).names = true)
    (available : ReadsAvailable _ (siteActs st acts) b [.rel inv.rel] out)
    (held : ReadsHeld _ (siteActs st acts) b ((siteActs st acts).readsFor [.rel inv.rel]))
    (tracked : ClauseSelections (siteActs st acts) (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
      (TracksSelection row alive (siteActs st acts)))
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
    MemberRun prm src f ms derive D row alive id base r b (FromInput (siteActs st acts) b out) loops := by
  obtain ⟨_, point, _⟩ := h.point G look
  exact ⟨.invariant p r acts inv site st a b prior out loops inside into look h.run edge apart available held tracked,
    h.keep.invariant G.reads G.rules G.listed G.flat G.starts G.runs G.formed into look point edge within, h.first⟩

/-- A join, by the input the run took. -/
theorem join {j : String} {fork : SPt} {fs : SiteState src}
    {inputs : List (SPt × List (Act (siteStateSetting src)))} {sts : List (SiteState src)} {i : Nat}
    (inside : r ∈ (soloCode prm src f ms).order) (into : SymCode.into (soloCode prm src f ms) r = .join j fork inputs)
    (atFork : codeAt prm src f ms derive fork = some fs)
    (states : edgeStates (soloCode prm src f ms) derive inputs = some sts) (formed : joinFormed j fs sts = true)
    (wfs : ∀ s ∈ sts, s.WellFormed = true) (rooted : ∀ s ∈ sts, s.knownRooted = true)
    (selected : inputs[i]? = some (p, acts)) (look : codeAt prm src f ms derive p = some st)
    (free : (siteActs st acts).namesJoin j = false) (held : ∀ m, base = some m → m.region r)
    (edge : SiteSteps.SiteEdge row id st acts a b prior out)
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
    MemberRun prm src f ms derive D row alive id base r (joinArrival b j i)
      (fun w => ∃ v, out v ∧ CoversUnder _ (siteActs st acts) b v ∧ w = v.atJoin (siteActs st acts) b j i) loops := by
  obtain ⟨_, point, _⟩ := h.point G look
  exact ⟨.join r j fork fs inputs sts i p acts st a b prior out loops inside into atFork states formed wfs rooted
      selected look free held h.run edge,
    h.keep.join G.reads G.rules G.listed G.flat G.starts G.runs G.formed inside into atFork states formed wfs rooted
      selected look free point edge within, h.first⟩

/-- A call that returned, where `site_returned` gives what its arguments'
valuations show and `site_guaranteed` what the callee promises. -/
theorem returned {a1 a2 : ArrivalAt (siteStateSetting src)} {args : SValuation → Prop}
    {before after : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    {params : List (RootEntry (siteRelSetting src))} {result : RootEntry (siteRelSetting src)}
    (inside : r ∈ (soloCode prm src f ms).order)
    (into : SymCode.into (soloCode prm src f ms) r = .continuation p before info after)
    (look : codeAt prm src f ms derive p = some st)
    (edge : SiteSteps.SiteEdge row id st before a a1 prior args) (formed : info.formedIn (siteActs st before) = true)
    (back : ∀ v, args v → CoversUnder _ (siteActs st before) a1 v →
      CallReturned _ (siteActs st before) info v a1 a2 params result ∧ ReturnArgs _ (siteActs st before) info v params ∧
        ReturnCuts row alive (siteActs st before) info v a1 a2)
    (promised : ResultEntry _ info result ∧
      PostconditionsAtReturn _ info (returnFrame _ params result a1.store a2.store a2.history) ∧
      InvariantsAtReturn _ info (returnFrame _ params result a1.store a2.store a2.history))
    (finish : SiteSteps.SiteEdge row id (callContinuation _ (siteActs st before) info) after a2 b
      (FromCall (siteActs st before) info a1 a2 result.held args) out)
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
    MemberRun prm src f ms derive D row alive id base r b out loops := by
  obtain ⟨_, point, _⟩ := h.point G look
  obtain ⟨res, posts, invs⟩ := promised
  exact ⟨.returned p r before info after st a a1 a2 b prior args out params result loops inside into look h.run edge
      formed back res posts invs finish,
    h.keep.returned G.reads G.rules G.listed G.flat G.starts G.runs G.formed into look point edge formed back res posts
      invs finish within, h.first⟩

/-- Other strands took steps that the state's reads do not see. -/
theorem others (look : codeAt prm src f ms derive p = some st) (entry : b.entry = a.entry) (place : b.place = a.place)
    (took : b.took = a.took)
    (away : ∀ st, codeAt prm src f ms derive p = some st → ∀ v, prior v → CoversUnder _ st a v →
      Untouched _ st v a b) :
    MemberRun prm src f ms derive D row alive id base p b
      (fun v => prior v ∧ ∀ st, codeAt prm src f ms derive p = some st → CoversUnder _ st a v) loops := by
  obtain ⟨_, point, _⟩ := h.point G look
  exact ⟨.others p a b prior loops h.run entry place took away,
    h.keep.others G.rules G.formed look point.measured.wf entry place took fun x _ _ is =>
      absurd (is.symm.trans (no_constants x)) (Option.some_ne_none _), h.first⟩

/-- **The run enters any loop.** `enter_reads` gives what the visit reads. -/
theorem enter {info : HeaderInfo} {H : SiteState src} (inside : r ∈ (soloCode prm src f ms).order)
    (into : SymCode.into (soloCode prm src f ms) r = .header p acts info) (clear : Clear f.name ms r)
    (judged : ∀ x, x = r ∨ BodyOf prm src f r x → D x) (look : codeAt prm src f ms derive p = some st)
    (at_ : codeAt prm src f ms derive r = some H) (edge : SiteSteps.SiteEdge row id st acts a b prior out)
    (formed : HeaderFormed derive (siteActs st acts) info (nextStates (soloCode prm src f ms) derive r))
    (binder : BinderHolds _ info (siteActs st acts) b false)
    (asked : ReadsHeld _ (siteActs st acts) b ((siteActs st acts).valueReads info.endpoints) ∧
      VisitReads row alive derive (siteActs st acts) (siteActs st acts) (baseBatchState (siteActs st acts) info) info
        (nextStates (soloCode prm src f ms) derive r) b out
        ((baseBatchState (siteActs st acts) info).readsFor info.stated))
    (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
    MemberRun prm src f ms derive D row alive id base r b
      (FromHeader (siteActs st acts) (siteActs st acts) info b out)
      (⟨r, siteActs st acts, info, b, FromHeader (siteActs st acts) (siteActs st acts) info b out⟩ :: loops) := by
  obtain ⟨_, point, _⟩ := h.point G look
  refine ⟨.enter p r acts info st a b prior out loops inside into look h.run edge formed binder asked.1 asked.2,
    h.keep.enter G.reads G.rules G.listed G.flat G.starts G.runs G.formed inside into clear judged look at_ point edge
      within, fun loop mem => ?_⟩
  rcases List.mem_cons.1 mem with rfl | mem
  · exact .enter r _ info b out
  · exact h.first loop mem

end Edges

/-- **The run visits the header of the loop it is in again.** The user gives what
the visit reads (`again_reads`), from what is concluded here of the edge: nothing
the loop keeps has changed, the counter is one more, and each valuation comes of
one of the last visit. -/
theorem next (G : RunGround prm src f ms derive D row alive base bound) {loop : OpenLoop src}
    (h : MemberRun prm src f ms derive D row alive id base p a prior (loop :: loops))
    (mem : (p, acts) ∈ SymCode.nextInputs (soloCode prm src f ms) loop.point)
    (look : codeAt prm src f ms derive p = some st) (edge : SiteSteps.SiteEdge row id st acts a b prior out)
    (names : ∀ t ∈ nextStates (soloCode prm src f ms) derive loop.point, ∀ y ∈ loop.info.endpoints,
      t.names.lookup y = loop.enter.names.lookup y)
    (live : ∀ c, loop.info.counted = some c → RootLive _ (siteActs st acts) b c.next false)
    (asked : UnwrittenKept _ loop.enter loop.info loop.at_ b → BinderHolds _ loop.info loop.enter b true →
      (∀ v, out v → CoversUnder _ (siteActs st acts) b v →
        ∃ u a0 v0, FromFirst loop.enter loop.info a0 v0 loop.at_ u ∧ KeepsInputs loop.enter u v) →
      VisitReads row alive derive loop.enter (siteActs st acts) (nextBatchState (siteActs st acts) loop.info) loop.info
        (nextStates (soloCode prm src f ms) derive loop.point) b out
        ((nextBatchState (siteActs st acts) loop.info).readsFor loop.info.stated ++
          (nextBatchState (siteActs st acts) loop.info).valueReads loop.info.endpoints)) :
    MemberRun prm src f ms derive D row alive id base loop.point b
      (FromHeader loop.enter (siteActs st acts) loop.info b out)
      ({ loop with at_ := b, last := FromHeader loop.enter (siteActs st acts) loop.info b out } :: loops) := by
  have laws := G.rules.laws
  obtain ⟨v, point, open_⟩ := h.point G look
  obtain ⟨unwritten, binder, counts, took⟩ := member_next G.reads G.rules G.listed G.flat G.starts G.runs G.formed
    h.keep open_ mem look point edge names live
  have back := h.keep.first_back laws G.formed (h.first loop List.mem_cons_self) look point.measured.wf edge.run
  obtain ⟨_, _, L, _⟩ := h.keep.stay loop List.mem_cons_self
  obtain ⟨_, _, _, formed⟩ := L.start laws G.formed
  refine ⟨.next p acts st a b prior out loop loops mem look h.run edge unwritten binder counts took
      (asked unwritten binder back),
    h.keep.next G.reads G.rules G.listed G.flat G.starts G.runs G.formed mem look point edge, fun old there => ?_⟩
  rcases List.mem_cons.1 there with rfl | there
  · exact .next (fun e he x hx => ((headerParts_of laws formed).params e he x hx).1) unwritten back
  · exact h.first old (List.mem_cons_of_mem _ there)

end MemberRun

/-- One point between edges. Its loop stack records the latest header
arrivals. No prior run or interpretation of the state is part of a cut. -/
structure EdgeCut (src : Source) where
  point : SPt
  arrival : ArrivalAt (siteStateSetting src)
  prior : SValuation → Prop
  loops : List (OpenLoop src)

/-- The local evidence consumed by each member edge. In particular a
back edge asks for readings conditional on preservation, and does not
itself assert that the loop has preserved anything. -/
inductive MemberEdge (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (row : List RowEntry) (alive : String → Prop)
    (id : ActId) (base : Option (Entered src)) : EdgeCut src → EdgeCut src → Prop where
  | leave {p a prior loop loops} : MemberEdge prm src f ms derive D row alive id base
      ⟨p, a, prior, loop :: loops⟩ ⟨p, a, prior, loops⟩
  | step {p r : SPt} {a b : ArrivalAt (siteStateSetting src)}
      {prior out : SValuation → Prop} {loops : List (OpenLoop src)} {st : SiteState src}
      {acts : List (Act (siteStateSetting src))} (inside : r ∈ (soloCode prm src f ms).order)
      (into : SymCode.into (soloCode prm src f ms) r = .step p acts) (look : codeAt prm src f ms derive p = some st)
      (edge : SiteSteps.SiteEdge row id st acts a b prior out)
      (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
      MemberEdge prm src f ms derive D row alive id base ⟨p, a, prior, loops⟩
        ⟨r, b, out, loops⟩
  | invariant {p r : SPt} {a b : ArrivalAt (siteStateSetting src)}
      {prior out : SValuation → Prop} {loops : List (OpenLoop src)} {st : SiteState src}
      {acts : List (Act (siteStateSetting src))} {inv : LocalInvariant} {site : String}
      (inside : r ∈ (soloCode prm src f ms).order)
      (into : SymCode.into (soloCode prm src f ms) r = .invariant p acts inv site)
      (look : codeAt prm src f ms derive p = some st) (edge : SiteSteps.SiteEdge row id st acts a b prior out)
      (apart : (siteActs st acts).bindingsApart (Stated.rel inv.rel).names = true)
      (available : ReadsAvailable _ (siteActs st acts) b [.rel inv.rel] out)
      (held : ReadsHeld _ (siteActs st acts) b ((siteActs st acts).readsFor [.rel inv.rel]))
      (tracked : ClauseSelections (siteActs st acts) (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
        (TracksSelection row alive (siteActs st acts)))
      (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
      MemberEdge prm src f ms derive D row alive id base ⟨p, a, prior, loops⟩
        ⟨r, b, (FromInput (siteActs st acts) b out), loops⟩
  | join {p r : SPt} {a b : ArrivalAt (siteStateSetting src)}
      {prior out : SValuation → Prop} {loops : List (OpenLoop src)} {st : SiteState src}
      {acts : List (Act (siteStateSetting src))} {j : String} {fork : SPt} {fs : SiteState src}
      {inputs : List (SPt × List (Act (siteStateSetting src)))} {sts : List (SiteState src)} {i : Nat}
      (inside : r ∈ (soloCode prm src f ms).order) (into : SymCode.into (soloCode prm src f ms) r = .join j fork inputs)
      (atFork : codeAt prm src f ms derive fork = some fs)
      (states : edgeStates (soloCode prm src f ms) derive inputs = some sts) (formed : joinFormed j fs sts = true)
      (wfs : ∀ s ∈ sts, s.WellFormed = true) (rooted : ∀ s ∈ sts, s.knownRooted = true)
      (selected : inputs[i]? = some (p, acts)) (look : codeAt prm src f ms derive p = some st)
      (free : (siteActs st acts).namesJoin j = false) (held : ∀ m, base = some m → m.region r)
      (edge : SiteSteps.SiteEdge row id st acts a b prior out)
      (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
      MemberEdge prm src f ms derive D row alive id base ⟨p, a, prior, loops⟩
        ⟨r, joinArrival b j i,
          (fun w => ∃ v, out v ∧ CoversUnder _ (siteActs st acts) b v ∧ w = v.atJoin (siteActs st acts) b j i), loops⟩
  | returned {p r : SPt} {a b : ArrivalAt (siteStateSetting src)}
      {prior out : SValuation → Prop} {loops : List (OpenLoop src)} {st : SiteState src}
      {a1 a2 : ArrivalAt (siteStateSetting src)} {args : SValuation → Prop}
      {before after : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
      {params : List (RootEntry (siteRelSetting src))} {result : RootEntry (siteRelSetting src)}
      (inside : r ∈ (soloCode prm src f ms).order)
      (into : SymCode.into (soloCode prm src f ms) r = .continuation p before info after)
      (look : codeAt prm src f ms derive p = some st)
      (edge : SiteSteps.SiteEdge row id st before a a1 prior args) (formed : info.formedIn (siteActs st before) = true)
      (back : ∀ v, args v → CoversUnder _ (siteActs st before) a1 v →
        CallReturned _ (siteActs st before) info v a1 a2 params result ∧ ReturnArgs _ (siteActs st before) info v params ∧
          ReturnCuts row alive (siteActs st before) info v a1 a2)
      (promised : ResultEntry _ info result ∧
        PostconditionsAtReturn _ info (returnFrame _ params result a1.store a2.store a2.history) ∧
        InvariantsAtReturn _ info (returnFrame _ params result a1.store a2.store a2.history))
      (finish : SiteSteps.SiteEdge row id (callContinuation _ (siteActs st before) info) after a2 b
        (FromCall (siteActs st before) info a1 a2 result.held args) out)
      (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
      MemberEdge prm src f ms derive D row alive id base ⟨p, a, prior, loops⟩
        ⟨r, b, out, loops⟩
  | others {p : SPt} {a b : ArrivalAt (siteStateSetting src)}
      {prior : SValuation → Prop} {loops : List (OpenLoop src)} {st : SiteState src}
      (look : codeAt prm src f ms derive p = some st) (entry : b.entry = a.entry) (place : b.place = a.place)
      (took : b.took = a.took)
      (away : ∀ st, codeAt prm src f ms derive p = some st → ∀ v, prior v → CoversUnder _ st a v →
        Untouched _ st v a b) :
      MemberEdge prm src f ms derive D row alive id base ⟨p, a, prior, loops⟩
        ⟨p, b, (fun v => prior v ∧ ∀ st, codeAt prm src f ms derive p = some st → CoversUnder _ st a v), loops⟩
  | enter {p r : SPt} {a b : ArrivalAt (siteStateSetting src)}
      {prior out : SValuation → Prop} {loops : List (OpenLoop src)} {st : SiteState src}
      {acts : List (Act (siteStateSetting src))} {info : HeaderInfo} {H : SiteState src}
      (inside : r ∈ (soloCode prm src f ms).order)
      (into : SymCode.into (soloCode prm src f ms) r = .header p acts info) (clear : Clear f.name ms r)
      (judged : ∀ x, x = r ∨ BodyOf prm src f r x → D x) (look : codeAt prm src f ms derive p = some st)
      (at_ : codeAt prm src f ms derive r = some H) (edge : SiteSteps.SiteEdge row id st acts a b prior out)
      (formed : HeaderFormed derive (siteActs st acts) info (nextStates (soloCode prm src f ms) derive r))
      (binder : BinderHolds _ info (siteActs st acts) b false)
      (asked : ReadsHeld _ (siteActs st acts) b ((siteActs st acts).valueReads info.endpoints) ∧
        VisitReads row alive derive (siteActs st acts) (siteActs st acts) (baseBatchState (siteActs st acts) info) info
          (nextStates (soloCode prm src f ms) derive r) b out
          ((baseBatchState (siteActs st acts) info).readsFor info.stated))
      (within : ∀ loop ∈ loops, BodyOf prm src f loop.point r) :
      MemberEdge prm src f ms derive D row alive id base ⟨p, a, prior, loops⟩
        ⟨r, b,
          (FromHeader (siteActs st acts) (siteActs st acts) info b out),
          (⟨r, siteActs st acts, info, b, FromHeader (siteActs st acts) (siteActs st acts) info b out⟩ :: loops)⟩
  | next {p : SPt} {a b : ArrivalAt (siteStateSetting src)}
      {prior out : SValuation → Prop} {loops : List (OpenLoop src)} {st : SiteState src}
      {acts : List (Act (siteStateSetting src))} {loop : OpenLoop src}
      (mem : (p, acts) ∈ SymCode.nextInputs (soloCode prm src f ms) loop.point)
      (look : codeAt prm src f ms derive p = some st) (edge : SiteSteps.SiteEdge row id st acts a b prior out)
      (names : ∀ t ∈ nextStates (soloCode prm src f ms) derive loop.point, ∀ y ∈ loop.info.endpoints,
        t.names.lookup y = loop.enter.names.lookup y)
      (live : ∀ c, loop.info.counted = some c → RootLive _ (siteActs st acts) b c.next false)
      (asked : UnwrittenKept _ loop.enter loop.info loop.at_ b → BinderHolds _ loop.info loop.enter b true →
        (∀ v, out v → CoversUnder _ (siteActs st acts) b v →
          ∃ u a0 v0, FromFirst loop.enter loop.info a0 v0 loop.at_ u ∧ KeepsInputs loop.enter u v) →
        VisitReads row alive derive loop.enter (siteActs st acts) (nextBatchState (siteActs st acts) loop.info) loop.info
          (nextStates (soloCode prm src f ms) derive loop.point) b out
          ((nextBatchState (siteActs st acts) loop.info).readsFor loop.info.stated ++
            (nextBatchState (siteActs st acts) loop.info).valueReads loop.info.endpoints)) :
      MemberEdge prm src f ms derive D row alive id base ⟨p, a, prior, loop :: loops⟩
        ⟨loop.point, b,
          (FromHeader loop.enter (siteActs st acts) loop.info b out),
          ({ loop with at_ := b, last := FromHeader loop.enter (siteActs st acts) loop.info b out } :: loops)⟩

variable {row : List RowEntry} {alive : String → Prop} {id : ActId} {base : Option (Entered src)}
  {bound : List (String × Owned)} {x y : EdgeCut src}

def EdgeCut.Reached (prm : RowParams) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (row : List RowEntry) (alive : String → Prop)
    (id : ActId) (base : Option (Entered src)) (x : EdgeCut src) : Prop :=
  MemberRun prm src f ms derive D row alive id base x.point x.arrival x.prior x.loops

theorem MemberEdge.advance (G : RunGround prm src f ms derive D row alive base bound)
    (edge : MemberEdge prm src f ms derive D row alive id base x y)
    (h : x.Reached prm f ms derive D row alive id base) :
    y.Reached prm f ms derive D row alive id base := by
  cases edge with
  | leave => exact MemberRun.leave h
  | step inside into look edge within =>
    exact MemberRun.step G h inside into look edge within
  | invariant inside into look edge apart available held tracked within =>
    exact MemberRun.invariant G h inside into look edge apart available held tracked within
  | join inside into atFork states formed wfs rooted selected look free held edge within =>
    exact MemberRun.join G h inside into atFork states formed wfs rooted selected look free held edge within
  | returned inside into look edge formed back promised finish within =>
    exact MemberRun.returned G h inside into look edge formed back promised finish within
  | others look entry place took away =>
    exact MemberRun.others G h look entry place took away
  | enter inside into clear judged look at_ edge formed binder asked within =>
    exact MemberRun.enter G h inside into clear judged look at_ edge formed binder asked within
  | next mem look edge names live asked =>
    exact MemberRun.next G h mem look edge names live asked

/-- A machine step can cross several symbolic points, or remain in a
callee without advancing the caller. No ledger update occurs here. -/
inductive Segment (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (row : List RowEntry) (alive : String → Prop)
    (id : ActId) (base : Option (Entered src)) (start : EdgeCut src) : EdgeCut src → Prop where
  | nil : Segment prm src f ms derive D row alive id base start start
  | snoc {a b} : Segment prm src f ms derive D row alive id base start a →
      MemberEdge prm src f ms derive D row alive id base a b →
      Segment prm src f ms derive D row alive id base start b

theorem Segment.advance (G : RunGround prm src f ms derive D row alive base bound)
    (steps : Segment prm src f ms derive D row alive id base x y)
    (h : x.Reached prm f ms derive D row alive id base) :
    y.Reached prm f ms derive D row alive id base := by
  induction steps with
  | nil => exact h
  | snoc _ edge ih => exact edge.advance G ih

#print axioms Segment.advance

#print axioms judged_formed
#print axioms MemberRun.returned
#print axioms MemberRun.next

end Kernel.SiteEdges

namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges DescribeProof.Formed SiteSteps

variable {src : Source} {c : SrcCode (siteStateSetting src)}

open Classical in
/-- A proof-only restriction of the row judgment. -/
noncomputable def publishedRows (s : SiteState src) (o : Obligation) : Bool :=
  if QuotientProof.Published s.facts then rowDerives s o else false

theorem publishedRows_sound (rules : SiteRules src) :
    DerivesSound (siteStateSetting src) publishedRows := by
  intro s o fr w proved
  by_cases valid : QuotientProof.Published s.facts
  · exact QuotientProof.row_sound rules.laws valid (by simpa only [publishedRows, ite_eq_left valid] using proved)
  · simp only [publishedRows, ite_eq_right valid, Bool.false_eq_true] at proved

private theorem plain_questions {inv : LocalInvariant} (plain : inv.certificate = none)
    (s : SiteState src) (o : Obligation) (mem : o ∈ owedAtInvariant inv) :
    siteDerivationFor src c s o = rowDerives s o := by
  unfold owedAtInvariant at mem
  rw [plain] at mem
  rcases List.mem_append.mp mem with read | last
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp read
    unfold ScopedRead.obligation
    cases r.binders <;> rfl
  · obtain rfl := List.mem_singleton.mp last
    rfl

theorem plain_transfer (rules : SiteRules src) (named : NamedCode c) {D : SPt → Prop}
    (F : PointsFormed c (siteDerivationFor src c) D)
    {p q : SPt} {acts : List (Act (siteStateSetting src))} {st : SiteState src}
    {site : String} {inv : LocalInvariant} (plain : inv.certificate = none)
    (listed : q ∈ c.order) (judged : D q) (edge : SymCode.into c q = .invariant p acts inv site)
    (look : SiteSteps.siteAt c (siteDerivationFor src c) p = some st)
    : State.localInvariant (siteDerivationFor src c) (siteActs st acts) inv site =
      State.localInvariant publishedRows (siteActs st acts) inv site := by
  classical
  have formed := F.each q listed judged
  have shaped := (named.into q).1
  rw [edge] at formed shaped
  have prior : siteTable c (siteDerivationFor src c) D p = some st :=
    siteTable_some.mpr ⟨formed.1, look⟩
  have published := edge_published rules.laws (formed.2 st look) shaped
    (siteTable_wf rules.laws named F prior) (states_free named look) (states_published rules.laws named F prior)
  have same : (owedAtInvariant inv).all (siteDerivationFor src c (siteActs st acts)) =
      (owedAtInvariant inv).all (publishedRows (siteActs st acts)) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun o => forall_congr' fun mem => ?_
    rw [plain_questions (c := c) plain _ o mem]
    simp only [publishedRows, ite_eq_left published]
  unfold State.localInvariant
  rw [same]

/-- On the actual input of an invariant without written steps, every
question uses the row judgment. Restrict it to published families in
the proof alone. The original transfer asks exactly the same questions. -/
theorem plain_invariant (rules : SiteRules src) (named : NamedCode c) {D : SPt → Prop}
    (F : PointsFormed c (siteDerivationFor src c) D)
    {p q : SPt} {acts : List (Act (siteStateSetting src))} {st : SiteState src}
    {site : String} {inv : LocalInvariant} (plain : inv.certificate = none)
    (listed : q ∈ c.order) (judged : D q) (edge : SymCode.into c q = .invariant p acts inv site)
    (look : SiteSteps.siteAt c (siteDerivationFor src c) p = some st)
    {row : List RowEntry} {alive : String → Prop} {b : ArrivalAt (siteStateSetting src)}
    {out : SValuation → Prop} {v : SValuation}
    (point : SitePoint row alive (siteActs st acts) b out v)
    (apart : (siteActs st acts).bindingsApart (Stated.rel inv.rel).names = true)
    (available : ReadsAvailable _ (siteActs st acts) b [.rel inv.rel] out)
    (held : ReadsHeld _ (siteActs st acts) b ((siteActs st acts).readsFor [.rel inv.rel]))
    (tracked : ClauseSelections (siteActs st acts) (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
      (TracksSelection row alive (siteActs st acts))) :
    let s := siteActs st acts
    let t := State.localInvariant (siteDerivationFor src c) s inv site
    ∃ w, SitePoint row alive t b (FromInput s b out) w ∧ KeepsInputs s v w ∧
      ∀ n ∈ s.nodes, n ∈ t.nodes := by
  have eq := plain_transfer rules named F plain listed judged edge look
  dsimp only
  rw [eq]
  exact point.invariant rules (publishedRows_sound rules) site apart available held tracked

#print axioms plain_invariant

open QuotientProof (Published)

private theorem binder_published {s : SiteState src} (pub : Published s.facts)
    (h : HeaderInfo) (root : Option String) : Published (s.withBinder h root).facts := by
  unfold State.withBinder
  split <;> exact pub

/-- The endpoint test sees the entering state. Each invariant batch
sees the facts of its own input even after changing the binder. -/
theorem header_checks {enter : SiteState src} {info : HeaderInfo} {nexts : List (SiteState src)}
    (first : Published enter.facts) (later : ∀ s ∈ nexts, Published s.facts)
    (formed : HeaderFormed (siteDerivationFor src c) enter info nexts) :
    headerValues _ (siteDerivationFor src c) enter info = headerValues _ publishedRows enter info ∧
    header _ (siteDerivationFor src c) enter info = header _ publishedRows enter info ∧
    HeaderFormed publishedRows enter info nexts := by
  have ends : ∀ x y : String,
      siteDerivationFor src c enter (.holds .headerInvariant 0 (.rel (.cmp .le (.name x) (.name y))) none) =
      publishedRows enter (.holds .headerInvariant 0 (.rel (.cmp .le (.name x) (.name y))) none) := by
    intro x y
    rw [publishedRows, ite_eq_left first]
    rfl
  have values : headerValues _ (siteDerivationFor src c) enter info = headerValues _ publishedRows enter info := by
    unfold headerValues
    simp only [ends]
  have batches := HeaderInvariants.batch_derived formed.accepted
  have give : ∀ s ∈ baseBatchState enter info :: nexts.map (fun t => nextBatchState t info),
      ∀ o ∈ info.batch, publishedRows s o = true := by
    intro s mem o ho
    have pub : Published s.facts := by
      rcases List.mem_cons.mp mem with rfl | rest
      · exact binder_published first info (info.counted.bind fun b => enter.names.lookup b.lower)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp rest
        exact binder_published (later t ht) info (info.counted.map (·.next))
    obtain ⟨_, _, _, _, plain, _⟩ := SiteWithdrawal.owed_alone (src := src) ho
    rw [publishedRows, ite_eq_left pub, ← SiteWithdrawal.site_plain c s plain]
    exact batches s mem o ho
  refine ⟨values, ?_, formed.formed, formed.kept, formed.every, ?_, ?_⟩
  · unfold header
    rw [values, List.all_eq_true.mpr (batches _ List.mem_cons_self), List.all_eq_true.mpr (give _ List.mem_cons_self)]
  · rw [← values]
    exact formed.apart
  · exact SiteWithdrawal.accepted_of (give _ List.mem_cons_self) fun s hs =>
      give _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hs))

/-- Obtain the inputs of the sound header judgment from the member's
table, including every back edge retained by nextStates. -/
theorem judged_publication {prm : RowParams} {f : SourceFn} {ms : List SoloMember}
    (laws : StateLaws (siteStateSetting src)) {D : SPt → Prop} {m : SoloMember} {q e : SPt}
    {info : HeaderInfo} {acts : List (Act (siteStateSetting src))} {st : SiteState src}
    (ok : m.owesNothing prm src f (soloCode prm src f ms) = true) (to : m.holds f.name q = true)
    (inside : q ∈ (soloCode prm src f ms).order) (from_ : m.holds f.name e = true)
    (froms : ∀ x ∈ SymCode.nextInputs (soloCode prm src f ms) q, m.holds f.name x.1 = true)
    (into : SymCode.into (soloCode prm src f ms) q = Into.header e acts info)
    (at_ : codeAt prm src f ms (siteJudge prm src f ms) e = some st)
    (F : PointsFormed (soloCode prm src f ms) (siteJudge prm src f ms) D)
    (mine : ∀ p, m.holds f.name p = true → D p) :
    Published (siteActs st acts).facts ∧
    ∀ t ∈ nextStates (soloCode prm src f ms) (siteJudge prm src f ms) q, Published t.facts := by
  have named := solo_named prm src f ms
  have each : ∀ p xs s, m.holds f.name p = true →
      codeAt prm src f ms (siteJudge prm src f ms) p = some s →
      Judged s xs → Published (siteActs s xs).facts := by
    intro p xs s own look edge
    have prior : siteTable (soloCode prm src f ms) (siteJudge prm src f ms) D p = some s :=
      siteTable_some.mpr ⟨mine p own, look⟩
    exact edge_published laws edge.edge edge.shaped (siteTable_wf laws named F prior)
      (states_free named look) (states_published laws named F prior)
  constructor
  · exact each e acts st from_ at_ (judged_edge ok from_ to inside
      (List.mem_append_left _ (by rw [into]; exact List.mem_cons_self)) at_)
  · intro t mem
    obtain ⟨⟨p, back⟩, listed, found⟩ := List.mem_filterMap.1 mem
    change (codeAt prm src f ms (siteJudge prm src f ms) p).map (fun s => siteActs s back) = some t at found
    obtain ⟨s, look, rfl⟩ := Option.map_eq_some_iff.1 found
    exact each p back s (froms _ listed) look
      (judged_edge ok (froms _ listed) to inside (List.mem_append_right _ listed) look)

#print axioms header_checks
#print axioms judged_publication

/-- In code without written local steps, formation supplies the
forward edges. Check the back edges separately since the table
visits each point just once. -/
theorem plain_run_checks (rules : SiteRules src) (named : NamedCode c) {D : SPt → Prop}
    (F : PointsFormed c (siteDerivationFor src c) D)
    (local_ : ∀ p q acts inv site, q ∈ c.order → SymCode.into c q = .invariant p acts inv site →
      D q ∧ inv.certificate = none)
    (headers : ∀ p q acts info, q ∈ c.order → SymCode.into c q = .header p acts info →
      D q ∧ ∀ x ∈ SymCode.nextInputs c q, ∀ s, SiteSteps.siteAt c (siteDerivationFor src c) x.1 = some s →
        D x.1 ∧ EdgeFormed s x.2) :
    RunChecks c (siteDerivationFor src c) := by
  constructor
  · intro p q acts inv site st listed edge look
    obtain ⟨judged, plain⟩ := local_ p q acts inv site listed edge
    exact ⟨publishedRows, publishedRows_sound rules, plain_transfer rules named F plain listed judged edge look⟩
  · intro p q acts info st listed edge look formed
    obtain ⟨judged, backs⟩ := headers p q acts info listed edge
    have forward := F.each q listed judged
    have shaped := (named.into q).1
    rw [edge] at forward shaped
    have prior : siteTable c (siteDerivationFor src c) D p = some st :=
      siteTable_some.mpr ⟨forward.1, look⟩
    have first := edge_published rules.laws (forward.2 st look).1 shaped
      (siteTable_wf rules.laws named F prior) (states_free named look) (states_published rules.laws named F prior)
    refine ⟨publishedRows, publishedRows_sound rules, header_checks first ?_ formed⟩
    intro t mem
    obtain ⟨⟨r, back⟩, hit, found⟩ := List.mem_filterMap.1 mem
    change (SiteSteps.siteAt c (siteDerivationFor src c) r).map (fun s => siteActs s back) = some t at found
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 found
    obtain ⟨from_, one⟩ := backs (r, back) hit s at_
    have prev : siteTable c (siteDerivationFor src c) D r = some s := siteTable_some.mpr ⟨from_, at_⟩
    have batch : Batch back := by
      rcases edge_listed (c := c) (q := q) (p := r) (acts := back)
        (states := siteStatesOf c (siteDerivationFor src c)) (List.mem_append_right _ hit) with rfl | listedEdge
      · exact fun _ mem => by cases mem
      · exact named.edge listedEdge
    exact edge_published rules.laws one batch (siteTable_wf rules.laws named F prev)
      (states_free named at_) (states_published rules.laws named F prev)

#print axioms plain_run_checks
#print axioms SiteSteps.run_covered_at

end Kernel.SiteEdges
