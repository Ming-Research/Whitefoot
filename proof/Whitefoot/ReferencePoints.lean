module

public import Whitefoot.ReferenceWaiting
public import Whitefoot.SafetyProof.FirstControl
public import Whitefoot.ConcurrencyProof.SourceJoins
public import Whitefoot.ConcurrencyProof.WaitEntries
public import Whitefoot.SourceSitesFollow

/-! # The points and rows of an accepted source with its sites

The proofs of the reference records follow every row of a program: the
header and the end of a counted loop, calls, the entry and the return of a
member that is a call, atomic statements and joins. The source judgment and
the form of the sites say which rows occur and where each goes on. The
records themselves are not looked at here.
-/

@[expose] public section


namespace Kernel

open DescribeProof.Formed SourceJoins

/-- The source is accepted, and its sites are formed and are left only at
their members' ends. -/
structure ReferenceSource (code : SiteCode) : Prop where
  accepts : ∃ ty, sourceRejections code.base.params code.base.source ty = []
  formed : SitesFormed code
  stay : MembersStayInRegion code
  texts : ReaderTexts code.base.params code.base.source

/-- A point to which the source's row goes on, or at which the header of a
counted loop that is a site launches the iterations. An edge of the table
leads there. The launch holds only references that the loop names. -/
def FnReads.Onward (reads : FnReads) (node : FlowNode) (q : SourcePt) : Prop :=
  (q.caller = none ∨ ∃ range refs, q.caller = some (.launch (some range) refs none) ∧
    q.phase = loopLaunchPhase ∧ (∃ t, stmtAt reads.f.body q.pos = some t) ∧
    ∀ x ∈ refs, x.1 ∈ usedRefs reads.f [q.pos]) ∧
  q.fn = reads.f.name ∧ reads.node q.pos q.phase ∈ reads.flowEdges node

/-- What a source's row leads to. It creates no member. -/
abbrev FnReads.Leads (reads : FnReads) (src : Source) (node : FlowNode) : Control SourcePt → Prop :=
  Control.LeadsTo (reads.Onward node) src.Enters (fun _ => False)

/-- In its region a member goes on at the point to which its row goes on. -/
theorem MemberAt.next_onward (v : MemberAt) {reads : FnReads} {node : FlowNode} {q : SourcePt}
    (lead : reads.Onward node q) (name : v.fn = reads.f.name) (within : v.region.isPrefixOf q.pos = true) :
    (v.next q).inside = some v ∧ (v.next q).fn = reads.f.name ∧ (v.next q).pos = q.pos ∧
      (v.next q).phase = q.phase ∧ (∀ refs inside, (v.next q).caller ≠ some (.launch none refs inside)) ∧
      (v.next q).Rooted := by
  rcases lead.1 with plain | ⟨range, refs, launch, phase, _⟩
  · have shape : v.next q = { q with fn := v.fn, caller := some (.member v) } := by
      simp only [MemberAt.next, within, ↓reduceIte, plain]
    rw [shape]
    exact ⟨rfl, name, rfl, rfl, fun _ _ h => (by cases h), fun x h => (by cases h; rfl),
      fun _ _ _ h => (by cases h)⟩
  · have shape : v.next q = { q with caller := some (.launch (some range) refs (some v)) } := by
      simp only [MemberAt.next, within, ↓reduceIte, launch]
    rw [shape]
    exact ⟨rfl, lead.2.1, rfl, rfl, fun _ _ h => (by cases h),
      fun x h => (by cases h; exact name.trans lead.2.1.symm), fun _ _ _ _ => phase⟩

/-- The names of the values that a launch point holds are those it reads. -/
theorem readRefs_named {Q : Control SourcePt → Prop} (home : String → ActId) {all : List String}
    {k : List (String × Held) → Row SourcePt}
    (rest : ∀ refs, (∀ x ∈ refs, x.1 ∈ all) → RowFinishes Q (k refs)) :
    ∀ (names : List String) (read : List (String × Held)), (∀ n ∈ names, n ∈ all) →
      (∀ x ∈ read, x.1 ∈ all) → RowFinishes Q (readRefs home names read k)
  | [], read, _, known => rest read known
  | n :: names, read, sub, known => .read _ _ fun h =>
    readRefs_named home rest names (read ++ [(n, h)]) (fun m mem => sub m (List.mem_cons_of_mem _ mem)) (by
      intro x mem
      rcases List.mem_append.mp mem with old | new
      · exact known x old
      · rw [List.mem_singleton.mp new]
        exact sub n List.mem_cons_self)

namespace ReferenceSource

variable {code : SiteCode} (ok : ReferenceSource code)
include ok

theorem targets : OwedRows.TargetEntries code.base.params code.base.source := ⟨ok.texts.supplied⟩

theorem rows : ∀ s ∈ code.sites, s.HasRows code.base.source := by
  intro s mem f found
  obtain ⟨g, known, _, shape⟩ := ok.formed s mem
  rw [found] at known
  cases known
  have stands : ∀ {p : SPos} {pi : PosInfo}, posInfo f p = some pi →
      ∃ t, stmtAt f.body p = some t ∧ pi.stmt = t.stmt := by
    intro p pi info
    unfold posInfo at info
    obtain ⟨t, at_, eq⟩ := Option.map_eq_some_iff.mp info
    exact ⟨t, at_, by rw [← eq]⟩
  cases form : s.form with
  | run =>
    simp only [form] at shape
    intro p pos
    obtain ⟨_, made⟩ := shape.2.2.1 none ([], 0) [] p pos
    obtain ⟨_, info, _⟩ := RowReasons.siteMember_entry made
    obtain ⟨t, at_, _⟩ := stands info
    exact ⟨t, at_⟩
  | loop | certified =>
    simp only [form] at shape
    obtain ⟨_, info, kind, _⟩ := shape
    obtain ⟨t, at_, eq⟩ := stands info
    exact ⟨t, at_, by rw [← eq]; exact kind⟩

end ReferenceSource

/-- Where a member goes on from a point of the source's own. -/
theorem MemberAt.next_plain (v : MemberAt) {q : SourcePt} (plain : q.caller = none) :
    (v.next q).caller = some (.member v) ∧ (v.next q).fn = v.fn ∧ v.region <+: (v.next q).pos ∧
      ((v.next q).phase ≠ memberReturnPhase → (v.next q).pos = q.pos ∧ (v.next q).phase = q.phase) := by
  unfold MemberAt.next
  split
  · rename_i within
    rw [plain]
    exact ⟨rfl, rfl, List.isPrefixOf_iff_prefix.mp within, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, List.prefix_refl _, fun h => (h rfl).elim⟩

/-! ## Where the rows go on -/

/-- Each row of a function follows an edge of its table, also at the header
of a counted loop that is a site, after its iterations and past a run. -/
theorem SiteCode.plainEdges {prm : RowParams} {code : SiteCode} {pt : SourcePt} {fn : SourceFn} {a : ActId}
    (stages : listStage? code.base.params = listStage? prm)
    (rows : ∀ s ∈ code.sites, s.HasRows code.base.source)
    (texts : OwedRows.TargetEntries code.base.params code.base.source)
    (known : code.base.source.fn? pt.fn = some fn) :
    let reads := FnReads.of prm code.base.source fn
    RowFinishes (reads.Leads code.base.source (reads.node pt.pos pt.phase))
      (code.plainRow { pt with caller := none } a) := by
  let reads := FnReads.of prm code.base.source fn
  have name : fn.name = pt.fn := by simpa using List.find?_some known
  have found : code.base.source.fn? ({ pt with caller := none } : SourcePt).fn = some fn := known
  have weaken : ∀ {row : Row SourcePt},
      RowFinishes (FlowRows.Flows reads code.base.source (reads.node pt.pos pt.phase)) row →
      RowFinishes (reads.Leads code.base.source (reads.node pt.pos pt.phase)) row := fun h =>
    h.mono fun _ h => h.mono (fun _ h => ⟨.inl h.1, h.2⟩) (fun _ h => h) (fun _ h => h)
  change RowFinishes (reads.Leads code.base.source (reads.node pt.pos pt.phase)) _
  have loops : code.isLoop pt.fn pt.pos = true →
      ∃ t, stmtAt fn.body pt.pos = some t ∧ t.stmt.prod = "for_stmt" := by
    intro loop
    obtain ⟨s, hs, here⟩ := List.any_eq_true.mp loop
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at here
    obtain ⟨⟨same, notRun⟩, first⟩ := here
    have counted := rows s hs fn (by rw [same]; exact known)
    rw [← first]
    cases form : s.form with
    | run => exact absurd form notRun
    | loop | certified => rw [form] at counted; exact counted
  unfold SiteCode.plainRow
  rw [found]
  dsimp only
  split
  · rename_i header
    obtain ⟨two, loop⟩ := Bool.and_eq_true_iff.mp header
    have two : pt.phase = 2 := eq_of_beq two
    obtain ⟨t, at', kind⟩ := loops loop
    have node3 : reads.node pt.pos pt.phase = (pt.pos, 3) := by
      rw [two]
      exact FlowRows.node_other (by decide)
    have tests : testsValue t.stmt = true := FlowRows.tests_stmt kind (by decide)
    unfold loopHeaderRow
    split
    · exact .outside _
    · refine .read _ _ fun _ => .read _ _ fun _ => ?_
      split
      · split
        · refine readRefs_named _ (all := usedRefs fn [pt.pos]) (fun refs known => .finish _ ?_) _ _
            (fun _ mem => mem) (fun _ mem => by cases mem)
          refine ⟨.inr ⟨_, _, rfl, rfl, ⟨t, at'⟩, known⟩, name.symm, ?_⟩
          rw [node3]
          show reads.node pt.pos loopLaunchPhase ∈ _
          rw [FlowRows.node_other (by decide)]
          exact FlowRows.to_other (c := reads) at'
        · refine .finish _ ⟨.inl rfl, name.symm, ?_⟩
          rw [node3]
          show reads.node pt.pos (leavePhase 1) ∈ _
          rcases FlowRows.node_leaves (c := reads) (p := pt.pos) (ph := leavePhase 1)
            (by unfold leavePhase; omega) with eq | eq
          · rw [eq]
            exact FlowRows.to_other (c := reads) at'
          · rw [eq]
            exact FlowRows.to_leaving (c := reads) at' List.mem_cons_self (.inl rfl) tests
              (FlowRows.two_edges (FlowRows.binary_stmt kind (by decide)) (by decide))
      · exact .outside _
  · split
    · rename_i resume
      obtain ⟨phase, loop⟩ := Bool.and_eq_true_iff.mp resume
      have phase : pt.phase = loopLaunchPhase := eq_of_beq phase
      obtain ⟨t, at', _⟩ := loops loop
      unfold loopEndRow
      split
      · exact .outside _
      · refine .read _ _ fun _ => ?_
        split
        · refine .write _ _ _ (.finish _ ⟨.inl rfl, name.symm, ?_⟩)
          show reads.node pt.pos 2 ∈ reads.flowEdges (reads.node pt.pos pt.phase)
          rw [phase, FlowRows.node_other (by decide), FlowRows.node_other (by decide)]
          exact FlowRows.to_other (c := reads) at'
        · exact .outside _
    · split
      · rename_i leaving
        obtain ⟨phase, run⟩ := Bool.and_eq_true_iff.mp leaving
        obtain ⟨s, mem, test⟩ := List.any_eq_true.mp run
        simp only [Bool.and_eq_true, beq_iff_eq] at test
        obtain ⟨⟨same, form⟩, pos⟩ := test
        have positions := rows s mem fn (by rw [same]; exact known)
        rw [form] at positions
        obtain ⟨t, atPos⟩ := positions _ (List.mem_of_elem_eq_true pos)
        have phase : pt.phase = runLeavePhase := eq_of_beq phase
        have node : reads.node pt.pos pt.phase = (pt.pos, 4) := by
          rw [phase, FlowRows.node_plain (by decide)]
          rfl
        apply weaken
        rw [node]
        exact FlowRows.of_edge (c := reads) (f := fn) (p := pt.pos)
          (target := followingWith fn.body pt.pos) rfl (FlowRows.to_other atPos)
          (fun _ eq => FlowRows.to_after atPos eq)
      · exact weaken (FlowRows.sourceRow_flows_of_entries (c := reads) (act := a)
          (pt := { pt with caller := none }) (prm := code.base.params) texts stages known)

/-- At a position without a statement the source's row does not go on. -/
theorem SiteCode.plainRow_stands {code : SiteCode} {pt : SourcePt} {fn : SourceFn} {a : ActId}
    (rows : ∀ s ∈ code.sites, s.HasRows code.base.source)
    (known : code.base.source.fn? pt.fn = some fn) (absent : stmtAt fn.body pt.pos = none) :
    RowFinishes (fun _ => False) (code.plainRow { pt with caller := none } a) := by
  have found : code.base.source.fn? ({ pt with caller := none } : SourcePt).fn = some fn := known
  have info : posInfo fn ({ pt with caller := none } : SourcePt).pos = none := by simp [posInfo, absent]
  unfold SiteCode.plainRow
  rw [found]
  dsimp only
  split
  · simp only [loopHeaderRow, info]
    exact .outside _
  · split
    · simp only [loopEndRow, info]
      exact .outside _
    · split
      · rename_i leaving
        obtain ⟨s, mem, test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp leaving).2
        simp only [Bool.and_eq_true, beq_iff_eq] at test
        obtain ⟨⟨same, form⟩, pos⟩ := test
        have positions := rows s mem fn (by rw [same]; exact known)
        rw [form] at positions
        obtain ⟨t, there⟩ := positions _ (List.mem_of_elem_eq_true pos)
        rw [absent] at there
        cases there
      · simp only [sourceRowOf, sourceRowWith, found, info]
        exact .outside _

/-- The row of a member that is a call enters the callee and returns to the
member's own return point. -/
theorem memberCallRow_edges {prm : RowParams} {src : Source} {pt : SourcePt} {caller : ActId} :
    RowFinishes (Control.LeadsTo (fun q => ∃ a, q.caller = some (.call a)) src.Enters (fun _ => False))
      (memberCallRow prm src pt caller) := by
  unfold memberCallRow
  split
  · exact .outside _
  · split
    · split
      · exact .outside _
      · split
        · rename_i g args found
          refine OwedRows.callRow_ends_at fun e ps _ r entry back => ?_
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp back
          obtain ⟨_, _, called⟩ := Option.bind_eq_some_iff.mp found
          have enters := FlowRows.entry_enters (OwedRows.callOf_fn called)
          rw [entry] at enters
          exact ⟨⟨_, rfl⟩, enters⟩
        · exact .outside _
    · exact .outside _

/-- A member's row keeps what holds of each control of the source's row but a
self-tail transfer, for which it has none. -/
theorem MemberAt.row_goes (w : MemberAt) (own : ActId) {Q Q' : Control SourcePt → Prop}
    (keep : ∀ c, c.isTail = false → Q c → Q' (w.control own c)) {row : Row SourcePt}
    (h : RowFinishes Q row) : RowFinishes Q' (w.row own row) := by
  induction h with
  | read p k _ ih => exact .read _ _ ih
  | consume p k _ ih => exact .consume _ _ ih
  | write p v n _ ih => exact .write _ _ _ ih
  | claim p u k _ ih => exact .claim _ _ _ ih
  | outside why => exact .outside why
  | finish c hc =>
    cases c
    case tail => exact .outside _
    all_goals exact .finish _ (keep _ rfl hc)

/-- All continuations of a member use its own `next`. -/
theorem MemberAt.liftControl {v : MemberAt} {own : ActId} {N E P F M : SourcePt → Prop} {ctl : Control SourcePt}
    (now : ∀ q, N q → P (v.next q)) (fresh : ∀ q, E q → F q)
    (flow : ctl.LeadsTo N E (fun _ => False)) :
    (v.control own ctl).LeadsTo P F M := by
  cases ctl <;> simp only [MemberAt.control, Control.LeadsTo] at flow ⊢
  all_goals first
    | exact now _ flow
    | exact fresh _ flow
    | exact ⟨now _ flow.1, fresh _ flow.2⟩
    | exact True.intro
    | skip
  refine ⟨now _ flow.1, ?_⟩
  intro e mem
  obtain ⟨x, hx, _⟩ := List.mem_map.mp mem
  exact (flow.2 x hx).elim

private theorem together {ctl : Control SourcePt} {N E M G : SourcePt → Prop} {K : Type}
    {o : Owing SourcePt K} {p : SourcePt} {act : ActId}
    (flows : ctl.LeadsTo N E M) (keeps : o.Keeps p act ctl) (onto : ctl.Onto G) :
    ctl.LeadsTo (fun q => N q ∧ G q) E M := by
  cases ctl <;> first
    | exact ⟨flows, onto⟩
    | exact ⟨⟨flows.1, onto.2⟩, flows.2⟩
    | exact flows
    | exact False.elim keeps

namespace ReferenceSource

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt}

/-- Every frame stands at a point of the source, of a member or of a launch,
at a phase that its statement has. -/
theorem good (ok : ReferenceSource c.code) (past : Followed c env m L) (live : m.ended = none) :
    StandingFrames.On (fun _ p => c.code.Good p) m := by
  obtain ⟨ty, accepts⟩ := ok.accepts
  induction past with
  | start =>
    intro y hy
    rw [List.mem_singleton.mp hy]
    refine StandingFrames.at_run rfl fun g hg => ?_
    rw [List.mem_singleton.mp hg]
    exact (entry_kept (c := c.code)).1
  | @step u z R src before step ih =>
    have active : u.ended = none := by
      cases ended : u.ended with
      | none => rfl
      | some value =>
        exfalso
        cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, ended] at step
    refine (StandingFrames.stepAtFrame (K' := fun _ p => c.code.Good p)
      before.reached step (ih active) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
      ?_).resolve_left (fun bad => bad live)
    intro g _ _ stands _ _ st _ out events control row
    obtain ⟨keeps, onto⟩ := own_execRow_finishes st.reach
      (rowAt_onward (c := c.code) (act := g.act) accepts ok.formed (sitesFollow_of_formed ok.formed)
        ok.texts stands) row
    apply StandingFrames.leadsAt_of_leadsTo
    cases control <;> first
      | exact onto
      | exact fun _ _ _ => onto
      | exact ⟨onto.2, fun _ _ _ => onto.1⟩
      | exact ⟨onto.2, fun e he _ _ _ => onto.1 e he⟩
      | exact False.elim keeps

theorem goodAt (ok : ReferenceSource c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl) : c.code.Good f.point := by
  apply ok.good past run.live t (List.mem_of_find?_eq_some run.lookup) f
  unfold Strand.facing
  rw [run.mode, run.frames]
  exact List.mem_cons_self

end ReferenceSource

/-- Away from a site a frame is outside any member, at the entry or the
return of a member that is a call, or in a member. -/
theorem SiteCode.Good.roles {code : SiteCode} {pt : SourcePt} (good : code.Good pt)
    (away : code.siteAt pt = none) :
    pt.caller = none ∨
    (∃ a, pt.caller = some (.call a) ∧ code.inRun pt.fn pt.pos = true ∧
      (pt.phase = 0 ∨ pt.returnsMember = true)) ∨
    ∃ v, pt.caller = some (.member v) ∧ code.hasMember v = true ∧
      (pt.phase ≠ memberReturnPhase →
        Steady code.base.source { pt with caller := none } ∧ code.InMember v pt) := by
  unfold SiteCode.Good at good
  cases role : pt.caller with
  | none => exact .inl rfl
  | some r =>
    cases r with
    | call a =>
      simp only [role] at good
      exact .inr (.inl ⟨a, rfl, (Bool.and_eq_true_iff.mp good.2).1, good.1⟩)
    | member v =>
      simp only [role] at good
      exact .inr (.inr ⟨v, rfl, good⟩)
    | launch range refs inside =>
      simp only [role] at good
      rw [away] at good
      exact absurd good.1 (by simp)

/-- Outside any member a row goes on outside any member. -/
theorem ReferenceSource.outerRow {code : SiteCode} (ok : ReferenceSource code) {pt : SourcePt} {act : ActId}
    (good : code.Good pt) (away : code.siteAt pt = none) (outer : pt.inside = none) :
    RowFinishes (Control.LeadsTo (fun q => q.inside = none) code.base.source.Enters (fun _ => False))
      (Code.rowAt code pt act) := by
  rcases good.roles away with role | ⟨a, role, run, stage⟩ | ⟨v, role, _⟩
  · cases known : code.base.source.fn? pt.fn with
    | none => exact FollowedRefs.unknown_row known trivial
    | some fn =>
      change RowFinishes _ (code.rowAt pt act)
      simp only [SiteCode.rowAt, away, role]
      have edges := SiteCode.plainEdges (code := code) (pt := pt) (a := act) (prm := code.base.params)
        rfl ok.rows ok.targets known
      have eq : { pt with caller := none } = pt := by rw [← role]
      rw [eq] at edges
      refine edges.mono fun _ h => h.mono (fun q lead => ?_) (fun _ h => h) (fun _ h => h)
      rcases lead.1 with plain | ⟨_, _, launch, _⟩
      · simp [SourcePt.inside, plain]
      · simp [SourcePt.inside, launch]
  · change RowFinishes _ (code.rowAt pt act)
    simp only [SiteCode.rowAt, away, role, run, ↓reduceIte]
    split
    · exact .finish _ trivial
    · rename_i on
      have entry : (pt.phase == 0) = true := by
        rcases stage with zero | returned
        · rw [zero]; decide
        · exact (on returned).elim
      simp only [entry, ↓reduceIte]
      refine memberCallRow_edges.mono fun _ h => h.mono (fun q lead => ?_) (fun _ h => h) (fun _ h => h)
      obtain ⟨b, call⟩ := lead
      simp [SourcePt.inside, call]
  · simp [SourcePt.inside, role] at outer

/-- The source's row behind the row that a frame in a member executed. The
machine shows only the point in the member; `raw` keeps the edge itself. -/
structure MemberRow (code : SiteCode) (v : MemberAt) (f : Frame SourcePt) (ctl : Control SourcePt)
    (fn : SourceFn) (raw : Control SourcePt) : Prop where
  known : code.base.source.fn? f.point.fn = some fn
  name : v.fn = f.point.fn
  within : v.region <+: f.point.pos
  stands : ∃ t, stmtAt fn.body f.point.pos = some t
  control : ctl = v.control f.act raw
  goes : ReferenceDelivery.Continues ctl
  leads : raw.LeadsTo (fun q => (FnReads.of code.base.params code.base.source fn).Onward
      ((FnReads.of code.base.params code.base.source fn).node f.point.pos f.point.phase) q ∧
        q.phase ≠ memberReturnPhase)
    code.base.source.Enters (fun _ => False)

namespace ReferenceSource

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt}

/-- A step after which the machine runs did not end it. -/
private theorem running_on (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none) {name : String} {args : List Owned}
    {status : Held} {dest : Option Place} : ctl ≠ .endExecution name args status dest := by
  rintro rfl
  obtain ⟨u, e, raw⟩ := stepBy_next step
  obtain ⟨_, _, _, row, control⟩ := ReplaySteps.rowRaw raw run.lookup run.empty run.mode run.frames
  cases run.row.symm.trans row
  rw [ReplaySteps.commitOf step raw] at live
  change u.ended = none at live
  simp only [applyControl] at control
  split at control
  · cases control
  · cases control
    have emitted : ∀ (x : Machine SourcePt) y ks, (x.emit y ks).ended = x.ended := by
      intro x y ks
      unfold Machine.emit
      split <;> rfl
    exact absurd ((emitted _ _ _).symm.trans live) (Option.some_ne_none _)

theorem memberRow (ok : ReferenceSource c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase) :
    ∃ fn raw, MemberRow c.code v f ctl fn raw := by
  obtain ⟨ty, accepts⟩ := ok.accepts
  have good := ok.goodAt past run
  have facts : c.code.hasMember v = true ∧
      Steady c.code.base.source { f.point with caller := none } ∧ c.code.InMember v f.point := by
    rcases good.roles away with none_ | ⟨_, call, _⟩ | ⟨w, tag, held, inner⟩
    · rw [role] at none_; cases none_
    · rw [role] at call; cases call
    · rw [role] at tag
      cases tag
      exact ⟨held, inner ordinary⟩
  obtain ⟨member, steady, inside⟩ := facts
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp [SiteCode.rowAt, away, role, member, ordinary] at row
  obtain ⟨s, mem, name, _⟩ := SiteCode.member_region member
  obtain ⟨fn, foundAt, _⟩ := ok.formed s mem
  have foundV : c.code.base.source.fn? v.fn = some fn := by rw [← name]; exact foundAt
  have known : c.code.base.source.fn? f.point.fn = some fn := inside.2.1.trans foundV
  have names : v.fn = f.point.fn := by
    have left : fn.name = v.fn := by simpa using List.find?_some foundV
    have right : fn.name = f.point.fn := by simpa using List.find?_some known
    exact left.symm.trans right
  have stands : ∃ s, stmtAt fn.body f.point.pos = some s := by
    cases there : stmtAt fn.body f.point.pos with
    | some s => exact ⟨s, rfl⟩
    | none =>
      exact (own_execRow_finishes (Q := fun _ => False) t.reach (v.row_finishes f.act (fun _ h => h)
        (SiteCode.plainRow_stands (code := c.code.marking) (pt := f.point) (a := f.act) ok.rows known there))
        row).elim
  let reads := FnReads.of c.code.base.params c.code.base.source fn
  let node := reads.node f.point.pos f.point.phase
  have edges : RowFinishes (reads.Leads c.code.base.source node)
      (c.code.marking.plainRow { f.point with caller := none } f.act) :=
    SiteCode.plainEdges (prm := c.code.base.params) (code := c.code.marking) (pt := f.point) (a := f.act)
      rfl ok.rows ⟨ok.targets.supplied⟩ known
  have onto := plain_onward (c := c.code.marking) (act := f.act) (marking_accepts accepts) ok.formed
    ⟨(sitesFollow_of_formed ok.formed).next, (sitesFollow_of_formed ok.formed).startless⟩
    (RowReasons.marking_texts ok.texts) steady
  have quiet := MemberEntry.FirstReturn.plainRaw ok.stay inside (fun g s found at_ => by
    have fits := steady.2.2 g found
    have no := WaitCalls.no_member_return ok.stay member (inside.2.1.symm.trans found) inside.2.2 at_
    exact ⟨fun last => no (fits.final (.inl last) s at_), fun last => no (fits.final (.inr last) s at_)⟩) f.act
  have image : ∀ {Q : Control SourcePt → Prop} {source : Row SourcePt}, RowFinishes Q source →
      RowFinishes (fun k => ∃ raw, raw.isTail = false ∧ k = v.control f.act raw ∧ Q raw) (v.row f.act source) :=
    fun h => v.row_goes f.act (fun raw tail holds => ⟨raw, tail, rfl, holds⟩) h
  have result := own_execRow_finishes t.reach (image (finishes_and (finishes_and edges onto) quiet)) row
  obtain ⟨raw, tail, eq, ⟨leads, keeps, onto⟩, quiet⟩ := result
  refine ⟨fn, raw, known, names, inside.2.2, stands, eq, ?_, ?_⟩
  · have on := fun name args status dest => running_on run step live (name := name) (args := args)
      (status := status) (dest := dest)
    rw [eq] at on ⊢
    cases raw <;> first
      | exact trivial
      | exact False.elim quiet
      | (cases tail; done)
      | exact (on _ _ _ _ rfl).elim
  · exact together leads keeps (onto_mono (fun _ h => h.2.2.1) onto)

/-- The statement at which a site launches stands in the source. -/
theorem siteStands {code : SiteCode} (ok : ReferenceSource code) {pt : SourcePt} {s : SourceSite} {fn : SourceFn}
    (here : code.siteAt pt = some s) (found : code.base.source.fn? s.fn = some fn) :
    ∃ t, stmtAt fn.body pt.pos = some t := by
  have mem := List.mem_of_find?_eq_some here
  have data := List.find?_some here
  simp only [Bool.and_eq_true, beq_iff_eq] at data
  have rows := ok.rows s mem fn found
  obtain ⟨g, known, _, shape⟩ := ok.formed s mem
  rw [← data.1.2]
  cases form : s.form with
  | run =>
    simp only [form] at shape rows
    obtain ⟨count, placed, _⟩ := shape
    apply rows
    refine List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
    obtain ⟨b, i, eq⟩ : ∃ b i, s.first = b ++ [i] := ⟨_, _, (List.dropLast_concat_getLast placed).symm⟩
    rw [eq, List.dropLast_concat, List.getLast?_concat]
    rfl
  | loop | certified =>
    simp only [form] at rows
    obtain ⟨t, there, _⟩ := rows
    exact ⟨t, there⟩

/-- A frame in a member runs a member of a site of the code. -/
theorem held (ok : ReferenceSource c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v)) :
    c.code.hasMember v = true := by
  rcases (ok.goodAt past run).roles away with none_ | ⟨_, call, _⟩ | ⟨w, tag, member, _⟩
  · rw [role] at none_; cases none_
  · rw [role] at call; cases call
  · rw [role] at tag
    cases tag
    exact member

/-- What holds of the next point of each frame away from a site. A member's
last row ends its frame. Its other rows go on inside the member or at its
return. No row away from a site launches a member. -/
theorem moves (ok : ReferenceSource c.code) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) {K : ActId → SourcePt → Prop} {old : List ActId}
    {count : Counts} {added : List (StrandId × MemberKey)}
    (outer : f.point.inside = none → ∀ q : SourcePt, q.inside = none → K f.act q)
    (inner : ∀ v fn raw, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase →
      MemberRow c.code v f ctl fn raw → ∀ q,
      (FnReads.of c.code.base.params c.code.base.source fn).Onward
        ((FnReads.of c.code.base.params c.code.base.source fn).node f.point.pos f.point.phase) q →
      q.phase ≠ memberReturnPhase → K f.act (v.next q))
    (fresh : ∀ (q : SourcePt) (a : ActId), q.caller = none → a ∉ old → firstAmong added a = false → K a q) :
    StandingFrames.LeadsAt K f count old added ctl := by
  apply StandingFrames.leadsAt_of_leadsTo
  have good := ok.goodAt past run
  have beside : f.point.inside = none → ctl.LeadsTo (K f.act)
      (fun p => ∀ a, a ∉ old → firstAmong added a = false → K a p)
      (fun p => ∀ a, a ∉ old → firstAmong added a = true → K a p) := fun none_ =>
    (own_execRow_finishes t.reach (ok.outerRow (act := f.act) good away none_) run.row).mono
      (fun q h => outer none_ q h) (fun q h a new_ other => fresh q a h.1 new_ other) (fun _ h => h.elim)
  rcases good.roles away with role | ⟨_, role, _⟩ | ⟨v, role, member, _⟩
  · exact beside (by simp [SourcePt.inside, role])
  · exact beside (by simp [SourcePt.inside, role])
  · by_cases last : f.point.phase = memberReturnPhase
    · have row := run.row
      change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
      simp only [SiteCode.rowAt, away, role, member, last, beq_self_eq_true, ↓reduceIte] at row
      have ret := own_execRow_finishes t.reach
        (v.handBack_finishes f.act (Q := fun k => k = .ret []) rfl) row
      rw [ret]
      trivial
    · obtain ⟨fn, raw, source⟩ := ok.memberRow past run step live away role last
      rw [source.control]
      exact MemberAt.liftControl (fun q lead => inner v fn raw role last source q lead.1 lead.2)
        (fun q enter a new_ other => fresh q a enter.1 new_ other) source.leads

#print axioms held
#print axioms moves
#print axioms siteStands
#print axioms good
#print axioms outerRow
#print axioms memberRow

end ReferenceSource
end Kernel

namespace Kernel.ReferenceChecks

/-- Retain the entry index even when different statements construct
identical launch arguments. -/
private theorem mappedEntry {A B E : Type} {buildEntry : A → Except E B} {xs : List A}
    {ys : List B} {j : Nat} {y : B} (done : xs.mapM buildEntry = .ok ys) (atY : ys[j]? = some y) :
    ∃ x, xs[j]? = some x ∧ buildEntry x = .ok y := by
  induction xs generalizing j ys with
  | nil =>
    rw [List.mapM_nil] at done
    cases done
    simp at atY
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    cases first : buildEntry x with
    | error => rw [first] at done; cases done
    | ok b =>
      cases rest : xs.mapM buildEntry with
      | error => rw [first, rest] at done; cases done
      | ok bs =>
        rw [first, rest] at done
        cases done
        cases j with
        | zero =>
          have same : b = y := Option.some.inj atY
          subst b
          exact ⟨x, rfl, first⟩
        | succ i => exact ih rest (j := i) atY

/-- A successful run produces exactly the slots for its source list.
This also covers a member which never takes its assignment branch. -/
theorem runEntries {c : SiteCode} {s : SourceSite} {fn : SourceFn} {pt : SourcePt}
    {act : ActId} {es : Launch.Entries SourcePt}
    (form : s.form = .run)
    (made : s.positions.mapM (siteMember c.base.params c.base.source s fn pt.inside act pt.refs) = .ok es) :
    (∀ member ∈ s.solo, ∃ j : Nat, ∃ e, es[j]? = some e ∧ s.solo[j]? = some member) ∧
    (∀ (j : Nat) e, es[j]? = some e → ∃ p, s.solo[j]? = some (SoloMember.statement s.first p) ∧
      siteMember c.base.params c.base.source s fn pt.inside act pt.refs p = .ok e) := by
  have len : es.length = s.solo.length := by
    simp [mapM_ok_length made, SourceSite.solo, form]
  constructor
  · intro member mem
    obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp mem
    have lt : j < es.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp get).1
    exact ⟨j, _, List.getElem?_eq_getElem lt, get⟩
  · intro j e entry
    obtain ⟨p, atP, created⟩ := mappedEntry made entry
    exact ⟨p, by simp [SourceSite.solo, form, atP], created⟩

#print axioms runEntries

end Kernel.ReferenceChecks

namespace Kernel

open DescribeProof.Formed SourceJoins

/-! ## The references a counted loop's launch point holds -/

/-- The point at which a counted loop launches its iterations holds only
references that the loop names. -/
def SiteCode.RangeNames (code : SiteCode) (pt : SourcePt) : Prop :=
  ∀ range refs inside, pt.caller = some (.launch (some range) refs inside) →
    ∀ fn, code.base.source.fn? pt.fn = some fn → ∀ x ∈ refs, x.1 ∈ usedRefs fn [pt.pos]

namespace SiteCode.RangeNames

variable {code : SiteCode} {pt q : SourcePt}

theorem quiet (none_ : ∀ range refs inside, pt.caller ≠ some (.launch (some range) refs inside)) :
    code.RangeNames pt := fun _ _ _ eq => (none_ _ _ _ eq).elim

theorem plain (role : pt.caller = none) : code.RangeNames pt :=
  quiet fun _ _ _ eq => by rw [role] at eq; cases eq

theorem next (v : MemberAt) (names : code.RangeNames q) : code.RangeNames (v.next q) := by
  unfold MemberAt.next
  split
  · split
    · rename_i range refs inside role
      intro range' refs' _ eq
      cases eq
      exact names _ _ _ role
    · exact quiet fun _ _ _ eq => by cases eq
  · exact quiet fun _ _ _ eq => by cases eq

theorem back (inside : Option MemberAt) (names : code.RangeNames q) : code.RangeNames (backTo inside q) := by
  cases inside with
  | none => exact names
  | some v => exact next v names

theorem onward {prm : RowParams} {fn : SourceFn} {node : FlowNode}
    (known : code.base.source.fn? pt.fn = some fn)
    (lead : (FnReads.of prm code.base.source fn).Onward node q) : code.RangeNames q := by
  intro range refs inside eq g found x mem
  have name : fn.name = pt.fn := by simpa using List.find?_some known
  rcases lead.1 with plain | ⟨_, _, launch, _, _, names⟩
  · rw [plain] at eq
    cases eq
  · rw [launch] at eq
    cases eq
    have same : q.fn = pt.fn := lead.2.1.trans name
    rw [same, known] at found
    cases found
    exact names x mem

end SiteCode.RangeNames

namespace ReferenceSource

theorem rangeRow {code : SiteCode} (ok : ReferenceSource code) {pt : SourcePt} {act : ActId}
    (good : code.Good pt) :
    RowFinishes (Control.LeadsTo code.RangeNames code.RangeNames code.RangeNames) (Code.rowAt code pt act) := by
  change RowFinishes _ (code.rowAt pt act)
  cases site : code.siteAt pt with
  | some s =>
    simp only [SiteCode.rowAt, site]
    unfold siteRow
    split
    · exact .outside _
    · split
      · rename_i form
        split
        · split
          · exact .outside _
          · rename_i ms made
            split
            · exact .outside _
            · refine .finish _ ⟨.back _ (.plain rfl), fun e he => ?_⟩
              obtain ⟨j, entry⟩ := List.mem_iff_getElem?.mp he
              obtain ⟨p, _, created⟩ := (ReferenceChecks.runEntries (c := code) form made).2 j e entry
              obtain ⟨_, _, ⟨_, _, call⟩ | own⟩ := RowReasons.siteMember_entry created
              · rw [call]
                exact .quiet fun _ _ _ eq => by cases eq
              · rw [own]
                exact .next _ (.plain rfl)
        · exact readRefs_finishes _ (fun refs => .finish _ (.quiet fun _ _ _ eq => by cases eq)) _ _
      · split
        · refine .finish _ ⟨.back _ (.plain rfl), fun e he => ?_⟩
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
          exact .next _ (.plain rfl)
        · exact .outside _
  | none =>
    cases known : code.base.source.fn? pt.fn with
    | none => exact FollowedRefs.unknown_row known trivial
    | some fn =>
      have fresh : ∀ q, code.base.source.Enters q → code.RangeNames q := fun _ h => .plain h.1
      rcases good.roles site with role | ⟨a, role, run, stage⟩ | ⟨v, role, member, _⟩
      · simp only [SiteCode.rowAt, site, role]
        have edges := SiteCode.plainEdges (code := code) (pt := pt) (a := act) (prm := code.base.params)
          rfl ok.rows ok.targets known
        have eq : { pt with caller := none } = pt := by rw [← role]
        rw [eq] at edges
        exact edges.mono fun _ h => h.mono (fun _ lead => .onward known lead) fresh (fun _ h => h.elim)
      · simp only [SiteCode.rowAt, site, role, run, ↓reduceIte]
        split
        · exact .finish _ trivial
        · rename_i on
          have entry : (pt.phase == 0) = true := by
            rcases stage with zero | returned
            · rw [zero]; decide
            · exact (on returned).elim
          simp only [entry, ↓reduceIte]
          refine memberCallRow_edges.mono fun _ h => h.mono (fun q lead => ?_) fresh (fun _ h => h.elim)
          obtain ⟨b, call⟩ := lead
          exact .quiet fun _ _ _ eq => by rw [call] at eq; cases eq
      · simp only [SiteCode.rowAt, site, role, member, ↓reduceIte]
        split
        · exact v.handBack_finishes act trivial
        · exact v.row_finishes act
            (fun _ h => MemberAt.liftControl (fun _ lead => .next v (.onward known lead)) fresh h)
            (SiteCode.plainEdges (prm := code.base.params) (code := code.marking) (pt := pt) (a := act)
              rfl ok.rows ⟨ok.targets.supplied⟩ known)

/-- Every launch point of a counted loop that is reached holds only
references that the loop names. -/
theorem ranges {c : Started SiteCode} (ok : ReferenceSource c.code) {env : Env} {m : Machine SourcePt} {L : Ledger}
    (past : Followed c env m L) (live : m.ended = none) :
    StandingFrames.On (fun _ p => c.code.RangeNames p) m := by
  induction past with
  | start =>
    intro y hy
    rw [List.mem_singleton.mp hy]
    refine StandingFrames.at_run rfl fun g hg => ?_
    rw [List.mem_singleton.mp hg]
    exact .plain c.code.entry_caller
  | @step u z R src before step ih =>
    have active : u.ended = none := by
      cases ended : u.ended with
      | none => rfl
      | some value =>
        exfalso
        cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, ended] at step
    have points := ok.good before active
    have both : StandingFrames.On (fun _ p => c.code.RangeNames p ∧ c.code.Good p) u :=
      fun y hy g hg => ⟨ih active y hy g hg, points y hy g hg⟩
    refine (StandingFrames.stepAtFrame (K' := fun _ p => c.code.RangeNames p)
      before.reached step both (fun _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.1)
      ?_).resolve_left (fun bad => bad live)
    intro g _ _ stands _ _ st _ out events control row
    have leads := own_execRow_finishes st.reach (ok.rangeRow (act := g.act) stands.2) row
    apply StandingFrames.leadsAt_of_leadsTo
    exact leads.mono (fun _ h => h) (fun _ h _ _ _ => h) (fun _ h _ _ _ => h)

#print axioms rangeRow
#print axioms ranges

end ReferenceSource
end Kernel
