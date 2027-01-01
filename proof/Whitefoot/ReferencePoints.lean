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
        OwedRows.Steady code.base.source { pt with caller := none } ∧ code.InMember v pt) := by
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
  leads : let reads := FnReads.of code.base.params code.base.source fn
    raw.LeadsTo (fun q => reads.Onward (reads.node f.point.pos f.point.phase) q ∧ q.phase ≠ memberReturnPhase)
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
      OwedRows.Steady c.code.base.source { f.point with caller := none } ∧ c.code.InMember v f.point := by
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
  have result := own_execRow_finishes (Q := fun k => ∃ raw, raw.isTail = false ∧ k = v.control f.act raw ∧
      ((_ ∧ _) ∧ _)) t.reach
    (v.row_goes f.act (fun raw tail h => ⟨raw, tail, rfl, h⟩) (finishes_and (finishes_and edges onto) quiet)) row
  obtain ⟨raw, tail, eq, ⟨leads, keeps, onto⟩, quiet⟩ := result
  refine ⟨fn, raw, known, names, inside.2.2, stands, eq, ?_, ?_⟩
  · have on := fun name args status dest => running_on run step live (name := name) (args := args)
      (status := status) (dest := dest)
    rw [eq] at on ⊢
    cases raw <;> first
      | exact trivial
      | exact False.elim quiet
      | cases tail
      | exact (on _ _ _ _ rfl).elim
  · exact together leads keeps (onto_mono (fun _ h => h.2.2.1) onto)

#print axioms good
#print axioms outerRow
#print axioms memberRow

end ReferenceSource
end Kernel
