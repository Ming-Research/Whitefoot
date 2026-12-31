module

public import Whitefoot.ReferenceReceiver

/-! # Holding the outgoing target until the member hands it back -/

@[expose] public section


namespace Kernel.ReferenceDelivery

private theorem together {P Q : Control SourcePt → Prop} {row : Row SourcePt}
    (h : RowFinishes P row) (g : RowFinishes Q row) :
    RowFinishes (fun k => P k ∧ Q k) row := by
  induction h with
  | read p k _ ih =>
    cases g with
    | read _ _ cont => exact .read p k fun x => ih x (cont x)
  | consume p k _ ih =>
    cases g with
    | consume _ _ cont => exact .consume p k fun x => ih x (cont x)
  | claim p u k _ ih =>
    cases g with
    | claim _ _ _ cont => exact .claim p u k fun x => ih x (cont x)
  | write p x row _ ih =>
    cases g with
    | write _ _ _ cont => exact .write p x row (ih cont)
  | outside why => exact .outside why
  | finish k good =>
    cases g with
    | finish _ valid => exact .finish k ⟨good, valid⟩

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {v : MemberAt} {q : SourcePt}
  {ctl : Control SourcePt} {s : SourceSite} {fn : SourceFn}

/-- Keep the phase and edge evidence on the same raw control. Two
different outgoing edges can have the same image under MemberAt.next. -/
theorem AtExit.ordinary (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase) :
    StandingFrames.LeadsAt (AtExit c.code n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  have before := ok.running past run
  have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
  obtain ⟨origin, same, _⟩ := before.1 v inside
  have member := origin.hasMember ok.rows
  obtain ⟨_, _, _, _, _, _, fn, found, _⟩ := origin
  rw [same] at found
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have stage := ReferenceControls.reached ok tested past run.live t
    (List.mem_of_find?_eq_some run.lookup) f facing v role ordinary
  let reads := FnReads.of c.code.base.params c.code.base.source fn
  let node := reads.node f.point.pos f.point.phase
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp [SiteCode.rowAt, away, role, member, ordinary] at row
  have raw : ∃ k, ctl = v.control f.act k ∧ ReferenceControls.localGo k ∧
      FlowRows.Flows reads c.code.base.source node k :=
    own_execRow_finishes (Q := fun z => ∃ k, z = v.control f.act k ∧ ReferenceControls.localGo k ∧
      FlowRows.Flows reads c.code.base.source node k) t.reach
      (v.row_finishes f.act (fun _ h => ⟨_, rfl, h⟩)
        (together (ReferenceControls.localRow ok.rows tested before.1 inside found stage)
          (SiteCode.markingFlows (pt := f.point) (a := f.act) ok.rows ok.texts found))) row
  have next : ∀ p : SourcePt, ReferenceControls.phase p.phase = true → reads.LeadsFrom node p →
      Continues ctl → AtExit c.code n (L.step c.code m (.strand t.id) n) f.act (v.next p) := by
    intro p valid lead goes w tag last
    have leaves : v.region.isPrefixOf p.pos = false := by
      cases h : v.region.isPrefixOf p.pos with
      | false => rfl
      | true =>
        simp only [MemberAt.next, h, ↓reduceIte, lead.1] at last
        rw [last] at valid
        cases valid
    simp only [MemberAt.next, leaves, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      SiteCaller.member.injEq] at tag
    subst tag
    refine Routed.exit (q := p) ok tested listed past run step live away role ordinary goes ?_ leaves
    intro w flow
    unfold flowOf at flow
    rw [found] at flow
    cases flow
    unfold RefFlow.nodeAt
    rw [RefFlow.of_reads]
    exact lead.2.2
  obtain ⟨k, eq, go, flow⟩ := raw
  rcases go with ⟨p, rfl, valid⟩ | ⟨ends, rel, p, rfl, valid⟩
  · have move : ctl = .goto (v.next p) := eq
    have result := next p valid flow (.inl ⟨_, move⟩)
    rw [move]
    exact result
  · have move : ctl = .scopeExit (ends.filter fun name => !v.isOuter name)
        (v.releases f.act ends rel) (v.next p) := eq
    have result := next p valid flow (.inr (.inr ⟨_, _, _, move⟩))
    rw [move]
    exact result

theorem AtExit.site (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (visible : c.code.visibleResume = true) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (here : c.code.siteAt f.point = some s) (form : s.form = .run) :
    StandingFrames.LeadsAt (AtExit c.code n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  cases found : c.code.base.source.fn? s.fn with
  | none =>
    simp only [SiteCode.rowAt, here, siteRow, found, execRow] at row
    cases row
  | some fn =>
    cases ready : s.ready fn f.point with
    | false =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, Bool.false_eq_true, ↓reduceIte] at row
      have prep : ∃ refs, ctl = .goto { f.point with caller := some (.launch none refs f.point.inside) } :=
        own_execRow_finishes (Q := fun k => ∃ refs,
          k = .goto { f.point with caller := some (.launch none refs f.point.inside) }) t.reach
          (readRefs_finishes (homeIn f.point.inside f.act)
            (k := fun refs => .finish (.goto { f.point with caller := some (.launch none refs f.point.inside) }))
            (fun refs => .finish _ ⟨refs, rfl⟩) (usedRefs fn s.positions) []) row
      obtain ⟨refs, rfl⟩ := prep
      show AtExit c.code n (L.step c.code m (.strand t.id) n) f.act _
      intro _ impossible
      cases impossible
    | true =>
      simp only [SiteCode.rowAt, here, siteRow, found, form, ready, ↓reduceIte] at row
      split at row
      · cases row
      · rename_i members made
        split at row
        · cases row
        · rename_i last target endsAt
          simp only [execRow] at row
          cases row
          constructor
          · have dest := destination (ok.running past run).1 run here found form ready
            intro w tag lastPhase
            exact (dest.2.2 tested visible w tag lastPhase).elim
          · intro j e entry _ _ _
            obtain ⟨p, _, created⟩ :=
              (ReferenceChecks.runEntries (c := c.code) (pt := f.point) form made).2 j e entry
            obtain ⟨pi, _, ⟨_, _, called⟩ | own⟩ := RowReasons.siteMember_entry created
            · rw [called]
              intro _ impossible
              cases impossible
            · rw [own]
              have self : p.isPrefixOf p = true := List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
              intro w tag lastPhase
              simp only [MemberAt.next, runMember, self, ↓reduceIte] at lastPhase
              cases lastPhase

#print axioms AtExit.ordinary
#print axioms AtExit.site

private theorem plain {code : SiteCode} {a : ActId} (role : q.caller = none) :
    AtExit code m L a q := by
  intro _ tag
  rw [role] at tag
  cases tag

theorem AtExit.away (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (noSite : c.code.siteAt f.point = none) :
    StandingFrames.LeadsAt (AtExit c.code n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  have before := ok.running past run
  rcases before.2.1 noSite with role | ⟨w, role⟩
  · apply StandingFrames.leadsAt_of_leadsTo
    refine own_execRow_finishes t.reach ?_ run.row
    cases known : c.code.base.source.fn? f.point.fn with
    | none => exact FollowedRefs.unknown_row (c := c.code) known trivial
    | some fn =>
      rw [show Code.rowAt c f.point f.act = c.code.rowAt f.point f.act from rfl]
      simp only [SiteCode.rowAt, noSite, role]
      have flows := SiteCode.plainFlows (code := c.code) (pt := f.point)
        (a := f.act) (prm := c.code.base.params) rfl ok.rows ok.texts known
      have eq : { f.point with caller := none } = f.point := by rw [← role]
      rw [eq] at flows
      exact flows.mono fun _ h => h.mono (fun _ lead => plain lead.1)
        (fun _ enter _ _ _ => plain enter.1) (fun _ h => h.elim)
  · by_cases last : f.point.phase = memberReturnPhase
    · have inside : f.point.inside = some w := by simp [SourcePt.inside, role]
      have member := (before.1 w inside).1.hasMember ok.rows
      apply StandingFrames.leadsAt_of_leadsTo
      refine own_execRow_finishes t.reach ?_ run.row
      rw [show Code.rowAt c f.point f.act = c.code.rowAt f.point f.act from rfl]
      simp only [SiteCode.rowAt, noSite, role, member, last, beq_self_eq_true, ↓reduceIte]
      exact w.handBack_finishes f.act trivial
    · exact AtExit.ordinary ok tested listed past run step live noSite role last

theorem AtExit.step {src : StepSource}
    (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (visible : c.code.visibleResume = true) (listed : RefersAsListed c env m L)
    (past : Followed c env m L) (before : StandingFrames.On (AtExit c.code m L) m)
    (move : stepAt c env m src = some n) (live : n.ended = none) :
    StandingFrames.On (AtExit c.code n (L.step c.code m src n)) n := by
  let present := fun (a : ActId) (p : SourcePt) =>
    ∃ y ∈ m.strands, ∃ h ∈ y.facing, h.act = a ∧ h.point = p
  have on : StandingFrames.On present m := fun y hy h hh => ⟨y, hy, h, hh, rfl, rfl⟩
  refine (StandingFrames.stepAtFrame (K' := AtExit c.code n (L.step c.code m src n))
    past.reached move on ?_ ?_ ?_).resolve_left (fun bad => bad live)
  · rintro empty _ _ ⟨y, hy, h, hh, rfl, rfl⟩
    have same : L.step c.code m src n = { L with opened := L.entered (flowOf c.code.base.params c.code.base.source) m src n } := by
      unfold Ledger.step Ledger.stepIn
      rw [ite_eq_left live, empty]
    rw [same]
    intro w role last d due
    obtain ⟨p, wait, fits⟩ := before y hy h hh w role last d due
    exact ⟨p, wait.beside past move live (by simp [empty]), fits⟩
  · rintro g frame _ _ old other ⟨y, hy, h, hh, rfl, rfl⟩
    refine AtExit.beside ok tested visible past move live hy hh old ?_ (before y hy h hh)
    intro z eq
    cases Option.some.inj (frame.symm.trans eq)
    exact other
  · intro g frame old _ id which st lookup out events control row
    subst src
    obtain ⟨key, rest, run⟩ := RefersAsListed.runningRow (c := c) (env := env) (id := id)
      (n := n) move frame lookup row
    subst id
    cases here : c.code.siteAt g.point with
    | none => exact AtExit.away ok tested listed past run move live here
    | some site =>
      have form := eq_of_beq (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp ok.rows site (List.mem_of_find?_eq_some here))).1
      exact AtExit.site (n := n) ok tested visible past run here form

#print axioms AtExit.step

end Kernel.ReferenceDelivery

namespace Kernel.ReferenceRun

open ReferenceDelivery

/-- Prove both properties together. The exit reads the listed inputs of
the preceding row. A later return reads the saved result of that exit. -/
theorem listedAndExits {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (visible : c.code.visibleResume = true) (past : Followed c env m L) (live : m.ended = none) :
    RefersAsListed c env m L ∧ StandingFrames.On (AtExit c.code m L) m := by
  induction past with
  | start =>
    refine ⟨.start c env, ?_⟩
    intro y hy g hg v role last d due
    cases due
  | @step u n R src before move ih =>
    have active : u.ended = none := by
      cases ended : u.ended with
      | none => rfl
      | some value =>
        exfalso
        cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, ended] at move
    obtain ⟨listed, exits⟩ := ih active
    refine ⟨?_, AtExit.step ok tested visible listed before exits move live⟩
    cases frame : rowFrame? u src with
    | none => exact listed.noRow before move live frame
    | some f =>
      obtain ⟨t, fs, store, evs, ctl, rfl, run, step⟩ := Followed.runningAt frame move
      cases here : c.code.siteAt f.point with
      | some site =>
        have form := eq_of_beq (Bool.and_eq_true_iff.mp
          (List.all_eq_true.mp ok.rows site (List.mem_of_find?_eq_some here))).1
        exact ok.checks.runSite listed before run step live here form
      | none =>
        apply ok.listedAway tested before listed run step live here
        intro v d role last due r mem
        have facing : f ∈ t.facing := by
          unfold Strand.facing
          rw [run.mode, run.frames]
          exact List.mem_cons_self
        obtain ⟨q, wait, facts⟩ :=
          exits t (List.mem_of_find?_eq_some run.lookup) f facing v role last d due
        refine ⟨(facts r mem).1, ?_⟩
        intro y hy g hg same
        rw [wait.2 y hy g hg same]
        exact (facts r mem).2

#print axioms listedAndExits

/-- The code supplies all checks. The history supplies the actual
initial activation, execution environment and ledger. -/
def Listings (code : SiteCode) : Prop :=
  ∀ {start : EntryStart} {formed : start.Formed} {env : Env} {m : Machine SourcePt} {L : Ledger},
    let c : Started SiteCode := ⟨code, start, formed⟩
    Followed c env m L → m.ended = none → RefersAsListed c env m L

theorem listings {code : SiteCode} (ok : ReferenceRun code)
    (tested : ReferenceControls.checked code = true) (visible : code.visibleResume = true) :
    Listings code := by
  intro start formed env m L c past live
  exact (listedAndExits (c := c) ok tested visible past live).1

namespace Listings

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
  {g : Frame SourcePt} {s : SourceSite} {x : String × List (Option ResolvedPlace)}

theorem launch (checked : Listings c.code) (past : Followed c env m L)
    (actual : LaunchingAt c env m g) (site : c.code.siteAt g.point = some s)
    (mem : x ∈ c.code.outerReferences s) :
    ∃ w, flowOf c.code.base.params c.code.base.source g.point = some w ∧
      (none ∈ x.2 ∨ ∃ q : ResolvedPlace, some q ∈ x.2 ∧ some q.toTargetPlace =
        ((L.atLaunch c.code.base.params c.code.base.source g).now w.reads g.act x.1).target.place) := by
  obtain ⟨u, prefixHistory, live, atSite⟩ := past.launchPrefix actual
  have listed := checked (start := c.start) (formed := c.formed) prefixHistory live
  obtain ⟨rooted, input⟩ := listed.launchInput atSite site mem
  exact Ledger.outerListed site rooted mem input

theorem atLedger (checked : Listings c.code)
    (actual : LaunchingAt c env m g) (site : c.code.siteAt g.point = some s)
    (mem : x ∈ c.code.outerReferences s) :
    ∃ w, flowOf c.code.base.params c.code.base.source g.point = some w ∧
      (none ∈ x.2 ∨ ∃ q : ResolvedPlace, some q ∈ x.2 ∧ some q.toTargetPlace =
        (((ledgerAt c env m).atLaunch c.code.base.params c.code.base.source g).now
          w.reads g.act x.1).target.place) :=
  launch checked (ledgerAt_followed actual.reached) actual site mem

#print axioms launch
#print axioms atLedger

end Listings
end Kernel.ReferenceRun
