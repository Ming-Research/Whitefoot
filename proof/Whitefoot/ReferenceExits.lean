module

public import Whitefoot.ReferenceReceiver

/-! # Holding the outgoing target until the member hands it back -/

@[expose] public section


namespace Kernel.ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {v : MemberAt} {q : SourcePt}
  {ctl : Control SourcePt} {s : SourceSite} {fn : SourceFn}

theorem AtExit.quiet {a : ActId} (free : L.owed a = none) : AtExit c.code m L a q :=
  fun _ _ _ d due => by rw [free] at due; cases due

private theorem plain {code : SiteCode} {a : ActId} (outer : q.inside = none) :
    AtExit code m L a q := by
  intro _ tag
  simp [SourcePt.inside, tag] at outer

/-- Keep the phase and edge evidence on the same raw control. Two
different outgoing edges can have the same image under MemberAt.next. -/
theorem AtExit.away (ok : ReferenceRun c.code) (resumes : c.code.nestedResume = true)
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (noSite : c.code.siteAt f.point = none) :
    StandingFrames.LeadsAt (AtExit c.code n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  refine ok.source.moves past run step live noSite (fun _ _ => plain) ?_
    (fun q _ role _ _ => plain (by simp [SourcePt.inside, role]))
  intro v fn raw role ordinary source q lead valid w tag last
  have name : fn.name = f.point.fn := by simpa using List.find?_some source.known
  have leaves : v.region.isPrefixOf q.pos = false := by
    cases h : v.region.isPrefixOf q.pos with
    | false => rfl
    | true =>
      have stage := (v.next_onward lead (source.name.trans name.symm) h).2.2.2.1
      exact (valid (stage.symm.trans last)).elim
  simp only [MemberAt.next, leaves, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
    SiteCaller.member.injEq] at tag
  subst tag
  refine Routed.exit (q := q) ok resumes listed past run step live noSite role ordinary ?_ leaves
  intro w flow
  unfold flowOf at flow
  rw [source.known] at flow
  cases flow
  unfold RefFlow.nodeAt
  rw [RefFlow.of_reads]
  exact ⟨source.stands, lead.2.2⟩

/-- After the launch of a group the starter keeps the record of each name that no
member of the group hands back, with what the launch leaves of it. -/
theorem starterRecord {w : RefFlow} {node : FlowNode} {r : String}
    (ok : ReferenceRun c.code) (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) (found : c.code.base.source.fn? s.fn = some fn)
    (table : w = RefFlow.of (.of c.code.base.params c.code.base.source fn))
    (ready : s.form = .run → s.ready fn f.point = true) (resume : w.resume s = some node)
    (noWriter : ∀ member ∈ s.solo, r ∉ w.reads.outputs member)
    (closed : w.closed = true) (inside : f.point.inside = some v) (bound : r ∈ v.bound) :
    ∃ e, (L.step c.code m (.strand t.id) n).refs f.act r = some e ∧ e.target ∈ w.at_ node r := by
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have present := List.mem_of_find?_eq_some run.lookup
  have rooted := (listed t present f facing).1
  obtain ⟨name, launch, calls, ends⟩ := siteNode here rooted w
  have initial : flowOf c.code.base.params c.code.base.source f.point = some w := by
    unfold flowOf
    rw [← name, found, table]
    rfl
  have transfer : w.transfers s = true := by
    rw [table] at closed ⊢
    exact ((ok.checks.atSite (List.mem_of_find?_eq_some here) found).2.2.1 closed).1
  have stands : ∃ t, stmtAt w.reads.f.body f.point.pos = some t := by
    rw [table, RefFlow.of_reads]
    exact ok.source.siteStands here found
  have known := (listed.running past run calls ends initial closed r).resolve_right
    fun unused => (unused.excludes stands).2.2 v inside bound
  rw [launch] at known
  have pass := RefFlow.transfers.unchanged (now := L.now w.reads f.act) transfer
    resume noWriter known
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  have alive : f.act ∈ m.store.acts := by
    apply (FrameReach.struct_reaches past.reached).alive t present
    apply List.mem_append_left
    simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
    exact List.mem_cons_self
  have crosses : L.row c.code w f m.store = L.leave w f := by
    apply Ledger.launched here
    rw [table]
    simpa only [RefFlow.of_reads, FnReads.of] using ready
  refine ⟨w.leaves s.launchNode (L.now w.reads f.act) r, ?_, pass⟩
  simp only [Ledger.step, Ledger.stepIn, live, frame, initial, alive, ↓reduceIte, crosses, Ledger.leave, launch]

/-- After a group the point of its starter is visible, or its member hands on
what the group leaves. An iteration of a loop owes nothing. -/
theorem AtExit.site (ok : ReferenceRun c.code) (resumes : c.code.nestedResume = true)
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (here : c.code.siteAt f.point = some s) :
    StandingFrames.LeadsAt (AtExit c.code n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl := by
  refine SiteCode.siteMoves run here ?_ ?_ ?_
  · intro refs _ _ _ impossible
    cases impossible
  · intro fn es cells q found form ready made eq _
    subst eq
    refine ⟨fun w tag last d due r out => ?_, fun j e entry => ?_⟩
    · have facing : f ∈ t.facing := by
        unfold Strand.facing
        rw [run.mode, run.frames]
        exact List.mem_cons_self
      have present := List.mem_of_find?_eq_some run.lookup
      have alive : f.act ∈ m.store.acts := by
        apply (FrameReach.struct_reaches past.reached).alive t present
        apply List.mem_append_left
        simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
        exact List.mem_cons_self
      have before := Ledger.owedBefore alive due
      have actual := ok.running past run
      obtain ⟨v, inside, mem, name, grouped, parent, index, region, g, found', names, _⟩ :=
        Routed.reached ok resumes past run.live t present f facing d before
      obtain ⟨y, atY, owner⟩ := actual.2 d before
      cases Option.some.inj (inside.symm.trans atY)
      have dest := destination actual.1 run here found form ready
      have fnEq : d.site.fn = s.fn := name.trans (actual.1.enclosing here form v inside).2.1
      rw [fnEq, found] at found'
      cases Option.some.inj found'
      have hands := (dest.2.2 resumes v ((launched_inside run here found form ready).trans inside) d.site mem
        fnEq grouped parent (List.mem_of_getElem? index) region).resolve_left
          (fun visible => visible w tag last) r (names ▸ out)
      have hands' := hands
      obtain ⟨node, resume, _⟩ := (Option.any_eq_true _ _).mp hands'
      by_cases writer : ∃ member ∈ s.solo,
          r ∈ (FnReads.of c.code.base.params c.code.base.source fn).outputs member
      · obtain ⟨member, inSolo, output⟩ := writer
        obtain ⟨j, e, entry, source⟩ :=
          (ReferenceChecks.runEntries (c := c.code) (pt := f.point) form made).1 member inSolo
        have indexed : s.solo[if s.form == .run then j else 0]? = some member := by
          simpa only [form, beq_self_eq_true, ↓reduceIte] using source
        obtain ⟨u, pending⟩ :=
          (ok.checks.startWriter past run step live entry here found indexed (fun _ => ready) output).1
        obtain ⟨_, wait, debt, name, _⟩ := pending.facts
        exact .inr ⟨_, _, u, wait, debt, rfl, name⟩
      · obtain ⟨e, record, target⟩ := starterRecord (n := n) ok listed past run live here found rfl
          (fun _ => ready) resume (fun member inSolo output => writer ⟨member, inSolo, by
            rw [RefFlow.of_reads] at output
            exact output⟩)
          ((ok.checks.atSite mem (by rw [fnEq]; exact found)).2.2.2 parent (List.mem_of_getElem? index) r
            (names ▸ out)) inside (owner.2.1.symm ▸ out)
        exact .inl ⟨e, record, .passed (by rw [fnEq]; exact found) index hands resume target⟩
    · obtain ⟨p, _, created⟩ :=
        (ReferenceChecks.runEntries (c := c.code) (pt := f.point) form made).2 j e entry
      obtain ⟨pi, _, ⟨_, _, called⟩ | own⟩ := RowReasons.siteMember_entry created
      · rw [called]
        exact plain rfl
      · rw [own]
        have self : p.isPrefixOf p = true := List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
        intro w tag lastPhase
        simp only [MemberAt.next, runMember, self, ↓reduceIte] at lastPhase
        cases lastPhase
  · intro fn es cells pi a found form info eq
    subst eq
    have solo := SourceSite.solo_loop form
    have origin := ok.checks.loopOrigin (List.mem_of_find?_eq_some here) found solo info f.point.inside f.act
      (f.point.refs.map (·.1))
    have other : (s.form == .run) = false := beq_eq_false_iff_ne.mpr form
    refine ⟨?_, fun j e entry _ => .quiet (Ledger.owesNothing past run step live entry here found
      (by simp only [solo, other, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero]) origin.1)⟩
    cases inside : f.point.inside with
    | none => exact plain rfl
    | some v =>
      have data := List.find?_some here
      simp only [Bool.and_eq_true, beq_iff_eq] at data
      have within : v.region.isPrefixOf s.first = true := by
        rw [data.1.2]
        exact List.isPrefixOf_iff_prefix.mpr ((ok.running past run).1 v inside).2.2.1
      intro w tag last
      simp only [backTo, MemberAt.next, within, ↓reduceIte] at last
      exact absurd last (by decide)

#print axioms AtExit.away
#print axioms AtExit.site

theorem AtExit.step {src : StepSource}
    (ok : ReferenceRun c.code)
    (resumes : c.code.nestedResume = true) (listed : RefersAsListed c env m L)
    (past : Followed c env m L) (before : StandingFrames.On (AtExit c.code m L) m)
    (move : stepAt c env m src = some n) (live : n.ended = none) :
    StandingFrames.On (AtExit c.code n (L.step c.code m src n)) n := by
  let present := fun (a : ActId) (p : SourcePt) =>
    ∃ y ∈ m.strands, ∃ h ∈ y.facing, h.act = a ∧ h.point = p
  have on : StandingFrames.On present m := fun y hy h hh => ⟨y, hy, h, hh, rfl, rfl⟩
  refine (StandingFrames.stepAtFrame (K' := AtExit c.code n (L.step c.code m src n))
    past.reached move on ?_ ?_ ?_).resolve_left (fun bad => bad live)
  · rintro empty _ _ ⟨y, hy, h, hh, rfl, rfl⟩
    have same : L.step c.code m src n =
        { L with opened := L.entered (flowOf c.code.base.params c.code.base.source) m src n } := by
      unfold Ledger.step Ledger.stepIn
      rw [ite_eq_left live, empty]
    rw [same]
    intro w role last d due
    intro r out
    rcases before y hy h hh w role last d due r out with settled | ⟨b, e, u, wait, rest⟩
    · exact .inl settled
    · exact .inr ⟨b, e, u, wait.beside past.reached move live (by simp [empty]), rest⟩
  · rintro g frame _ _ old other ⟨y, hy, h, hh, rfl, rfl⟩
    refine AtExit.beside ok resumes past move live before hy hh old ?_
    intro z eq
    cases Option.some.inj (frame.symm.trans eq)
    exact other
  · intro g frame old _ id which st lookup out events control row
    subst src
    obtain ⟨key, rest, run⟩ := RefersAsListed.runningRow (c := c) (env := env) (id := id)
      (n := n) move frame lookup row
    subst id
    cases here : c.code.siteAt g.point with
    | none => exact AtExit.away ok resumes listed past run move live here
    | some site => exact AtExit.site ok resumes listed past run move live here

#print axioms AtExit.step

end Kernel.ReferenceDelivery

namespace Kernel.ReferenceRun

open ReferenceDelivery

/-- Prove both properties together. The exit reads the listed inputs of
the preceding row. A later return reads the saved result of that exit. -/
theorem listedAndExits {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (ok : ReferenceRun c.code)
    (resumes : c.code.nestedResume = true) (past : Followed c env m L) (live : m.ended = none) :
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
    refine ⟨?_, AtExit.step ok resumes listed before exits move live⟩
    cases frame : rowFrame? u src with
    | none => exact listed.noRow before move live frame
    | some f =>
      obtain ⟨t, fs, store, evs, ctl, rfl, run, step⟩ := Followed.runningAt frame move
      cases here : c.code.siteAt f.point with
      | some site => exact ok.checks.siteStep ok.source listed before run step live here
      | none =>
        apply ok.listedAway before listed run step live here
        intro v d role last due r mem
        have facing : f ∈ t.facing := by
          unfold Strand.facing
          rw [run.mode, run.frames]
          exact List.mem_cons_self
        have present := List.mem_of_find?_eq_some run.lookup
        obtain ⟨record, saved, settles, sent⟩ :=
          AtExit.sends ok resumes before run (exits t present f facing) role last due mem
        obtain ⟨_, _, _, _, _, _, _, _, fn, found, _, _, q, wait, dest, _⟩ :=
          Routed.reached ok resumes before run.live t present f facing d due
        obtain ⟨_, _, node, lookup, _, resume, target, _⟩ := settles
        rw [found] at lookup
        cases Option.some.inj lookup
        refine ⟨sent, wait.fits dest ⟨resume, ?_⟩⟩
        unfold Ledger.now
        rw [saved]
        exact target

#print axioms listedAndExits

/-- The code supplies all checks. The history supplies the actual
initial activation, execution environment and ledger. -/
def Listings (code : SiteCode) : Prop :=
  ∀ {start : EntryStart} {formed : start.Formed} {env : Env} {m : Machine SourcePt} {L : Ledger},
    let c : Started SiteCode := ⟨code, start, formed⟩
    Followed c env m L → m.ended = none → RefersAsListed c env m L

theorem listings {code : SiteCode} (ok : ReferenceRun code)
    (resumes : code.nestedResume = true) :
    Listings code := by
  intro start formed env m L c past live
  exact (listedAndExits (c := c) ok resumes past live).1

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
