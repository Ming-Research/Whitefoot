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
theorem AtExit.away (ok : ReferenceRun c.code)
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
  refine Routed.exit (q := q) ok listed past run step live noSite role ordinary source.goes ?_ leaves
  intro w flow
  unfold flowOf at flow
  rw [source.known] at flow
  cases flow
  unfold RefFlow.nodeAt
  rw [RefFlow.of_reads]
  exact ⟨source.stands, lead.2.2⟩

/-- After a group the point of its starter is visible. An iteration of a
loop owes nothing. -/
theorem AtExit.site (ok : ReferenceRun c.code)
    (visible : c.code.visibleResume = true) (past : Followed c env m L)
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
    refine ⟨fun w tag last => ?_, fun j e entry => ?_⟩
    · exact ((destination (ok.running past run).1 run here found form ready).2.2 visible w tag last).elim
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
    have same : L.step c.code m src n =
        { L with opened := L.entered (flowOf c.code.base.params c.code.base.source) m src n } := by
      unfold Ledger.step Ledger.stepIn
      rw [ite_eq_left live, empty]
    rw [same]
    intro w role last d due
    obtain ⟨p, wait, fits⟩ := before y hy h hh w role last d due
    exact ⟨p, wait.beside past move live (by simp [empty]), fits⟩
  · rintro g frame _ _ old other ⟨y, hy, h, hh, rfl, rfl⟩
    refine AtExit.beside ok visible past move live hy hh old ?_ (before y hy h hh)
    intro z eq
    cases Option.some.inj (frame.symm.trans eq)
    exact other
  · intro g frame old _ id which st lookup out events control row
    subst src
    obtain ⟨key, rest, run⟩ := RefersAsListed.runningRow (c := c) (env := env) (id := id)
      (n := n) move frame lookup row
    subst id
    cases here : c.code.siteAt g.point with
    | none => exact AtExit.away ok listed past run move live here
    | some site => exact AtExit.site ok visible past run move live here

#print axioms AtExit.step

end Kernel.ReferenceDelivery

namespace Kernel.ReferenceRun

open ReferenceDelivery

/-- Prove both properties together. The exit reads the listed inputs of
the preceding row. A later return reads the saved result of that exit. -/
theorem listedAndExits {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (ok : ReferenceRun c.code)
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
    refine ⟨?_, AtExit.step ok visible listed before exits move live⟩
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
    (visible : code.visibleResume = true) :
    Listings code := by
  intro start formed env m L c past live
  exact (listedAndExits (c := c) ok visible past live).1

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
