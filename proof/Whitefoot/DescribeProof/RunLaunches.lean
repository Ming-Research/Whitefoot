module

public import Whitefoot.DescribeProof.StatementOpens
public import Whitefoot.DescribeProof.ViewedArrivals
public import Whitefoot.MemberSteps

/-!
# The launch of a run leaves the activation that reached it where it was (part L8, #2117)

A run is launched in one step or in two. Where its members name reference
variables declared outside it, a step before the launch reads what they are
given. Either step is of the strand that stands at the run's first statement,
by the row of the site, and leaves it there: at the point that holds the values
read, or in the frame of the first member (`launched_of`). Both are read in the
activation that reached the site, at that statement (`launched_reads`), where
no join and no atomic statement is, and no row of the statement left a value for
the next. So the run of the symbolic code that describes the strand before the
step describes it after (`described_on`).

What the state there reads of the store and the history is the same under the
names of the members that run after the step and of those before it by
`LaunchNamesKept` (#2351), the one premise `runLaunchesTaken` has beside those
of every piece.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace RunLaunches

open FrameStep StrandOrigins ReadyArrivalsProof SitePlaces StrandLocal ViewedArrivals

variable {c : SiteCode}

/-! ## What the launch makes of a statement -/

private theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The first point `q` of the member that the statement at `p` is, launched by
activation `act` from inside `inside`: of the statement, which moves no part of
a binding, and with no value given to a later row. -/
structure EntryOf (s : SourceSite) (f : SourceFn) (inside : Option MemberAt) (act : ActId) (p : SPos)
    (q : SourcePt) : Prop where
  whole : ∃ s0, stmtAt f.body p = some s0 ∧ partMove? (scopeAt f p) s0.stmt = none
  role : q = s.entry act p ∧ inside = none ∨
    ∃ w : MemberAt, q = { fn := s.fn, pos := p, caller := some (.member w) } ∧ w.fn = s.fn ∧ w.region = p ∧
      w.base = reaching inside act

theorem entry_of {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn} {inside : Option MemberAt}
    {act : ActId} {refs : List (String × Held)} {p : SPos} {e : SourcePt × List (String × Held)}
    (h : siteMember prm src s f inside act refs p = .ok e) : EntryOf s f inside act p e.1 := by
  unfold siteMember at h
  split at h
  · cases h
  · rename_i pi info
    obtain ⟨s0, at_, eq⟩ := Option.map_eq_some_iff.1 info
    split at h
    · cases h
    · rename_i whole
      have whole : partMove? (scopeAt f p) s0.stmt = none := by
        rw [← eq] at whole
        exact whole
      split at h
      · cases h
      · split at h
        · rename_i shape
          cases h
          exact ⟨⟨s0, at_, whole⟩, .inl ⟨rfl, Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp shape).1⟩⟩
        · cases h
          refine ⟨⟨s0, at_, whole⟩, .inr ⟨runMember s.fn f inside act p pi (refs.map (·.1)), ?_, rfl, rfl, rfl⟩⟩
          have within : (runMember s.fn f inside act p pi (refs.map (·.1))).region.isPrefixOf p = true :=
            List.isPrefixOf_iff_prefix.mpr (List.prefix_refl p)
          show (runMember s.fn f inside act p pi (refs.map (·.1))).next { fn := s.fn, pos := p } = _
          unfold MemberAt.next
          exact ite_eq_left within

/-- The row of a run's site goes to the point that holds what the members are
given, or launches them. -/
theorem site_finishes {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn} (fn : src.fn? s.fn = some f)
    (form : s.form = .run) (pt : SourcePt) (act : ActId) :
    RowFinishes (fun ctl =>
      (∃ refs, ctl = .goto { pt with caller := some (.launch none refs pt.inside) }) ∨
        ∃ ms next, s.positions.mapM (siteMember prm src s f pt.inside act pt.refs) = .ok ms ∧
          ctl = .overlap ms (s.launchCells prm src pt act) next) (siteRow prm src s pt act) := by
  unfold siteRow
  simp only [fn, form]
  split
  · split
    · exact .outside _
    · rename_i ms ok
      split
      · exact .outside _
      · exact .finish _ (.inr ⟨ms, _, ok, rfl⟩)
  · exact readRefs_finishes _ (fun refs => .finish _ (.inl ⟨refs, rfl⟩)) _ _

theorem rowAt_site {s : SourceSite} {pt : SourcePt} (at_ : c.siteAt pt = some s) (act : ActId) :
    (Code.rowAt c pt act : Row SourcePt) = siteRow c.base.params c.base.source s pt act := by
  show c.rowAt pt act = _
  simp only [SiteCode.rowAt, at_]

/-! ## The step -/

/-- Strand `s` stood in frame `g` at a run's first statement and is in frame `f`
after a step of the run's launch.

- `reads`: the step read what the members are given.
- `begins`: it began the members, of which the first is of that statement. -/
inductive Launched (c : SiteCode) (s : SourceSite) (fn : SourceFn) (g f : Frame SourcePt) : Prop
  | reads (refs : List (String × Held)) :
      f.point = { g.point with caller := some (.launch none refs g.point.inside) } → f.act = g.act →
      Launched c s fn g f
  | begins (e : SourcePt × List (String × Held)) :
      siteMember c.base.params c.base.source s fn g.point.inside g.act g.point.refs s.first = .ok e →
      f.point = e.1 → Launched c s fn g f

private theorem launched_own {b : Started SiteCode} {env : Env} {a n : Machine SourcePt} {s : StrandId}
    {e : List Effect} {g f : Frame SourcePt} (h : stepStrand b env a s = .next n e) (none_ : NoneTaken n)
    (ready : Ready a s g) (ready' : Ready n s f) {site : SourceSite} {fn : SourceFn}
    (at_ : b.code.siteAt g.point = some site) (form : site.form = .run)
    (fn_ : b.code.base.source.fn? site.fn = some fn) {rest : List SPos}
    (first : site.positions = site.first :: rest) : Launched b.code site fn g f := by
  obtain ⟨_, _, room⟩ := stepStrand_next_shape h
  obtain ⟨live, x, hs, active, owes, mode, callers, fr⟩ := ready
  have id : x.id = s := StepWalk.found_id hs
  obtain ⟨_, y, hy, _, _, _, below, frames⟩ := ready'
  have found : ∀ {u : Machine SourcePt} {z : Strand SourcePt}, (u.setStrand z).strand? s = some y →
      u.strands = a.strands → z.id = s → y = z := by
    intro u z hy same idz
    rw [strand?_setStrand_self u idz ((strand?_same same s).trans hs)] at hy
    exact (Option.some.inj hy).symm
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte, owes, mode] at h
  simp only [rowStep, fr] at h
  split at h
  · cases h
  rename_i store evs ctl row
  replace h : ∃ (M : Machine SourcePt) (Z : Strand SourcePt) (accs : List Access) (eff : List Effect),
      applyControl env M Z g callers ctl accs eff = .next n e ∧ M.strands = a.strands ∧ Z.id = s :=
    ⟨_, _, _, _, h, by (rw [Machine.noteClaims_strands, Machine.emit_strands]) <;> rfl, id⟩
  obtain ⟨M, Z, accs, eff, h, strands, idz⟩ := h
  have row_ : (Code.rowAt b g.point g.act : Row SourcePt) =
      siteRow b.code.base.params b.code.base.source site g.point g.act := rowAt_site at_ g.act
  rw [row_] at row
  rcases own_execRow_finishes _ (site_finishes fn_ form g.point g.act) row with ⟨refs, rfl⟩ | ⟨ms, next, ok, rfl⟩
  · simp only [applyControl] at h
    cases h
    have eq := found hy strands idz
    rw [eq] at frames
    have here := (List.cons.inj frames).1
    subst here
    exact .reads refs rfl rfl
  · rw [first, List.mapM_cons] at ok
    obtain ⟨⟨entry, args⟩, he, ok⟩ := bind_ok ok
    obtain ⟨es, _, ok⟩ := bind_ok ok
    cases ok
    simp only [applyControl] at h
    split at h
    · exfalso
      cases h
      obtain ⟨w, hw, taken⟩ := MemberStacks.startMembers_taken Z.id g.origin (M.counts g.origin).sites
        (site.launchCells b.code.base.params b.code.base.source g.point g.act) Z.reach
        (List.cons_ne_nil (entry, args) es)
        (M.setCounts g.origin { M.counts g.origin with sites := (M.counts g.origin).sites + 1 }) 0
      have not := none_ w hw
      rw [taken] at not
      cases not
    · cases h
      have eq := found hy (by
        rw [Machine.noteLaunch_strands, Machine.emit_strands, OwnStep.inOrderMembers_strands,
          OwnStep.setCounts_strands, strands]) idz
      have whole : y.frames = ReplayEffects.orderedFrames g.origin
          ((M.setCounts g.origin { M.counts g.origin with sites := (M.counts g.origin).sites + 1 }).counts
            g.origin).started ((entry, args) :: es) ++ { g with point := next } :: callers := by
        rw [eq]
        exact congrArg (· ++ { g with point := next } :: callers) (ReplayEffects.inOrder_frames g.origin _ _ _ 0)
      have here := (List.cons.inj (whole.symm.trans frames)).1
      exact .begins (entry, args) he (congrArg Frame.point here).symm

/-- A step after which the strand at a run's first statement has another record
is one of the run's launch. -/
theorem launched_of {b : Started SiteCode} {env : Env} {a n : Machine SourcePt} {from_ : StepSource}
    (reach : Reaches b env (Machine.start b) a) (step : stepAt b env a from_ = some n) (none_ : NoneTaken n)
    {s : StrandId} {g f : Frame SourcePt} (ready : Ready a s g) (ready' : Ready n s f)
    (changed : ¬ n.strand? s = a.strand? s) {site : SourceSite} {fn : SourceFn}
    (at_ : b.code.siteAt g.point = some site) (form : site.form = .run)
    (fn_ : b.code.base.source.fn? site.fn = some fn) {rest : List SPos}
    (first : site.positions = site.first :: rest) : Launched b.code site fn g f := by
  have mine : from_.concerns = s := by
    by_cases here : from_.concerns = s
    · exact here
    · have none_ := ((frameRecords (Started SiteCode) SourcePt b env a n from_ reach step).1 s (Ne.symm here)
        changed).1
      obtain ⟨_, x, hx, _⟩ := ready
      rw [hx] at none_
      cases none_
  cases from_ with
  | terminate =>
    have ended := terminate_ended step
    rw [ready'.1] at ended
    cases ended
  | host t =>
    exfalso
    have mine : t = s := mine
    subst mine
    obtain ⟨_, y, hy, _, _, mode, _⟩ := ready'
    simp only [stepAt] at step
    split at step
    · exact produce_mode step hy mode
    · cases step
  | strand t =>
    have mine : t = s := mine
    subst mine
    have by_ : stepBy b env a t = some n := step
    obtain ⟨n', e, next⟩ := stepBy_next by_
    simp only [stepBy, next] at by_
    split at by_
    · cases by_
      exact launched_own next none_ ready ready' at_ form fn_ first
    · cases by_

/-! ## The points of the launch -/

/-- A point where a run is launched is the first of the run's first statement,
and of no member that is a call. -/
theorem site_point {s : SourceSite} {pt : SourcePt} (at_ : c.siteAt pt = some s) (form : s.form = .run) :
    pt.fn = s.fn ∧ pt.pos = s.first ∧ pt.phase = 0 ∧ pt.sourcePhase = 0 ∧ pt.callAct? = none := by
  have here := List.find?_some at_
  obtain ⟨front, _⟩ := Bool.and_eq_true_iff.mp here
  obtain ⟨inFn, atPos⟩ := Bool.and_eq_true_iff.mp front
  have phase := SiteCode.siteAt_run at_ form
  refine ⟨(beq_iff_eq.mp inFn).symm, (beq_iff_eq.mp atPos).symm, phase,
    (SiteCode.siteAt_run_source at_ form).trans phase, ?_⟩
  obtain ⟨fn, pos, ph, caller⟩ := pt
  rcases caller with _ | (a | _ | _)
  · rfl
  · rw [SiteCode.no_launch] at at_
    cases at_
  · rfl
  · rfl

theorem site_between {s : SourceSite} {pt : SourcePt} (at_ : c.siteAt pt = some s) (form : s.form = .run) :
    c.between pt = false := by
  have phase := SiteCode.siteAt_run at_ form
  obtain ⟨fn, pos, ph, caller⟩ := pt
  have phase : ph = 0 := phase
  subst phase
  rcases caller with _ | (_ | _ | _) <;> rfl

private theorem statement_plain {pt : SourcePt} (uncalled : pt.callAct? = none) (source : pt.sourcePhase = 0) :
    PointReading.statement pt = { fn := pt.fn, pos := pt.pos } ∧
      SPt.of pt = { fn := pt.fn, pos := pt.pos, phase := 0 } := by
  constructor
  · simp only [PointReading.statement, uncalled, source, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  · simp only [SPt.of, uncalled, source, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem act_plain {f : Frame SourcePt} (uncalled : f.point.callAct? = none) :
    f.readAct = reaching f.point.inside f.act := by
  show f.point.callAct?.getD ((f.point.inside.map (·.base)).getD f.act) = _
  rw [uncalled]
  rfl

/-- After a step of a run's launch the strand is read where it was: in the
activation that reached the site, at the first statement's first point. -/
theorem launched_reads {s : SourceSite} {fn : SourceFn} {g f : Frame SourcePt} (at_ : c.siteAt g.point = some s)
    (form : s.form = .run) (launched : Launched c s fn g f) :
    f.readAct = g.readAct ∧ PointReading.statement f.point = PointReading.statement g.point ∧
      SPt.of f.point = SPt.of g.point ∧ f.point.caller ≠ none := by
  obtain ⟨inFn, atPos, phase, source, uncalled⟩ := site_point at_ form
  obtain ⟨statement, spt⟩ := statement_plain uncalled source
  rw [statement, spt, act_plain uncalled, inFn, atPos]
  obtain ⟨pt, act, dests, children, origin⟩ := f
  cases launched with
  | reads refs point same =>
    have point : pt = { g.point with caller := some (.launch none refs g.point.inside) } := point
    have same : act = g.act := same
    subst point
    subst same
    obtain ⟨statement', spt'⟩ := statement_plain
      (pt := { g.point with caller := some (.launch none refs g.point.inside) }) rfl phase
    refine ⟨rfl, ?_, ?_, nofun⟩
    · show PointReading.statement ({ g.point with caller := some (.launch none refs g.point.inside) } : SourcePt) = _
      rw [statement', ← inFn, ← atPos]
    · show SPt.of ({ g.point with caller := some (.launch none refs g.point.inside) } : SourcePt) = _
      rw [spt', ← inFn, ← atPos]
  | begins e made point =>
    have point : pt = e.1 := point
    subst point
    rcases (entry_of made).role with ⟨eq, outside⟩ | ⟨w, eq, _, _, base⟩
    · rw [outside]
      show PointReading.act e.1 act = _ ∧ PointReading.statement e.1 = _ ∧ SPt.of e.1 = _ ∧ e.1.caller ≠ none
      rw [eq]
      exact ⟨rfl, rfl, rfl, nofun⟩
    · show PointReading.act e.1 act = _ ∧ PointReading.statement e.1 = _ ∧ SPt.of e.1 = _ ∧ e.1.caller ≠ none
      rw [eq]
      exact ⟨base, rfl, rfl, nofun⟩

/-- After a step of a run's launch the strand is at a statement's first point. -/
theorem launched_phase {s : SourceSite} {fn : SourceFn} {g f : Frame SourcePt} (at_ : c.siteAt g.point = some s)
    (form : s.form = .run) (launched : Launched c s fn g f) : f.point.phase = 0 := by
  cases launched with
  | reads refs point _ =>
    rw [point]
    exact (site_point at_ form).2.2.1
  | begins e made point =>
    rw [point]
    rcases (entry_of made).role with ⟨eq, _⟩ | ⟨w, eq, _⟩ <;> rw [eq] <;> rfl

/-! ## The row after the step -/

private theorem whole_place (w : MemberAt) (own : ActId) (p : Place) : w.whole.place own p = p := by
  obtain ⟨r, path⟩ := p
  cases r with
  | binding a n =>
    show (if a = own then _ else _) = _
    split
    · rename_i same
      subst same
      rfl
    · rfl
  | state _ => rfl
  | constant _ => rfl
  | frozen _ => rfl
  | word _ => rfl

private theorem whole_begins {N : Root → Prop} (w : MemberAt) (own : ActId) {r : Row SourcePt}
    (h : FirstReads.Begins N r) : FirstReads.Begins N (w.whole.row own r) := by
  cases r with
  | read p k =>
    show N (w.whole.place own p).root
    rw [whole_place]
    exact h
  | consume p k mark =>
    show N (w.whole.place own p).root
    rw [whole_place]
    exact h
  | write p v n => exact True.intro
  | claim p u k => exact True.intro
  | outside why => exact True.intro
  | finish ctl => cases ctl <;> exact True.intro

/-- Where the step of a launch read what the members are given, the row takes
the result of no earlier row. -/
private theorem read_begins (names : ∀ f ∈ c.base.source.fns, FnNamesOf FirstReads.Unhashed f)
    {s : SourceSite} {pt : SourcePt} (at_ : c.siteAt pt = some s) (form : s.form = .run)
    (refs : List (String × Held)) (view : Root → Root) (act : ActId) (pos : SPos) :
    FirstReads.Begins (fun r => r ≠ .binding act (hiddenName "result" pos))
      (Code.rowAt c (SourcePt.asStatement view { pt with caller := some (.launch none refs pt.inside) }) act :
        Row SourcePt) := by
  obtain ⟨inFn, atPos, phase, _, _⟩ := site_point at_ form
  cases found : c.siteAt { pt with caller := some (.launch none refs pt.inside) } with
  | none =>
    exact absurd (by simp [form, inFn, atPos, phase])
      (List.find?_eq_none.mp found s (List.mem_of_find?_eq_some at_))
  | some s' =>
    rw [rowAt_site ((siteAt_viewed (c := c) view _).trans found)]
    exact FirstReads.launch_begins names _ _ _

/-- A run is launched at no point of its own first member. -/
private theorem own_member {s : SourceSite} (w : MemberAt) (region : w.region = s.first) :
    c.siteAt { fn := s.fn, pos := s.first, caller := some (.member w) } = none := by
  unfold SiteCode.siteAt
  rw [List.find?_eq_none]
  intro s' _ yes
  obtain ⟨front, last⟩ := Bool.and_eq_true_iff.mp yes
  have same : s'.first = s.first := beq_iff_eq.mp (Bool.and_eq_true_iff.mp front).2
  cases kind : s'.form with
  | run =>
    rw [kind] at last
    have last : ((0 : Nat) == 0 && w.region != s'.first) = true := last
    exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp last).2 (region.trans same.symm)
  | loop =>
    rw [kind] at last
    exact Bool.false_ne_true last
  | certified =>
    rw [kind] at last
    exact Bool.false_ne_true last

/-- Where a member that is no call began, its first row takes the result of no
earlier row. -/
private theorem entered_begins (names : ∀ f ∈ c.base.source.fns, FnNamesOf FirstReads.Unhashed f)
    {s : SourceSite} (hs : s ∈ c.sites) (form : s.form = .run) {rest : List SPos}
    (first : s.positions = s.first :: rest) (w : MemberAt) (fn : w.fn = s.fn) (region : w.region = s.first) :
    FirstReads.Begins (fun r => r ≠ .binding w.base (hiddenName "result" s.first))
      (c.rowAt { fn := s.fn, pos := s.first, caller := some (.member w.whole) } w.base) := by
  have run : c.inRun s.fn s.first = true := List.any_eq_true.mpr ⟨s, hs, by simp [form, first]⟩
  have has : c.hasMember w.whole = true := by
    show (c.inRun w.fn w.region || _) = true
    rw [fn, region, run]
    rfl
  have row : c.rowAt { fn := s.fn, pos := s.first, caller := some (.member w.whole) } w.base =
      w.whole.row w.base (c.marking.plainRow { fn := s.fn, pos := s.first } w.base) := by
    unfold SiteCode.rowAt
    rw [own_member w.whole region]
    show (if c.hasMember w.whole then _ else _) = _
    rw [ite_eq_left has]
    rfl
  have plain : c.marking.plainRow { fn := s.fn, pos := s.first } w.base =
      sourceRowOf c.marking.base.params c.base.source posInfo { fn := s.fn, pos := s.first } w.base := by
    unfold SiteCode.plainRow
    cases c.marking.base.source.fn? s.fn <;> rfl
  rw [row, plain]
  exact whole_begins w w.base (FirstReads.fresh_begins (prm := c.marking.base.params) (pt := { fn := s.fn, pos := s.first }) names rfl
    (fun _ _ _ _ => .inl rfl) w.base)

/-- The row at a run's first statement after a step of its launch, as the
source's statements have it, takes the result of no earlier row. -/
theorem launched_begins (names : ∀ f ∈ c.base.source.fns, FnNamesOf FirstReads.Unhashed f)
    {s : SourceSite} {fn : SourceFn} {g f : Frame SourcePt} (at_ : c.siteAt g.point = some s) (form : s.form = .run)
    {rest : List SPos} (first : s.positions = s.first :: rest) (launched : Launched c s fn g f) (view : Root → Root) :
    FirstReads.Begins
      (fun r => r ≠ .binding (f.asStatement view).readAct (hiddenName "result" (f.asStatement view).point.pos))
      (Code.rowAt c (f.asStatement view).point (f.asStatement view).act : Row SourcePt) := by
  have point_ : (f.asStatement view).point = f.point.asStatement view := rfl
  have act_ : (f.asStatement view).act = (f.point.inside.map (·.base)).getD f.act := rfl
  have reads_ : f.readAct = PointReading.act f.point f.act := rfl
  rw [frame_reads, point_, act_, reads_]
  cases launched with
  | reads refs point _ =>
    rw [point]
    exact read_begins names at_ form refs view _ _
  | begins e made point =>
    rw [point]
    rcases (entry_of made).role with ⟨eq, _⟩ | ⟨w, eq, fnEq, region, _⟩
    · rw [eq]
      exact FirstReads.member_begins (pt := s.entry g.act s.first) (caller := g.act) names rfl rfl _ "result" s.first
    · rw [eq]
      exact entered_begins names (List.mem_of_find?_eq_some at_) form first w fnEq region

/-! ## A step that keeps what a strand reads -/

section Described

variable {R : Reader} {src : SourceProgram}

/-- Where a step leaves a strand at the statement and in the activation it was
at, at no join, after a row that opens no state and starts no call, and leaves
what the state there reads as it was, the strand is described after the step as
it was before. -/
theorem described_on (formed : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (validity : ReadsTrace (R.setting src) (R.history src)) {m m0 : Machine SourcePt}
    {before : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
    (nd : (m.strands.map (·.id)).Nodup) (ready : Ready m s f) (ready0 : Ready m0 s g)
    (arrives : ∃ a ∈ stepArrivals m0 m, a.strand = s ∧ a.frame = f)
    (recorded : ∃ r, Others.recordOf R src (m0 :: before) s g.readAct = some r ∧
      PointReading.statement r.last = PointReading.statement g.point)
    (act : f.readAct = g.readAct) (stays : PointReading.statement f.point = PointReading.statement g.point)
    (spt : SPt.of f.point = SPt.of g.point) (closed : (R.symbolic src).opens (PointReading.statement g.point) = [])
    (marked : f.point.caller ≠ none) (apart : (R.symbolic src).joinOf f.point = none)
    (constants : ConstantsKept (R.setting src).toRelSetting m0.store m.store)
    (kept : R.NamesKept src m m0 before s g)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [])
    (startless : ∀ (r : StrandReach) (s0 s1 : Store) (es : List RowEvent) (entry : SourcePt)
      (args : List (String × Held)) (dest : Option Place) (next : SourcePt) (rel : Option (Owned → List ObjId)),
      execRow r (Code.rowAt (R.code src) g.point g.act) s0 [] ≠ .ok s1 es (.start entry args dest next rel))
    (described : R.StrandDescribed src m0 before s g) : R.StrandDescribed src m (m0 :: before) s f := by
  obtain ⟨inputs, traced, follow, _, started⟩ := described
  obtain ⟨arr, mem, rfl, rfl⟩ := arrives
  obtain ⟨r, record, last⟩ := recorded
  obtain ⟨r', record', entry, took, opened⟩ := SiteSteps.arrival_record nd mem (r := r)
    (by rw [act]; exact record) (stays.trans last.symm) (by rw [last]; exact closed) marked apart
  obtain ⟨entry, place, took⟩ := SiteSteps.reading_kept record record' act.symm entry took opened
  obtain ⟨settles, _, keeps⟩ := kept_reading (Z := R.ReadsRoot src m0 before arr.strand g) (c := R.symbolic src)
    (derives := R.derives src) (q := SPt.of g.point) (a := R.reading src m0 before arr.strand g)
    (a' := R.reading src m (m0 :: before) arr.strand arr.frame) (inputs := inputs)
    (fun state found => formed _ state found) entry place took ⟨kept.roots, kept.acts⟩ constants
    fun state at_ x hx p found => ⟨state, at_, x, hx, p, found, rfl⟩
  have valid : R.ValidFrom src arr.frame.readAct (SPt.of arr.frame.point) (R.reading src m0 before arr.strand g)
      (R.reading src m (m0 :: before) arr.strand arr.frame) := by
    intro st at_ x hx now
    rw [spt] at at_
    have now : (R.setting src).refValid (R.history src m.trace) (.binding arr.frame.readAct x.1) = true := now
    show (R.setting src).refValid (R.history src m0.trace) (.binding arr.frame.readAct x.1) = true
    rw [(validity m.trace _).1, act] at now
    rw [(validity m0.trace _).1, act]
    refine kept.history st at_ x hx ?_
    have whole : m.trace = (m.trace.toList.take m0.trace.size).toArray ++
        (m.trace.toList.drop m0.trace.size).toArray := by
      refine Array.ext' ?_
      rw [Array.toList_append]
      exact (List.take_append_drop _ _).symm
    rw [whole] at now
    exact (valid_since _ _ (fun e he => kept.later st at_ x hx e he) now).1
  have traced : R.Walked src arr.strand arr.frame.readAct (m0 :: before) (SPt.of arr.frame.point)
      (R.reading src m0 before arr.strand g) inputs := by
    rw [act, spt]
    exact traced
  refine ⟨inputs, .settles m _ arr.frame _ inputs (.later m _ _ _ inputs traced) (.inl ready) rfl
    (by rw [spt]; exact settles) valid took, by rw [spt]; exact keeps follow, ?_, ?_⟩
  · intro st _ v _ _
    rw [empty]
    rfl
  · intro n later g' args acts info row within
    rw [act] at row within
    rw [spt]
    refine started n later g' args acts info ?_ (inReach_within within (List.suffix_cons _ _))
    obtain ⟨⟨n', sub, changed⟩, there, mine, ran, given⟩ := row
    refine ⟨⟨n', ?_, changed⟩, there, mine, ran, given⟩
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · exfalso
      obtain ⟨_, back⟩ := List.cons.inj eq
      obtain ⟨atM0, _⟩ := List.cons.inj back
      subst atM0
      obtain rfl := ready_frame ready0 there
      obtain ⟨z, store, events, entry', dest, next', rel, _, ran⟩ := ran
      exact startless _ _ _ _ _ _ _ _ _ ran
    · exact shorter

end Described

/-! ## The named constants -/

/-- Two machines of an execution hold the same at every named constant, as the
source's statements have them. -/
theorem constants_viewed {b : Started SiteCode} (some_ : b.code.sites.isEmpty = false) {env : Env}
    {m m' : Machine SourcePt} {τ : RelSetting} (reach : Reaches b env (Machine.start b) m)
    (reach' : Reaches b env (Machine.start b) m') :
    ConstantsKept τ (m.asStatements b.code).store (m'.asStatements b.code).store := by
  intro x _ _ _
  have each : ∀ {n : Machine SourcePt}, Reaches b env (Machine.start b) n →
      (n.asStatements b.code).store.root? (.constant x) =
        (Machine.start b : Machine SourcePt).store.root? (.constant x) := by
    intro n reach
    have same : n.store.root? (.constant x) = (Machine.start b : Machine SourcePt).store.root? (.constant x) :=
      (reaches_keeps_constants reach).1 x
    have named := Store.root?_renamed (viewNames_injective n.running) n.store (.constant x)
    rw [(viewNames_rootMap n.running).constant x] at named
    rw [viewed_eq some_]
    show (n.store.renamed (viewNames n.running)).root? (.constant x) = _
    rw [named, same]
    cases held : (Machine.start b : Machine SourcePt).store.root? (.constant x) with
    | none => rfl
    | some v =>
      have owned : ∃ o, v = .owned o := by
        rcases Machine.start_root?_some held with brought | ⟨_, o, _, _, owned⟩
        · exact absurd rfl (EntryStart.Holds.ne_constant brought x)
        · exact ⟨o, owned⟩
      obtain ⟨o, rfl⟩ := owned
      rfl
  exact (each reach).trans (each reach').symm

end RunLaunches

open RunLaunches ViewedArrivals ReadyArrivalsProof in
theorem runLaunchesTaken : RunLaunchesTaken := by
  intro names accepted R w permits src env start received h free m prior so s f ready launch
  obtain ⟨m0, before, g, rfl, ready0, changed, run⟩ := launch
  obtain ⟨site, at_, form⟩ : ∃ site, (R.code src).siteAt g.point = some site ∧ site.form = .run := by
    unfold SiteCode.launchesRun at run
    cases found : (R.code src).siteAt g.point with
    | none =>
      rw [found] at run
      cases run
    | some site =>
      rw [found] at run
      exact ⟨site, rfl, beq_iff_eq.mp run⟩
  have hs : site ∈ (R.code src).sites := List.mem_of_find?_eq_some at_
  have some_ : (R.code src).sites.isEmpty = false := by
    cases all : (R.code src).sites with
    | nil =>
      rw [all] at hs
      cases hs
    | cons _ _ => rfl
  obtain ⟨fn, fn_, still, shape⟩ := h.contexts.sites site hs
  simp only [form] at shape
  obtain ⟨two, placed, entries, _⟩ := shape
  obtain ⟨rest, first⟩ := SiteEdges.positions_cons two placed
  have among : site.first ∈ site.positions := by
    rw [first]
    exact List.mem_cons_self
  obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail so.execution
  obtain ⟨f0, raw, _, rfl⟩ := ready_viewed some_ ready
  have launched := launched_of (newest_reached earlier) step so.inOrder ready0 raw changed at_ form fn_ first
  obtain ⟨act, stays, spt, role⟩ := launched_reads at_ form launched
  obtain ⟨_, stays0, spt0⟩ := point_reads (viewNames m0.running) g.point
  obtain ⟨_, stays1, spt1⟩ := point_reads (viewNames m.running) f0.point
  have viewed0 := viewed_ready some_ ready0 (site_between at_ form)
  have run0 : (R.code src).launchesRun (g.asStatement (viewNames m0.running)).point = true := by
    show ((R.code src).siteAt (g.point.asStatement (viewNames m0.running))).any _ = true
    rw [siteAt_viewed]
    exact run
  have role1 : (f0.asStatement (viewNames m.running)).point.caller ≠ none := by
    intro plain
    refine role ?_
    have plain : (f0.point.asStatement (viewNames m.running)).caller = none := plain
    unfold SourcePt.asStatement at plain
    split at plain
    · cases plain
    · cases plain
    · exact plain
  -- The statement there opens no state.
  have closed : (R.symbolic src).opens (PointReading.statement g.point) = [] := by
    obtain ⟨e, made⟩ := entries none ([], 0) [] site.first among
    obtain ⟨s0, there, whole⟩ := (entry_of made).whole
    have kind := (still (.statement site.first site.first) (by
      unfold SourceSite.solo
      rw [form]
      exact List.mem_map.mpr ⟨_, among, rfl⟩) site.first s0 (List.prefix_refl _) there).2
    obtain ⟨inFn, atPos, phase, source, uncalled⟩ := site_point at_ form
    have here : PointReading.statement g.point = { fn := site.fn, pos := site.first } := by
      rw [← inFn, ← atPos]
      simp only [PointReading.statement, uncalled, source, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [here]
    exact SiteEdges.opens_atomless h.reads fn_ rfl there kind whole
  refine described_on (Formed.accepted_wellFormed R src h.accepts h.reads h.laws) h.validity
    (viewed_nodup so.execution) ready viewed0 (viewed_arrives some_ so.execution ready changed)
    (viewed_record some_ earlier viewed0) ?_ (stays1.trans (stays.trans stays0.symm))
    (spt1.trans (spt.trans spt0.symm)) ?_ role1 (SiteEdges.joinOf_marked h.reads role1)
    (constants_viewed (b := R.started src start received) some_ (newest_reached earlier) (newest_reached so.execution))
    (names accepted R w permits src env start received h free m _ so m0 before s _ rfl viewed0 run0 changed)
    ?_ (fun r s0 s1 es entry args dest next rel ran => ?_)
    ((so.before _ (List.suffix_refl _)).1 s _ viewed0 (by
      have name := (site_point ((siteAt_viewed (c := R.code src) (viewNames m0.running) g.point).trans at_) form).1
      show ((R.code src).base.source.fn? (g.point.asStatement (viewNames m0.running)).fn).isSome = true
      rw [name, fn_]
      rfl))
  · rw [frame_reads, frame_reads]
    exact act
  · show (R.symbolic src).opens (PointReading.statement (g.point.asStatement (viewNames m0.running))) = []
    rw [stays0]
    exact closed
  · refine SitePlaces.no_slots (.inl ?_) (launched_begins
      (fun f hf => FirstReads.reads_unhashed h.reads hf) at_ form first launched (viewNames m.running))
    have start_ : f0.point.phase = 0 := launched_phase at_ form launched
    have same : (f0.point.asStatement (viewNames m.running)).phase = f0.point.phase := by
      unfold SourcePt.asStatement
      split <;> rfl
    show (f0.point.asStatement (viewNames m.running)).phase < 4
    omega
  · have viewedAt := (siteAt_viewed (c := R.code src) (viewNames m0.running) g.point).trans at_
    have ran : execRow r (Code.rowAt (R.code src) (g.point.asStatement (viewNames m0.running))
      (g.asStatement (viewNames m0.running)).act : Row SourcePt) s0 [] =
        .ok s1 es (.start entry args dest next rel) := ran
    rw [rowAt_site viewedAt] at ran
    rcases own_execRow_finishes _ (site_finishes fn_ form _ _) ran with ⟨_, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq

#print axioms runLaunchesTaken

end DescribeProof
end Kernel
