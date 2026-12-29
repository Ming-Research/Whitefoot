import Whitefoot.DescribeProof.Entries
import Whitefoot.ConcurrencyProof.PlainPoints
import Whitefoot.SafetyProof
import Whitefoot.SourceLaunches
import Whitefoot.SourceArguments
import Whitefoot.DescribeStatements

/-!
# The rows an execution runs where a site's members are calls (part L8)

A member that is a call is read in the activation that reached its site, and
the proofs of the steps of a site are of such members. What they take of the
rows an execution runs is `SourceRows`: outside a member's call a row goes on
outside one, or launches a site whose members are all calls (`Launch`), and at a
member's call it makes the call or returns.

It holds of every execution of a code whose sites are of calls alone
(`SourceRows.of_calls`), whatever its bodies are. Of a code with any other site
it holds because a row that begins a site realizes no node (`plainPoints`), so
no site is launched at all (`SourceRows.of_real`). Once a body has a node for a
site (#2143) the second ground is gone: `MemberFrames.lean` says of every member
what stands below it, and `EveryViewed` what is said of the arrivals there.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel

namespace DescribeProof

namespace MemberStacks

open RowReasons SourceJoins

variable {c : SiteCode} {env : Env}

/-! ## The points of a member's call -/

/-- The caller of a member's point that is read in another activation. -/
theorem called_role {pt : SourcePt} {act : ActId} (called : pt.callAct? = some act) :
    pt.caller = some (.call act) := by
  unfold SourcePt.callAct? at called
  split at called
  · rename_i role
    cases called
    exact role
  · cases called

theorem uncalled_of_plain {pt : SourcePt} (plain : pt.caller = none) : pt.callAct? = none := by
  simp only [SourcePt.callAct?, plain]

theorem uncalled_of_bare {pt : SourcePt} (bare : Bare c pt) : pt.callAct? = none := by
  rcases bare with plain | ⟨_, _, role, _⟩
  · exact uncalled_of_plain plain
  · simp only [SourcePt.callAct?, role]

/-- The row of a member's returning point returns no result. -/
theorem return_row {pt : SourcePt} {caller act : ActId} {r : StrandReach} {before after : Store}
    {events : List RowEvent} {ctl : Control SourcePt} (member : pt.callAct? = some caller)
    (returns : pt.returnsMember = true)
    (run : execRow r (Code.rowAt c pt act) before [] = .ok after events ctl) :
    after = before ∧ events = [] ∧ ctl = .ret [] := by
  obtain ⟨fn, pos, phase, who⟩ := pt
  have role : who = some (.call caller) := called_role member
  subst role
  have site := c.no_launch fn pos phase caller
  cases here : c.inRun fn pos with
  | false =>
    have row : (Code.rowAt c { fn, pos, phase, caller := some (.call caller) } act : Row SourcePt) =
        .outside "a member entry without its site" := by
      show c.rowAt _ act = _
      simp [SiteCode.rowAt, site, here, sourceRowOf, sourceRowWith]
    rw [row] at run
    cases run
  | true =>
    have row : (Code.rowAt c { fn, pos, phase, caller := some (.call caller) } act : Row SourcePt) =
        .finish (.ret []) := by
      show c.rowAt _ act = _
      simp [SiteCode.rowAt, site, here, returns]
    rw [row] at run
    cases run
    exact ⟨rfl, rfl, rfl⟩

/-! ## A launch of calls -/

/-- Each statement of a site is launched as a call read in the activation that
reached the site. -/
def Made (c : SiteCode) (s : SourceSite) : Prop :=
  ∀ p ∈ s.positions, ∃ g act refs args, c.base.source.fn? s.fn = some g ∧
    siteMember c.base.params c.base.source s g none act refs p = .ok (s.entry act p, args)

/-- What a row that launches a site of calls leaves: the members at the entries
of the site's statements, and the starter where the last one goes on. -/
structure Launch (c : SiteCode) (act : ActId) (ms : List (SourcePt × List (String × Held)))
    (next : SourcePt) (s : SourceSite) (g : SourceFn) (last : SPos) (target : Arrival) : Prop where
  site : s ∈ c.sites
  form : s.form = .run
  made : Made c s
  points : ms.map Prod.fst = s.positions.map (s.entry act)
  fn : c.base.source.fn? s.fn = some g
  final : s.positions.getLast? = some last
  follows : followingWith g.body last = some target
  next_ : next = { fn := s.fn, pos := (stmtContinuation posInfo g last target).1.1,
                   phase := (stmtContinuation posInfo g last target).1.2 }

/-- What the proofs of a site's steps take of the rows an execution runs. -/
structure SourceRows (b : Started SiteCode) (env : Env) : Prop where
  plain : ∀ {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {store : Store}
      {events : List RowEvent} {ctl : Control SourcePt}, RunningFrame b env m s st f → f.point.callAct? = none →
    execRow st.reach (Code.rowAt b f.point f.act) m.store [] = .ok store events ctl →
      (ctl.Settled (fun q => q.callAct? = none) ∧ ctl.Straight) ∨
        ∃ ms cells next s g last target, ctl = .overlap ms cells next ∧ b.code.siteAt f.point = some s ∧
          f.point.inside = none ∧ Launch b.code f.act ms next s g last target
  member : ∀ {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {store : Store}
      {events : List RowEvent} {ctl : Control SourcePt} {caller : ActId}, RunningFrame b env m s st f →
    f.point.callAct? = some caller →
    execRow st.reach (Code.rowAt b f.point f.act) m.store [] = .ok store events ctl →
      ctl = .ret [] ∨ ∃ entry args g,
        ctl = .call entry args [] (memberReturn b.code.base.params g f.point.fn f.point.pos caller) ∧
        entry.callAct? = none ∧ b.code.MemberCallee f.point g

/-- `SourceRows` of the rows whose steps an execution took on its way to
`last`. The row a strand of `last` would execute next is none of them, so
nothing is asked of an outgoing row. A launch is one of the two forms
`plain` admits: it need not realize a node. -/
structure SourceRowsTo (b : Started SiteCode) (env : Env) (last : Machine SourcePt) : Prop where
  plain : ∀ {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {store : Store}
      {events : List RowEvent} {ctl : Control SourcePt}, StepTaken b env last m s → RunningFrame b env m s st f →
    f.point.callAct? = none →
    execRow st.reach (Code.rowAt b f.point f.act) m.store [] = .ok store events ctl →
      (ctl.Settled (fun q => q.callAct? = none) ∧ ctl.Straight) ∨
        ∃ ms cells next s g last target, ctl = .overlap ms cells next ∧ b.code.siteAt f.point = some s ∧
          f.point.inside = none ∧ Launch b.code f.act ms next s g last target
  member : ∀ {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {store : Store}
      {events : List RowEvent} {ctl : Control SourcePt} {caller : ActId}, StepTaken b env last m s →
    RunningFrame b env m s st f → f.point.callAct? = some caller →
    execRow st.reach (Code.rowAt b f.point f.act) m.store [] = .ok store events ctl →
      ctl = .ret [] ∨ ∃ entry args g,
        ctl = .call entry args [] (memberReturn b.code.base.params g f.point.fn f.point.pos caller) ∧
        entry.callAct? = none ∧ b.code.MemberCallee f.point g

/-- Rows known of every execution are known of the steps taken. -/
theorem SourceRows.to {b : Started SiteCode} (h : SourceRows b env) (last : Machine SourcePt) : SourceRowsTo b env last :=
  ⟨fun _ => h.plain, fun _ => h.member⟩

/-! ## A code whose sites are of calls -/

/-- Each site of a code is a run of calls. -/
def CallRuns (c : SiteCode) : Prop :=
  ∀ s ∈ c.sites, s.form = .run ∧ ∀ f, c.base.source.fn? s.fn = some f → ∀ p ∈ s.positions, ∀ pi,
    posInfo f p = some pi → callStatement c.base.params c.base.source pi.stmt = true

/-- A call launched outside any member is entered in the activation that
launches it. -/
private theorem call_entry {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn} {act : ActId}
    {refs : List (String × Held)} {p : SPos} {e : SourcePt × List (String × Held)} {pi : PosInfo}
    (h : siteMember prm src s f none act refs p = .ok e) (info : posInfo f p = some pi)
    (called : callStatement prm src pi.stmt = true) : e.1 = s.entry act p := by
  unfold siteMember at h
  split at h
  · cases h
  · rename_i pi' info'
    obtain rfl : pi = pi' := Option.some.inj (info.symm.trans info')
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          rfl
        · rename_i other
          exact absurd (Bool.and_eq_true_iff.mpr ⟨rfl, called⟩) other

private theorem mapM_points {f : SPos → Except String (SourcePt × List (String × Held))} {h : SPos → SourcePt} :
    ∀ {ps : List SPos} {ms : List (SourcePt × List (String × Held))}, ps.mapM f = .ok ms →
      (∀ p ∈ ps, ∀ e, f p = .ok e → e.1 = h p) → ms.map Prod.fst = ps.map h
  | [], ms, ok, _ => by
    rw [List.mapM_nil] at ok
    cases ok
    rfl
  | p :: ps, ms, ok, each => by
    rw [List.mapM_cons] at ok
    obtain ⟨e, he, ok⟩ := SiteCode.bind_ok ok
    obtain ⟨es, hes, ok⟩ := SiteCode.bind_ok ok
    cases ok
    rw [List.map_cons, List.map_cons, each p List.mem_cons_self e he,
      mapM_points hes fun q hq => each q (List.mem_cons_of_mem _ hq)]

private theorem launch_of (calls : CallRuns c) (formed : SitesFormed c) {pt : SourcePt} {act : ActId}
    {s : SourceSite} (site : c.siteAt pt = some s) (outside : pt.inside = none) {r : StrandReach}
    {before after : Store} {events : List RowEvent} {ms : List (SourcePt × List (String × Held))}
    {cells : List Cell} {next : SourcePt}
    (run : execRow r (siteRow c.base.params c.base.source s pt act) before [] =
      .ok after events (.overlap ms cells next)) :
    ∃ g last target, Launch c act ms next s g last target := by
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  obtain ⟨form, each⟩ := calls s hs
  obtain ⟨f, fn, _, sound⟩ := formed s hs
  simp only [form] at sound
  have each := each f fn
  unfold siteRow at run
  simp only [fn, form, outside] at run
  split at run
  rotate_left
  · exact (own_execRow_finishes (Q := fun ctl => ∀ ms cells next, ctl ≠ .overlap ms cells next) r
      (readRefs_finishes _ (fun _ => .finish _ (by intro _ _ _ no; cases no)) _ _) run _ _ _ rfl).elim
  split at run
  · cases run
  rename_i entries ok
  split at run
  · cases run
  rename_i last target final
  obtain ⟨p, hp, found⟩ := Option.bind_eq_some_iff.mp final
  obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  have info : ∀ q ∈ s.positions, ∃ pi, posInfo f q = some pi := fun q hq => by
    obtain ⟨e, he⟩ := sound.2.2.1 none act [] q hq
    obtain ⟨pi, info, _⟩ := siteMember_entry he
    exact ⟨pi, info⟩
  have called : (posInfo f last).any (fun pi => callStatement c.base.params c.base.source pi.stmt) = true := by
    have mem := List.mem_of_getLast? hp
    obtain ⟨pi, info⟩ := info last mem
    rw [info]
    exact each last mem pi info
  cases run
  refine ⟨f, last, target, hs, form, fun q hq => ?_, mapM_points ok fun q hq e he => ?_, fn, hp, ht, ?_⟩
  · obtain ⟨⟨entry, args⟩, he⟩ := sound.2.2.1 none act [] q hq
    obtain ⟨pi, info⟩ := info q hq
    have at_ : entry = s.entry act q := call_entry he info (each q hq pi info)
    subst at_
    exact ⟨f, act, [], args, fn, he⟩
  · obtain ⟨pi, info⟩ := info q hq
    exact call_entry he info (each q hq pi info)
  · simp only [backTo, called, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- A point an execution of such a code reaches: no point of a member that is
no call. -/
private def CallPoint (c : SiteCode) (pt : SourcePt) : Prop :=
  c.Good pt ∧ (Bare c pt ∨ ∃ act, pt.caller = some (.call act))

private theorem settled_mono {G G' : SourcePt → Prop} (more : ∀ p, G p → G' p) {ctl : Control SourcePt}
    (h : ctl.Settled G) : ctl.Settled G' := by
  cases ctl with
  | call _ _ _ _ | start _ _ _ _ _ => exact ⟨more _ h.1, more _ h.2⟩
  | overlap _ _ _ => exact ⟨fun e he => more _ (h.1 e he), more _ h.2⟩
  | atomicBegin _ _ _ => exact ⟨h.1, more _ h.2⟩
  | ret _ | endExecution _ _ _ _ => exact True.intro
  | close _ _ _ | input _ _ => exact h.elim
  | _ => exact more _ h

private theorem settled_and {G G' : SourcePt → Prop} {ctl : Control SourcePt} (h : ctl.Settled G)
    (h' : ctl.Settled G') : ctl.Settled fun p => G p ∧ G' p := by
  cases ctl with
  | call _ _ _ _ | start _ _ _ _ _ => exact ⟨⟨h.1, h'.1⟩, ⟨h.2, h'.2⟩⟩
  | overlap _ _ _ => exact ⟨fun e he => ⟨h.1 e he, h'.1 e he⟩, ⟨h.2, h'.2⟩⟩
  | atomicBegin _ _ _ => exact ⟨h.1, ⟨h.2, h'.2⟩⟩
  | ret _ | endExecution _ _ _ _ => exact True.intro
  | close _ _ _ | input _ _ => exact h.elim
  | _ => exact ⟨h, h'⟩

variable {ty : SourceTyping}

/-- Outside any member a row goes on outside any, or launches a site of calls. -/
private theorem bare_row (calls : CallRuns c) (accepts : sourceRejections c.base.params c.base.source ty = [])
    (formed : SitesFormed c) (texts : ReaderTexts c.base.params c.base.source)
    (once : ty.SettlesAsRows c.base.params c.base.source) {pt : SourcePt} {act : ActId}
    {r : StrandReach} {before after : Store} {events : List RowEvent} {ctl : Control SourcePt} (good : c.Good pt)
    (bare : Bare c pt) (run : execRow r (Code.rowAt c pt act) before [] = .ok after events ctl) :
    (ctl.Settled (Bare c) ∧ ctl.Straight) ∨
      ∃ ms cells next s g last target, ctl = .overlap ms cells next ∧ c.siteAt pt = some s ∧
        pt.inside = none ∧ Launch c act ms next s g last target := by
  cases site : c.siteAt pt with
  | none =>
    have plain : pt.caller = none := by
      rcases bare with plain | ⟨_, _, _, launched⟩
      · exact plain
      · rw [site] at launched
        cases launched
    have row : (Code.rowAt c pt act : Row SourcePt) = c.plainRow pt act := by
      show c.rowAt pt act = _
      simp only [SiteCode.rowAt, site, plain]
    rw [row] at run
    refine .inl ⟨(plainRow_ends texts plain (fun _ _ _ fn info rows =>
      rows_stand accepts texts once (good_steady good plain) fn info rows) act).exec run, ?_⟩
    exact own_execRow_finishes r (c.plainRow_finishes pt act (sourceRowWith_straight _ _ _ _ _ _)
      (fun _ => True.intro) fun _ _ _ _ => True.intro) run
  | some s =>
    have outside : pt.inside = none := by
      rcases bare with plain | ⟨_, _, role, _⟩
      · simp only [SourcePt.inside, plain]
      · simp only [SourcePt.inside, role]
    have row : (Code.rowAt c pt act : Row SourcePt) = siteRow c.base.params c.base.source s pt act := by
      show c.rowAt pt act = _
      simp only [SiteCode.rowAt, site]
    rw [row] at run
    rcases own_execRow_finishes r (siteRow_controls site act) run with ⟨ms, cells, next, rfl⟩ | ⟨refs, rfl, there⟩
    · obtain ⟨g, last, target, launch⟩ := launch_of calls formed site outside run
      exact .inr ⟨ms, cells, next, s, g, last, target, rfl, rfl, outside, launch⟩
    · refine .inl ⟨?_, True.intro⟩
      rw [outside] at there ⊢
      exact .inr ⟨_, refs, rfl, there⟩

/-- A member's row makes its statement's call or returns. -/
theorem call_row (accepts : sourceRejections c.base.params c.base.source ty = [])
    (texts : ReaderTexts c.base.params c.base.source)
    (once : ty.SettlesAsRows c.base.params c.base.source) {pt : SourcePt} {caller act : ActId} {r : StrandReach}
    {before after : Store} {events : List RowEvent} {ctl : Control SourcePt} (good : c.Good pt)
    (role : pt.caller = some (.call caller))
    (run : execRow r (Code.rowAt c pt act) before [] = .ok after events ctl) :
    ctl = .ret [] ∨ ∃ entry args g, ctl = .call entry args [] (memberReturn c.base.params g pt.fn pt.pos caller) ∧
      entry.caller = none ∧ c.MemberCallee pt g := by
  have called : pt.callAct? = some caller := by simp only [SourcePt.callAct?, role]
  unfold SiteCode.Good at good
  simp only [role] at good
  rcases good.1 with entry | returned
  · obtain ⟨g, to_, args, dests, next, rfl, callee, plain⟩ := c.member_execRow role entry run
    refine .inr ⟨to_, args, g, rfl, ?_, callee⟩
    have none_ : (PointReading.statement pt).caller = none := by
      simp [PointReading.statement, called]
    have begins : (PointReading.statement pt).phase = 0 := by
      simp [PointReading.statement, called, entry, discardPhase]
    have steady : Steady c.base.source (PointReading.statement pt) :=
      ⟨none_, by rw [begins]; show (0 : Nat) ≠ 10; decide, fun _ _ => .begin (.inl begins)⟩
    have ends := (sourceRowWith_ends (mk := fun q _ => q) (G := fun q : SourcePt => q.caller = none)
      texts (fun _ _ h => h) posInfo none_ (rows_stand accepts texts once steady) caller).exec plain
    exact ends.1
  · exact .inl (return_row called returned run).2.2

variable {b : Started SiteCode}

private theorem rows_run (calls : CallRuns b.code) (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) :
    SourceStops.RowsRunSettled b env (CallPoint b.code) := by
  intro m s st f store events k _ ⟨good, point⟩ row
  refine settled_and (((siteCode_rowsSettle accepts formed (sitesFollow_of_formed formed) texts once).rows
    f.point f.act good).exec row) ?_
  rcases point with bare | ⟨a, role⟩
  · rcases bare_row calls accepts formed texts once good bare row with
      ⟨settled, _⟩ | ⟨ms, cells, next, s, g, last, target, rfl, _, _, launch⟩
    · exact settled_mono (fun _ => .inl) settled
    · refine ⟨fun e he => .inr ?_, .inl (.inl ?_)⟩
      · have there : e.1 ∈ ms.map Prod.fst := List.mem_map.mpr ⟨e, he, rfl⟩
        rw [launch.points] at there
        obtain ⟨p, _, eq⟩ := List.mem_map.mp there
        exact ⟨f.act, by rw [← eq]; rfl⟩
      · rw [launch.next_]
  · rcases call_row accepts texts once good role row with rfl | ⟨entry, args, g, rfl, plain, _⟩
    · exact True.intro
    · exact ⟨.inl (.inl plain), .inr ⟨a, rfl⟩⟩

/-- Every execution of a code whose sites are runs of calls runs such rows. -/
theorem SourceRows.of_calls (calls : CallRuns b.code) (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) : SourceRows b env := by
  have point : ∀ {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt},
      RunningFrame b env m s st f → CallPoint b.code f.point := by
    rintro m s st f ⟨reach, _, found, _, _, _, frames⟩
    exact (SourceStops.settled_of_run (c := b) (G := CallPoint b.code)
      (⟨(siteCode_rowsSettle accepts formed (sitesFollow_of_formed formed) texts once).entry, .inl (.inl b.code.entry_caller)⟩ :
        CallPoint b.code (Code.entry b))
      (rows_run calls accepts formed texts once) reach st (List.mem_of_find?_eq_some found)).1 f
      (by rw [frames]; exact List.mem_cons_self)
  refine ⟨fun run plain row => ?_, fun run called row => ?_⟩
  · obtain ⟨good, bare | ⟨a, role⟩⟩ := point run
    · exact (bare_row calls accepts formed texts once good bare row).imp
        (fun h => ⟨settled_mono (fun _ => uncalled_of_bare) h.1, h.2⟩) id
    · simp only [SourcePt.callAct?, role] at plain
      cases plain
  · obtain ⟨entry, args, g, eq, plain, callee⟩ | ret := (call_row accepts texts once (point run).1 (called_role called) row).symm
    · exact .inr ⟨entry, args, g, eq, uncalled_of_plain plain, callee⟩
    · exact .inl ret

/-- Up to the first machine where a site would be launched, the rows whose steps
were taken are such rows: none of them began a site, whatever its members. What
the row of `last` does is not asked. -/
theorem SourceRowsTo.of_launchFree (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) {last : Machine SourcePt}
    (past : PlainPoints.LaunchFree b env last) : SourceRowsTo b env last := by
  have follow := sitesFollow_of_formed formed
  have now : ∀ {m s}, StepTaken b env last m s → PlainPoints.LaunchFreeAt b env m := by
    rintro m s ⟨reach, m1, step, rest⟩
    exact past m ⟨reach, m1, .strand s, step, rest⟩
  have back : ∀ {m s}, StepTaken b env last m s → PlainPoints.LaunchFree b env m := by
    rintro m s ⟨_, m1, step, rest⟩ u ⟨reach, v, from_, first, path⟩
    exact past u ⟨reach, v, from_, first, path.trans (.step _ _ _ (.strand s) step rest)⟩
  refine ⟨fun {m s st f store events ctl} took run _ row => .inl ⟨?_, ?_⟩, fun took run called _ => ?_⟩
  · exact settled_mono (fun _ => uncalled_of_bare) (PlainPoints.rows_plain accepts formed follow texts once
      (now took) s st f store events ctl run
      (.inl (plainPoints_running accepts formed follow texts once (back took) (now took) run)) row)
  · cases ctl with
    | overlap _ _ _ => exact (now took s st f _ _ _ _ _ run row).elim
    | _ => exact True.intro
  · have role := called_role called
    rw [plainPoints_running accepts formed follow texts once (back took) (now took) run] at role
    cases role

/-! ## A code whose bodies have no node for a site -/

section Realized

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
  {nodeOf : NodeMap SourcePt Ty} {val : Machine SourcePt → Frame SourcePt → Valuation}

/-- An execution whose rows realize the program's bodies launches no site. -/
theorem SourceRows.of_real (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (real : RealizesProgram b env tc pr prog nodeOf val) : SourceRows b env := by
  have follow := sitesFollow_of_formed formed
  refine ⟨fun {m s st f store events ctl} run _ row => .inl ⟨?_, ?_⟩, fun run called _ => ?_⟩
  · exact settled_mono (fun _ => uncalled_of_bare) (PlainPoints.rows_plain accepts formed follow texts once
      (PlainPoints.launchFree_of_real real m) s st f store events ctl run (.inl (plainPoints_running accepts formed follow texts once
      (fun u _ => PlainPoints.launchFree_of_real real u) (PlainPoints.launchFree_of_real real _) run)) row)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := real
    obtain ⟨fn, j, _, step, _⟩ := steps m trivial s st f run
    rw [row] at step
    cases ctl with
    | overlap _ _ _ => exact (PlainPoints.overlap_unrealized step).elim
    | _ => exact True.intro
  · have role := called_role called
    rw [plainPoints_running accepts formed follow texts once
      (fun u _ => PlainPoints.launchFree_of_real real u) (PlainPoints.launchFree_of_real real _) run] at role
    cases role

/-- Every execution of an accepted and realized program runs such rows. -/
theorem SourceRows.of (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (real : RealizesProgram b env tc pr prog nodeOf val) : SourceRows b env := by
  by_cases calls : CallRuns b.code
  · exact .of_calls calls accepts formed texts once
  · exact .of_real accepts formed texts once real

end Realized

end MemberStacks

/-- The rows of a described program's executions. -/
theorem sourceRows {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) :
    MemberStacks.SourceRows (R.started src start received) env :=
  .of (sourceJudged h.accepts) h.contexts.sites h.rows.texts h.rows.once (codeRealizes h.accepts h.ownership free)

end DescribeProof

end Kernel
