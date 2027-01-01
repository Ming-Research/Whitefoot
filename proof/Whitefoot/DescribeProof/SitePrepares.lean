module

public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.Forms.Came
public import Whitefoot.DescribeProof.Forms.Opening
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.DescribeProof.SiteBegins

/-!
# The step that reads what a run's members are given keeps its activation's arrival

A run of statements that names references declared outside it is launched in two
steps. The first reads those references and goes to the same statement, where the
machine keeps what it read in the point's caller (`siteRow`). The strand has taken
none of the statement's edge, so this is no arrival of the symbolic code's
(`Reader.Prepares`): the store is as it was, the row's records are reads, and the
state, the edges the joins took and the slots are those of the machine before it
(`keeps_prepared`).

Nothing here is asked of the row of the machine the step leads to, so it holds
where the site is about to be launched, whether or not its members then overlap.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SiteSteps

open ReadyArrivalsProof SitePlaces Others StrandLocal

/-! ## The row -/

section Row

variable {c : SiteCode} {pt : SourcePt} {z : SourceSite}

/-- The reads of a row that reads references and then goes on leave the store. -/
private theorem readRefs_quiet (home : String → ActId) (q : List (String × Held) → SourcePt) {r : StrandReach} :
    ∀ (names : List String) (read : List (String × Held)) {s : Store} {acc : List RowEvent} {s' : Store}
      {evs : List RowEvent} {ctl : Control SourcePt},
      execRow r (readRefs home names read fun refs => .finish (.goto (q refs))) s acc = .ok s' evs ctl →
        s' = s ∧ ∃ added, evs = acc ++ added ∧ ∀ e ∈ added, ∃ a v, e = .access a v
  | [], _, _, _, _, _, _, h => by
    simp only [readRefs, execRow] at h
    cases h
    exact ⟨rfl, [], (List.append_nil _).symm, fun _ mem => nomatch mem⟩
  | n :: names, _, _, _, _, _, _, h => by
    simp only [readRefs, execRow] at h
    split at h
    · obtain ⟨same, added, eq, all⟩ := readRefs_quiet home q names _ h
      refine ⟨same, .access { kind := .read, place := (Place.binding (home n) n).redirectBy r.redirect } none :: added,
        ?_, fun e he => ?_⟩
      · rw [eq, List.append_assoc]
        rfl
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨_, _, rfl⟩
        · exact all e he
    · cases h

theorem site_row (site : c.siteAt pt = some z) (act : ActId) :
    Code.rowAt c pt act = siteRow c.base.params c.base.source z pt act := by
  show c.rowAt pt act = _
  simp only [SiteCode.rowAt, site]

/-- A site at a point without a caller is a run. -/
theorem run_of_plain (site : c.siteAt pt = some z) (plain : pt.caller = none) : z.form = .run := by
  have listed := List.find?_some site
  cases kind : z.form <;> simp [plain, kind] at listed ⊢

/-- The site launched from the references read at a statement is one at that
statement. -/
theorem launched_site (plain : pt.caller = none) {refs : List (String × Held)} {inside : Option MemberAt}
    (at_ : (c.siteAt { pt with caller := some (.launch none refs inside) }).isSome = true) :
    (c.siteAt pt).isSome = true := by
  obtain ⟨y, site⟩ := Option.isSome_iff_exists.mp at_
  have there := List.find?_some site
  have form : y.form = .run := by
    cases kind : y.form <;> simp [kind] at there ⊢
  have phase : pt.phase = 0 := by
    have phase := SiteCode.siteAt_run site form
    exact phase
  simp only [Bool.and_eq_true] at there
  have name : (y.fn == pt.fn) = true := there.1.1
  have first : (y.first == pt.pos) = true := there.1.2
  unfold SiteCode.siteAt
  rw [List.find?_isSome]
  exact ⟨y, List.mem_of_find?_eq_some site, by simp [form, plain, name, first, phase]⟩

/-- A site's row that goes on has read references alone. -/
theorem prepares_quiet (site : c.siteAt pt = some z) (form : z.form = .run) {act : ActId} {r : StrandReach}
    {s s' : Store} {evs : List RowEvent} {q : SourcePt}
    (ran : execRow r (Code.rowAt c pt act) s [] = .ok s' evs (.goto q)) :
    s' = s ∧ ∀ e ∈ evs, ∃ a v, e = .access a v := by
  rw [site_row site] at ran
  cases fn : c.base.source.fn? z.fn with
  | none =>
    simp [siteRow, fn, execRow] at ran
  | some f =>
    simp only [siteRow, fn, form] at ran
    split at ran
    · split at ran
      · simp [execRow] at ran
      · split at ran
        · simp [execRow] at ran
        · simp [execRow] at ran
    · obtain ⟨same, added, eq, all⟩ :=
        readRefs_quiet _ (fun refs => { pt with caller := some (.launch none refs pt.inside) }) _ _ ran
      rw [List.nil_append] at eq
      exact ⟨same, fun e he => all e (eq ▸ he)⟩

/-- The header of a counted loop goes to a launch with a range, or past the loop. -/
private theorem header_ranged (fn : SourceFn) (plain : pt.caller = none) (act : ActId) :
    RowFinishes (fun ctl => ∀ n ∈ ctl.continuations, ∀ refs inside, n.caller ≠ some (.launch none refs inside))
      (loopHeaderRow fn pt act) := by
  unfold loopHeaderRow
  split
  · exact .outside _
  · refine .read _ _ fun _ => .read _ _ fun _ => ?_
    split
    · split
      · refine readRefs_finishes _ (fun refs => .finish _ ?_) _ _
        intro n mem refs' inside role
        rw [List.mem_singleton.mp mem] at role
        simp at role
      · refine .finish _ ?_
        intro n mem refs' inside role
        rw [List.mem_singleton.mp mem] at role
        simp [plain] at role
    · exact .outside _

end Row

/-! ## The step -/

/-- The step from `made` to `m`, by which strand `s` reads what a run's members are
given: it stood in the frame `g` at the run's first statement, and stands in `f`
at the same one with what it read. The store is as it was, and the step binds no
reference. -/
structure PreparedBy (c : SiteCode) (made m : Machine SourcePt) (s : StrandId) (g f : Frame SourcePt) : Prop where
  ready : Ready made s g
  caller : g.point.caller = none
  site : (c.siteAt g.point).isSome = true
  point : ∃ refs, f.point = { g.point with caller := some (.launch none refs g.point.inside) }
  act : f.act = g.act
  store : m.store = made.store
  quiet : ∃ new : List Event, m.trace = made.trace ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e
  row : ∃ strand store events q, made.strand? s = some strand ∧
    execRow strand.reach (Code.rowAt c g.point g.act) made.store [] = .ok store events (.goto q)

/-- An executed row at a run that goes on is such a step. -/
theorem prepared_of {C : Type} [Code C SourcePt] {c : C} {sc : SiteCode}
    (rows : ∀ p a, (Code.rowAt c p a : Row SourcePt) = Code.rowAt sc p a) {env : Env} {made m : Machine SourcePt}
    {s : StrandId} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {q : SourcePt} (ready : Ready made s g) (caller : g.point.caller = none)
    (running : made.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt c g.point g.act) made.store [] = .ok store events (.goto q))
    (site : (sc.siteAt g.point).isSome = true) (step : stepBy c env made s = some m) :
    PreparedBy sc made m s g { g with point := q } := by
  obtain ⟨z, at_⟩ := Option.isSome_iff_exists.mp site
  have there := row
  rw [rows] at there
  obtain ⟨same, only⟩ := prepares_quiet at_ (run_of_plain at_ caller) there
  have goes := there
  rw [site_row at_] at goes
  obtain ⟨refs, point⟩ : ∃ refs, q = { g.point with caller := some (.launch none refs g.point.inside) } := by
    rcases own_execRow_finishes strand.reach (RowReasons.siteRow_controls at_ g.act) goes with
      ⟨_, _, _, no⟩ | ⟨refs, eq, _⟩
    · cases no
    · exact ⟨refs, Control.goto.inj eq⟩
  obtain ⟨_, _, _, _, _, _, kept, trace⟩ := goto_step ready running row step
  obtain ⟨new, added, among⟩ := OtherSteps.emit_appends made s (events.map RowEvent.toEvKind)
  refine ⟨ready, caller, site, ⟨refs, point⟩, rfl, kept.trans same, ⟨new, ?_, fun e he r ts b kind => ?_⟩,
    strand, store, events, q, running, there⟩
  · rw [trace, FormsProof.afterRow_events, added]
  · obtain ⟨x, hx, eq⟩ := List.mem_map.mp (among e he)
    obtain ⟨a, v, rfl⟩ := only x hx
    have no : EvKind.access a = .refBind r ts b := Eq.trans eq kind
    cases no

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- What is asked where a site is about to be launched, that `SitesFormed` does not
say.

- `run`: the site is a run. This is false of a counted loop, whose header also reads
  its range and passes the edge into the loop with it. The description of a strand
  there is another result, of the loop's own steps (#2142);
- `waits`: its first member is no atomic statement, which would open its objects'
  states a second time. PAR-1 admits no member that waits (#2117 proves it of the
  sites a source derives). -/
structure RunLaunch (R : Reader) (src : SourceProgram) (f : Frame SourcePt) : Prop where
  run : ∃ refs inside, f.point.caller = some (.launch none refs inside)
  waits : ∀ fn ∈ (R.source src).fns, f.point.fn = fn.name → Formed.prodAt fn.body f.point.pos ≠ some "atomic_stmt"

/-- An executed call or start enters a function of the source at a point without a caller. -/
theorem enters_plain {w : Witness R} {permits : HostPermits} {made : Machine SourcePt}
    (h : RunsAt w permits src env start received made) (covered : StepStaysCovered)
    {earlier : List (Machine SourcePt)} (described : R.Described src env start (made :: earlier)) {s : StrandId}
    {st0 : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store}
    {events : List RowEvent} {c : Control SourcePt}
    (row : RanRow (R.started src start received) made s st0 f callers store events c) {entry : SourcePt}
    {args : List (String × Held)} (enters : EntryRows.Entering c entry args)
    (source : R.InSource src entry) : entry.caller = none := by
  have caller := Others.ready_plain h row.ready
  obtain ⟨_, _, _, state⟩ := EntryRows.ready_state h.static covered described row.ready
    (SiteCode.has_of_ran h.contexts.sites caller row.ran)
  have at_ : ∃ name, EntryOf (R.params src) (R.source src) f.point.fn entry name := by
    rcases enters with ⟨dests, resume, rfl⟩ | ⟨dest, next, walk, rfl⟩ | ⟨rel, rfl⟩
    · obtain ⟨name, at_, _⟩ := EntryCalls.row_begins h.accepts h.reads caller state
        (EntryRows.source_begins (ph := 0) caller (by exact fun no => no) row.ran)
      exact ⟨name, at_⟩
    · obtain ⟨name, at_, _⟩ := EntryCalls.row_begins h.accepts h.reads caller state
        (EntryRows.source_begins (ph := 0) caller (by exact fun no => no) row.ran)
      exact ⟨name, at_⟩
    · obtain ⟨g, mem, point, _⟩ := EntryRows.transfer_entry h covered described row
      exact ⟨g.name, .inl ⟨g, mem, point, rfl⟩⟩
  obtain ⟨name, own | ⟨offset, t, there, kind, _⟩⟩ := at_
  · obtain ⟨g, _, rfl, _⟩ := own
    exact (Formed.entry_point g).2.1
  · obtain ⟨_, _, _, _, _, _, agrees⟩ := h.declarations _ _ _ there
    have none_ := (agrees.entered entry kind).2.2
    have some_ : ((R.source src).fn? entry.fn).isSome = true := source
    rw [none_] at some_
    cases some_

/-- **A strand that stands before the launch of a run got there by the last step,
from the run's first statement.** Only the rows executed before are read: the
activation did not begin there, and no other row of its goes to such a point. -/
theorem prepared {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (h : LandsAt w permits src env start received m) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f)
    (arrives : ∃ a ∈ arrivalsAt (fromStart (m :: prior)) ((m :: prior).length - 1), a.strand = s ∧ a.frame = f)
    (run : ∃ refs inside, f.point.caller = some (.launch none refs inside)) :
    ∃ made earlier g, prior = made :: earlier ∧ PreparedBy (R.code src) made m s g f := by
  have ex := so.execution
  obtain ⟨refs, inside, role⟩ := run
  have at_ : ((R.code src).siteAt f.point).isSome = true := by
    rcases Others.ready_bare h ready with plain | ⟨_, _, _, at_⟩
    · rw [role] at plain
      cases plain
    · exact at_
  have source : R.InSource src f.point := by
    obtain ⟨z, site⟩ := Option.isSome_iff_exists.mp at_
    obtain ⟨fn, found, _, _⟩ := h.contexts.sites z (List.mem_of_find?_eq_some site)
    have here := List.find?_some site
    simp only [Bool.and_eq_true] at here
    have same : z.fn = f.point.fn := beq_iff_eq.mp here.1.1
    rw [same] at found
    show ((R.source src).fn? f.point.fn).isSome = true
    exact Option.isSome_iff_exists.mpr ⟨fn, found⟩
  cases last : R.lastPoint src prior s f with
  | none =>
    exfalso
    cases prior with
    | nil =>
      obtain ⟨_, _, eq⟩ := first_start ex ready
      have plain : f.point.caller = none := by
        rw [eq]
        exact SiteCode.entry_caller (R.code src)
      rw [role] at plain
      cases plain
    | cons made earlier =>
      have plain : f.point.caller = none := by
        rcases first_origin h ex ready last with began | ⟨_, _, path⟩
        · have runs := h.earlier ex (List.suffix_refl _)
          have described := so.before _ (List.suffix_refl _)
          cases began with
          | call row _ _ => exact enters_plain runs covered described row (.inl ⟨_, _, rfl⟩) source
          | start row _ _ => exact enters_plain runs covered described row (.inr (.inl ⟨_, _, _, rfl⟩)) source
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sub, row, _⟩ := EntryRows.clearing_bound path h ex
        exact enters_plain (h.earlier ex sub) covered (so.before _ sub) row (.inr (.inr ⟨_, rfl⟩)) source
      rw [role] at plain
      cases plain
  | some p =>
    obtain ⟨made, earlier, g, left, _⟩ := last_left ex last
    obtain ⟨n1, strand, store, events, ctl, sub, step, _, running, row, goes⟩ :=
      next_point_any h ex ready arrives left
    have ran := h.earlier ex left.1
    have caller := Others.ready_plain ran left.2.1
    have source := SiteCode.has_of_ran h.contexts.sites caller row
    have came : Began.Came (R.source src) earlier (g.act, g.point) := by
      obtain ⟨live, z, hz, _, _, mode, callers, frames⟩ := id left.2.1
      refine Began.came covered earlier made ran.toLandsAt (soFar_before so left.1) live z
        (List.mem_of_find?_eq_some hz) _ ?_
      rw [mode, frames]
      exact Began.mem_targets List.mem_cons_self
    obtain ⟨_, fn, _, _, _, H⟩ := FormsProof.here_of ran covered (so.before _ left.1) left.2.1 source
    obtain ⟨jumps, refs', point⟩ : ctl = .goto f.point ∧
        ∃ refs', f.point = { g.point with caller := some (.launch none refs' g.point.inside) } := by
      rcases H.shape with plain | ⟨_, prep⟩ | ⟨_, header⟩
      · exfalso
        rw [plain] at row
        have follows := own_execRow_finishes strand.reach
          (AtomicInside.sourceRow_follows h.rows.texts H.fn_ H.caller (came.1 fn H.fn_)) row
        have none_ := (follows.1 _ goes).2.1
        rw [role] at none_
        cases none_
      · obtain ⟨refs', eq⟩ := (prep _ _).1 _ _ _ row
        rw [eq] at goes
        have point := List.mem_singleton.mp goes
        exact ⟨by rw [eq, point], refs', point⟩
      · exfalso
        rw [header] at row
        exact own_execRow_finishes strand.reach (header_ranged fn caller g.act) row _ goes refs inside role
    subst jumps
    replace row : execRow strand.reach (Code.rowAt (R.started src start received) g.point g.act) made.store [] =
      .ok store events (.goto f.point) := row
    have there := goto_ready left.2.1 running row step
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      refine ⟨made, earlier, g, rfl, ?_⟩
      rw [ready_frame ready there]
      exact prepared_of (sc := R.code src) (fun _ _ => rfl) left.2.1 caller running row
        (launched_site caller (by rw [← point]; exact at_)) step
    · refine absurd there (left.2.2.2 n1 _ shorter (Nat.lt_succ_self _) _ ?_)
      have own : g.readAct = g.act := (SourcePt.reading_plain caller).1 g.act
      refine Eq.trans ?_ (own.symm.trans left.2.2.1)
      have outside : f.point.inside = none := by
        rw [point]
        simp only [SourcePt.inside, caller]
      show f.point.callAct?.getD ((f.point.inside.map (·.base)).getD g.act) = g.act
      rw [outside]
      simp only [SourcePt.callAct?, role, Option.map_none, Option.getD_none]

/-- **That step keeps the activation's arrival.** -/
theorem keeps_prepared {made m : Machine SourcePt} {earlier : List (Machine SourcePt)} (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (validity : ReadsTrace (R.setting src) (R.history src))
    (sites : SitesFormed (R.code src)) (ex : Execution (R.started src start received) env (m :: made :: earlier))
    {s : StrandId} {g f : Frame SourcePt} (by_ : PreparedBy (R.code src) made m s g f)
    (waits : ∀ fn ∈ (R.source src).fns, f.point.fn = fn.name →
      Formed.prodAt fn.body f.point.pos ≠ some "atomic_stmt")
    (arrives : ∃ a ∈ arrivalsAt (fromStart (m :: made :: earlier)) ((m :: made :: earlier).length - 1),
      a.strand = s ∧ a.frame = f) :
    StepKeepsArrival R src m (made :: earlier) s f := by
  obtain ⟨arr, mem, rfl, rfl⟩ := arrives
  have mem := step_arrival mem
  have earlier' := (execution_tail ex).2
  have reach := newest_reached ex
  have reach0 := newest_reached earlier'
  obtain ⟨ready0, caller, site, ⟨refs, point⟩, act, store, ⟨new, trace, unbinding⟩, strand, _, _, _, running, ran⟩ := by_
  obtain ⟨z, at_⟩ := Option.isSome_iff_exists.mp site
  have form := run_of_plain at_ caller
  have phase : g.point.phase = 0 := SiteCode.siteAt_run at_ form
  have role : arr.frame.point.caller = some (.launch none refs g.point.inside) := by rw [point]
  have own : g.readAct = g.act := (SourcePt.reading_plain caller).1 g.act
  have own' : arr.frame.readAct = arr.frame.act := by
    have outside : arr.frame.point.inside = none := by
      rw [point]
      simp only [SourcePt.inside, caller]
    show arr.frame.point.callAct?.getD ((arr.frame.point.inside.map (·.base)).getD arr.frame.act) = arr.frame.act
    rw [outside]
    simp only [SourcePt.callAct?, role, Option.map_none, Option.getD_none]
  have same : g.readAct = arr.frame.readAct := own.trans (act.symm.trans own'.symm)
  have spt : SPt.of g.point = SPt.of arr.frame.point := by
    rw [point]
    simp [SPt.of, SourcePt.callAct?, SourcePt.sourcePhase, caller]
  have reads0 : PointReading.statement g.point = g.point := (SourcePt.reading_plain caller).2.1
  have stays : PointReading.statement arr.frame.point = PointReading.statement g.point := by
    have whole : ∀ q : SourcePt, q.caller = none → ∀ refs inside,
        PointReading.statement { q with caller := some (.launch none refs inside) } = q := by
      intro ⟨_, _, _, _⟩ none_ _ _
      cases none_
      simp [PointReading.statement, SourcePt.callAct?, SourcePt.sourcePhase]
    rw [reads0, point]
    exact whole _ caller _ _
  -- The statement is a run's first member, so its first edge opens no state.
  obtain ⟨fn, found, _, _⟩ := sites z (List.mem_of_find?_eq_some at_)
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have named : g.point.fn = fn.name := by
    have name := List.find?_some found
    have here := List.find?_some at_
    simp only [Bool.and_eq_true] at here
    exact (beq_iff_eq.mp here.1.1).symm.trans (beq_iff_eq.mp name).symm
  have closed : (R.symbolic src).opens (PointReading.statement g.point) = [] := by
    rw [reads0]
    refine Opening.opens_away reads hf named fun atomic => absurd atomic ?_
    have no := waits fn hf (by rw [point]; exact named)
    rw [point] at no
    exact no
  obtain ⟨r, record⟩ := Option.isSome_iff_exists.mp (ready_recorded (R := R) (src := src) earlier' ready0)
  have last := newest_last earlier' ready0 record
  obtain ⟨r', record', entry, took, opened⟩ := arrival_record (strandIds_nodup reach) mem (r := r)
    (by rw [← same]; exact record)
    (by rw [last]; exact stays) (by rw [last]; exact closed)
    (by rw [role]; exact Option.some_ne_none _) (SiteEdges.joinOf_marked reads (by rw [role]; exact Option.some_ne_none _))
  obtain ⟨entry, place, took⟩ := reading_kept record record' same entry took opened
  have kept : SameOn (fun _ => True) made.store m.store := by
    rw [store]
    exact ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
  refine ⟨made, earlier, g, rfl, ready0, same, spt, fun inputs _ => ?_⟩
  obtain ⟨settles, _, follow⟩ := kept_reading (Z := fun _ => True) (c := R.symbolic src)
    (derives := R.derives src) (q := SPt.of g.point) (a := R.reading src made earlier arr.strand g)
    (a' := R.reading src m (made :: earlier) arr.strand arr.frame) (inputs := inputs)
    (fun state there => Formed.accepted_wellFormed R src accepts reads laws _ state there) entry place took kept
    (constants_kept reach0 reach) fun _ _ _ _ _ _ => True.intro
  have valid : R.ValidFrom src g.readAct (SPt.of g.point) (R.reading src made earlier arr.strand g)
      (R.reading src m (made :: earlier) arr.strand arr.frame) := by
    intro state _ x _ valid
    have valid : (R.setting src).refValid (R.history src m.trace) (.binding g.readAct x.1) = true := valid
    rw [(validity m.trace _).1, trace] at valid
    show (R.setting src).refValid (R.history src made.trace) (.binding g.readAct x.1) = true
    rw [(validity made.trace _).1]
    exact (valid_since new _ (fun e he q ts b kind _ => unbinding e he q ts b kind) valid).1
  refine ⟨settles, valid, took, follow, fun _ => ?_, fun started => ?_⟩
  · have empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) arr.frame.point arr.frame.act) arr.frame.point arr.frame.readAct = [] := by
      have early : arr.frame.point.phase < 4 := by
        rw [point]
        show g.point.phase < 4
        omega
      refine no_slots (.inl early) ?_
      obtain ⟨y, there⟩ := Option.isSome_iff_exists.mp (RowReasons.relaunch_site at_ form refs)
      rw [own', site_row (z := y) (by rw [point]; exact there)]
      exact FirstReads.launch_begins (fun k hk => FirstReads.reads_unhashed reads hk) _ _ _
    intro st _ v _ _
    rw [empty]
    rfl
  · have started : ∀ n later k args acts info, R.StartRow src (made :: earlier) arr.strand arr.frame.readAct n later k
        args acts info → Reader.InReach (made :: earlier) arr.strand arr.frame.readAct later (SPt.of k.point) →
        R.ArgumentsKept src (SPt.of arr.frame.point) inputs info args := by
      rw [← same, ← spt]
      exact started
    intro n later k args acts info row within
    refine started n later k args acts info ?_ (inReach_within within (List.suffix_cons _ _))
    obtain ⟨⟨n', sub, changed⟩, there, mine, started', given⟩ := row
    refine ⟨⟨n', ?_, changed⟩, there, mine, started', given⟩
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · exfalso
      obtain ⟨_, back⟩ := List.cons.inj eq
      obtain ⟨atMade, _⟩ := List.cons.inj back
      subst atMade
      obtain rfl := ready_frame ready0 there
      obtain ⟨y, _, _, _, _, _, _, running', ran'⟩ := started'
      obtain rfl : strand = y := Option.some.inj (running.symm.trans running')
      cases ran.symm.trans ran'
    · exact shorter

/-- `SiteStepsTake.prepares` at a machine whose executed rows launched no site. -/
theorem prepares {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (h : LandsAt w permits src env start received m) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (comes : Reader.Prepares (m :: prior) s f) (launch : RunLaunch R src f) :
    StepKeepsArrival R src m prior s f := by
  obtain ⟨made, earlier, g, rfl, by_⟩ := prepared h covered so ready comes.1 launch.run
  exact keeps_prepared h.accepts h.reads h.laws h.validity h.contexts.sites so.execution by_ launch.waits comes.1

end SiteSteps
end DescribeProof
end Kernel
