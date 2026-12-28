import Whitefoot.OwnProofs.CallWaits
import Whitefoot.DescribeProof.Since
import Whitefoot.DescribeProof.SiteTargets
import Whitefoot.DescribeProof.Forms.Edges
import Whitefoot.ConcurrencyProof.PlainPoints
import Whitefoot.DescribeProof.CallerRecords
import Whitefoot.DescribeProof.Others
import Whitefoot.DescribeProof.Transfers
import Whitefoot.DescribeProof.Expressions.Listed
import Whitefoot.DescribeProof.PointEdges

/-!
# Where a strand stands that executes a row next (part L8, #2025)

`Described` gives a symbolic run at each point where a strand executes a row
next. `Here` is what a row and the edges of its point take of that: the
statement at the point, the state there and the run. Away from a loop
header or the exit of a run, its row is the source's unless the point
prepares a launch. A preparation can neither finish a step at a plain
point nor stop for an operation (`never_launches`, `launch_reads`). `here_of` gives it. The point has an edge (`point_edge`),
and the code then has a transfer for each edge of it (`Here.listed`).
-/

namespace Kernel

namespace DescribeProof.Formed

private theorem listed_edge {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {fn : SourceFn} {e : SymEdge σ} (he : e ∈ liveEdges prm sp source fn ∨ e ∈ exitEdges prm sp source fn) :
    e ∈ (fnPoints fn).flatMap (symEdgesOf prm sp source fn) := by
  rcases he with he | he <;>
    · have mem := (List.mem_filter.1 he).1
      rw [fnEdges_eq] at mem
      exact (List.mem_filter.1 mem).1

/-- The phase reserved for leaving a run of members is no statement phase. -/
private theorem off_run_leave {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {fn : SourceFn} {e : SymEdge σ} (he : e ∈ liveEdges prm sp source fn ∨ e ∈ exitEdges prm sp source fn) :
    (e.src.phase == runLeavePhase) = false := by
  obtain ⟨pt, mem, edge⟩ := List.mem_flatMap.1 (listed_edge he)
  have srcEq : e.src = pt := ((symEdges_fine _ _ _).2.1 e edge).1
  obtain ⟨pos, _, phases⟩ := List.mem_flatMap.1 mem
  obtain ⟨ph, hph, eq⟩ := List.mem_map.1 phases
  rw [srcEq, ← eq]
  change (ph == runLeavePhase) = false
  refine beq_eq_false_iff_ne.2 ?_
  unfold runLeavePhase
  simp only [stmtPhases, List.mem_append, List.mem_range, List.mem_map] at hph
  rcases hph with (lt | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
  · omega
  · omega
  · unfold leavePhase
    omega

end DescribeProof.Formed

namespace FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

/-- No row of an execution begins an overlap site where the program realizes its
node view: the view has no control for one (`PlainPoints.overlap_unrealized`). -/
theorem never_launches {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {st : Strand SourcePt} {callers : List (Frame SourcePt)} (live : m.ended = none) (found : m.strand? s = some st)
    (owes : st.pending = []) (runs : st.mode = .run) (frames : st.frames = f :: callers) {store : Store}
    {events : List RowEvent} {ms : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt} :
    execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] ≠ .ok store events (.overlap ms cells next) := by
  intro row
  replace row : execRow st.reach (Code.rowAt (R.started src entryStart received) f.point f.act) m.store [] =
      .ok store events (.overlap ms cells next) := row
  obtain ⟨fn, j, _, real⟩ := realizes_at (codeRealizes h.accepts h.ownership free)
    (show RunningFrame (R.started src entryStart received) env m s st f from ⟨reach, live, found, owes, runs, callers, frames⟩)
  rw [row] at real
  exact PlainPoints.overlap_unrealized real

/-- In a completed step the target of a jump is the next running point.
For a return or a stop this condition holds vacuously. -/
def PlainJump (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (f : Frame SourcePt)
    (st : Strand SourcePt) : Prop :=
  ∀ store events next, execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
    .ok store events (.goto next) → next.caller = none

theorem plainJump_step {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {st : Strand SourcePt} {m1 : Machine SourcePt} (ready : Ready m s f) (at_ : m.strand? s = some st)
    (step : stepBy (R.code src) env m s = some m1) (live : m1.ended = none) : PlainJump R src m f st := by
  intro store events next row
  obtain ⟨st1, callers, found, mode, frames, pending, _⟩ := goto_step ready at_ row step
  have reached := reach.tail (s := .strand s) (m'' := m1)
    ((stepBy_started (R.started src entryStart received) env m s).trans step)
  exact plainPoints_running (c := R.started src entryStart received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once (codeRealizes h.accepts h.ownership free)
    (s := s) (st := st1) (f := { f with point := next })
    ⟨reached, live, found, pending, mode, callers, frames⟩

/-- Reading the inputs of a launch can only stop at an ordinary read.
A successful row would jump to the launch point. -/
theorem launch_reads {r : StrandReach} {store : Store} {home : String → ActId}
    {next : List (String × Held) → SourcePt} {why : String}
    (names : List String) (seen : List (String × Held)) (events : List RowEvent)
    (stopped : execRow r (readRefs home names seen fun xs => .finish (.goto (next xs))) store events =
      .stuck why) : stuckOwner why ≠ some .operations := by
  induction names generalizing seen events with
  | nil => simp [readRefs, execRow] at stopped
  | cons n names ih =>
    simp only [readRefs, execRow] at stopped
    split at stopped
    · exact ih _ _ stopped
    · cases stopped
      decide +kernel

/-- A run that needs references gathers them at the first point. Its only
success goes to the launch point, and a failed read is not an operation. -/
def Prepares (p : SourcePt) (row : Row SourcePt) : Prop :=
  ∀ r t, Does r (fun _ _ c => ∃ refs, c = .goto { p with caller := some (.launch none refs p.inside) })
    False row t []

private theorem prepares_refs (p : SourcePt) (home : String → ActId) (names : List String) :
    Prepares p (readRefs home names [] fun refs =>
      .finish (.goto { p with caller := some (.launch none refs p.inside) })) := by
  intro r t
  suffices ∀ read acc, Does r (fun _ _ c => ∃ refs, c = .goto { p with caller := some (.launch none refs p.inside) })
      False (readRefs home names read fun refs =>
        .finish (.goto { p with caller := some (.launch none refs p.inside) })) t acc from this [] []
  induction names with
  | nil => exact fun read _ => does_finish ⟨read, rfl⟩
  | cons n names ih =>
    intro read acc
    constructor
    · intro store events ctl ran
      simp only [readRefs, execRow] at ran
      split at ran
      · exact (ih _ _).1 _ _ _ ran
      · cases ran
    · intro why ran owner
      simp only [readRefs, execRow] at ran
      split at ran
      · exact (ih _ _).2 _ ran owner
      · cases ran
        exact absurd owner (by decide +kernel)

variable (R src m prior s f) in
/-- The strand executes the row of the statement `s0` of the function `fn`
next, in the state `st0`, and `inputs` are the valuations of a run that stands
there. -/
structure Here (strand : Strand SourcePt) (fn : SourceFn) (s0 : Tree) (st0 : State (R.setting src))
    (inputs : SValuation → Prop) : Prop where
  ready : Ready m s f
  at_ : m.strand? s = some strand
  plain : strand.redirect = []
  mem : fn ∈ (R.source src).fns
  fn_ : (R.source src).fn? f.point.fn = some fn
  named : f.point.fn = fn.name
  caller : f.point.caller = none
  own : f.readAct = f.act
  stands : stmtAt fn.body f.point.pos = some s0
  state : R.stateAt src (SPt.of f.point) = some st0
  wellFormed : st0.WellFormed = true
  formed : ∀ acts, (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    st0.actsFormed acts = true
  admits : ∃ v, inputs v ∧ CoversUnder (R.setting src) st0 (R.reading src m prior s f) v
  traced : R.Traced src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs
  follows : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs
  slots : R.SlotsHold src f (R.reading src m prior s f) inputs
  started : R.StartedHold src (m :: prior) s f inputs
  row : (f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase) → PlainJump R src m f strand →
    Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act ∨
    ∀ post site, Does strand.reach post site (Code.rowAt (R.code src) f.point f.act) m.store []
  finished : ∀ {store : Store} {events : List RowEvent} {ctl : Control SourcePt},
    execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl →
    (∀ q, ctl = .goto q → q.caller = none) →
    Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act ∨
      (f.point.phase = 2 ∧ ∃ q, ctl = .goto q)

theorem here_of {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior) (described : R.Described src env entryStart (m :: prior)) (ready : Ready m s f)
    (source : R.InSource src f.point) :
    ∃ strand fn s0 st0 inputs, Here R src m prior s f strand fn s0 st0 inputs := by
  have reach := newest_reached so.execution
  have caller := Others.ready_plain h free reach ready
  obtain ⟨inputs, traced, follows, slots, started⟩ := described.1 s f ready source
  have formed := acceptedCodeFormed R src h.accepts h.reads
  obtain ⟨st0, v, state, holds, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ _
    inputs h.laws h.sound h.accepts.headers formed (traced_run traced)
  obtain ⟨fn, mem, named, s0, stands, e, he, source⟩ := Formed.point_edge h.accepts h.reads caller state
  obtain ⟨running, strand, at_, live, owes, mode, callers, frames⟩ := ready
  have ready : Ready m s f := ⟨running, strand, at_, live, owes, mode, callers, frames⟩
  refine ⟨strand, fn, s0, st0, inputs, {
    ready, at_, mem, named, caller, stands, state, traced, follows, slots, started
    plain := ((reached_strands (codeRealizes h.accepts h.ownership free) reach).2.2 strand
      (List.mem_of_find?_eq_some at_)).redirect
    fn_ := by rw [named]; exact Formed.found_fn h.reads mem
    own := (SourcePt.reading_plain caller).1 f.act
    wellFormed := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
    formed := fun acts => DescribeProof.transfers_formed R src h.accepts h.reads _ _ _
    admits := ⟨v, holds, covers⟩
    row := ?_
    finished := ?_ }⟩
  intro ph jumps
  cases site : (R.code src).siteAt f.point with
  | none =>
    left
    show (R.code src).rowAt f.point f.act = _
    simp only [SiteCode.rowAt, site, caller]
    exact SiteTargets.plainRow_source (beq_eq_false_iff_ne.2 ph.1) (beq_eq_false_iff_ne.2 ph.2)
  | some z =>
    have form : z.form = .run := by
      have is := List.find?_some site
      cases kind : z.form <;> simp [caller, kind] at is ⊢
    have row : Code.rowAt (R.code src) f.point f.act =
        siteRow (R.code src).base.params (R.code src).base.source z f.point f.act := by
      show (R.code src).rowAt f.point f.act = _
      simp only [SiteCode.rowAt, site]
    obtain ⟨g, fnz, _, sound⟩ := h.contexts.sites z (List.mem_of_find?_eq_some site)
    simp only [form] at sound
    obtain ⟨ms, launch, _⟩ := RowReasons.mapM_ok_each (sound.2.2.1 f.point.inside f.act f.point.refs)
    right
    intro post reason
    constructor
    · intro store events ctl ran
      have run := ran
      rw [row] at run
      rcases own_execRow_finishes _ (RowReasons.siteRow_controls site f.act) run with
        ⟨_, _, _, rfl⟩ | ⟨_, rfl, _⟩
      · exact absurd ran (never_launches h free reach running at_ owes mode frames)
      · have bad := jumps _ _ _ ran
        cases bad
    · intro why stopped owner
      rw [row] at stopped
      simp only [siteRow, fnz, form, launch] at stopped
      split at stopped
      · split at stopped
        · cases stopped
          exact absurd owner normalExit_apart
        · cases stopped
      · exact absurd owner (launch_reads _ _ _ stopped)

  intro store events ctl ran ordinary
  change execRow strand.reach ((R.code src).rowAt f.point f.act) m.store [] = _ at ran
  show (R.code src).rowAt f.point f.act = _ ∨ _
  cases site : (R.code src).siteAt f.point with
  | none =>
    have row : (R.code src).rowAt f.point f.act = (R.code src).plainRow f.point f.act := by
      simp only [SiteCode.rowAt, site, caller]
    have found : (R.code src).base.source.fn? f.point.fn = some fn := by
      rw [named]
      exact Formed.found_fn h.reads mem
    have leave := Formed.off_run_leave he
    rw [source] at leave
    rw [row] at ran ⊢
    by_cases header : (f.point.phase == 2 && (R.code src).isLoop f.point.fn f.point.pos) = true
    · simp only [SiteCode.plainRow, found, header, ↓reduceIte] at ran
      simp only [Bool.and_eq_true, beq_iff_eq] at header
      refine .inr ⟨header.1, ?_⟩
      exact own_execRow_finishes strand.reach
        (loopHeaderRow_finishes (Q := fun c => ∃ q, c = .goto q) (fun q => ⟨q, rfl⟩) _ _ _) ran
    · left
      show (R.code src).plainRow f.point f.act =
        sourceRowOf (R.code src).base.params (R.code src).base.source posInfo f.point f.act
      simp only [SiteCode.plainRow, found, header, leave, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | some z =>
    have row : (R.code src).rowAt f.point f.act =
        siteRow (R.code src).base.params (R.code src).base.source z f.point f.act := by
      simp only [SiteCode.rowAt, site]
    have launch := ran
    rw [row] at launch
    rcases own_execRow_finishes strand.reach (RowReasons.siteRow_controls site f.act) launch with
      ⟨_, _, _, rfl⟩ | ⟨_, rfl, _⟩
    · exact absurd ran (never_launches h free reach running at_ owes mode frames)
    · have impossible := ordinary _ rfl
      cases impossible

namespace Here

variable {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
  {inputs : SValuation → Prop}

/-- The three possible row shapes, including preparation for a launch
before the jump is known to be plain. -/
theorem shape {w : Witness R} {permits : HostPermits}
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior) :
    Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act ∨
    (f.point.phase = 0 ∧ Prepares f.point (Code.rowAt (R.code src) f.point f.act)) ∨
    (f.point.phase = 2 ∧ Code.rowAt (R.code src) f.point f.act = loopHeaderRow fn f.point f.act) := by
  have reach := newest_reached so.execution
  have caller := H.caller
  obtain ⟨_, _, _, _, _, _, he, source⟩ := Formed.point_edge h.accepts h.reads caller H.state
  obtain ⟨running, st, at_, _, owes, mode, callers, frames⟩ := H.ready
  change (R.code src).rowAt f.point f.act = _ ∨
    (f.point.phase = 0 ∧ Prepares f.point ((R.code src).rowAt f.point f.act)) ∨
    (f.point.phase = 2 ∧ (R.code src).rowAt f.point f.act = _)
  cases site : (R.code src).siteAt f.point with
  | none =>
    have row : (R.code src).rowAt f.point f.act = (R.code src).plainRow f.point f.act := by
      simp only [SiteCode.rowAt, site, caller]
    have found : (R.code src).base.source.fn? f.point.fn = some fn := by
      exact H.fn_
    have leave := Formed.off_run_leave he
    rw [source] at leave
    rw [row]
    by_cases header : (f.point.phase == 2 && (R.code src).isLoop f.point.fn f.point.pos) = true
    · exact .inr (.inr ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp header).1, by
        simp only [SiteCode.plainRow, found, header, ↓reduceIte]⟩)
    · left
      show (R.code src).plainRow f.point f.act =
        sourceRowOf (R.code src).base.params (R.code src).base.source posInfo f.point f.act
      simp only [SiteCode.plainRow, found, header, leave, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | some z =>
    have row : (R.code src).rowAt f.point f.act =
        siteRow (R.code src).base.params (R.code src).base.source z f.point f.act := by
      simp only [SiteCode.rowAt, site]
    have form : z.form = .run := by
      have listed := List.find?_some site
      cases kind : z.form <;> simp [caller, kind] at listed ⊢
    refine .inr (.inl ⟨SiteCode.siteAt_run site form, ?_⟩)
    obtain ⟨g, fnz, _, sound⟩ := h.contexts.sites z (List.mem_of_find?_eq_some site)
    simp only [form] at sound
    obtain ⟨ms, launch, _⟩ := RowReasons.mapM_ok_each (sound.2.2.1 f.point.inside f.act f.point.refs)
    simp only [siteRow, fnz, form, launch] at row
    split at row
    · split at row
      · rw [row]
        exact fun _ _ => does_outside fun owner => normalExit_apart owner
      · exfalso
        have impossible := fun ms cells next =>
          never_launches h free reach running at_ owes mode frames (store := m.store) (events := [])
            (ms := ms) (cells := cells) (next := next)
        change ∀ ms cells next, execRow st.reach ((R.code src).rowAt f.point f.act) m.store [] ≠
          .ok m.store [] (.overlap ms cells next) at impossible
        rw [row] at impossible
        exact impossible _ _ _ rfl
    · rw [row]
      exact prepares_refs _ _ _

/-- A step that goes to another row leaves a running frame there. In a
realized execution this rules out the point that would launch a site. -/
theorem ordinary (h : Here R src m prior s f strand fn s0 st0 inputs) {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {m1 : Machine SourcePt} (step : stepBy (R.started src entryStart received) env m s = some m1)
    {t : Store} {evs : List RowEvent} {q : SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t evs (.goto q)) :
    q.caller = none := by
  change execRow strand.reach (Code.rowAt (R.started src entryStart received) f.point f.act) m.store [] =
    .ok t evs (.goto q) at ran
  obtain ⟨st, rest, found, mode, frames, pending, _⟩ := goto_step h.ready h.at_ ran step
  have live : m1.ended = none := by
    obtain ⟨_, _, _, _, _, _, _, raw, rfl⟩ := row_step h.ready h.at_ ran step
    simp only [applyControl] at raw
    injection raw with eq _
    subst eq
    change (m.afterRow s t evs).ended = none
    rw [Machine.afterRow, noteClaims_ended, emit_ended]
    exact h.ready.1
  exact plainPoints_running (c := R.started src entryStart received) (sourceJudged premises.accepts)
    premises.contexts.sites (sitesFollow_of_formed premises.contexts.sites) premises.rows.texts premises.rows.once
    (codeRealizes premises.accepts premises.ownership free) (s := s) (st := st) (f := { f with point := q })
    ⟨Reaches.tail (s := StepSource.strand s) reach step, live, found, pending, mode, rest, frames⟩

theorem reach_plain (h : Here R src m prior s f strand fn s0 st0 inputs) : strand.reach.redirect = [] := by
  unfold Strand.reach
  split <;> exact h.plain

theorem along (h : Here R src m prior s f strand fn s0 st0 inputs) :
    Along R src m prior s f st0 inputs [] (R.reading src m prior s f) inputs :=
  .start h.state ⟨_, h.traced, .inl rfl⟩ h.admits

/-- The code has a transfer for each edge of the point, which has one, and the
statement is at one of the function's positions. -/
theorem listed (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src) (reads : R.Reads src) :
    symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point ≠ [] ∧
      (∀ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point, EdgeListed R src f st0 e) ∧
        f.point.pos ∈ fnPositions fn := by
  obtain ⟨g, hg, named, t0, stands, e, he, at_⟩ := Formed.point_edge accepts reads h.caller h.state
  have same : g = fn := Formed.same_of_nodup_map reads.functionKeys g hg fn h.mem (named.symm.trans h.named)
  subst same
  have same : t0 = s0 := Option.some.inj (stands.symm.trans h.stands)
  subst same
  have coded := Formed.point_coded accepts reads hg he
  have mem : e ∈ (Formed.fnPoints g).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) g) := by
    rcases he with he | he <;>
      · have mem := (List.mem_filter.1 he).1
        rw [Formed.fnEdges_eq] at mem
        exact (List.mem_filter.1 mem).1
  have own := (Formed.edge_at _ _ _ g mem).1
  rw [at_] at coded own
  refine ⟨List.ne_nil_of_mem own, fun e' he' => ?_, at_ ▸ Listed.source_position _ _ _ g mem⟩
  obtain ⟨acts, begins, transfer⟩ := coded e' he'
  have from_ : e'.src = f.point := ((Formed.symEdges_fine _ _ _).2.1 e' he').1
  rw [from_, h.state] at transfer
  exact ⟨acts, ⟨begins.1, fun passed => ⟨[], by rw [begins.2 passed, List.append_nil]⟩⟩, transfer⟩

end Here

end FormsProof

end Kernel
