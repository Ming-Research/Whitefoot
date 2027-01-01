module

public import Whitefoot.DescribeProof.Since
public import Whitefoot.OwnProofs.CallWaits
public import Whitefoot.DescribeProof.Forms.Edges
public import Whitefoot.ConcurrencyProof.PlainPoints
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.Transfers
public import Whitefoot.DescribeProof.Expressions.Listed
public import Whitefoot.DescribeProof.PointEdges

/-!
# Where a strand stands that executes a row next (part L8, #2025)

`Described` gives a symbolic run at each point where a strand executes a row
next. `Here` is what a row and the edges of its point take of that: the
statement at the point, the state there, the run, and whether the row
executes the statement, prepares a run of members or tests a counted site's
header. `here_of` gives it. The point has an edge (`point_edge`),
and the code then has a transfer for each edge of it (`Here.listed`).
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.Formed

private theorem listed_edge {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {fn : SourceFn} {e : SymEdge σ} (he : e ∈ liveEdges prm sp source fn ∨ e ∈ exitEdges prm sp source fn) :
    e ∈ (fnPoints fn).flatMap (symEdgesOf prm sp source fn) := by
  rcases he with he | he <;>
    · have mem := (List.mem_filter.1 he).1
      rw [fnEdges_eq] at mem
      exact (List.mem_filter.1 mem).1

/-- Leaving a run and resuming a launched loop both use phases outside the statement phases. -/
private theorem off_site_phases {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
    {fn : SourceFn} {e : SymEdge σ} (he : e ∈ liveEdges prm sp source fn ∨ e ∈ exitEdges prm sp source fn) :
    (e.src.phase == runLeavePhase) = false ∧ (e.src.phase == loopLaunchPhase) = false := by
  obtain ⟨pt, mem, edge⟩ := List.mem_flatMap.1 (listed_edge he)
  have srcEq : e.src = pt := ((symEdges_fine _ _ _).2.1 e edge).1
  obtain ⟨pos, _, phases⟩ := List.mem_flatMap.1 mem
  obtain ⟨ph, hph, eq⟩ := List.mem_map.1 phases
  rw [srcEq, ← eq]
  change (ph == runLeavePhase) = false ∧ (ph == loopLaunchPhase) = false
  simp only [beq_eq_false_iff_ne, runLeavePhase, loopLaunchPhase]
  simp only [stmtPhases, List.mem_append, List.mem_range, List.mem_map] at hph
  rcases hph with (lt | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
  · omega
  · omega
  · unfold leavePhase
    omega

/-- Use the actual table entry or back edge. A transfer alone could also
come from the separate list of start arguments. -/
theorem listed_kept {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    {p : SPt} {st : State (R.setting src)} {acts : List (Act (R.setting src))}
    (state : R.stateAt src p = some st)
    (found : Listed (R.symbolic src).table (R.symbolic src).nexts (p, acts)) :
    st.temporariesKept [] acts = true := by
  have nodup := table_nodup R src reads
  have fed := table_fed R src accepts reads
  have nexts := nexts_listed R src reads
  have formed := acceptedCodeFormed R src accepts reads
  have order : (R.symbolic src).order = topo (R.symbolic src).table := rfl
  unfold Reader.stateAt at state
  generalize R.symbolic src = c at nodup fed nexts formed order state found
  have kept : ∀ q ∈ c.order, (p, acts) ∈ (SymCode.into c q).edges ++ SymCode.nextInputs c q →
      st.temporariesKept [] acts = true := by
    intro q hq mem
    have ok := formed.2 q hq
    simp only [SymCode.formedAt, SymCode.temporariesKept, Bool.and_eq_true] at ok
    have one := List.all_eq_true.mp ok.1.2.1.1 _ mem
    simpa only [state, Option.all_some] using one
  have ordered : ∀ x ∈ c.table, x.1 ∈ c.order := fun x hx => by
    rw [order]
    exact (topo_spec c.table nodup).2.2.2 x hx fun d hd => order ▸ fed x hx d hd
  rcases found with ⟨⟨q, i⟩, mem, hit⟩ | ⟨⟨q, ins⟩, mem, hit⟩
  · apply kept q (ordered _ mem)
    rw [into_entry nodup mem]
    exact List.mem_append_left _ (by cases i <;> exact hit)
  · obtain ⟨y, hy, eq⟩ := List.mem_map.mp (nexts.subset (List.mem_map.mpr ⟨_, mem, rfl⟩))
    have same : y.1 = q := eq
    apply kept q (same ▸ ordered y hy)
    have inputs : SymCode.nextInputs c q = ins := by
      change (c.nexts.lookup q).getD [] = ins
      rw [lookup_entry c.nexts (nexts.nodup nodup) mem]
      rfl
    rw [inputs]
    exact List.mem_append_right _ hit

end DescribeProof.Formed

namespace FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

/-- A row executed as its node has it begins no overlap site: a node has no control
for one (`PlainPoints.overlap_unrealized`). -/
theorem never_launches {w : Witness R} {permits : HostPermits}
    (h : RunsAt w permits src env entryStart received m)
    {st : Strand SourcePt} {callers : List (Frame SourcePt)} (live : m.ended = none) (found : m.strand? s = some st)
    (owes : st.pending = []) (runs : st.mode = .run) (frames : st.frames = f :: callers) {store : Store}
    {events : List RowEvent} {ms : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt} :
    execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] ≠ .ok store events (.overlap ms cells next) := by
  intro row
  replace row : execRow st.reach (Code.rowAt (R.started src entryStart received) f.point f.act) m.store [] =
      .ok store events (.overlap ms cells next) := row
  exact h.noLaunch s st f _ _ _ _ _ ⟨h.reaches, live, found, owes, runs, callers, frames⟩ row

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
    (step : stepBy (R.code src) env m s = some m1) : PlainJump R src m f st := by
  intro store events next row
  have reached := reach.tail (s := .strand s) (m'' := m1)
    ((stepBy_started (R.started src entryStart received) env m s).trans step)
  exact Others.ready_plain (h.runsAt free reached) (goto_ready ready at_ row step)

/-- A run that needs references gathers them at the first point. Its only
success goes to the launch point, and a failed read is not an operation. -/
def Prepares (p : SourcePt) (row : Row SourcePt) : Prop :=
  ∀ r t, Does r (fun _ _ c => ∃ refs, c = .goto { p with caller := some (.launch none refs p.inside) })
    False row t []

theorem prepares_refs (p : SourcePt) (home : String → ActId) (names : List String) :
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

/-- The row at a point of an overlap site that is not yet launching gathers
the references of the members, whose reads stop for no operation. -/
theorem site_prepares_at {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env entryStart received)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (quiet : PlainPoints.LaunchFreeAt (R.started src entryStart received) env m)
    (ready : Ready m s f) (caller : f.point.caller = none) {z : SourceSite}
    (site : (R.code src).siteAt f.point = some z) :
    f.point.phase = 0 ∧ Prepares f.point (Code.rowAt (R.code src) f.point f.act) := by
  change f.point.phase = 0 ∧ Prepares f.point ((R.code src).rowAt f.point f.act)
  obtain ⟨running, strand, at_, _, owes, mode, callers, frames⟩ := ready
  have row : (R.code src).rowAt f.point f.act =
      siteRow (R.code src).base.params (R.code src).base.source z f.point f.act := by
    simp only [SiteCode.rowAt, site]
  have form : z.form = .run := by
    have listed := List.find?_some site
    cases kind : z.form <;> simp [caller, kind] at listed ⊢
  refine ⟨SiteCode.siteAt_run site form, ?_⟩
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
        quiet s strand f m.store [] ms cells next ⟨reach, running, at_, owes, mode, callers, frames⟩
      change ∀ ms cells next, execRow strand.reach ((R.code src).rowAt f.point f.act) m.store [] ≠
        .ok m.store [] (.overlap ms cells next) at impossible
      rw [row] at impossible
      exact impossible _ _ _ rfl
  · rw [row]
    exact prepares_refs _ _ _

theorem site_prepares {w : Witness R} {permits : HostPermits} (h : RunsAt w permits src env entryStart received m)
    (ready : Ready m s f) (caller : f.point.caller = none) {z : SourceSite}
    (site : (R.code src).siteAt f.point = some z) :
    f.point.phase = 0 ∧ Prepares f.point (Code.rowAt (R.code src) f.point f.act) :=
  site_prepares_at h.static h.reaches h.noLaunch ready caller site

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
  walked : R.Walked src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs
  follows : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs
  slots : R.SlotsHold src f (R.reading src m prior s f) inputs
  started : R.StartedHold src (m :: prior) s f inputs
  preparing : ∀ names, (R.code src).preparationNames f.point = some names →
    f.point.phase = 0 ∧ Prepares f.point (Code.rowAt (R.code src) f.point f.act)
  shape : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act ∨
    (f.point.phase = 0 ∧ Prepares f.point (Code.rowAt (R.code src) f.point f.act)) ∨
    (f.point.phase = 2 ∧ Code.rowAt (R.code src) f.point f.act = loopHeaderRow fn f.point f.act)

/-- The row at a loop's phase 2 is the header of a counted loop that is a
site, or the source's own. -/
theorem Here.site_header {w : Witness R} {permits : HostPermits} {strand : Strand SourcePt} {fn : SourceFn}
    {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src m prior s f strand fn s0 st0 inputs)
    (h : StaticPremises w permits src env entryStart received) (phase : f.point.phase = 2) :
    s0.stmt.prod = "for_stmt" ∨ Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act := by
  have found : (R.code src).base.source.fn? f.point.fn = some fn := here.fn_
  change _ ∨ (R.code src).rowAt f.point f.act = _
  cases site : (R.code src).siteAt f.point with
  | some z =>
    have form : z.form = .run := by
      have listed := List.find?_some site
      cases kind : z.form <;> simp [here.caller, kind] at listed ⊢
    have := SiteCode.siteAt_run site form
    omega
  | none =>
    have row : (R.code src).rowAt f.point f.act = (R.code src).plainRow f.point f.act := by
      simp only [SiteCode.rowAt, site, here.caller]
    have leave : (f.point.phase == runLeavePhase) = false := by rw [phase]; rfl
    have resume : (f.point.phase == loopLaunchPhase) = false := by rw [phase]; rfl
    cases header : (f.point.phase == 2 && (R.code src).isLoop f.point.fn f.point.pos) with
    | false =>
      right
      rw [row]
      show (R.code src).plainRow f.point f.act =
        sourceRowOf (R.code src).base.params (R.code src).base.source posInfo f.point f.act
      simp only [SiteCode.plainRow, found, header, leave, resume, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | true =>
      left
      obtain ⟨z, mem, is⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 header).2
      simp only [Bool.and_eq_true, beq_iff_eq] at is
      obtain ⟨⟨name, kind⟩, first⟩ := is
      obtain ⟨k, fnz, _, sound⟩ := h.contexts.sites z mem
      rw [name, found] at fnz
      obtain rfl := Option.some.inj fnz
      have loops : ∃ pi, posInfo fn z.first = some pi ∧ pi.stmt.prod = "for_stmt" ∧
          (enterWith fn.body z.first 0).isSome = true := by
        cases form : z.form with
        | run =>
          rw [form] at kind
          exact absurd kind (by decide)
        | loop =>
          rw [form] at sound
          exact sound
        | certified =>
          rw [form] at sound
          exact sound
      obtain ⟨pi, info, is, _⟩ := loops
      rw [first] at info
      obtain ⟨pi', info', stmt, _⟩ := position_info here.stands
      obtain rfl := Option.some.inj (info.symm.trans info')
      rw [← stmt]
      exact is

theorem here_at {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env entryStart received)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (quiet : PlainPoints.LaunchFreeAt (R.started src entryStart received) env m)
    (redirect : ∀ st ∈ m.strands, st.redirect = [])
    (caller : f.point.caller = none)
    (covered : RunsCovered) (described : R.Described src env entryStart (m :: prior)) (ready : Ready m s f)
    (source : R.InSource src f.point) :
    ∃ strand fn s0 st0 inputs, Here R src m prior s f strand fn s0 st0 inputs := by
  obtain ⟨inputs, walked, follows, slots, started⟩ := described.1 s f ready source
  have formed := acceptedCodeFormed R src h.accepts h.reads
  obtain ⟨st0, v, state, holds, covers, _⟩ := covered R src h.accepts h.reads h.laws h.sound _ _ inputs (traced_run walked.traced)
  obtain ⟨fn, mem, named, s0, stands, e, he, source⟩ := Formed.point_edge h.accepts h.reads caller state
  obtain ⟨running, strand, at_, live, owes, mode, callers, frames⟩ := ready
  have ready : Ready m s f := ⟨running, strand, at_, live, owes, mode, callers, frames⟩
  refine ⟨strand, fn, s0, st0, inputs, {
    ready, at_, mem, named, caller, stands, state, walked, follows, slots, started
    plain := redirect strand (List.mem_of_find?_eq_some at_)
    fn_ := by rw [named]; exact Formed.found_fn h.reads mem
    own := (SourcePt.reading_plain caller).1 f.act
    wellFormed := Formed.accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
    formed := fun acts => DescribeProof.transfers_formed R src h.accepts h.reads _ _ _
    admits := ⟨v, holds, covers⟩
    preparing := by
      intro names prep
      cases site : (R.code src).siteAt f.point with
      | none => simp [SiteCode.preparationNames, site] at prep
      | some z => exact site_prepares_at h reach quiet ready caller site
    shape := ?_ }⟩
  change (R.code src).rowAt f.point f.act = _ ∨
    (f.point.phase = 0 ∧ Prepares f.point ((R.code src).rowAt f.point f.act)) ∨
    (f.point.phase = 2 ∧ (R.code src).rowAt f.point f.act = _)
  cases site : (R.code src).siteAt f.point with
  | none =>
    have row : (R.code src).rowAt f.point f.act = (R.code src).plainRow f.point f.act := by
      simp only [SiteCode.rowAt, site, caller]
    have found : (R.code src).base.source.fn? f.point.fn = some fn := by
      rw [named]
      exact Formed.found_fn h.reads mem
    have leave := Formed.off_site_phases he
    rw [source] at leave
    rw [row]
    by_cases header : (f.point.phase == 2 && (R.code src).isLoop f.point.fn f.point.pos) = true
    · exact .inr (.inr ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp header).1, by
        simp only [SiteCode.plainRow, found, header, ↓reduceIte]⟩)
    · left
      show (R.code src).plainRow f.point f.act =
        sourceRowOf (R.code src).base.params (R.code src).base.source posInfo f.point f.act
      simp only [SiteCode.plainRow, found, header, leave.1, leave.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | some z =>
    exact .inr (.inl (site_prepares_at h reach quiet ready caller site))

theorem here_of {w : Witness R} {permits : HostPermits} (h : RunsAt w permits src env entryStart received m)
    (covered : RunsCovered) (described : R.Described src env entryStart (m :: prior)) (ready : Ready m s f)
    (source : R.InSource src f.point) :
    ∃ strand fn s0 st0 inputs, Here R src m prior s f strand fn s0 st0 inputs := by
  exact here_at h.static h.reaches h.noLaunch
    (fun st mem => ((reached_strands h.source.1 h.source.2.2.1).2.2 st mem).redirect)
    (Others.ready_plain h ready) covered described ready source

namespace Here

variable {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
  {inputs : SValuation → Prop}

theorem row (h : Here R src m prior s f strand fn s0 st0 inputs) :
    ∀ {r : StrandReach} {before store : Store} {events : List RowEvent} {ctl : Control SourcePt},
    execRow r (Code.rowAt (R.code src) f.point f.act) before [] = .ok store events ctl →
    (∀ q, ctl = .goto q → q.caller = none) →
    Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act ∨
      (f.point.phase = 2 ∧ ∃ q, ctl = .goto q) := by
  intro r before store events ctl ran ordinary
  rcases h.shape with source | ⟨_, prepares⟩ | ⟨phase, header⟩
  · exact .inl source
  · obtain ⟨_, eq⟩ := (prepares _ _).1 _ _ _ ran
    cases ordinary _ eq
  · rw [header] at ran
    exact .inr ⟨phase, own_execRow_finishes r
      (loopHeaderRow_finishes (Q := fun c => ∃ q, c = .goto q) (fun q => ⟨q, rfl⟩) _ _ _) ran⟩

/-- A row that ends otherwise than at a launch prepares nothing. -/
theorem unprepared (h : Here R src m prior s f strand fn s0 st0 inputs)
    {r : StrandReach} {before store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow r (Code.rowAt (R.code src) f.point f.act) before [] = .ok store events ctl)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none) : (R.code src).preparationNames f.point = none := by
  cases role : (R.code src).preparationNames f.point with
  | none => rfl
  | some names =>
    obtain ⟨_, eq⟩ := ((h.preparing names role).2 _ _).1 _ _ _ ran
    cases ordinary _ eq

/-- A site can only prepare a jump. Object creation and atomic entry and
completion therefore use the row of the source statement. -/
theorem source_of_non_goto (h : Here R src m prior s f strand fn s0 st0 inputs)
    {r : StrandReach} {before store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow r (Code.rowAt (R.code src) f.point f.act) before [] = .ok store events ctl)
    (other : ∀ q, ctl ≠ .goto q) :
    Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act := by
  rcases h.row ran (fun q eq => (other q eq).elim) with row | ⟨_, q, eq⟩
  · exact row
  · exact (other q eq).elim

/-- A step that goes to another row leaves a running frame there, at an ordinary
point where the next machine prepares no launch. -/
theorem ordinary (h : Here R src m prior s f strand fn s0 st0 inputs)
    {m1 : Machine SourcePt} (next : Others.PlainReady m1)
    (step : stepBy (R.started src entryStart received) env m s = some m1)
    {t : Store} {evs : List RowEvent} {q : SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t evs (.goto q)) :
    q.caller = none := by
  change execRow strand.reach (Code.rowAt (R.started src entryStart received) f.point f.act) m.store [] =
    .ok t evs (.goto q) at ran
  exact next s { f with point := q } (goto_ready h.ready h.at_ ran step)

/-- The same at a step of an accepted program's execution. -/
theorem ordinary_step (h : Here R src m prior s f strand fn s0 st0 inputs) {w : Witness R} {permits : HostPermits}
    (premises : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {m1 : Machine SourcePt} (step : stepBy (R.started src entryStart received) env m s = some m1)
    {t : Store} {evs : List RowEvent} {q : SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t evs (.goto q)) :
    q.caller = none :=
  h.ordinary (fun _ _ ready => Others.ready_plain (premises.runsAt free (reach.tail (s := .strand s) step)) ready)
    step ran

/-- A preparation can neither jump to a plain point nor stop at an operation. -/
theorem source_or_blocked (h : Here R src m prior s f strand fn s0 st0 inputs)
    (ph : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase) (jumps : PlainJump R src m f strand) :
    ((R.code src).preparationNames f.point = none ∧ Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act) ∨
    ∀ post site, Does strand.reach post site (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  cases role : (R.code src).preparationNames f.point with
  | some names =>
    right
    intro post site
    have prep := (h.preparing names role).2
    constructor
    · intro t evs ctl ran
      obtain ⟨_, rfl⟩ := (prep _ _).1 _ _ _ ran
      cases jumps _ _ _ ran
    · exact fun why ran owner => ((prep _ _).2 why ran owner).elim
  | none =>
    rcases h.shape with source | ⟨_, prep⟩ | ⟨phase, _⟩
    · exact .inl ⟨rfl, source⟩
    · right
      intro post site
      constructor
      · intro t evs ctl ran
        obtain ⟨_, rfl⟩ := (prep _ _).1 _ _ _ ran
        cases jumps _ _ _ ran
      · exact fun why ran owner => ((prep _ _).2 why ran owner).elim
    · exact (ph.1 phase).elim

theorem after_start (h : Here R src m prior s f strand fn s0 st0 inputs)
    (later : f.point.phase ≠ 0) : (R.code src).preparationNames f.point = none := by
  cases role : (R.code src).preparationNames f.point with
  | none => rfl
  | some names => exact (later (h.preparing names role).1).elim

theorem later (h : Here R src m prior s f strand fn s0 st0 inputs)
    (first : f.point.phase ≠ 0) (header : f.point.phase ≠ 2) :
    Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act := by
  rcases h.shape with source | ⟨phase, _⟩ | ⟨phase, _⟩
  · exact source
  · exact absurd phase first
  · exact absurd phase header

theorem reach_plain (h : Here R src m prior s f strand fn s0 st0 inputs) : strand.reach.redirect = [] := by
  unfold Strand.reach
  split <;> exact h.plain

theorem along (h : Here R src m prior s f strand fn s0 st0 inputs) :
    Along R src m prior s f st0 inputs [] (R.reading src m prior s f) inputs :=
  .start h.state h.walked.stands h.admits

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
  obtain ⟨acts, begins, listed, transfer⟩ := coded e' he'
  have from_ : e'.src = f.point := ((Formed.symEdges_fine _ _ _).2.1 e' he').1
  rw [from_, h.state] at transfer
  rw [from_] at listed
  exact ⟨acts, ⟨begins.1, fun passed => ⟨[], by rw [begins.2 passed, List.append_nil]⟩⟩,
    Formed.listed_kept accepts reads h.state listed, transfer⟩

end Here

end FormsProof

end Kernel
