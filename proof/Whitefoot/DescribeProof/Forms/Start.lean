import Whitefoot.DescribeProof.Since
import Whitefoot.DescribeProof.Forms.Edges
import Whitefoot.ConcurrencyProof.PlainPoints
import Whitefoot.DescribeProof.CallerRecords
import Whitefoot.DescribeProof.Others
import Whitefoot.DescribeProof.Transfers
import Whitefoot.DescribeProof.Expressions.Listed

/-!
# Where a strand stands that executes a row next (part L8, #2025)

`Described` gives a symbolic run at each point where a strand executes a row
next. `Here` is what a row and the edges of its point take of that: the
statement at the point, the state there and the run. A row with an ordinary
successor is the source's or a counted site's header. A launch realizes no
node (`never_launches`), and a step preparing one goes to a launch point.
`here_of` gives this classification. Acceptance asks that the code
goes on from each point the program reaches (`incompleteFlow`), so the point
has an edge (`point_edge`), and the code then has a transfer for each edge of
it (`Here.listed`).
-/

namespace Kernel

namespace DescribeProof.Formed

section Built

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)}

/-- What a function's code records of arrivals is of the edges it goes on
by. -/
theorem arrivals_live {sig : EntrySig σ} (entry : sp.entry f = some sig) {a}
    (ha : a ∈ (buildFn prm sp src f settled).arrivals) : ∃ e ∈ liveEdges prm sp src f, a.1 = (e.src, e.dst) := by
  unfold buildFn at ha
  rw [entry] at ha
  obtain ⟨key, hkey, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hkey)
  obtain ⟨⟨e, vs, last, hdr⟩, hc, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e', he', shape⟩ := List.mem_map.1 hc
  have same := chainOf_edge f (sp.localInvariant f) e'
  rw [shape] at same
  have same : e = e' := same
  subst same
  exact ⟨e, he', rfl⟩

/-- What it records of its ends is of the edges that end its activation. -/
theorem exits_ending {sig : EntrySig σ} (entry : sp.entry f = some sig) {x}
    (hx : x ∈ (buildFn prm sp src f settled).exits) : ∃ e ∈ exitEdges prm sp src f, x.arrive.src = e.src := by
  have eq : (buildFn prm sp src f settled).exits =
      ((exitEdges prm sp src f).filterMap SymEdge.exitPoints).map (·.2) := by
    unfold buildFn
    rw [entry]
    rfl
  rw [eq] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e, he, made⟩ := List.mem_filterMap.1 hy
  refine ⟨e, he, ?_⟩
  unfold SymEdge.exitPoints at made
  obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.1 made
  rfl

end Built

/-! ## What a point's form needs -/

private theorem range_some (n : Nat) : List.range (max 1 n) ≠ [] := by
  intro none'
  have len := congrArg List.length none'
  rw [List.length_range, List.length_nil] at len
  omega

/-- A point that needs edges or ends by its statement's form needs one at
least. -/
theorem needed_some {prm : RowParams} {src : Source} {f : SourceFn} {s : Tree} {p : SourcePt} {ks ends : List Nat}
    (h : neededEdges prm src f s p = some (ks, ends)) : ks ≠ [] ∨ ends ≠ [] := by
  unfold neededEdges at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (simp only [Option.bind_eq_some_iff] at h
       obtain ⟨_, _, h⟩ := h)
    | skip
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl (List.cons_ne_nil _ _))
    | (cases h; exact .inr (List.cons_ne_nil _ _))
    | (cases h; exact .inl (range_some _))

section Source

variable {R : Reader} {src : SourceProgram}

theorem part_exits (R : Reader) (src : SourceProgram) (f : SourceFn) : ∃ settled,
    (partOf R src f).exits = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).exits := by
  unfold partOf settledFn
  dsimp only
  split
  · exact ⟨[], rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨[], rfl⟩

theorem symbolic_exits (R : Reader) (src : SourceProgram) :
    (R.symbolic src).exits = (R.source src).fns.flatMap fun f => (partOf R src f).exits := by
  change ((R.source src).fns.map (partOf R src)).flatMap (·.exits) = _
  rw [List.flatMap_map]

/-- A function of the source is the one its name finds. -/
theorem found_fn (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) :
    (R.source src).fn? f.name = some f := by
  cases found : (R.source src).fn? f.name with
  | none => exact absurd (beq_self_eq_true f.name) (by simpa using List.find?_eq_none.1 found f hf)
  | some g =>
    have mem := List.mem_of_find?_eq_some found
    have name : g.name = f.name := by simpa using List.find?_some found
    rw [same_of_nodup_map reads.functionKeys g mem f hf name]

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

/-- The code goes on from each point the program reaches, or ends there. -/
theorem point_edge (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) :
    ∃ f ∈ (R.source src).fns, p.fn = f.name ∧ ∃ s0, stmtAt f.body p.pos = some s0 ∧
      ∃ e, (e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
        e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) ∧ e.src = p := by
  obtain ⟨f, hf, named, reached⟩ := point_reached reads caller state
  refine ⟨f, hf, named, ?_⟩
  have entered : p ∈ (R.source src).fns.map entryOf ++ (R.symbolic src).arrivals.map (·.1.2) := by
    refine List.mem_append.2 ?_
    rcases reached with rfl | ⟨e, he, rfl⟩
    · exact .inl (List.mem_map.2 ⟨f, hf, rfl⟩)
    · obtain ⟨settled, sig, entry, _, arrivals⟩ := part_built R src reads f hf
      obtain ⟨a, ha, eq⟩ := buildFn_arrivals _ _ _ f settled entry e he
      refine .inr (List.mem_map.2 ⟨a, ?_, by rw [eq]⟩)
      rw [symbolic_arrivals]
      exact List.mem_flatMap.2 ⟨f, hf, arrivals ▸ ha⟩
  have flow := List.filter_eq_nil_iff.1 accepts.complete.1 p (List.mem_eraseDups.2 entered)
  have here : (statesOf (R.symbolic src) (R.derives src)).lookup (SPt.of p) = some st := state
  have fn_ : (R.source src).fn? p.fn = some f := by rw [named]; exact found_fn reads hf
  simp only [here, fn_, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at flow
  cases stands : stmtAt f.body p.pos with
  | none =>
    rw [stands] at flow
    exact absurd rfl flow
  | some s0 =>
    refine ⟨s0, rfl, Classical.byContradiction fun none_ => ?_⟩
    have off : ∀ g ∈ (R.source src).fns, ∀ e,
        (e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g ∨
          e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) g) → (e.src == p) = false := by
      intro g hg e he
      refine beq_eq_false_iff_ne.2 fun same => ?_
      have fnName : e.src.fn = g.name := (edge_at _ _ _ g (listed_edge he)).2.1
      have eq : g = f := same_of_nodup_map reads.functionKeys g hg f hf
        (fnName.symm.trans ((congrArg SourcePt.fn same).trans named))
      subst eq
      exact none_ ⟨e, he, same⟩
    have noEdges : ((R.symbolic src).arrivals.flatMap fun x => if x.1.1 == p then x.2 else []) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun x hx => ?_
      rw [symbolic_arrivals] at hx
      obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨settled, sig, entry, _, arrivals⟩ := part_built R src reads g hg
      obtain ⟨e, he, key⟩ := arrivals_live entry (arrivals ▸ hx)
      rw [key, off g hg e (.inl he)]
      rfl
    have noEnds : ∀ k, ((R.symbolic src).exits.any fun x => x.arrive.src == p && x.arrive.choice == some k &&
        (R.symbolic src).table.any (·.1 == x.point)) = false := by
      intro k
      refine List.any_eq_false.2 fun x hx => ?_
      rw [symbolic_exits] at hx
      obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨settled, exits⟩ := part_exits R src g
      obtain ⟨sig, entry, _⟩ := reads.entry g hg
      obtain ⟨e, he, key⟩ := exits_ending entry (exits ▸ hx)
      rw [key, off g hg e (.inr he)]
      simp
    rw [stands] at flow
    simp only [Option.map_some, noEdges, noEnds, List.any_nil, List.isEmpty_nil] at flow
    have wants : ∀ o : Option (List Nat × List Nat), (o = some ([], []) → False) →
        (match o with
          | some (ks, exits) => !(ks.all fun _ => false) || !(exits.all fun _ => false)
          | none => true) = true := by
      rintro (_ | ⟨_ | ⟨_, _⟩, _ | ⟨_, _⟩⟩) h
      · rfl
      · exact absurd rfl h
      · rfl
      · rfl
      · rfl
    exact flow (wants _ fun eq => (needed_some eq).elim (fun h => h rfl) fun h => h rfl)

end Source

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
  shape : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act ∨
    (f.point.phase = 0 ∧ Prepares f.point (Code.rowAt (R.code src) f.point f.act)) ∨
    (f.point.phase = 2 ∧ Code.rowAt (R.code src) f.point f.act = loopHeaderRow fn f.point f.act)

theorem here_of {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (described : R.Described src env entryStart (m :: prior)) (ready : Ready m s f) :
    ∃ strand fn s0 st0 inputs, Here R src m prior s f strand fn s0 st0 inputs := by
  have reach := newest_reached so.execution
  have caller := Others.ready_plain h free reach ready
  obtain ⟨inputs, traced, follows, slots, started⟩ := described.1 s f ready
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
        change ∀ ms cells next, execRow strand.reach ((R.code src).rowAt f.point f.act) m.store [] ≠
          .ok m.store [] (.overlap ms cells next) at impossible
        rw [row] at impossible
        exact impossible _ _ _ rfl
    · rw [row]
      exact prepares_refs _ _ _

namespace Here

variable {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
  {inputs : SValuation → Prop}

/-- Outside the two special phases, a row with an ordinary jump has
the source's code or can only stop for a non-operation. -/
theorem row (h : Here R src m prior s f strand fn s0 st0 inputs)
    (ph : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase) (jumps : PlainJump R src m f strand) :
    Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act ∨
    ∀ post site, Does strand.reach post site (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  rcases h.shape with source | ⟨_, prep⟩ | ⟨header, _⟩
  · exact .inl source
  · have does := prep strand.reach m.store
    refine .inr fun _ _ => ⟨?_, fun why ran owner => (does.2 why ran owner).elim⟩
    intro store events ctl ran
    obtain ⟨refs, rfl⟩ := does.1 _ _ _ ran
    cases jumps _ _ _ ran
  · exact absurd header ph.1

theorem executed (h : Here R src m prior s f strand fn s0 st0 inputs) :
    ∀ {store : Store} {events : List RowEvent} {ctl : Control SourcePt},
    execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl →
    (∀ q, ctl = .goto q → q.caller = none) →
    Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act ∨
      (f.point.phase = 2 ∧ ∃ q, ctl = .goto q) := by
  intro store events ctl ran ordinary
  rcases h.shape with source | ⟨_, prepares⟩ | ⟨phase, header⟩
  · exact .inl source
  · obtain ⟨_, eq⟩ := (prepares _ _).1 _ _ _ ran
    cases ordinary _ eq
  · rw [header] at ran
    exact .inr ⟨phase, own_execRow_finishes strand.reach
      (loopHeaderRow_finishes (Q := fun c => ∃ q, c = .goto q) (fun q => ⟨q, rfl⟩) _ _ _) ran⟩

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
  have mem := Formed.listed_edge he
  have own := (Formed.edge_at _ _ _ g mem).1
  rw [at_] at coded own
  refine ⟨List.ne_nil_of_mem own, fun e' he' => ?_, at_ ▸ Listed.source_position _ _ _ g mem⟩
  obtain ⟨acts, begins, transfer⟩ := coded e' he'
  have from_ : e'.src = f.point := ((Formed.symEdges_fine _ _ _).2.1 e' he').1
  rw [from_, h.state] at transfer
  exact ⟨acts, begins, transfer⟩

end Here

end FormsProof

end Kernel
