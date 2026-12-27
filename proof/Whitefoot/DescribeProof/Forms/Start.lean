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
statement at the point, the state there, the run, and that the row is the
source's, since no row of an accepted program begins an overlap site
(`never_launches`). `here_of` gives it. The point has an edge (`point_edge`),
and the code then has a transfer for each edge of it (`Here.listed`).
-/

namespace Kernel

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
  have row : execRow st.reach (Code.rowAt (R.started src entryStart received) f.point f.act) m.store [] =
      .ok store events (.overlap ms cells next) := row
  rw [row] at real
  exact PlainPoints.overlap_unrealized real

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
  row : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act ∨
    Code.rowAt (R.code src) f.point f.act = .outside whyNormalExit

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
  obtain ⟨fn, mem, named, s0, stands, _⟩ := Formed.point_edge h.accepts h.reads caller state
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
    row := ?_ }⟩
  show (R.code src).rowAt f.point f.act = _ ∨ (R.code src).rowAt f.point f.act = _
  cases site : (R.code src).siteAt f.point with
  | none => exact .inl (SiteCode.rowAt_base site f.act)
  | some z =>
    have row : (R.code src).rowAt f.point f.act = siteRow (R.params src) (R.source src) z f.act := by
      simp only [SiteCode.rowAt, site, caller]
      rfl
    obtain ⟨_, _, g, fnz, entries⟩ := h.contexts.sites z (List.mem_of_find?_eq_some site)
    obtain ⟨ms, all, _⟩ := RowReasons.mapM_ok_each (entries f.act)
    have launch : z.positions.mapM (siteMember (R.params src) (R.source src) z g f.act) = .ok ms := all
    right
    rw [row]
    unfold siteRow at row ⊢
    simp only [show (R.source src).fn? z.fn = some g from fnz, launch] at row ⊢
    cases next : z.positions.getLast?.bind (fun p => (followingWith g.body p).map (p, ·)) with
    | none => rfl
    | some x =>
      simp only [next] at row
      have ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
          .ok m.store [] (.overlap ms []
            { fn := z.fn
              pos := (stmtContinuation posInfo g x.1 x.2).1.1
              phase := (stmtContinuation posInfo g x.1 x.2).1.2 }) := by
        show execRow strand.reach ((R.code src).rowAt f.point f.act) m.store [] = _
        rw [row]
        rfl
      exact absurd ran (never_launches h free reach running at_ owes mode frames)

namespace Here

variable {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
  {inputs : SValuation → Prop}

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
  exact ⟨acts, begins, transfer⟩

end Here

end FormsProof

end Kernel
