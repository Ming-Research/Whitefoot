module

public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.Forms.Returning.ListTargets
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.Entries

/-!
# Which row an activation executed before it arrived in a returned list (#2124)

An activation that arrives at a later stage of a returned list, or at the
row that packs it, executed a stage of the same list last
(`arrival_stage`). It is not the activation's first arrival, since a
function is entered at phase 0 (`first_phase`), and the rows that read a
run's references or a counted loop's range go on at no such point.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open ReadyArrivalsProof DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {f g : Frame SourcePt} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}

/-- A call or a start of a source function enters it at phase 0. -/
private theorem entering_phase (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (made :: earlier))
    (described : R.Described src env start (made :: earlier))
    {st : Strand SourcePt} {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} (row : RanRow (R.started src start received) made s st g callers store events ctl)
    {entry : SourcePt} (source : R.InSource src entry)
    (enters : (∃ args dests resume, ctl = .call entry args dests resume) ∨
      ∃ args dest next walk, ctl = .start entry args dest next walk) : entry.phase = 0 := by
  have caller := Others.ready_plain (h.runsAt free (newest_reached ex)) row.ready
  obtain ⟨_, st0, _, state⟩ := EntryRows.ready_state h.static covered described row.ready
    (SiteCode.has_of_ran h.contexts.sites caller row.ran)
  have zero : ∀ {name}, EntryOf (R.params src) (R.source src) g.point.fn entry name → entry.phase = 0 := by
    rintro name (⟨k, _, at_, _⟩ | ⟨offset, t, there, kind, _⟩)
    · rw [at_]
      exact Formed.entry_phase k
    · obtain ⟨_, _, _, _, _, _, agrees⟩ := h.declarations _ _ _ there
      have none_ := (agrees.entered entry kind).2.2
      have some_ : ((R.source src).fn? entry.fn).isSome = true := source
      rw [none_] at some_
      cases some_
  rcases enters with ⟨args, dests, resume, rfl⟩ | ⟨args, dest, next, walk, rfl⟩
  · obtain ⟨name, at_, _⟩ := EntryCalls.row_begins h.accepts h.reads caller state
      (EntryRows.source_begins (ph := 0) caller (by exact fun no => no) row.ran)
    exact zero at_
  · obtain ⟨name, at_, _⟩ := EntryCalls.row_begins h.accepts h.reads caller state
      (EntryRows.source_begins (ph := 0) caller (by exact fun no => no) row.ran)
    exact zero at_

/-- An activation arrives first at phase 0. -/
theorem first_phase (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (ready : Ready m s f)
    (source : R.InSource src f.point) (first : R.lastPoint src prior s f = none) : f.point.phase = 0 := by
  cases prior with
  | nil =>
    obtain ⟨_, _, rfl⟩ := first_start so.execution ready
    show (Source.entryPt (R.source src)).phase = 0
    unfold Source.entryPt
    split
    · exact Formed.entry_phase _
    · rfl
  | cons made earlier =>
    have ex := (execution_tail so.execution).2
    have described : R.Described src env start (made :: earlier) := so.before _ (List.suffix_refl _)
    have lands := h.lands free so.execution
    rcases first_origin lands so.execution ready first with began | ⟨y, _, path⟩
    rotate_left
    · obtain ⟨past, older, _, _, _, _, _, _, _, _, _, sub, row, _⟩ :=
        EntryRows.clearing_received path lands so.execution ready.1
          (h.frozenUnread free _ (newest_reached so.execution)).1
      obtain ⟨g, _, eq, _⟩ := EntryRows.transfer_entry (lands.earlier so.execution sub) covered (so.before _ sub) row
      rw [eq]
      exact Formed.entry_phase _
    cases began with
    | call row _ _ => exact entering_phase h covered free ex described row source (.inl ⟨_, _, _, rfl⟩)
    | start row _ _ => exact entering_phase h covered free ex described row source (.inr ⟨_, _, _, _, rfl⟩)

/-- The row at a loop's phase 2 is the header of a counted loop that is a
site, or the source's own. -/
private theorem header_row {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
    {inputs : SValuation → Prop} (h : DescribePremises w permits src env start received)
    (here : Here R src m prior s g strand fn s0 st0 inputs) (phase : g.point.phase = 2) :
    s0.stmt.prod = "for_stmt" ∨ Code.rowAt (R.code src) g.point g.act =
      sourceRowOf (R.params src) (R.source src) posInfo g.point g.act := by
  have found : (R.code src).base.source.fn? g.point.fn = some fn := here.fn_
  change _ ∨ (R.code src).rowAt g.point g.act = _
  cases site : (R.code src).siteAt g.point with
  | some z =>
    have form : z.form = .run := by
      have listed := List.find?_some site
      cases kind : z.form <;> simp [here.caller, kind] at listed ⊢
    have := SiteCode.siteAt_run site form
    omega
  | none =>
    have row : (R.code src).rowAt g.point g.act = (R.code src).plainRow g.point g.act := by
      simp only [SiteCode.rowAt, site, here.caller]
    have leave : (g.point.phase == runLeavePhase) = false := by rw [phase]; rfl
    have resume : (g.point.phase == loopLaunchPhase) = false := by rw [phase]; rfl
    cases header : (g.point.phase == 2 && (R.code src).isLoop g.point.fn g.point.pos) with
    | false =>
      right
      rw [row]
      show (R.code src).plainRow g.point g.act =
        sourceRowOf (R.code src).base.params (R.code src).base.source posInfo g.point g.act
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

private theorem header_next {p : SourcePt} {ph : Nat} {c : Option SiteCaller} (h : ph ≠ 17) :
    (⟨p.fn, p.pos, ph, c⟩ : SourcePt).fn = p.fn ∧ (⟨p.fn, p.pos, ph, c⟩ : SourcePt).pos = p.pos ∧
      (⟨p.fn, p.pos, ph, c⟩ : SourcePt).phase ≠ 17 :=
  ⟨rfl, rfl, h⟩

/-- An activation that arrives in a returned list left a stage of that list
last: the row there held the item's operands, or completed the item. -/
theorem arrival_stage (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {fn : SourceFn}
    (fn_ : (R.source src).fn? f.point.fn = some fn) (at_ : ListPoint fn f.point) :
    ∃ made earlier g strand store events ctl s0 st0 inputs es i second e,
      CallRow R src prior s f.readAct made earlier g strand store events ctl ∧
      Here R src made earlier s g strand fn s0 st0 inputs ∧
      listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = some (es, i, second) ∧
      es[i]? = some e ∧ f.point ∈ ctl.continuations ∧
      ((f.point = { g.point with phase := 20 + 2 * i + 1 } ∧ ∃ move rest,
          partMove? (scopeAt fn g.point.pos) (.node "return_stmt" [e]) = some move ∧ second = false ∧
            ctl = .scopeExit [] rest f.point) ∨
        f.point = { g.point with phase := afterListed es.length i } ∧ ∃ v,
          Chosen (partMove? (scopeAt fn g.point.pos) (.node "return_stmt" [e])) second e v ∧
            Delivers (R.params src) (R.source src) g.point g.act v i f.point ctl) := by
  have caller := Others.ready_plain (h.runsAt free (newest_reached so.execution)) ready
  have source : R.InSource src f.point := by
    show ((R.source src).fn? f.point.fn).isSome = true
    rw [fn_]
    rfl
  cases last : R.lastPoint src prior s f with
  | none =>
    have zero := first_phase h covered free so ready source last
    rcases at_ with bad | ⟨bad, _⟩ <;> omega
  | some p =>
    obtain ⟨made, earlier, g, left, _⟩ := last_left so.execution last
    obtain ⟨_, strand, store, events, ctl, _, _, _, running, row, goes⟩ :=
      next_point (h.lands free so.execution) so.execution ready arrives left
    have soMade := soFar_before so left.1
    have sourceG := SiteCode.has_of_ran h.contexts.sites
      (Others.ready_plain (h.runsAt free (newest_reached soMade.execution)) left.2.1) row
    obtain ⟨strand', fnG, s0, st0, inputs, here⟩ :=
      here_of (h.runsAt free (newest_reached soMade.execution)) covered (so.before _ left.1) left.2.1 sourceG
    obtain rfl : strand' = strand := Option.some.inj (here.at_.symm.trans running)
    have called : CallRow R src prior s f.readAct made earlier g strand' store events ctl :=
      ⟨left.1, left.2.1, left.2.2.1, left.2.2.2, running, row⟩
    have own : Code.rowAt (R.code src) g.point g.act =
        sourceRowOf (R.params src) (R.source src) posInfo g.point g.act →
        (Avoids fnG g.point ctl ∨ StageEnds (R.params src) (R.source src) fnG g.point g.act ctl) := fun shape => by
      rw [shape] at row
      exact own_execRow_finishes strand'.reach (sourceRow_stage here.fn_ here.caller) row
    have from_ : Avoids fnG g.point ctl ∨ StageEnds (R.params src) (R.source src) fnG g.point g.act ctl := by
      rcases here.shape with shape | ⟨_, prep⟩ | ⟨two, shape⟩
      · exact own shape
      · obtain ⟨refs, rfl⟩ := (prep _ _).1 _ _ _ row
        rw [List.mem_singleton.1 goes] at caller
        cases caller
      · rcases header_row h here two with loop | shape'
        · -- The header goes on in the loop, which is no return.
          have onLoop : ∀ q ∈ ctl.continuations, q.fn = g.point.fn ∧ q.pos = g.point.pos ∧ q.phase ≠ 17 := by
            rw [shape] at row
            refine own_execRow_finishes strand'.reach
              (Q := fun ctl => ∀ q ∈ ctl.continuations, q.fn = g.point.fn ∧ q.pos = g.point.pos ∧ q.phase ≠ 17)
              ?_ row
            have one : ∀ q : SourcePt, q.fn = g.point.fn ∧ q.pos = g.point.pos ∧ q.phase ≠ 17 →
                ∀ n ∈ (Control.goto q).continuations, n.fn = g.point.fn ∧ n.pos = g.point.pos ∧ n.phase ≠ 17 :=
              fun q ok n mem => List.mem_singleton.1 mem ▸ ok
            unfold loopHeaderRow
            split
            · exact .outside _
            · refine .read _ _ fun _ => .read _ _ fun _ => ?_
              split
              · split
                · refine readRefs_finishes _ (fun _ => ?_) _ _
                  exact .finish _ (one _ (header_next (by decide)))
                · exact .finish _ (one _ (header_next (by decide)))
              · exact .outside _
          obtain ⟨name, pos, phase⟩ := onLoop _ goes
          rcases at_ with bad | ⟨_, ret⟩
          · exact absurd bad phase
          · have eq : fnG = fn := by
              rw [name, here.fn_] at fn_
              exact Option.some.inj fn_
            subst eq
            have stands := here.stands
            unfold Formed.prodAt at ret
            rw [pos, stands, Option.map_some, loop] at ret
            exact absurd ret (by decide)
        · exact own shape'
    have at' : f.point.fn = g.point.fn → fnG = fn := fun same => by
      have found := fn_
      rw [same, here.fn_] at found
      exact Option.some.inj found
    rcases from_ with away | ⟨t, es, i, second, e, stands, stage, item, next⟩
    · obtain ⟨same, not⟩ := away _ goes
      rw [at' same] at not
      exact absurd at_ not
    · have point : f.point = { g.point with phase := 20 + 2 * i + 1 } ∨
          f.point = { g.point with phase := afterListed es.length i } := by
        rcases next with ⟨_, _, _, _, rfl⟩ | ⟨_, _, delivers⟩
        · exact .inl (List.mem_singleton.1 goes)
        · exact .inr (delivers.next goes)
      have eq : fnG = fn := by
        rcases point with eq | eq
        · have same := congrArg SourcePt.fn eq
          exact at' same
        · have same := congrArg SourcePt.fn eq
          exact at' same
      subst eq
      obtain rfl := Option.some.inj (here.stands.symm.trans stands)
      refine ⟨made, earlier, g, strand', store, events, ctl, _, st0, inputs, es, i, second, e, called, here,
        stage, item, goes, ?_⟩
      rcases next with ⟨move, rest, moves, first, rfl⟩ | ⟨v, chosen, delivers⟩
      · have is := List.mem_singleton.1 goes
        exact .inl ⟨is, move, rest, moves, first, by rw [is]⟩
      · have is := delivers.next goes
        exact .inr ⟨is, v, chosen, by rw [is]; exact delivers⟩

end Kernel.FormsProof.ListStage
