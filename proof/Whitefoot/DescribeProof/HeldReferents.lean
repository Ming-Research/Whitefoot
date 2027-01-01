module

public import Whitefoot.DescribeProof.Expressions.HolderReads
public import Whitefoot.DescribeProof.Forms.Unreferred
public import Whitefoot.DescribeProof.MemberDeclared
public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.StartStore

/-!
# No reference points to a held binding (part L8, #2293)

The second row of a statement that moves a part reads the offsets of its
operands from bindings the first row wrote. No borrow starts at one of them,
and no key set that selects entries does (`RowTargets.point_unheld`). So each
reference a row records or passes on selects, and is supported by, places of
other bindings, and this holds of every last binding of the trace
(`recorded`). A held binding can therefore be read by the second row and end
later without ending a reference (`row_unselected`).

The caller of the entry may lend bindings of any name, in an activation the
execution never begins (`Admitted`).
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferents

open RowTargets Others FormsProof

/-- The bindings a reference of an execution may point to. -/
def Admitted (c : Started SiteCode) (a : ActId) (n : String) : Prop :=
  FrameReach.Lends (P := SourcePt) c a ∨ Unheld n

/-- Each last binding of the trace points to these alone. -/
def Recorded (c : Started SiteCode) (t : History) : Prop :=
  ∀ r i ts b, lastBind t r = some (i, ts, b) → ∀ p, p ∈ ts ∨ p ∈ b.places → RootOk (Admitted c) p

variable {c : Started SiteCode}

/-- So does each reference the store holds. -/
theorem Recorded.stored {m : Machine SourcePt} (old : Recorded c m.trace)
    (logged : ExitHistory.Logged m.store m.trace) : StoreOnly (Admitted c) m.store := by
  intro r h at_ _ p hp
  cases targets : h.targets with
  | none =>
    cases h with
    | owned v =>
      rw [FrameReach.owned_places] at hp
      cases hp
    | ref | range => cases targets
  | some ts =>
    obtain ⟨i, _, last, _⟩ := logged r h ts at_ targets
    refine old r i ts h.support last p ?_
    unfold Held.places at hp
    rw [targets] at hp
    exact List.mem_append.mp hp

theorem Recorded.append {t : History} (old : Recorded c t) {es : List RowEvent} (binds : BindsOnly (Admitted c) es)
    (s o : StrandId) : Recorded c (Creation.appendEvents t s o (es.map RowEvent.toEvKind)) := by
  intro r i ts b last
  rcases FrameSteps.bound_or_old _ _ last with new | prior
  · obtain ⟨ev, mem, eq⟩ := List.mem_map.mp new
    cases ev with
    | access => cases eq
    | refBind r' ts' b' =>
      simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact binds _ _ _ mem
  · exact old r i ts b prior

/-- The step before a launch only reads. -/
private theorem prepared_records {r : StrandReach} {names : List String} {home : String → ActId}
    {args : List (String × Held)} {k : List (String × Held) → SourcePt} {t u : Store} {acc evs : List RowEvent}
    {ctl : Control SourcePt} {Q : ActId → String → Prop} (old : BindsOnly Q acc)
    (ran : execRow r (readRefs home names args fun refs => .finish (.goto (k refs))) t acc = .ok u evs ctl) :
    BindsOnly Q evs ∧ ctl.passes = [] := by
  induction names generalizing acc args with
  | nil =>
    simp only [readRefs, execRow] at ran
    cases ran
    exact ⟨old, rfl⟩
  | cons n ns ih =>
    rw [readRefs] at ran
    simp only [execRow] at ran
    split at ran
    · exact ih (old.access _ _) ran
    · cases ran

theorem begins_passes {P : Type} {ctl : Control P} {args : List (String × Held)} (begins : FrameSteps.Begins ctl args)
    {v : String × Held} (mem : v ∈ args) : v.2 ∈ ctl.passes := by
  rcases begins with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
  all_goals exact List.mem_map_of_mem (f := (·.2)) mem

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
  {t : Store} {evs : List RowEvent} {ctl : Control SourcePt}

/-- A row an execution runs records and passes on only such references. -/
theorem row_recorded (h : RunsAt w permits src env start received m)
    (old : Recorded (R.started src start received) m.trace) (ready : Ready m s f) (found : m.strand? s = some st)
    (ran : execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t evs ctl) :
    BindsOnly (Admitted (R.started src start received)) evs ∧
      ∀ v ∈ ctl.passes, Only (Admitted (R.started src start received)) v := by
  have caller := ready_plain h ready
  have straight : st.reach.redirect = [] := by
    have plain := ((reached_strands h.source.1 h.source.2.2.1).2.2 st (List.mem_of_find?_eq_some found)).redirect
    unfold Strand.reach
    split <;> exact plain
  have store := old.stored (ExitHistory.recordedAt h.source)
  have whole := ran
  change execRow st.reach ((R.code src).rowAt f.point f.act) m.store [] = _ at ran
  cases site : (R.code src).siteAt f.point with
  | none =>
    simp only [SiteCode.rowAt, site, caller] at ran
    have forms := plain_forms (act := f.act) (R := Admitted (R.started src start received))
      (MemberStacks.supplies_foreign h.rows.texts) h.contexts.names.source fun _ fn at_ pi info =>
        have name : f.point.fn = fn.name := (by simpa using List.find?_some at_ : fn.name = f.point.fn).symm
        (point_unheld h.reads (List.mem_of_find?_eq_some at_) name info).mono fun _ => .inr
    obtain ⟨_, passes, _, _, binds⟩ := forms.run straight _ _ _ _ _ store ran
    exact ⟨binds .nil, passes⟩
  | some z =>
    simp only [SiteCode.rowAt, site] at ran
    unfold siteRow at ran
    split at ran
    · cases ran
    split at ran
    · split at ran
      · split at ran
        · cases ran
        split at ran
        · cases ran
        obtain ⟨live, st', found', _, pending, mode, rest⟩ := ready
        cases found.symm.trans found'
        simp only [execRow] at ran
        cases ran
        exact (h.noLaunch s st f _ _ _ _ _ ⟨h.reaches, live, found, pending, mode, rest⟩ whole).elim
      · obtain ⟨binds, none_⟩ := prepared_records .nil ran
        exact ⟨binds, fun v mem => by rw [none_] at mem; cases mem⟩
    · split at ran
      all_goals first
        | (rename_i role
           rw [caller] at role
           cases role
           done)
        | cases ran

/-- No last binding at a machine of an execution points to a held binding, but
where the entry's caller lent one of such a name. -/
theorem recorded (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) :
    Recorded (R.started src start received) m.trace := by
  have caller : start.CallerPlain := by
    obtain ⟨_, _, typed, _⟩ := h.base.entry.2.typed
    exact typed.callerPlain
  refine reaches_invariant (fun x : Machine SourcePt => Recorded (R.started src start received) x.trace) ?_ ?_ reach
  · intro r i ts b last p mem a n root
    obtain ⟨x, v, rfl, arg, targets, rfl⟩ := StartState.last_argument last
    have admits := (Code.entryStart_formed (P := SourcePt) (R.started src start received)).refs _ arg p
      (mem.imp_left fun mem => by rw [targets]; exact mem)
    obtain ⟨rfl, own⟩ := EntryStart.admits_binding admits root
    exact ⟨⟨.inl rfl, (caller _ own).bound⟩, .inl ⟨rfl, fun empty => by rw [empty] at own; cases own⟩⟩
  intro x y by_ before old step
  have here := h.runsAt free before
  by_cases strand : ∃ id, by_ = .strand id
  · obtain ⟨id, rfl⟩ := strand
    change stepBy (R.started src start received) env x id = some y at step
    obtain ⟨z, eff, next⟩ := stepBy_next step
    unfold stepBy at step
    simp only [next] at step
    split at step
    · obtain rfl := Option.some.inj step
      intro r i ts b last
      rcases FrameSteps.step_binds (n := z) here.source next last with prior | ⟨st, f, u, es, ctl, run, res, _, new⟩
      · exact old r i ts b prior
      obtain ⟨_, live, found, pending, mode, rest⟩ := Realized.run_running.mp run
      obtain ⟨_, ⟨st', found', active⟩, _⟩ := stepStrand_next_shape next
      cases found.symm.trans found'
      obtain ⟨binds, passes⟩ := row_recorded here old ⟨live, st, found, active, pending, mode, rest⟩ found res
      rcases new with row | ⟨args, begins, v, mem, targets, rfl⟩
      · rw [RowKept.trace_after _ (ExitHistory.recording here.source)] at row
        exact old.append binds _ _ r i ts b row
      · intro p hp
        refine passes v.2 (begins_passes begins mem) p (List.mem_append.mpr (hp.imp_left fun hp => ?_))
        rw [targets]
        exact hp
    · cases step
  · have same := FrameSteps.other_binds here.source step fun id eq => strand ⟨id, eq⟩
    exact fun r i ts b last => old r i ts b ((same r).symm.trans last)

/-- The entry's caller lends nothing under the activation of a frame. -/
theorem lent_apart (reach : Reaches c env (Machine.start c) m) (ready : Ready m s f) :
    ¬ FrameReach.Lends (P := SourcePt) c f.act := by
  intro lent
  obtain ⟨_, st, found, _, _, _, _, frames⟩ := ready
  refine (FrameReach.lends_reaches reach lent).2.2 st (List.mem_of_find?_eq_some found) ?_
  have top : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  exact List.mem_append_left _ (List.mem_map.mpr ⟨FrameReach.key f, List.mem_map.mpr ⟨f, top, rfl⟩, rfl⟩)

theorem Recorded.unselected {t : History} (old : Recorded c t) {act : ActId}
    (own : ¬ FrameReach.Lends (P := SourcePt) c act) {y : String} (slot : RootTypes.Slot y) :
    Unselected t (.binding act y) :=
  fun b i ts base last _ q mem root => ((old b i ts base last q mem act y root).2).elim own fun unheld => unheld slot

/-- No valid reference points to a held binding of the frame that runs next. -/
theorem held_unselected (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) {y : String} (slot : RootTypes.Slot y) :
    Unselected m.trace (.binding f.readAct y) := by
  rw [read_ready (h.runsAt free reach).toLandsAt ready]
  exact (recorded h free reach).unselected (lent_apart reach ready) slot

/-- Nor does one after the frame's row. -/
theorem row_unselected (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some st)
    (ran : execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t evs ctl)
    {y : String} (slot : RootTypes.Slot y) :
    Unselected (m.emit s (evs.map RowEvent.toEvKind)).trace (.binding f.readAct y) := by
  have here := h.runsAt free reach
  have old := recorded h free reach
  have trace : (m.emit s (evs.map RowEvent.toEvKind)).trace =
      Creation.appendEvents m.trace s (m.originOf s) (evs.map RowEvent.toEvKind) := by
    rw [Machine.emit, ite_eq_left (ExitHistory.recording here.source)] <;> rfl
  rw [trace, read_ready here.toLandsAt ready]
  exact (old.append (row_recorded here old ready found ran).1 _ _).unselected (lent_apart reach ready) slot

/-- So none points to a binding that holds an operand of a part move, whether
the row moved the value or read it. -/
theorem names_unselected (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some st)
    (ran : execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t evs ctl)
    {scope : List (String × String)} {tree : Tree} {move : PartMove} (moved : partMove? scope tree = some move) :
    ∀ name ∈ move.names f.point.pos,
      Unselected (m.emit s (evs.map RowEvent.toEvKind)).trace (.binding f.readAct name.2) := by
  intro name mem
  obtain ⟨⟨z, a⟩, held, rfl⟩ := List.mem_map.1 mem
  obtain ⟨i, at_⟩ := List.getElem?_of_mem held
  exact row_unselected h free reach ready found ran
    ⟨i, f.point.pos, congrArg (binderName · f.point.pos) (RootTypes.partMove_numbered moved i (z, a) at_)⟩

#print axioms recorded
#print axioms row_unselected

end Kernel.DescribeProof.HeldReferents
