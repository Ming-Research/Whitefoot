module

public import Whitefoot.OwnProofs.CaptureImmediate
public import Whitefoot.OwnProofs.CaptureResume
public import Whitefoot.OwnProofs.CaptureHostTurns
public import Whitefoot.OwnProofs.CaptureFinalEdge

/-! # Choosing the next cut with outstanding waits -/

@[expose] public section


namespace Kernel.CaptureArrival

open CapturePrefix SharesKept

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {R : SeqRun C P Ty} {m n : Machine P} {src : StepSource}
  {ms : Nat → Machine P} {ss : Nat → StepSource}
  {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop}
  {reads : Nat → ActId → List (Nat × Nat)} {vs : Nat → ActId → Valuation}
  {i : Nat}

/-- Read conditions at the next cut. A nonempty list identifies a running
head, so silence for a whole paused stack follows without a separate rule. -/
structure NextReads (R : SeqRun C P Ty) (n : Machine P) (future : ActId → List (Nat × Nat)) : Prop where
  same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w
  silent : ∀ act ∈ waitingActs n, future act = []
  present : ∀ act, future act ≠ [] → ∃ t ∈ n.strands, ∃ h ∈ t.frames, h.act = act
  reading : ∀ t ∈ n.strands, ∀ h ∈ t.frames, future h.act ≠ [] →
    (∃ tail, t.frames = h :: tail) ∧ t.mode = .run ∧
    ∀ fn j b, R.nodeOf h.point = some (fn, j) → R.prog[fn]? = some b →
      ∀ a v, (a, v) ∈ future h.act → CaptureFresh.freshAt b j a = true

/-- An activation on a still paused stack. The equalities end at i,
before installation. The machine at i+1 is used only for the wait mode,
actual transition and frame membership. -/
def Outstanding (R : SeqRun C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource)
    (tracks : Nat → ActId → Holder Ty → Loc Ty → Prop) (vs : Nat → ActId → Valuation)
    (i : Nat) (a : ActId) : Prop :=
  ∃ d : RowDone C P Ty, ∃ p start y, d.R = R ∧ WaitingOn d p ms ss start (i+1) y ∧
    Reaches R.code R.env (Machine.start R.code) d.m ∧
    (∀ j, start < j → j < i+1 → R.Reached (ms j) ∧ R.Arrival (ms j) ∧
      (ms j).ended = none ∧ R.Goes (ms j) (ss j) (ms (j+1))) ∧
    (∀ g ∈ d.st.frames, R.val d.m g = vs start g.act) ∧
    vs start a = vs i a ∧ tracks start a = tracks i a ∧ ∃ g ∈ y.frames, g.act = a

theorem Outstanding.fixed {a : ActId} (saved : Outstanding R ms ss tracks vs i a)
    (chosen : Chosen R.toRealized ms ss tracks reads i vs)
    (free : R.toRealized.MemberFree)
    (after : Reaches R.code R.env (Machine.start R.code) (ms (i+1)))
    (next : NextReads R (ms (i+1)) (reads (i+1)))
    (shape : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b → CaptureFresh.sourceShape b = true) :
    TurnLanding R.toRealized ms ss i a (vs i a) (tracks i a) (reads (i+1) a) (vs i a) (tracks i a) := by
  obtain ⟨d, p, start, y, rfl, wait, before, past, values, val, origin, g, mem, rfl⟩ := saved
  obtain ⟨_, _, _, look, paused⟩ := wait.current
  have quiet : reads (i+1) g.act = [] := by
    apply Classical.byContradiction
    intro ne
    have run := (next.reading y (List.mem_of_find?_eq_some look) g mem ne).2.1
    cases paused.mode with
    | all _ eq | one _ _ _ _ eq | guard _ eq => rw [run] at eq; contradiction
  obtain ⟨f, rest, frames, act, _, stack⟩ := paused.stack
  rw [frames, List.mem_cons] at mem
  rcases mem with rfl | below
  · rw [act] at val origin quiet ⊢
    exact wait.keep chosen (values d.f (by rw [stack]; exact List.mem_cons_self))
      val origin quiet (shape _ _ d.body) free before after past
  · exact wait.keep_caller chosen stack below
      (values g (by rw [stack]; exact List.mem_cons_of_mem _ below)) val origin quiet free before after past

/-- Each ordinary case identifies its actual source independently of
the assignment being installed. -/
inductive Ordinary (old : ActId → Valuation) : SeqRun C P Ty → Machine P → StepSource → Prop where
  | row {d : RowDone C P Ty} {rest : List (Frame P)}
      (kind : Direct d) (stack : d.st.frames = d.f :: rest)
      (values : ∀ g ∈ d.st.frames, d.R.val d.m g = old g.act)
      (below : d.R.SuspendedAgree d.m d.st.frames [] d.f rest) :
      Ordinary old d.R d.m (.strand d.strand)
  | pending {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
      (look : m.strand? s = some st) (due : st.pending ≠ []) : Ordinary old R m (.strand s)
  | host {R : SeqRun C P Ty} {m : Machine P} {src : StepSource}
      (kind : (∃ s, src = .host s) ∨ ∃ s x, src = .strand s ∧ m.strand? s = some x ∧
        x.pending = [] ∧ x.atHost) : Ordinary old R m src

theorem Ordinary.landings {old : ActId → Valuation} {origins : ActId → Holder Ty → Loc Ty → Prop}
    {past future : ActId → List (Nat × Nat)} (kind : Ordinary old R m src)
    (accounts : ∀ a, Account R.toRealized m a (origins a) (past a) (old a))
    (free : R.toRealized.MemberFree) (before : Reaches R.code R.env (Machine.start R.code) m)
    (reach : R.Reached m) (arrival : R.Arrival m) (live : m.ended = none) (continues : n.ended = none)
    (step : stepAt R.code R.env m src = some n) (goes : R.Goes m src n)
    (starts : ∀ entry fn b, R.nodeOf entry = some (fn, 0) → R.prog[fn]? = some b → 0 < b.nodes.length)
    (shape : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (next : NextReads R n future) (arguments : PlainArguments n.store) :
    ∀ a, ∃ v tr, Landing R.toRealized m n src a (old a) (origins a) (future a) v tr := by
  cases kind with
  | row row stack values below =>
    exact row.landings accounts values free before arrival stack below step goes continues starts shape
      next.same next.silent next.present next.reading arguments
  | pending look due =>
    exact pending_landings accounts free before reach arrival live step goes look due shape
      next.same next.present next.reading
  | host how =>
    exact host_landings accounts free before reach arrival live step goes how shape
      next.same next.present next.reading

omit [PointReading P] in
private theorem wait_set {d : RowDone C P Ty} {p : P} {start : Nat} {y : Strand P}
    (wait : WaitingOn d p ms ss start (i+1) y) (turn : ss i = .strand d.strand) :
    (∃ x, (ms i).strand? d.strand = some x) ∧
    ∃ w, (ms (i+1)).strands = Strands.setL (ms i).strands w ∧ w.id = d.strand := by
  cases wait with
  | enter source _ step _ paused =>
    rw [source]
    refine ⟨⟨_, d.running.2.2.1⟩, ?_⟩
    obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
    obtain ⟨u, e, control, done⟩ := actual_control d stack step
    have id := ExitOthers.strand_id d.running.2.2.1
    have sets : (ms (i+1)).strands = u.strands := by rw [done]; rfl
    cases paused.mode with
    | all ctl _ =>
      rw [ctl] at control
      have set := Strands.join_strands control
      rw [Machine.afterRow_strands] at set
      exact ⟨_, sets.trans set, id⟩
    | one ctl _ _ _ _ =>
      rw [ctl] at control
      obtain ⟨_, _, _, _, _, set⟩ := Strands.joinOne_strands control
      rw [Machine.afterRow_strands] at set
      exact ⟨_, sets.trans set, id⟩
    | guard ctl _ =>
      rw [ctl] at control
      have set := (Strands.ctlAtomicBegin_strands control).2
      rw [Machine.afterRow_strands] at set
      exact ⟨_, sets.trans set, id⟩
  | other _ away _ _ => exact (away (by rw [turn]; rfl)).elim
  | retry prior _ step _ _ =>
    obtain ⟨_, _, _, look, paused⟩ := prior.current
    exact ⟨⟨_, look⟩, paused.replaced look step⟩

/-- The row, pending action or host turn, an entering or retrying wait,
or a successful resumption. Only earlier valuations occur here. -/
def Continuing (R : SeqRun C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource)
    (tracks : Nat → ActId → Holder Ty → Loc Ty → Prop) (vs : Nat → ActId → Valuation)
    (i : Nat) : Prop :=
  Ordinary (vs i) R (ms i) (ss i) ∨
  ∃ d : RowDone C P Ty, ∃ p start y, d.R = R ∧ ss i = .strand d.strand ∧
    Reaches R.code R.env (Machine.start R.code) d.m ∧
    (∀ j, start < j → j < i → R.Reached (ms j) ∧ R.Arrival (ms j) ∧
      (ms j).ended = none ∧ R.Goes (ms j) (ss j) (ms (j+1))) ∧
    (∀ g ∈ d.st.frames, R.val d.m g = vs start g.act ∧
      vs start g.act = vs i g.act ∧ tracks start g.act = tracks i g.act) ∧
    (WaitingOn d p ms ss start (i+1) y ∨
      (WaitingOn d p ms ss start i y ∧ ∃ z, (ms (i+1)).strand? d.strand = some z ∧ z.mode = .run))

omit [PointReading P] in
theorem WaitingOn.intervening {d : RowDone C P Ty} {p : P} {start : Nat} {y : Strand P}
    (wait : WaitingOn d p ms ss start i y) (away : (ss i).concerns ≠ d.strand)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms i))
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1))) :
    WaitingOn d p ms ss start (i+1) y := by
  obtain ⟨_, _, _, look, _⟩ := wait.current
  refine .other wait away step ?_
  by_cases changed : (ms (i+1)).strand? d.strand ≠ (ms i).strand? d.strand
  · have missing := ((frameRecords C P d.R.code d.R.env _ _ _ before step).1 d.strand
      (Ne.symm away) changed).1
    rw [look] at missing
    contradiction
  · exact (Classical.byContradiction changed).trans look

omit [PointReading P] in
/-- Classify the actual row. A successful endExecution cannot supply a
continuing cut, and the existing control check excludes overlap. -/
theorem Continuing.row {d : RowDone C P Ty} {rest : List (Frame P)}
    (source : ms i = d.m) (turn : ss i = .strand d.strand)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (stack : d.st.frames = d.f :: rest)
    (values : ∀ g ∈ d.st.frames, d.R.val d.m g = vs i g.act)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f rest)
    (step : stepBy d.R.code d.R.env d.m d.strand = some (ms (i+1)))
    (live : (ms (i+1)).ended = none) :
    Continuing d.R ms ss tracks vs i := by
  have direct (kind : Direct d) : Continuing d.R ms ss tracks vs i := by
    apply Or.inl
    rw [source, turn]
    exact .row kind stack values below
  have entering (p : P) (kind : d.ctl = .join p ∨ (∃ q, d.ctl = .joinOne q p) ∨
      (∃ o hd, d.ctl = .atomicBegin o hd p)) : Continuing d.R ms ss tracks vs i := by
    obtain ⟨y, found, paused⟩ := enter_wait d step kind
    exact .inr ⟨d, p, i, y, rfl, turn, before, fun _ lo hi => (Nat.lt_asymm lo hi).elim,
      fun g hg => ⟨values g hg, rfl, rfl⟩,
      .inl (.enter source turn step found paused)⟩
  cases ctl : d.ctl with
  | goto _ => exact direct (.advance (.jump ctl))
  | scopeExit => exact direct (.advance (.leave ctl))
  | atomicEnd _ => exact direct (.advance (.endBlock ctl))
  | input => exact direct (.advance (.input ctl))
  | create => exact direct (.advance (.create ctl))
  | share => exact direct (.advance (.share ctl))
  | close => exact direct (.advance (.close ctl))
  | host => exact direct (.advance (.host ctl))
  | call => exact direct (.call ctl)
  | ret => exact direct (.returned ctl)
  | tail => exact direct (.tail ctl)
  | start => exact direct (.start ctl)
  | join p => exact entering p (.inl ctl)
  | joinOne q p => exact entering p (.inr (.inl ⟨q, ctl⟩))
  | atomicBegin o hd p => exact entering p (.inr (.inr ⟨o, hd, ctl⟩))
  | overlap =>
    have edge := RowControl.control_edge d
    rw [ctl] at edge
    exact False.elim edge
  | endExecution =>
    obtain ⟨u, e, control, done⟩ := actual_control d stack step
    rw [ctl] at control
    have running : u.ended = none := by rw [done] at live; exact live
    rw [HostSteps.ended_of control] at running
    contradiction

omit [PointReading P] in
/-- Both outcomes come from the observed mode of this turn. A blocked
attempt supplies no step and therefore never extends the prefix. -/
theorem Continuing.waiting {d : RowDone C P Ty} {p : P} {start : Nat} {y : Strand P}
    (wait : WaitingOn d p ms ss start i y) (turn : ss i = .strand d.strand)
    (entry : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (saved : ∀ g ∈ d.st.frames, d.R.val d.m g = vs start g.act ∧
      vs start g.act = vs i g.act ∧ tracks start g.act = tracks i g.act)
    (step : stepBy d.R.code d.R.env (ms i) d.strand = some (ms (i+1))) :
    Continuing d.R ms ss tracks vs i := by
  obtain ⟨_, _, _, look, paused⟩ := wait.current
  obtain ⟨z, hit, result⟩ := paused.turn look step
  rcases result with ⟨again, _⟩ | ⟨run, _⟩
  · exact .inr ⟨d, p, start, z, rfl, turn, entry, past, saved, .inl (.retry wait turn step hit again)⟩
  · exact .inr ⟨d, p, start, y, rfl, turn, entry, past, saved, .inr ⟨wait, z, hit, run⟩⟩

omit [PointReading P] in
/-- Feed the restriction and fixed choices of the installed cut back
into the next wait. At entry, start = i and both input equalities are
reflexive. The top frame may have changed its list of children. -/
theorem WaitingOn.saved_at_next {d : RowDone C P Ty} {p : P} {start : Nat} {y : Strand P}
    {origins : Nat → ActId → Holder Ty → Loc Ty → Prop} {ws : Nat → ActId → Valuation}
    (wait : WaitingOn d p ms ss start (i+1) y)
    (entry : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (past : ∀ j, start < j → j < i+1 → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (saved : ∀ g ∈ d.st.frames, d.R.val d.m g = vs start g.act ∧
      vs start g.act = vs i g.act ∧ tracks start g.act = tracks i g.act)
    (earlier : ∀ j ≤ i, origins j = tracks j ∧ ws j = vs j)
    (fixed : ∀ a, Outstanding d.R ms ss tracks vs i a →
      ws (i+1) a = vs i a ∧ origins (i+1) a = tracks i a) :
    ∀ g ∈ d.st.frames, d.R.val d.m g = ws start g.act ∧
      ws start g.act = ws (i+1) g.act ∧ origins start g.act = origins (i+1) g.act := by
  obtain ⟨lt, _, _, _, paused⟩ := wait.current
  obtain ⟨f, rest, frames, act, _, stack⟩ := paused.stack
  obtain ⟨track, value⟩ := earlier start (Nat.le_of_lt_succ lt)
  intro g mem
  obtain ⟨source, same, origin⟩ := saved g mem
  have current : ∃ h ∈ y.frames, h.act = g.act := by
    rw [frames]
    rw [stack, List.mem_cons] at mem
    rcases mem with rfl | below
    · exact ⟨f, List.mem_cons_self, act⟩
    · exact ⟨g, List.mem_cons_of_mem _ below, rfl⟩
  obtain ⟨val, tr⟩ := fixed g.act
    ⟨d, p, start, y, rfl, wait, entry, past, fun h hh => (saved h hh).1, same, origin, current⟩
  rw [track, value, val, tr]
  exact ⟨source, same, origin⟩

def Installed (R : SeqRun C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource)
    (tracks : Nat → ActId → Holder Ty → Loc Ty → Prop) (reads : Nat → ActId → List (Nat × Nat))
    (vs : Nat → ActId → Valuation) (i : Nat) : Prop :=
  ∃ origins ws, Chosen R.toRealized ms ss origins reads (i+1) ws ∧
    (∀ j ≤ i, origins j = tracks j ∧ ws j = vs j) ∧
    (∀ a, Outstanding R ms ss tracks vs i a → ws (i+1) a = vs i a ∧ origins (i+1) a = tracks i a) ∧
    ∀ j < i+1, ∀ a, TurnTaken R.toRealized ms ss reads j a (ws j a) (ws (j+1) a)
      (origins j a) (origins (j+1) a)

theorem Continuing.install (kind : Continuing R ms ss tracks vs i)
    (chosen : Chosen R.toRealized ms ss tracks reads i vs)
    (history : ∀ j < i, ∀ a, TurnTaken R.toRealized ms ss reads j a (vs j a) (vs (j+1) a)
      (tracks j a) (tracks (j+1) a))
    (free : R.toRealized.MemberFree)
    (before : Reaches R.code R.env (Machine.start R.code) (ms i))
    (reach : R.Reached (ms i)) (arrival : R.Arrival (ms i)) (live : (ms i).ended = none)
    (continues : (ms (i+1)).ended = none)
    (step : stepAt R.code R.env (ms i) (ss i) = some (ms (i+1)))
    (goes : R.Goes (ms i) (ss i) (ms (i+1)))
    (starts : ∀ entry fn b, R.nodeOf entry = some (fn, 0) → R.prog[fn]? = some b → 0 < b.nodes.length)
    (shape : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (next : NextReads R (ms (i+1)) (reads (i+1))) (arguments : PlainArguments (ms (i+1)).store) :
    Installed R ms ss tracks reads vs i := by
  have after := before.tail step
  have fixed (a) (h : Outstanding R ms ss tracks vs i a) := h.fixed chosen free after next shape
  have accounts := chosen.accounts i (Nat.le_refl _)
  unfold Installed
  rcases kind with ordinary | ⟨d, p, start, y, rfl, turn, entry, past, values, waiting | resumed⟩
  · apply chosen.extend_turn history step fixed
    intro a _
    obtain ⟨v, tr, land⟩ := ordinary.landings accounts free before reach arrival live continues
      step goes starts shape next arguments a
    exact ⟨v, tr, land.at_turn⟩
  · obtain ⟨⟨x, look⟩, w, set, id⟩ := wait_set waiting turn
    obtain ⟨_, _, _, found, paused⟩ := waiting.current
    have through : ∀ j, start < j → j < i+1 → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
        (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)) := by
      intro j lo hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact ⟨reach, arrival, live, goes⟩
      · exact past j lo lt
    apply chosen.extend_turn history step fixed
    refine turn_cases (R := d.R) accounts free before reach arrival live step goes shape next.same
      next.present next.reading (fun a => ¬ Outstanding d.R ms ss tracks vs i a →
        ∃ v tr, TurnLanding d.R.toRealized ms ss i a (vs i a) (tracks i a) (reads (i+1) a) v tr)
      (fun _ _ _ land _ => ⟨_, _, land.at_turn⟩) ?_ ?_
    · intro t hit g mem absent
      rw [turn] at hit
      have eq : t = y := Option.some.inj (hit.symm.trans found)
      subst t
      apply False.elim
      apply absent
      refine ⟨d, p, start, y, rfl, waiting, entry, through, fun f hf => (values f hf).1,
        ?_, ?_, g, mem, rfl⟩
      all_goals
        obtain ⟨f, rest, frames, act, _, stack⟩ := paused.stack
        rw [frames, List.mem_cons] at mem
        rcases mem with rfl | below
        · rw [act]
          have both := (values d.f (by rw [stack]; exact List.mem_cons_self)).2
          first | exact both.1 | exact both.2
        · have both := (values g (by rw [stack]; exact List.mem_cons_of_mem _ below)).2
          first | exact both.1 | exact both.2
    · intro t ht missing
      have hit := strand?_of_nodup (strandIds_nodup after) ht
      rcases strand_after set id hit with ⟨eq, _⟩ | ⟨_, prior⟩
      · rw [eq, look] at missing
        contradiction
      · rw [prior] at missing
        contradiction
  · obtain ⟨wait, z, found, run⟩ := resumed
    obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
    obtain ⟨source, val, origin⟩ := values d.f (by rw [stack]; exact List.mem_cons_self)
    exact wait.extend chosen source val origin free entry before past reach arrival next.silent turn step
      found run goes shape next.same next.present next.reading fixed history

open ReadyArrivalsProof

/-- The last valuation covers this step and every earlier source. A
continuing execution also gets the accounts for the next induction
step. An ended execution instead has no later cut. -/
theorem Chosen.advance_or_finish
    (chosen : Chosen R.toRealized ms ss tracks reads i vs)
    (run : RunTo R.code R.env ms i)
    (history : ∀ j < i, ∀ a, TurnTaken R.toRealized ms ss reads j a (vs j a) (vs (j+1) a)
      (tracks j a) (tracks (j+1) a))
    (free : R.toRealized.MemberFree)
    (live : (ms i).ended = none)
    (step : stepAt R.code R.env (ms i) (ss i) = some (ms (i+1)))
    (shape : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (ordinary : ∀ (fn : Nat) (b : Body Ty), R.prog[fn]? = some b →
      CaptureFresh.ordinaryTargets R.tc (R.pr fn) b = true)
    (sources : (ms (i+1)).ended = none →
      R.Reached (ms i) ∧ R.Arrival (ms i) ∧ R.Goes (ms i) (ss i) (ms (i+1)) ∧
      (∀ entry fn b, R.nodeOf entry = some (fn, 0) → R.prog[fn]? = some b → 0 < b.nodes.length) ∧
      NextReads R (ms (i+1)) (reads (i+1)) ∧ PlainArguments (ms (i+1)).store ∧
      Continuing R ms ss tracks vs i)
    (outside : Machine P → Frame P → Valuation) :
    ∃ val : Machine P → Frame P → Valuation,
      (∀ j ≤ i, val (ms j) = fun f => vs j f.readAct) ∧
      (∀ j ≤ i, CapturesKeptOn R.code R.env R.tc R.pr R.prog R.nodeOf val
        (ms j) (ms (j+1)) (ss j)) ∧
      (((ms (i+1)).ended ≠ none ∧ ∀ src, stepAt R.code R.env (ms (i+1)) src = none) ∨
        ((ms (i+1)).ended = none ∧ ∃ origins ws, Chosen R.toRealized ms ss origins reads (i+1) ws ∧
          val = valuation ms (i+1) (fun j f => ws j f.readAct) outside ∧
          (∀ j ≤ i, origins j = tracks j ∧ ws j = vs j) ∧
          (∀ a, Outstanding R ms ss tracks vs i a →
            ws (i+1) a = vs i a ∧ origins (i+1) a = tracks i a) ∧
          ∀ j < i+1, ∀ a, TurnTaken R.toRealized ms ss reads j a (ws j a) (ws (j+1) a)
            (origins j a) (origins (j+1) a))) := by
  by_cases next : (ms (i+1)).ended = none
  · obtain ⟨reach, arrival, goes, starts, reading, arguments, kind⟩ := sources next
    have before := execution_reaches (PrefixInduction.actual run) _ _ (fromStart_last _ _)
    obtain ⟨origins, ws, result, earlier, fixed, kept⟩ :=
      kind.install chosen history free before reach arrival live next step goes starts shape reading arguments
    have full : RunTo R.code R.env ms (i+1) := by
      refine ⟨run.1, ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
      · exact ⟨_, step⟩
      · exact run.2 j lt
    refine ⟨valuation ms (i+1) (fun j f => ws j f.readAct) outside, ?_,
      fun j le => result.captures ordinary full outside j (Nat.lt_succ_of_le le),
      .inr ⟨next, origins, ws, result, rfl, earlier, fixed, kept⟩⟩
    intro j le
    rw [valuation_at full (Nat.le_succ_of_le le), (earlier j le).2]
  · obtain ⟨val, earlier, kept, last⟩ := chosen.finish run free shape ordinary step live next outside
    exact ⟨val, earlier, kept, .inl ⟨next, last⟩⟩

end Kernel.CaptureArrival
