module

public import Whitefoot.OwnProofs.CaptureCut
public import Whitefoot.ConcurrencyProof.HandleEnds

/-! # Waiting records rebuilt from the turns already taken

The records of a wait name one realization, valuation included. A longer
prefix has another valuation, so its records are obtained again from the
machines, under the realization of that prefix. -/

@[expose] public section


namespace Kernel.CaptureArrival

open CapturePrefix SharesKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {R : SeqRun C P Ty} {m n : Machine P} {src : StepSource}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {i k : Nat}

theorem Halted.not_run {y : Strand P} (h : Halted y) : y.mode ≠ .run := by
  cases h with
  | join mode | guard mode => rw [mode]; exact fun eq => nomatch eq

theorem Halted.not_host {y : Strand P} (h : Halted y) : ¬ y.atHost := by
  rintro ⟨_, _, _, _, _, host⟩
  cases h with
  | join mode | guard mode => rw [mode] at host; cases host

theorem Halted.same {x y : Strand P} (h : Halted y) (eq : y.mode = x.mode) : Halted x := by
  cases h with
  | join mode => exact .join (eq.symm.trans mode)
  | guard mode => exact .guard (eq.symm.trans mode)

private theorem replaced {s : StrandId} {X y : Strand P} (set : n.strands = Strands.setL m.strands X)
    (id : X.id = s) (look : n.strand? s = some y) : y = X :=
  (strand_after set id look).elim And.right (fun other => (other.1 rfl).elim)

private theorem goto_id (t : Strand P) (p : P) : (t.goto p).id = t.id := by
  unfold Strand.goto
  split <;> rfl

/-- What a completed row leaves of the strands. It replaces its own record and
may add one strand that runs rows, or it leaves them all. Only the three
waiting controls halt its own strand. -/
theorem row_record (d : RowDone C P Ty) {rest : List (Frame P)} (stack : d.st.frames = d.f :: rest)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) :
    n.strands = d.m.strands ∨ ∃ X : Strand P, X.id = d.strand ∧
      (n.strands = Strands.setL d.m.strands X ∨
        ∃ S : Strand P, S.mode = .run ∧ n.strands = Strands.setL (d.m.strands ++ [S]) X) ∧
      (Halted X → ∃ p, d.ctl = .join p ∨ (∃ q, d.ctl = .joinOne q p) ∨ ∃ o hd, d.ctl = .atomicBegin o hd p) := by
  obtain ⟨u, e, control, done⟩ := actual_control d stack step
  have id := ExitOthers.strand_id (st := d.st) d.running.2.2.1
  have run := d.running.2.2.2.2.1
  have sets : n.strands = u.strands := by rw [done]; rfl
  have rows := Machine.afterRow_strands d.m d.strand d.store d.events
  have plain {X : Strand P} (set : u.strands = Strands.setL (d.m.afterRow d.strand d.store d.events).strands X)
      (same : X.id = d.strand) (mode : X.mode = .run) :
      n.strands = d.m.strands ∨ ∃ X : Strand P, X.id = d.strand ∧
        (n.strands = Strands.setL d.m.strands X ∨
          ∃ S : Strand P, S.mode = .run ∧ n.strands = Strands.setL (d.m.strands ++ [S]) X) ∧
        (Halted X → ∃ p, d.ctl = .join p ∨ (∃ q, d.ctl = .joinOne q p) ∨ ∃ o hd, d.ctl = .atomicBegin o hd p) := by
    rw [rows] at set
    exact .inr ⟨X, same, .inl (sets.trans set), fun halted => (halted.not_run mode).elim⟩
  cases ctl : d.ctl with
  | join p =>
    rw [ctl] at control
    have set := Strands.join_strands control
    rw [rows] at set
    refine .inr ⟨_, ?_, .inl (sets.trans set), fun _ => ⟨p, .inl rfl⟩⟩
    exact id
  | joinOne q p =>
    rw [ctl] at control
    obtain ⟨_, _, _, _, _, set⟩ := Strands.joinOne_strands control
    rw [rows] at set
    refine .inr ⟨_, ?_, .inl (sets.trans set), fun _ => ⟨p, .inr (.inl ⟨q, rfl⟩)⟩⟩
    exact id
  | atomicBegin o hd p =>
    rw [ctl] at control
    have set := (Strands.ctlAtomicBegin_strands control).2
    rw [rows] at set
    refine .inr ⟨_, ?_, .inl (sets.trans set), fun _ => ⟨p, .inr (.inr ⟨o, hd, rfl⟩)⟩⟩
    exact id
  | goto p =>
    rw [← ctl]
    rw [ctl] at control
    exact plain (Strands.goto_strands control) id run
  | scopeExit es rs p =>
    rw [← ctl]
    rw [ctl] at control
    obtain ⟨_, set⟩ := Strands.scopeExit_strands control
    exact plain set id run
  | call entry args ds p =>
    rw [← ctl]
    rw [ctl] at control
    exact plain (Strands.call_strands control) id run
  | tail entry args rel =>
    rw [← ctl]
    rw [ctl] at control
    exact plain (Strands.tail_strands control) id run
  | create kind walk value dest p =>
    rw [← ctl]
    rw [ctl] at control
    exact plain (Strands.ctlCreate_strands control) id run
  | share o dest p =>
    rw [← ctl]
    rw [ctl] at control
    exact plain (Strands.ctlShare_strands control) id run
  | close h dest p =>
    rw [← ctl]
    rw [ctl] at control
    obtain ⟨_, _, _, _, set⟩ := Strands.ctlClose_strands control
    exact plain set id run
  | atomicEnd p =>
    rw [← ctl]
    rw [ctl] at control
    obtain ⟨_, set⟩ := Strands.ctlAtomicEnd_strands control
    exact plain set id run
  | input dest p =>
    rw [← ctl]
    rw [ctl] at control
    exact plain (Strands.ctlInput_strands control) id run
  | host name args waits dest writes p =>
    rw [ctl] at control
    obtain ⟨mode, set, kind⟩ := Strands.ctlHost_strands control
    rw [rows] at set
    refine .inr ⟨_, ?_, .inl (sets.trans set), ?_⟩
    · exact id
    intro halted
    rcases kind with ⟨_, same⟩ | ⟨_, host⟩
    · exact (halted.not_run (same.trans run)).elim
    · exact (halted.not_host ⟨_, _, _, _, _, host⟩).elim
  | start entry args dest p walk =>
    rw [ctl] at control
    obtain ⟨S, set, _, _, mode, _⟩ := Hold.start_out control
    rw [rows] at set
    refine .inr ⟨_, ?_, .inr ⟨S, mode, sets.trans set⟩, ?_⟩
    · exact id
    · exact fun halted => (halted.not_run run).elim
  | ret r =>
    rw [← ctl]
    rw [ctl] at control
    rcases Strands.ret_strands control with same | ⟨_, _, _, set⟩ | ⟨_, _, _, set⟩ | ⟨_, _, _, set⟩
    · exact .inl (sets.trans (same.trans rows))
    · exact plain set id run
    · exact plain set id run
    · exact plain set id run
  | endExecution name args status dest =>
    rw [ctl] at control
    exact .inl (sets.trans ((Strands.ctlEnd_strands control).trans rows))
  | overlap members cells p =>
    have edge := RowControl.control_edge d
    rw [ctl] at edge
    exact False.elim edge

/-- Only the three waiting controls leave the strand of a row halted. -/
theorem halted_control (d : RowDone C P Ty) {rest : List (Frame P)} (stack : d.st.frames = d.f :: rest)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) {y : Strand P}
    (look : n.strand? d.strand = some y) (halted : Halted y) :
    ∃ p, d.ctl = .join p ∨ (∃ q, d.ctl = .joinOne q p) ∨ ∃ o hd, d.ctl = .atomicBegin o hd p := by
  rcases row_record d stack step with same | ⟨X, id, set | ⟨S, mode, set⟩, waits⟩
  · have found : d.m.strand? d.strand = some y := by
      unfold Machine.strand? at look ⊢
      rw [← same]
      exact look
    have eq := Option.some.inj (found.symm.trans d.running.2.2.1)
    subst y
    exact (halted.not_run d.running.2.2.2.2.1).elim
  · obtain rfl := replaced set id look
    exact waits halted
  · rcases StepShares.started_after set id look with ⟨_, eq⟩ | ⟨ne, _⟩ | ⟨_, eq⟩
    · exact waits (eq ▸ halted)
    · exact (ne rfl).elim
    · exact ((eq ▸ halted : Halted S).not_run mode).elim

/-- A turn cannot both leave an activation where it stood and complete a row of
it that goes on. -/
theorem Idle.excludes [PointReading P] (d : RowDone C P Ty) {rest : List (Frame P)}
    (stack : d.st.frames = d.f :: rest) (step : stepBy d.R.code d.R.env d.m d.strand = some n)
    (leaves : ¬ Halts d.ctl) (idle : Idle d.m n (.strand d.strand) d.f.act) {y : Strand P}
    (look : n.strand? d.strand = some y) {g : Frame P} (mem : g ∈ speakers y.frames) : g.readAct ≠ d.f.act :=
  fun same => leaves (halted_control d stack step look (idle _ _ _ _ rfl d.running.2.2.1 stack rfl
    (.inl d.running.2.2.2.2.1) d.running.2.2.2.1 y look ⟨g, mem, same⟩))

/-- A strand that a row starts runs rows. -/
theorem created_runs (d : RowDone C P Ty) {rest : List (Frame P)} (stack : d.st.frames = d.f :: rest)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) {s : StrandId} {y : Strand P}
    (look : n.strand? s = some y) (missing : d.m.strand? s = none) : ¬ Halted y := by
  intro halted
  have own : s ≠ d.strand := by
    rintro rfl
    rw [d.running.2.2.1] at missing
    cases missing
  have gone (prior : d.m.strand? s = some y) : False := by
    rw [prior] at missing
    cases missing
  rcases row_record d stack step with same | ⟨X, id, set | ⟨S, mode, set⟩, _⟩
  · refine gone ?_
    unfold Machine.strand? at look ⊢
    rw [← same]
    exact look
  · exact (strand_after set id look).elim (fun h => own h.1) (fun h => gone h.2)
  · rcases StepShares.started_after set id look with ⟨eq, _⟩ | ⟨_, prior⟩ | ⟨_, eq⟩
    · exact own eq
    · exact gone prior
    · exact (eq ▸ halted : Halted S).not_run mode

/-- What a rebuild reads of the turns up to `i`. The last of them has been
taken, but nothing is said of the edge it crossed. -/
structure Turns (R : SeqRun C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource) (i : Nat) : Prop where
  start : ms 0 = Machine.start R.code
  before : ∀ j ≤ i, Reaches R.code R.env (Machine.start R.code) (ms j)
  step : ∀ j ≤ i, stepAt R.code R.env (ms j) (ss j) = some (ms (j+1))
  goes : ∀ j ≤ i, R.Goes (ms j) (ss j) (ms (j+1))
  live : ∀ j ≤ i, (ms j).ended = none
  reach : ∀ j ≤ i, R.Reached (ms j)
  arrival : ∀ j ≤ i, R.Arrival (ms j)
  active : ∀ p, R.idle p = false
  calm : ∀ j ≤ i, R.Calm (ms j)

namespace Turns

variable (h : Turns R ms ss i)
include h

theorem past {start k : Nat} (le : k ≤ i + 1) : ∀ j, start < j → j < k → R.Reached (ms j) ∧ R.Arrival (ms j) ∧
    (ms j).ended = none ∧ R.Goes (ms j) (ss j) (ms (j+1)) := by
  intro j _ lt
  have hj : j ≤ i := by omega
  exact ⟨h.reach j hj, h.arrival j hj, h.live j hj, h.goes j hj⟩

/-- The row executed at a turn, under the realization of this prefix. -/
theorem row {j : Nat} (le : j ≤ i) {s : StrandId} {st : Strand P} (turn : ss j = .strand s)
    (look : (ms j).strand? s = some st) (empty : st.pending = []) (run : st.mode = .run) :
    ∃ d : RowDone C P Ty, ∃ rest, d.R = R ∧ d.m = ms j ∧ d.strand = s ∧ d.st = st ∧
      d.st.frames = d.f :: rest ∧ d.R.SuspendedAgree d.m d.st.frames [] d.f rest := by
  have step := h.step j le
  rw [turn] at step
  obtain ⟨u, e, raw, _⟩ := ConsumeKeeps.stepBy_commit (show stepBy R.code R.env (ms j) s = some (ms (j+1)) from step)
  obtain ⟨f, rest, store, evs, ctl, ran, _⟩ := HandleEnds.ranOf look empty run raw
  have reach := h.reach j le
  have running : R.Running (ms j) s st f :=
    ⟨⟨reach.2.2.1, h.active _, h.calm j le⟩, h.live j le, look, empty, run, rest, ran.frames⟩
  have result : R.result (ms j) st f = .ok store evs ctl := ran.row
  obtain ⟨fn, l, b, node, a, out, site⟩ := at_of reach running result
  exact ⟨contextOf reach (h.arrival j le).agreed running ran.frames result site, rest, rfl, rfl, rfl, rfl,
    ran.frames, (agrees_top (h.arrival j le).agreed.agree running ran.frames site.point site.body site.state).2⟩

/-- Every halted strand has a record that begins at the row that halted it. -/
theorem rebuild : ∀ k ≤ i + 1, (ms k).ended = none → ∀ s y, (ms k).strand? s = some y → Halted y →
    ∃ d : RowDone C P Ty, ∃ p start, d.R = R ∧ d.strand = s ∧ WaitingOn d p ms ss start k y ∧
      Reaches R.code R.env (Machine.start R.code) d.m := by
  intro k
  induction k with
  | zero =>
    intro _ _ s y look halted
    rw [h.start] at look
    have one : y ∈ [({ id := [], frames := [{ point := Code.entry R.code, act := (Code.entryStart R.code).act, origin := [] }] } : Strand P)] :=
      List.mem_of_find?_eq_some look
    obtain rfl := List.mem_singleton.mp one
    exact (halted.not_run rfl).elim
  | succ k ih =>
    intro le live s y look halted
    have hk : k ≤ i := Nat.le_of_succ_le_succ le
    have before := h.before k hk
    have step := h.step k hk
    have earlier := ih (Nat.le_of_succ_le le) (h.live k hk)
    have here := h.live k hk
    by_cases away : (ss k).concerns ≠ s
    · by_cases changed : (ms (k+1)).strand? s ≠ (ms k).strand? s
      · -- The only strands a turn adds run rows.
        obtain ⟨missing, _⟩ := (frameRecords C P R.code R.env _ _ _ before step).1 s (Ne.symm away) changed
        cases turn : ss k with
        | terminate =>
          rw [turn] at step
          obtain ⟨_, ended, _⟩ := stepAt_terminate step
          rw [ended] at live
          cases live
        | host t =>
          rw [turn] at step away
          obtain ⟨x, _, _, _, _, _, _, _, id, _, _, set⟩ := HostCalls.produced_strands step
          rcases strand_after set id look with ⟨eq, _⟩ | ⟨_, prior⟩
          · exact (away eq.symm).elim
          · rw [prior] at missing
            cases missing
        | strand t =>
          rw [turn] at step away
          have away : t ≠ s := away
          have keeps {X : Strand P} (set : (ms (k+1)).strands = Strands.setL (ms k).strands X) (id : X.id = t) :
              False := by
            rcases strand_after set id look with ⟨eq, _⟩ | ⟨_, prior⟩
            · exact away eq.symm
            · rw [prior] at missing
              cases missing
          obtain ⟨u, e, raw, done⟩ := ConsumeKeeps.stepBy_commit (show stepBy R.code R.env (ms k) t = some _ from step)
          obtain ⟨_, ⟨x, found, busy⟩, room⟩ := stepStrand_next_shape raw
          have tid := ExitOthers.strand_id found
          have sets : (ms (k+1)).strands = u.strands := by rw [done]; rfl
          cases due : x.pending with
          | cons q qs =>
            rw [stepStrand_pending here found busy room due] at raw
            rcases ReplaySteps.pending_strands raw with ⟨_, _, _, set⟩ | ⟨_, _, set⟩
            · exact (keeps (sets.trans set) tid).elim
            · exact (keeps (sets.trans set) tid).elim
          | nil =>
            cases mode : x.mode with
            | host c dest writes next produced =>
              exact (keeps (sets.trans (Strands.resume_strands here found busy room due mode raw))
                ((goto_id _ _).trans tid)).elim
            | joining ids cells next =>
              obtain ⟨d, p, start, rfl, rfl, wait, _⟩ := earlier t x found (.join mode)
              obtain ⟨_, _, _, at', paused⟩ := wait.current
              obtain ⟨w, set, id⟩ := paused.replaced at' step
              exact (keeps set id).elim
            | atomic o hd seen next =>
              obtain ⟨d, p, start, rfl, rfl, wait, _⟩ := earlier t x found (.guard mode)
              obtain ⟨_, _, _, at', paused⟩ := wait.current
              obtain ⟨w, set, id⟩ := paused.replaced at' step
              exact (keeps set id).elim
            | run =>
              obtain ⟨d, rest, rfl, same, rfl, rfl, stack, _⟩ := h.row hk turn found due mode
              rw [← same] at step missing
              exact (created_runs d stack step look missing halted).elim
      · have same : (ms k).strand? s = some y := (Classical.byContradiction changed).symm.trans look
        obtain ⟨d, p, start, rfl, rfl, wait, entry⟩ := earlier s y same halted
        exact ⟨d, p, start, rfl, rfl, wait.intervening away before step, entry⟩
    have own : (ss k).concerns = s := Classical.byContradiction away
    cases turn : ss k with
    | terminate =>
      rw [turn] at step
      obtain ⟨_, ended, _⟩ := stepAt_terminate step
      rw [ended] at live
      cases live
    | host t =>
      rw [turn] at step own
      have own : t = s := own
      rw [own] at step
      obtain ⟨x, c, dest, writes, next, _, _, _, id, _, _, set⟩ := HostCalls.produced_strands step
      have eq := replaced set id look
      subst y
      exact (halted.not_host ⟨_, _, _, _, _, rfl⟩).elim
    | strand t =>
      rw [turn] at step own
      have own : t = s := own
      rw [own] at step turn
      obtain ⟨u, e, raw, done⟩ := ConsumeKeeps.stepBy_commit (show stepBy R.code R.env (ms k) s = some _ from step)
      obtain ⟨_, ⟨x, found, busy⟩, room⟩ := stepStrand_next_shape raw
      have tid := ExitOthers.strand_id found
      have sets : (ms (k+1)).strands = u.strands := by rw [done]; rfl
      have again (was : Halted x) : ∃ d : RowDone C P Ty, ∃ p start, d.R = R ∧ d.strand = s ∧
          WaitingOn d p ms ss start (k+1) y ∧ Reaches R.code R.env (Machine.start R.code) d.m := by
        obtain ⟨d, p, start, rfl, rfl, wait, entry⟩ := earlier s x found was
        obtain ⟨_, _, _, at', paused⟩ := wait.current
        obtain ⟨z, hit, result⟩ := paused.turn at' step
        have eq := Option.some.inj (hit.symm.trans look)
        subst z
        rcases result with ⟨still, _⟩ | ⟨run, _⟩
        · exact ⟨d, p, start, rfl, rfl, .retry wait turn step look still, entry⟩
        · exact (halted.not_run run).elim
      cases due : x.pending with
      | cons q qs =>
        rw [stepStrand_pending here found busy room due] at raw
        have was : Halted x := by
          rcases ReplaySteps.pending_strands raw with ⟨_, _, _, set⟩ | ⟨_, _, set⟩
          · have eq := replaced (sets.trans set) tid look
            subst y
            exact halted.same rfl
          · have eq := replaced (sets.trans set) tid look
            subst y
            exact halted.same rfl
        obtain ⟨_, _, _, _, _, wait, _⟩ := earlier s x found was
        have empty := wait.current.2.2.2.2.empty
        rw [due] at empty
        cases empty
      | nil =>
        cases mode : x.mode with
        | host c dest writes next produced =>
          have eq := replaced (sets.trans (Strands.resume_strands here found busy room due mode raw))
            ((goto_id _ _).trans tid) look
          subst y
          exact (halted.not_run (HeldLive.goto_mode _ _)).elim
        | joining ids cells next => exact again (.join mode)
        | atomic o hd seen next => exact again (.guard mode)
        | run =>
          obtain ⟨d, rest, rfl, same, rfl, rfl, stack, _⟩ := h.row hk turn found due mode
          have taken : stepBy d.R.code d.R.env d.m d.strand = some (ms (k+1)) := by
            rw [same]
            exact step
          obtain ⟨p, kind⟩ := halted_control d stack taken look halted
          obtain ⟨z, hit, paused⟩ := enter_wait d taken kind
          have eq := Option.some.inj (hit.symm.trans look)
          subst z
          exact ⟨d, p, k, rfl, rfl, .enter same.symm turn taken look paused, same ▸ before⟩

end Turns

theorem Paused.saved_frame {d : RowDone C P Ty} {p : P} {y : Strand P} (h : Paused d p y) {g : Frame P}
    (mem : g ∈ d.st.frames) : ∃ x ∈ y.frames, x.act = g.act := by
  obtain ⟨f, rest, frames, act, _, stack⟩ := h.stack
  rw [stack, List.mem_cons] at mem
  rcases mem with rfl | below
  · exact ⟨f, by rw [frames]; exact List.mem_cons_self, act⟩
  · exact ⟨g, by rw [frames]; exact List.mem_cons_of_mem _ below, rfl⟩

theorem Paused.entering_frame {d : RowDone C P Ty} {p : P} {y : Strand P} (h : Paused d p y) {g : Frame P}
    (mem : g ∈ y.frames) : ∃ x ∈ d.st.frames, x.act = g.act := by
  obtain ⟨f, rest, frames, act, _, stack⟩ := h.stack
  rw [frames, List.mem_cons] at mem
  rcases mem with rfl | below
  · exact ⟨d.f, by rw [stack]; exact List.mem_cons_self, act.symm⟩
  · exact ⟨g, by rw [stack]; exact List.mem_cons_of_mem _ below, rfl⟩

section Choices

variable {d : RowDone C P Ty} {p : P} {y : Strand P} {start : Nat}
  {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop} {vs : Nat → ActId → Valuation}

/-- The strand is halted by the same row at every turn its record covers. -/
theorem WaitingOn.along (wait : WaitingOn d p ms ss start k y) :
    ∀ j, start < j → j ≤ k → ∃ x, (ms j).strand? d.strand = some x ∧ Paused d p x := by
  induction wait with
  | enter _ _ _ look paused =>
    intro j lo hi
    have eq : j = start + 1 := by omega
    subst eq
    exact ⟨_, look, paused⟩
  | other prior _ _ look ih =>
    intro j lo hi
    rcases Nat.lt_or_eq_of_le hi with lt | eq
    · exact ih j lo (Nat.le_of_lt_succ lt)
    · subst eq
      exact ⟨_, look, prior.current.2.2.2.2⟩
  | retry _ _ _ look paused ih =>
    intro j lo hi
    rcases Nat.lt_or_eq_of_le hi with lt | eq
    · exact ih j lo (Nat.le_of_lt_succ lt)
    · subst eq
      exact ⟨_, look, paused⟩

/-- No turn after which a stack is halted changes the values or the paths of
its activations. The turn that halted it is one of them. -/
def Steady (ms : Nat → Machine P) (tracks : Nat → ActId → Holder Ty → Loc Ty → Prop)
    (vs : Nat → ActId → Valuation) (i : Nat) : Prop :=
  ∀ j < i, ∀ s y, (ms (j+1)).strand? s = some y → Halted y → ∀ g ∈ y.frames,
    vs (j+1) g.act = vs j g.act ∧ tracks (j+1) g.act = tracks j g.act

theorem WaitingOn.steady (wait : WaitingOn d p ms ss start k y) (steady : Steady ms tracks vs i) :
    ∀ j, start ≤ j → j ≤ k → j ≤ i → ∀ g ∈ d.st.frames,
      vs start g.act = vs j g.act ∧ tracks start g.act = tracks j g.act := by
  intro j
  induction j with
  | zero =>
    intro lo _ _ g _
    rw [Nat.eq_zero_of_le_zero lo]
    exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro lo hk hi g mem
    rcases Nat.lt_or_eq_of_le lo with lt | eq
    · obtain ⟨x, look, paused⟩ := wait.along (j+1) lt hk
      obtain ⟨h, inside, same⟩ := paused.saved_frame mem
      obtain ⟨val, tr⟩ := steady j hi _ x look paused.halted h inside
      rw [same] at val tr
      obtain ⟨v, t⟩ := ih (Nat.le_of_lt_succ lt) (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hi) g mem
      exact ⟨v.trans val.symm, t.trans tr.symm⟩
    · rw [eq]
      exact ⟨rfl, rfl⟩

variable [PointReading P]

theorem WaitingOn.saved (wait : WaitingOn d p ms ss start k y) (h : Turns d.R ms ss i)
    (free : d.R.toRealized.MemberFree)
    (values : ∀ j ≤ i, d.R.val (ms j) = fun f => vs j f.readAct) (le : k ≤ i + 1) :
    ∀ g ∈ d.st.frames, d.R.val d.m g = vs start g.act := by
  intro g mem
  obtain ⟨lt, source, _⟩ := wait.current
  have hs : start ≤ i := by omega
  have found := d.running.2.2.1
  rw [← source] at found
  rw [← source, values start hs]
  exact congrArg (vs start) (free.stack (h.before start hs) found g mem)

namespace Turns

variable (h : Turns R ms ss i) (free : R.toRealized.MemberFree)
  (values : ∀ j ≤ i, R.val (ms j) = fun f => vs j f.readAct)
  (steady : Steady ms tracks vs i) (live : (ms (i+1)).ended = none)
include h free values steady live

/-- Every activation of a halted stack is outstanding at the turn just taken. -/
theorem outstanding {s : StrandId} (look : (ms (i+1)).strand? s = some y) (halted : Halted y) :
    ∀ g ∈ y.frames, Outstanding R ms ss tracks vs i g.act := by
  obtain ⟨d, p, start, rfl, rfl, wait, entry⟩ := h.rebuild (i+1) (Nat.le_refl _) live s y look halted
  intro g mem
  obtain ⟨lt, _, _, _, paused⟩ := wait.current
  obtain ⟨f, inside, act⟩ := paused.entering_frame mem
  obtain ⟨v, t⟩ := wait.steady steady i (Nat.le_of_lt_succ lt) (Nat.le_succ i) (Nat.le_refl i) f inside
  rw [act] at v t
  exact ⟨d, p, start, y, rfl, wait, entry, h.past (Nat.le_refl _),
    wait.saved h free values (Nat.le_refl _), v, t, g, mem, rfl⟩

/-- Every turn that leaves a live machine is one of the continuing kinds. -/
theorem continuing : Continuing R ms ss tracks vs i := by
  have step := h.step i (Nat.le_refl i)
  have before := h.before i (Nat.le_refl i)
  cases turn : ss i with
  | terminate =>
    rw [turn] at step
    obtain ⟨_, ended, _⟩ := stepAt_terminate step
    rw [ended] at live
    cases live
  | host s => exact .inl (.host (.inl ⟨s, turn⟩))
  | strand s =>
    rw [turn] at step
    obtain ⟨u, e, raw, _⟩ := ConsumeKeeps.stepBy_commit (show stepBy R.code R.env (ms i) s = some _ from step)
    obtain ⟨_, ⟨x, found, _⟩, _⟩ := stepStrand_next_shape raw
    by_cases due : x.pending = []
    · have waits (was : Halted x) : Continuing R ms ss tracks vs i := by
        obtain ⟨d, p, start, rfl, rfl, wait, entry⟩ :=
          h.rebuild i (Nat.le_succ i) (h.live i (Nat.le_refl i)) s x found was
        have lo := Nat.le_of_lt wait.current.1
        refine Continuing.waiting wait turn entry (h.past (Nat.le_succ i)) ?_ step
        intro g mem
        exact ⟨wait.saved h free values (Nat.le_succ i) g mem,
          wait.steady steady i lo (Nat.le_refl i) (Nat.le_refl i) g mem⟩
      cases mode : x.mode with
      | host c dest writes next produced =>
        exact .inl (.host (.inr ⟨s, x, turn, found, due, _, _, _, _, _, mode⟩))
      | joining ids cells next => exact waits (.join mode)
      | atomic o hd seen next => exact waits (.guard mode)
      | run =>
        obtain ⟨d, rest, rfl, same, rfl, rfl, stack, below⟩ := h.row (Nat.le_refl i) turn found due mode
        refine Continuing.row same.symm turn (by rw [same]; exact before) stack ?_ below
          (by rw [same]; exact step) live
        intro g mem
        rw [same, values i (Nat.le_refl i)]
        exact congrArg (vs i) (free.stack before found g mem)
    · refine .inl ?_
      rw [turn]
      exact .pending found due

end Turns

end Choices

end Kernel.CaptureArrival
