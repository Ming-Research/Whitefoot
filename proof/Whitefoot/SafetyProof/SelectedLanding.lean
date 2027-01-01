module

public import Whitefoot.CallProof.ExecutionEnd
public import Whitefoot.SafetyProof.SelectedPrefix
public import Whitefoot.OwnProofs.Arrivals
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.SafetyProof.CallPrefix
public import Whitefoot.DescribeProof.Others

/-! # The ownership evidence of a Reader execution

A suffix of the newest-first list identifies an earlier turn, including
its own prior list. The last turn has arrived but need not have run a row.
-/

@[expose] public section


namespace Kernel

open PrefixInduction ReadyArrivalsProof DescribeProof

namespace SelectedPrefix

variable {P : Type} {ms : Nat → Machine P} {m : Machine P} {xs : List (Machine P)} {n : Nat}

theorem strictSuffix (sub : (m :: xs) <:+ prior ms n) :
    ∃ i < n, m = ms i ∧ xs = prior ms i := by
  induction n with
  | zero => have := sub.length_le; simp [prior] at this
  | succ n ih =>
    rw [prior] at sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨a,b⟩ := List.cons.inj eq
      exact ⟨n, Nat.lt_succ_self _, a, b⟩
    · obtain ⟨i,lt,a,b⟩ := ih shorter
      exact ⟨i, Nat.lt_succ_of_lt lt, a, b⟩

theorem suffix (sub : (m :: xs) <:+ ms n :: prior ms n) :
    ∃ i ≤ n, m = ms i ∧ xs = prior ms i := by
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · exact ⟨n, Nat.le_refl _, List.cons.inj eq⟩
  · obtain ⟨i,lt,a,b⟩ := strictSuffix shorter
    exact ⟨i, Nat.le_of_lt lt, a, b⟩

end SelectedPrefix

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
  {n i : Nat} {m : Machine SourcePt} {xs : List (Machine SourcePt)}

/-- The two readings share one assignment. This does not change the
reader, any layout or the targets supplied by the witness. -/
def Witness.withValues (w : Witness R) (v : Machine SourcePt → Frame SourcePt → Valuation) : Witness R :=
  { w with ownVal := v, callVal := v }

theorem Witness.chooseOn (w : Witness R) (path : SelectedPrefix (R.started src start received) env ms ss n)
    (values : Nat → Frame SourcePt → Valuation) :
    ∃ v, ∀ i ≤ n, ((w.withValues v).realized src env start received).val (ms i) = values i ∧
      ((w.withValues v).realization src).val (ms i) = values i := by
  obtain ⟨v, atTurn⟩ := ArrivalValues.oneRun path.run values
  exact ⟨v, fun i le => ⟨atTurn i le, atTurn i le⟩⟩

/-- An edge of the chosen prefix, including its actual source. -/
def SelectedPrefix.Edge {P : Type} (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat)
    (u : Machine P) (src : StepSource) (v : Machine P) : Prop :=
  ∃ j < n, u = ms j ∧ src = ss j ∧ v = ms (j + 1)

end Kernel

namespace Kernel.Realized

variable {C P T : Type} [Code C P] {Q : Realized C P T}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {n i j : Nat}
  {u v : Machine P} {src : StepSource}

/-- The machine's own activation order and points, with just the
edges of this particular prefix available to the ownership induction. -/
def selected (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat) :
    SeqRun C P T :=
  { Q.run with Goes := SelectedPrefix.Edge ms ss n }

namespace Selected

variable (path : SelectedPrefix Q.code Q.env ms ss n)
include path

theorem actual (edge : (Q.selected ms ss n).Goes u src v) :
    stepAt Q.code Q.env u src = some v := by
  obtain ⟨k, lt, rfl, rfl, rfl⟩ := edge
  exact path.taken k lt

theorem sound : (Q.selected ms ss n).Sound := by
  refine ⟨⟨⟨fun _ _ _ lt _ => lt⟩, ⟨fun _ _ no => (by cases no), fun _ no => (by cases no), rfl,
    fun _ no => (by cases no)⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ same _ _ _ _ _ _ => same⟩, ?_⟩
  intro m _
  exact ⟨⟨fun _ _ => rfl, .inl (fun _ _ _ _ _ => rfl)⟩, fun _ _ goes => .honest (actual path goes)⟩

theorem reaches (here : (Q.selected ms ss n).At u) : Q.run.At u := by
  apply run_at.mpr
  have chain : StepPath (SelectedPrefix.Edge ms ss n) (Machine.start Q.code) u := here.2
  clear here
  generalize Machine.start Q.code = a at chain ⊢
  induction chain with
  | refl => exact .refl _
  | step _ _ _ s first _ ih => exact .step _ _ _ s (actual path first) ih

theorem atTurn (le : i ≤ n) : (Q.selected ms ss n).At (ms i) := by
  induction i with
  | zero =>
    rw [path.start]
    exact ⟨sound path, .refl _⟩
  | succ i ih => exact (ih (Nat.le_of_lt le)).tail (src := ss i) ⟨i, le, rfl, rfl, rfl⟩

/-- A path ending at turn i can only have started at an earlier or equal
turn. In the step case both indices of the intermediate machine agree. -/
theorem before (le : i ≤ n) (rest : (Q.selected ms ss n).Passes u (ms i)) :
    ∃ k ≤ i, u = ms k := by
  change StepPath (SelectedPrefix.Edge ms ss n) u (ms i) at rest
  generalize eq : ms i = b at rest
  induction rest with
  | refl => exact ⟨i, Nat.le_refl _, eq.symm⟩
  | step a b d s first _ ih =>
    obtain ⟨j, lt, rfl, rfl, rfl⟩ := first
    obtain ⟨k, hk, same⟩ := ih eq
    have pos := ArrivalValues.index_eq path.run (Nat.le_trans hk le) lt same
    exact ⟨j, by omega, rfl⟩

theorem crossed (le : i ≤ n) (h : (Q.selected ms ss n).Crossed (ms i) u src v) :
    SelectedPrefix.Edge ms ss i u src v := by
  obtain ⟨_, ⟨j, lt, rfl, rfl, rfl⟩, rest⟩ := h
  obtain ⟨k, hk, same⟩ := before path le rest
  have pos := ArrivalValues.index_eq path.run (Nat.le_trans hk le) lt same
  exact ⟨j, by omega, rfl, rfl, rfl⟩

omit path in
theorem segment (lo : j ≤ i) (hi : i ≤ n) : (Q.selected ms ss n).Passes (ms j) (ms i) := by
  induction i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero lo
    exact .refl _
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le lo with lt | rfl
    · exact StepPath.tail (src := ss i) (ih (Nat.le_of_lt_succ lt) (Nat.le_of_lt hi)) ⟨i, hi, rfl, rfl, rfl⟩
    · exact .refl _

theorem crossed_iff (le : i ≤ n) :
    (Q.selected ms ss n).Crossed (ms i) u src v ↔ SelectedPrefix.Edge ms ss i u src v := by
  refine ⟨crossed path le, ?_⟩
  rintro ⟨j, lt, rfl, rfl, rfl⟩
  have hj := Nat.lt_of_lt_of_le lt le
  exact ⟨atTurn path (Nat.le_of_lt hj), ⟨j, hj, rfl, rfl, rfl⟩, segment (Q := Q) (ss := ss) lt le⟩

theorem strict (le : i ≤ n) (h : (Q.selected ms ss n).StrictlyBefore (ms i) u) :
    ∃ j < i, u = ms j := by
  obtain ⟨here, v, s, first, rest⟩ := h
  obtain ⟨j, lt, eq, _⟩ := crossed path le (src := s) (v := v) ⟨here, first, rest⟩
  exact ⟨j, lt, eq⟩

theorem running {s : StrandId} {st : Strand P} {f : Frame P}
    (h : (Q.selected ms ss n).Running u s st f) : Q.run.Running u s st f :=
  ⟨⟨reaches path h.1.1, rfl, run_calm⟩, h.2⟩

theorem passes (h : (Q.selected ms ss n).Passes u v) : Q.run.Passes u v := by
  change StepPath (SelectedPrefix.Edge ms ss n) u v at h
  induction h with
  | refl => exact .refl _
  | step _ _ _ s first _ ih => exact .step _ _ _ s (actual path first) ih

theorem passes_iff (hi : i ≤ n) (hj : j ≤ n) :
    (Q.selected ms ss n).Passes (ms j) (ms i) ↔ j ≤ i := by
  refine ⟨fun rest => ?_, fun le => segment le hi⟩
  obtain ⟨k, hk, eq⟩ := before path hi rest
  exact (ArrivalValues.index_eq path.run (Nat.le_trans hk hi) hj eq).symm ▸ hk

theorem through_iff (le : i ≤ n) :
    (Q.selected ms ss n).PassesThrough (ms i) u ↔ ∃ k ≤ i, u = ms k := by
  refine ⟨fun h => before path le h.2, ?_⟩
  rintro ⟨k, hk, rfl⟩
  exact ⟨atTurn path (Nat.le_trans hk le), segment hk le⟩

theorem at_iff : (Q.selected ms ss n).At u ↔ ∃ k ≤ n, u = ms k := by
  constructor
  · intro here
    refine here.invariant (fun a => ∃ k ≤ n, a = ms k) ⟨0, Nat.zero_le _, path.start.symm⟩ ?_
    rintro _ _ _ _ _ ⟨j, lt, _, _, eq⟩
    exact ⟨j + 1, lt, eq⟩
  · rintro ⟨k, hk, rfl⟩
    exact atTurn path hk

theorem strict_iff (le : i ≤ n) :
    (Q.selected ms ss n).StrictlyBefore (ms i) u ↔ ∃ k < i, u = ms k := by
  refine ⟨strict path le, ?_⟩
  rintro ⟨k, hk, rfl⟩
  have lt := Nat.lt_of_lt_of_le hk le
  exact ⟨atTurn path (Nat.le_of_lt lt), ms (k+1), ss k, ⟨k, lt, rfl, rfl, rfl⟩, segment hk le⟩

variable [PointReading P] [DecidableEq T]

theorem row (free : Q.MemberFree)
    (rows : RowsRealizeAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u)
    (walks : CreationsWalkAt Q.code Q.env Q.tc Q.prog Q.nodeOf u)
    (host : HostValuesFitAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u) :
    (Q.selected ms ss n).RealizesAt u := by
  have h := run_realizesAt free rows walks host
  exact ⟨fun s st f r => h.rows s st f (running path r),
    fun s st f a b c d e g k r => h.walks s st f a b c d e g k (running path r),
    fun s st f a b c d e g k r => h.values s st f a b c d e g k (running path r)⟩

theorem carries (free : Q.MemberFree)
    (kept : CapturesKeptOn Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u v src) :
    (Q.selected ms ss n).Carries u src v :=
  fun t t' st st' g g' here active edge =>
    run_capturesKeptOn free kept t t' st st' g g' (reaches path here) active (actual path edge)

omit [PointReading P] [DecidableEq T] in
theorem created {o : ObjId} {t : T} (h : (Q.selected ms ss n).CreatedAs u o t) :
    Q.run.CreatedAs u o t := by
  rcases h with start | ⟨a, b, s, st, f, store, es, kind, w, value, d, point,
    run, result, origin, obj, edge, rest⟩
  · exact .inl start
  · exact .inr ⟨a, b, s, st, f, store, es, kind, w, value, d, point,
      running path run, result, origin, obj, actual path edge, passes path rest⟩

theorem facts (free : Q.MemberFree) (le : i ≤ n)
    (machine : MachineFacts Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf (ms i))
    (answers : ProvesHoldsAt Q.code Q.env Q.tc Q.pr Q.nodeOf Q.val (ms i)) :
    (Q.selected ms ss n).SourceFacts (ms i) := by
  have h := run_machineFacts free (run_at.mp (reaches path (atTurn path le))) machine
  refine ⟨⟨h.statementsLive, ?_, ⟨⟨h.contents.guardFit, ?_, h.contents.closeFit⟩, ?_⟩,
    ⟨h.frozen.1, fun s st f r => h.frozen.2 s st f (running path r)⟩,
    h.handles, (fun s st f r => h.rowHandles s st f (running path r)), h.words, ?_⟩, ?_⟩
  · exact fun s st f fn k r => h.outsideState s st f fn k (running path r)
  · exact fun s st f fn k r => h.contents.openFit s st f fn k (running path r)
  · intro live calm st mem f after os cap o ho
    have began := h.contents.beginType live calm st mem f after os cap o ho
    exact ⟨began.1, fun t made => began.2 t (created path made)⟩
  · exact fun s st f fn k r => h.namesAlike s st f fn k (running path r)
  · exact fun s st f fn k r => run_provesHoldsAt free answers s st f fn k (running path r)

end Selected

variable [PointReading P] [DecidableEq T]

/-- Independent inputs at a turn whose outgoing step has been taken. -/
structure TurnInputs (Q : Realized C P T) (u : Machine P) : Prop where
  rows : RowsRealizeAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u
  walks : CreationsWalkAt Q.code Q.env Q.tc Q.prog Q.nodeOf u
  host : HostValuesFitAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val u
  machine : MachineFacts Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf u
  answers : ProvesHoldsAt Q.code Q.env Q.tc Q.pr Q.nodeOf Q.val u
  keeps : RowsKeepHandlesAt Q u
  exits : ExitsWalkTheirTypeAt Q u
  bare : HostValuesHoldNoHandleAt Q u
  starts : StartsWalkTheirTypeAt Q u

structure InputsOn (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat) : Prop where
  path : SelectedPrefix Q.code Q.env ms ss n
  free : Q.MemberFree
  checks : Q.run.Static
  constants : constantsHeld Q.tc Q.prog (Machine.start Q.code).store = true
  turns : ∀ i < n, Q.TurnInputs (ms i)
  kept : ∀ i < n, CapturesKeptOn Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val (ms i) (ms (i+1)) (ss i)
  entries : ∀ i < n, Q.run.EntryNodes (ms (i+1))

namespace InputsOn

variable (h : Q.InputsOn ms ss n)
include h

theorem cut (le : i ≤ n) : Q.InputsOn ms ss i :=
  ⟨h.path.cut le, h.free, h.checks, h.constants, fun k lt => h.turns k (Nat.lt_of_lt_of_le lt le),
    fun k lt => h.kept k (Nat.lt_of_lt_of_le lt le), fun k lt => h.entries k (Nat.lt_of_lt_of_le lt le)⟩

theorem staticChecks : (Q.selected ms ss n).Static := by
  obtain ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,k,l,m,p,q,r,t⟩ := h.checks
  exact ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,k,l,m,p,q,r,t⟩

theorem row (lt : i < n) : (Q.selected ms ss n).RealizesAt (ms i) :=
  let t := h.turns i lt
  Selected.row h.path h.free t.rows t.walks t.host

theorem facts (lt : i < n) : (Q.selected ms ss n).SourceFacts (ms i) :=
  let t := h.turns i lt
  Selected.facts h.path h.free (Nat.le_of_lt lt) t.machine t.answers

theorem arrived (le : i ≤ n) : (Q.selected ms ss n).Arrived (ms i) := by
  apply SeqRun.Arrived.of_past h.staticChecks (Selected.atTurn h.path le) h.constants
  · intro a prior
    obtain ⟨k, lt, rfl⟩ := Selected.strict h.path le prior
    exact h.row (Nat.lt_of_lt_of_le lt le)
  · intro a s b edge
    obtain ⟨k, lt, rfl, rfl, rfl⟩ := Selected.crossed h.path le edge
    exact Selected.carries h.path h.free (h.kept k (Nat.lt_of_lt_of_le lt le))

theorem reached (lt : i < n) : (Q.selected ms ss n).Reached (ms i) := by
  refine (h.arrived (Nat.le_of_lt lt)).source (h.row lt) (h.facts lt) ?_
  intro a b s here edge rest
  obtain ⟨k, hk, rfl, _, _⟩ := Selected.crossed h.path (Nat.le_of_lt lt) (src := s) (v := b)
    ⟨here, edge, rest⟩
  exact h.facts (Nat.lt_trans hk lt)

theorem evidence (lt : i < n) (arrival : (Q.selected ms ss n).Arrival (ms i)) :
    CountSteps.SourceEvidence (Q.selected ms ss n) (ms i) := by
  have t := h.turns i lt
  refine ⟨h.reached lt, arrival.agreed, ?_, ?_, ?_, ?_⟩
  · intro s st f store evs ctl r ran
    have run := Selected.running h.path r
    have both := t.keeps s st f store evs ctl (h.free.ordered run) ran
    rw [h.free.own run] at both
    exact both
  · exact fun s st f fn k b node a store evs ctl rel r =>
      t.exits s st f fn k b node a store evs ctl rel (h.free.ordered (Selected.running h.path r))
  · exact fun s st f store evs ctl r =>
      t.bare s st f store evs ctl (h.free.ordered (Selected.running h.path r))
  · exact fun s st f store evs ctl r =>
      t.starts s st f store evs ctl (h.free.ordered (Selected.running h.path r))

/-- Induct inside one fixed relation. A cut can repeat the construction
using only its earlier inputs, even when the later reading changes. -/
theorem arrival (le : i ≤ n) : (Q.selected ms ss n).Arrival (ms i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      have here := Selected.atTurn h.path le
      rw [h.path.start] at here ⊢
      exact SeqRun.Arrival.initial h.staticChecks.toEntryChecks h.checks.cells here
    | succ i =>
      have past : CountSteps.EvidenceBefore (Q.selected ms ss n) (ms (i+1)) := by
        intro a b s here edge rest
        obtain ⟨k, hk, rfl, _, _⟩ := Selected.crossed h.path le (src := s) (v := b) ⟨here, edge, rest⟩
        have lt := Nat.lt_of_lt_of_le hk le
        exact h.evidence lt (ih k hk (Nat.le_of_lt lt))
      exact (ih i (Nat.lt_succ_self _) (Nat.le_of_lt le)).step (src := ss i) past (h.arrived le)
        (Selected.carries h.path h.free (h.kept i le)) (h.entries i le) ⟨i, le, rfl, rfl, rfl⟩

/-- The four outputs for the next Reader frame. The indexed inputs
include this step's source but no row at its destination. -/
theorem frame (lt : i < n) :
    let R := Q.selected ms ss n
    R.AllAgree (ms (i+1)) ∧ R.AllShare (ms (i+1)) ∧
    (R.OpenFit (ms (i+1)) ∧ R.CallerFit (ms (i+1))) ∧
    CountSteps.Balance R (ms (i+1)) none := by
  have a := h.arrival (i := i+1) lt
  refine ⟨a.agreed.agree, a.agreed.share, ?_, a.balance⟩
  have run := a.agreed
  generalize eq : ms (i+1) = m at run ⊢
  cases run with
  | start =>
    have impossible := ArrivalValues.index_eq h.path.run (i := 0) (j := i+1)
      (Nat.zero_le _) lt (eq.trans h.path.start.symm)
    omega
  | step _ _ _ _ _ fits => exact fits

theorem replaceValues {val : Machine P → Frame P → Valuation}
    (same : ∀ i ≤ n, val (ms i) = Q.val (ms i)) :
    ({ Q with val := val } : Realized C P T).InputsOn ms ss n := by
  obtain ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,k,l,m,p,q,r,t⟩ := h.checks
  refine ⟨h.path, ⟨h.free.acts, h.free.launches⟩, ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,k,l,m,p,q,r,t⟩,
    h.constants, ?_, ?_, h.entries⟩
  · intro j lt
    have turn := h.turns j lt
    have eq := same j (Nat.le_of_lt lt)
    refine ⟨?_, turn.walks, ?_, turn.machine, ?_, turn.keeps, turn.exits, turn.bare, turn.starts⟩
    · change RowsRealizeAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf val (ms j)
      unfold RowsRealizeAt RowsRealize AnswersGroundedAt
      rw [eq]
      exact turn.rows
    · change HostValuesFitAt Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf val (ms j)
      unfold HostValuesFitAt
      rw [eq]
      exact turn.host
    · change ProvesHoldsAt Q.code Q.env Q.tc Q.pr Q.nodeOf val (ms j)
      unfold ProvesHoldsAt
      rw [eq]
      exact turn.answers
  · intro j lt
    change CapturesKeptOn Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf val (ms j) (ms (j+1)) (ss j)
    unfold CapturesKeptOn
    rw [same j (Nat.le_of_lt lt), same (j+1) lt]
    exact h.kept j lt

theorem extendValues (next : SelectedPrefix Q.code Q.env ms ss (n+1)) (choice : Frame P → Valuation) :
    ∃ val, (∀ i ≤ n, val (ms i) = Q.val (ms i)) ∧ val (ms (n+1)) = choice ∧
      ({ Q with val := val } : Realized C P T).InputsOn ms ss n := by
  obtain ⟨val, same, fresh⟩ := ArrivalValues.extendValues next Q.val choice
  exact ⟨val, same, fresh, h.replaceValues same⟩

theorem edge (lt : i < n) : (Q.selected ms ss n).Edge (ms i) (ss i) (ms (i+1)) :=
  ⟨Selected.carries h.path h.free (h.kept i lt), h.arrived lt, h.entries i lt,
    (h.arrival (i := i+1) lt).live⟩

open StrandLocal DescribeProof

theorem invariant (le : i ≤ n) : OtherStep.Inv (ms i) :=
  OtherStep.Inv.path (h.path.cut le).reaches (.start Q.code)

theorem stepFrom (lt : i < n) {s : StrandId} {st : Strand P}
    (source : ss i = .strand s) (found : (ms i).strand? s = some st) :
    (Q.selected ms ss n).StepFrom (ms i) s st (ms (i+1)) := by
  have run := (h.arrival (Nat.le_of_lt lt)).agreed
  have step := h.path.taken i lt
  have next := h.edge lt
  rw [source] at step next
  exact ⟨h.reached lt, run.agree, found, step, run.share, run, next, i, lt, rfl, source.symm, rfl⟩

theorem delivery (lt : i < n) {st : Strand P} (mem : st ∈ (ms i).strands)
    {o : ObjId} {d : Place} (due : .endOfLife o (some d) ∈ st.pending) :
    st.pending = [.endOfLife o (some d)] ∧
    (ms i).store.root? d.root = some (.owned (.agg false 0 .nil)) ∧
    Receivers.Clears (Q.selected ms ss n) (ms i).store st.frames d :=
  Receivers.delivery_held (h.reached lt) (h.arrival (Nat.le_of_lt lt)).agreed st mem o d due

theorem frameIds (le : i ≤ n) {st : Strand P} (live : (ms i).ended = none)
    (mem : st ∈ (ms i).strands) :
    (ms i).record = true ∧ ∀ f ∈ st.frames, (Q.selected ms ss n).order.home f.act.1 = st.id :=
  ⟨ExitHistory.recording (h.arrived le), ExitHistory.frame_ids (h.arrived le) live mem⟩

theorem otherEffects (lt : i < n) {s : StrandId} {st : Strand P}
    (other : ss i ≠ .strand s) (away : ss i ≠ .host s)
    (found : (ms i).strand? s = some st) (busy : st.frames ≠ []) :
    let home := (Q.selected ms ss n).order.home
    SameOn (Readable home s st.holding) (ms i).store (ms (i+1)).store ∧
    (∃ new : List Event, (ms (i+1)).trace = (ms i).trace ++ new.toArray ∧
      ∀ e ∈ new, ∀ a : ActId, home a.1 = s → Others.Elsewhere a e) ∧
    ((ms (i+1)).ended = none → ∃ new : List Event, (ms (i+1)).trace = (ms i).trace ++ new.toArray ∧
      ∀ e ∈ new, EvApart (Readable home s st.holding) e) := by
  have run := (h.arrival (Nat.le_of_lt lt)).agreed
  have goes : (Q.selected ms ss n).Goes (ms i) (ss i) (ms (i+1)) := ⟨i, lt, rfl, rfl, rfl⟩
  exact ⟨Others.source_keeps (h.reached lt) run (h.edge lt) goes other away found busy,
    Others.source_elsewhere (h.reached lt) run (h.edge lt) goes other found busy,
    fun live => Others.source_apart (h.reached lt) run (h.edge lt) goes live other away found busy⟩

/-- A normal end identifies the actual last turn. Count.final alone
only supplies a running row at some earlier machine. -/
theorem normalReturn (lt : i < n) (done : (ms (i+1)).ended.isSome = true)
    (normal : ¬ EndsByHost (ms (i+1)).trace) :
    let R := Q.selected ms ss n
    StrandCount.Returned R (ms (i+1)) ∧ ss i = .strand [] ∧ R.Reached (ms i) ∧
    ∃ st f evs results, R.Running (ms i) [] st f ∧ st.frames = [f] ∧
      st.pending = [] ∧ StrandJoins.kids st = [] ∧ st.holding = [] ∧
      execRow st.reach (Code.rowAt Q.code f.point f.act) (ms i).store [] =
        .ok (ms (i+1)).store evs (.ret results) := by
  have returned : StrandCount.Returned (Q.selected ms ss n) (ms (i+1)) := by
    rcases (h.arrival (i := i+1) lt).balance with count | host
    · exact count.final done
    · exact (normal host.2.2).elim
  refine ⟨returned, ?_⟩
  have step := h.path.taken i lt
  have live : (ms i).ended = none := by
    cases eq : (ms i).ended with
    | none => rfl
    | some v =>
      have stop := ExecutionEnd.final (c := Q.code) (env := Q.env) (n := ms i)
        (by rw [eq]; rfl) (ss i)
      rw [step] at stop
      cases stop
  have record := (h.arrival (Nat.le_of_lt lt)).agreed.agree.1
  rcases endsOnlyByItsSource C P Q.code Q.env _ _ _ step live (fun eq => by rw [eq] at done; cases done)
    with stop | ⟨s, fs, ctl, src, ⟨st, f, store, evs, look, pending, mode, frames, exec⟩, how⟩
  · rw [stop] at step
    obtain ⟨status, _, _, _, _, _, _, traced⟩ := stepAt_terminate step
    exact (normal (.inl ⟨_, by rw [traced record, Array.toList_push]
                               exact List.mem_append_right _ List.mem_cons_self, status, rfl⟩)).elim
  rw [src] at step
  obtain ⟨m₂, e, control, eq⟩ :=
    ReplaySteps.rowNextOf (show stepBy Q.code Q.env (ms i) s = some (ms (i+1)) from step)
      look pending mode frames exec
  rcases how with ⟨rfl, rfl, results, rfl⟩ | ⟨fn, args, status, dest, rfl⟩
  · have root := ReplaySteps.foundId look
    have ret := CountControls.ret_root control root
    have strands : (ms (i+1)).strands = (ms i).strands := by
      rw [eq]
      change m₂.strands = _
      rw [ret, Machine.emit_strands, ReplaySteps.rowMachine_strands]
    have last : (ms (i+1)).store = store := by
      rw [eq]
      change m₂.store = _
      rw [ret, Machine.emit_store, ReplaySteps.rowMachine_store]
    have mem : st ∈ (ms (i+1)).strands := by
      rw [strands]
      exact List.mem_of_find?_eq_some look
    obtain ⟨_, kids, _, held, _⟩ := returned st mem root
    refine ⟨src, h.reached lt, st, f, evs, results, ⟨⟨Selected.atTurn h.path (Nat.le_of_lt lt),
      rfl, run_calm (R := Q) (m := ms i)⟩, live, look, pending, mode, [], frames⟩, frames, pending, kids, held, ?_⟩
    rw [last]
    exact exec
  · have recd : (ReplaySteps.rowMachine (ms i) st.id store evs).record = true :=
      ((ms i).afterRow_record st.id store evs).trans record
    apply False.elim
    apply normal
    rw [eq]
    exact (CountHost.ends_by_host recd control).2.2.2

/-- Enabling the queue is separate from proving balance. A row at
the endpoint is relevant only if it independently satisfies runs. -/
theorem enable (frames : FramesAgree) (formed : releaseInputsFormed Q.prog = true)
    (clean : ¬ Race (ms n).trace)
    (moves : ∀ i ≤ n, ∀ st f fn j, (Q.selected ms ss n).runs (ms i) st f fn j →
      ∀ (b : Body T) (node : Node T), Q.prog[fn]? = some b → b.nodes[j]? = some node →
      (∀ e ∈ node.evs, e.endsStep = true → ∃ scopes, e = .scopeExit scopes) →
      ∀ store evs ctl, Q.result (ms i) st f = .ok store evs ctl →
        edgeMovesFit Q.tc b f.act st.reach (Code.rowAt Q.code f.point f.act) f.point (ms i).store
          node.evs (RowEvent.accesses evs) = true)
    (owners : ∀ i ≤ n, (Q.selected ms ss n).premises (ms i) →
      (Q.selected ms ss n).OwnersReleasedAtRows (ms i)) :
    StrandCount.Edged (Q.selected ms ss n) (ms n) := by
  refine ⟨frames, ⟨formed, ?_⟩, clean, ?_⟩
  · intro m st f fn k run
    obtain ⟨i, le, rfl⟩ := (Selected.at_iff h.path).mp run.1.2.2.1
    exact moves i le st f fn k run
  · intro m prem
    obtain ⟨i, le, rfl⟩ := (Selected.at_iff h.path).mp prem.2.2.1
    exact owners i le prem

theorem releases (lt : i < n) (enabled : StrandCount.Edged (Q.selected ms ss n) (ms i))
    {s : StrandId} {st : Strand P} {f : Frame P} {fn k : Nat}
    (running : (Q.selected ms ss n).Running (ms i) s st f) (point : Q.nodeOf f.point = some (fn,k))
    {store : Store} {evs : List RowEvent} {ctl : Control P} {rel : List (Place × (Owned → List ObjId))}
    (ran : Q.result (ms i) st f = .ok store evs ctl) (exit : ctl.exitReleases = some rel) :
    (∀ pw ∈ rel, store.holds pw.1 = true) ∧
    (rel.Pairwise fun x y => x.1.covers y.1 = false) ∧
    (∀ entry args, ctl = .tail entry args rel → ∀ x v, store.root? (.binding f.act x) = some (.owned v) →
      v.releaseWork = true → Place.binding f.act x ∈ rel.map (·.1)) := by
  obtain ⟨frames, inputs, clean, owners⟩ := enabled
  have prem := (h.reached lt).premises (h.arrival (Nat.le_of_lt lt)).agreed.agree.1 clean
  have run : (Q.selected ms ss n).runs (ms i) st f fn k := ⟨prem, ⟨s, running⟩, point⟩
  exact ⟨occupiedReleases_of_framesAgree frames C P T _ _ st f fn k run inputs store evs ctl rel ran exit,
    releasesOrdered C P T _ _ st f fn k run inputs store evs ctl rel ran exit,
    fun entry args => (owners _ prem st f fn k run store evs ctl ran).2.2 entry args rel⟩

/-- The queue retains the order of the releases. Only after the
preceding releases have run does a drop require a clean activation. -/
theorem queue (le : i ≤ n) (live : (ms i).ended = none) {st : Strand P}
    (mem : st ∈ (ms i).strands) :
    let R := Q.selected ms ss n
    StrandCount.Ready (StrandCount.Edged R (ms i)) R.order.home st.id (ms i).store st.pending := by
  rcases (h.arrival le).balance with count | host
  · exact (count.queue st mem).ready
  · simp [live] at host

theorem dropClean (le : i ≤ n) (live : (ms i).ended = none) {st : Strand P}
    (mem : st ∈ (ms i).strands) {a : ActId} {rest : List Pending} (due : st.pending = .drop a :: rest)
    (enabled : StrandCount.Edged (Q.selected ms ss n) (ms i)) : StrandCount.Clean (ms i).store a := by
  have ready := h.queue le live mem
  rw [due, StrandCount.Ready] at ready
  exact ready.2.1 enabled

end InputsOn
end Kernel.Realized

namespace Kernel

open PrefixInduction ReadyArrivalsProof DescribeProof CallProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
  {n i : Nat} {m : Machine SourcePt} {xs : List (Machine SourcePt)}

structure LandsOn (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) (ms : Nat → Machine SourcePt)
    (ss : Nat → StepSource) (n : Nat) : Prop extends StaticPremises w permits src env start received where
  inputs : (w.realized src env start received).InputsOn ms ss n
  counted : ∀ i, i ≤ n → ∀ p h, (ms i).store.get? p = some h → h.counted
  ordinary : ∀ i, i ≤ n → ReferencesOrdinary (ms i).store

namespace LandsOn

variable (h : LandsOn w permits src env start received ms ss n)
include h

theorem launchAt (u : Machine SourcePt) : PlainPoints.LaunchFreeAt (R.started src start received) env u :=
  fun s st f store events members cells next run =>
    h.inputs.free.launches u s st f run store events members cells next

theorem launchFree : PlainPoints.LaunchFree (R.started src start received) env (ms n) :=
  fun u _ => h.launchAt u

theorem cut (le : i ≤ n) : LandsOn w permits src env start received ms ss i :=
  ⟨h.toStaticPremises, h.inputs.cut le, fun _ upto => h.counted _ (Nat.le_trans upto le),
    fun _ upto => h.ordinary _ (Nat.le_trans upto le)⟩

theorem earlier (sub : (m :: xs) <:+ prior ms n) :
    ∃ i < n, m = ms i ∧ xs = prior ms i ∧ LandsOn w permits src env start received ms ss i ∧
      ((w.realized src env start received).selected ms ss n).Reached m ∧
      ((w.realized src env start received).selected ms ss n).Edge m (ss i) (ms (i+1)) := by
  obtain ⟨i,lt,rfl,rfl⟩ := SelectedPrefix.strictSuffix sub
  exact ⟨i, lt, rfl, rfl, h.cut (Nat.le_of_lt lt), h.inputs.reached lt, h.inputs.edge lt⟩

theorem suffix (sub : (m :: xs) <:+ ms n :: prior ms n) :
    ∃ i ≤ n, m = ms i ∧ xs = prior ms i ∧ LandsOn w permits src env start received ms ss i := by
  obtain ⟨i,le,rfl,rfl⟩ := SelectedPrefix.suffix sub
  exact ⟨i, le, rfl, rfl, h.cut le⟩

theorem handles (sub : (m :: xs) <:+ ms n :: prior ms n) : HandlesCountedIn m := by
  obtain ⟨j, _, rfl, _, atTurn⟩ := h.suffix sub
  exact (atTurn.inputs.arrival (Nat.le_refl j)).counted

theorem source : ∀ s act made earlier g strand store events c,
    CallRow R src (prior ms n) s act made earlier g strand store events c → R.InSource src g.point := by
  intro s act made earlier g strand store events c row
  obtain ⟨i, _, eq, _, atRow, _, _⟩ := h.earlier row.before
  subst made
  obtain ⟨live, st, found, _, pending, mode, rest⟩ := row.ready
  apply SiteCode.has_of_ran h.contexts.sites _ row.row
  exact plainPoints_running (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once atRow.launchFree
    (atRow.launchAt _) (s := s) (st := st)
    ⟨atRow.inputs.path.reaches, live, found, pending, mode, rest⟩

theorem stored : ∀ u ∈ ms n :: prior ms n, ∀ p x, u.store.get? p = some x → x.counted := by
  intro u mem
  obtain ⟨_, _, eq⟩ := List.append_of_mem mem
  obtain ⟨i, le, rfl, _, _⟩ := h.suffix ⟨_, eq.symm⟩
  exact h.counted i le

end LandsOn

end Kernel

namespace Kernel
open CallProof PrefixInduction ReadyArrivalsProof DescribeProof

/-- The same assignment interprets both chapters. The call induction
can use ownership at the current cut before giving its selected inputs. -/
theorem Witness.jointOn {R : Reader} (w : Witness R) {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
    {n : Nat} (v : Machine SourcePt → Frame SourcePt → Valuation)
    (own : ((w.withValues v).realized src env start received).InputsOn ms ss n)
    (ordered : NoneTaken (ms n)) (e : EntryCall R.BodyTy) (reading : RunReading SourcePt R.OverlapPlace R.BodyTy) :
    letI := R.bodyTypes src
    let c := R.started src start received
    let r := (w.withValues v).realization src
    let Q := (w.withValues v).realized src env start received
    let calls := CallsAt (R.functions src) c r (R.judges src) reading env e (R.cells src)
      (R.answers src) w.nodeOf.node v ms
    CallBasis (R.functions src) c r e (R.cells src) (R.answers src) w.views w.nodeOf.node v →
    (∀ j, j ≤ n → (Q.selected ms ss j).Arrival (ms j) → (∀ k, k < j → calls k) →
      SelectedCallArrival (R.functions src) c r (R.judges src) reading env e (R.cells src)
        (R.answers src) w.nodeOf.node v ms j ss) →
    ∀ j, j ≤ n → (Q.selected ms ss j).Arrival (ms j) ∧ calls j := by
  letI := R.bodyTypes src
  intro c r Q calls basis provide
  have arrivals : ∀ j, j ≤ n → (Q.selected ms ss j).Arrival (ms j) :=
    fun j le => (own.cut le).arrival (Nat.le_refl j)
  have judgments : ∀ j, j ≤ n → calls j :=
    callsOnSelected basis own.path ordered fun j le => provide j le (arrivals j le)
  exact fun j le => ⟨arrivals j le, judgments j le⟩

/-- Keep both halves of the completed prefix when choosing the next
valuation. No call provider is needed again for a completed turn. -/
theorem Witness.extendJoint {R : Reader} (w : Witness R) {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
    {n : Nat} (v : Machine SourcePt → Frame SourcePt → Valuation)
    (own : ((w.withValues v).realized src env start received).InputsOn ms ss n)
    (next : SelectedPrefix (R.started src start received) env ms ss (n+1))
    (choice : Frame SourcePt → Valuation) (ordered : NoneTaken (ms n))
    (e : EntryCall R.BodyTy) (reading : RunReading SourcePt R.OverlapPlace R.BodyTy) :
    letI := R.bodyTypes src
    let c := R.started src start received
    let calls := fun u => CallsAt (R.functions src) c ((w.withValues u).realization src) (R.judges src)
      reading env e (R.cells src) (R.answers src) w.nodeOf.node u ms
    CallBasis (R.functions src) c ((w.withValues v).realization src) e (R.cells src)
      (R.answers src) w.views w.nodeOf.node v →
    (∀ j ≤ n, calls v j) →
    ∃ u, (∀ j ≤ n, u (ms j) = v (ms j)) ∧ u (ms (n+1)) = choice ∧
      ((w.withValues u).realized src env start received).InputsOn ms ss n ∧
      ∀ j ≤ n, (((w.withValues u).realized src env start received).selected ms ss j).Arrival (ms j) ∧
        calls u j := by
  letI := R.bodyTypes src
  intro c calls basis old
  obtain ⟨u, same, fresh, kept⟩ := own.extendValues next choice
  have replay : ∀ j ≤ n, calls u j :=
    callsWithValues (v := u) basis own.path ordered old same
  exact ⟨u, same, fresh, kept, fun j le =>
    ⟨(kept.cut le).arrival (Nat.le_refl j), replay j le⟩⟩

end Kernel
