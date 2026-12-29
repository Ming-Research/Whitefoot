import Whitefoot.SafetyProof.SelectedPrefix
import Whitefoot.OwnProofs.Arrivals
import Whitefoot.DescribeProof.Prefix

/-! # The ownership evidence of a Reader execution

A suffix of the newest-first list identifies an earlier turn, including
its own prior list. The last turn has arrived but need not have run a row.
-/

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

namespace Realized

variable {C P T : Type} [Code C P] [DecidableEq T] {Q : Realized C P T}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {n i : Nat}

/-- The release checks at the running rows of one source. The caller
supplies these only when demanding the conditional part of the queue. -/
structure ReleaseChecks (Q : Realized C P T) (u : Machine P) : Prop where
  frames : Q.AllAgree u
  moves : ∀ s st f fn j, RunningFrame Q.code Q.env u s st f → Q.nodeOf f.point = some (fn, j) →
    EdgeMovesAt Q u st f fn j
  owners : ∀ s st f fn j, RunningFrame Q.code Q.env u s st f → Q.nodeOf f.point = some (fn, j) →
    Q.OwnersReleasedAt u st f

structure EdgedOn (Q : Realized C P T) (ms : Nat → Machine P) (n : Nat) : Prop where
  formed : releaseInputsFormed Q.prog = true
  free : ¬ Race (ms n).trace
  rows : ∀ j, j < n → Q.ReleaseChecks (ms j)

theorem EdgedOn.cut (h : Q.EdgedOn ms n) (le : i ≤ n)
    (more : (ms i).trace.toList <+: (ms n).trace.toList) : Q.EdgedOn ms i :=
  ⟨h.formed, fun race => h.free (race_of_prefix race more), fun j lt => h.rows j (Nat.lt_of_lt_of_le lt le)⟩

/-- A whole-run caller can supply the local checks at each source. -/
theorem EdgedOn.of_whole (h : StrandCount.Edged Q (ms n))
    (past : ∀ j, j < n → Q.premises (ms j)) : Q.EdgedOn ms n := by
  refine ⟨h.2.1.1, h.2.2.1, fun j lt => ?_⟩
  have p := past j lt
  exact ⟨h.1 C P T Q _ p, fun s st f fn k run node =>
    h.2.1.2 _ st f fn k ⟨p, ⟨s, run⟩, node⟩, fun s st f fn k run node =>
    h.2.2.2 _ p st f fn k ⟨p, ⟨s, run⟩, node⟩⟩

/-- A scope exit queues its releases in order. A self-tail transfer then
drops the activation, after releasing every owner it still contains. -/
theorem ArrivedOn.releaseQueue (h : Q.ArrivedOn ms ss (n + 1))
    {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat}
    {store : Store} {evs : List RowEvent} {ctl : Control P} {rel : List (Place × (Owned → List ObjId))}
    (run : RunningFrame Q.code Q.env (ms n) s st f) (point : Q.nodeOf f.point = some (fn, j))
    (result : Q.result (ms n) st f = .ok store evs ctl) (exit : ctl.exitReleases = some rel)
    (exits : ExitsWalkTheirTypeAt Q (ms n)) (own : f.act.1 = s)
    (roots : ∀ pw ∈ rel, ∃ x, pw.1.root = .binding f.act x) :
    let pending := rel.map fun (q, w) => Pending.release q w
    StrandCount.Ready (Q.EdgedOn ms (n + 1)) s store pending ∧
    ∀ entry args, ctl = .tail entry args rel →
      StrandCount.Ready (Q.EdgedOn ms (n + 1)) s store (pending ++ [.drop f.act]) := by
  have row := RunningAt.of_row h.checks (h.rows n (Nat.lt_succ_self n)) run point
  obtain ⟨_, a, node, atNode⟩ := row.node
  obtain ⟨b, body, state, index, _⟩ := nodeAt?_some atNode
  have walk := exits s st f fn j b node a store evs ctl rel run point body index
    (stateAt_of body state) result exit
  have bindings : ∀ pw ∈ rel, ∃ act x, pw.1.root = .binding act x ∧ act.1 = s := by
    intro pw mem
    obtain ⟨x, eq⟩ := roots pw mem
    exact ⟨_, x, eq, own⟩
  have checked : Q.EdgedOn ms (n + 1) → (∀ pw ∈ rel, store.holds pw.1 = true) ∧
      rel.Pairwise fun x y => x.1.covers y.1 = false := by
    intro edge
    have here := edge.rows n (Nat.lt_succ_self n)
    exact ⟨row.occupied here.frames (here.moves s st f fn j run point) result exit,
      row.ordered edge.formed result exit⟩
  refine ⟨CountRows.ready_exit bindings checked (fun k q w hk => (walk k q w hk).2), ?_⟩
  intro entry args tail
  refine CountRows.ready_tail own bindings checked (fun k q w hk => (walk k q w hk).2) ?_
  intro edge x v root owns
  have named := (edge.rows n (Nat.lt_succ_self n)).owners s st f fn j run point store evs ctl result
  cases v with
  | owned v => exact named.2.2 entry args rel tail x v root owns
  | _ => cases owns

/-- The last edge is the return itself. A row on a different incoming
history cannot discharge this condition. -/
def ReturnedOn (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat) : Prop :=
  StrandCount.ReturnedFrom Q (ms n) fun u s =>
    ∃ j, n = j + 1 ∧ u = ms j ∧ ss j = .strand s ∧ Q.RealizesAt u ∧ Q.SourceFacts u

abbrev CountOn (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat) :=
  StrandCount.Count Q (fun _ => 0) (ms n) none (Q.EdgedOn ms n) (Q.ReturnedOn ms ss n)

abbrev BalanceOn (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat) :=
  Q.CountOn ms ss n ∨ ((ms n).ended.isSome = true ∧ HandlesCountedIn (ms n) ∧ EndsByHost (ms n).trace)

theorem BalanceOn.counted (h : Q.BalanceOn ms ss n) : HandlesCountedIn (ms n) :=
  h.elim StrandCount.Count.counted fun done => done.2.1

theorem CountOn.initial (checks : Q.Static) (path : SelectedPrefix Q.code Q.env ms ss 0) :
    Q.CountOn ms ss 0 := by
  have count : StrandCount.Count Q (fun _ => 0) (ms 0) := by
    rw [path.start]
    exact CountSteps.initial checks.toEntryChecks checks.cells fun _ eq => nomatch eq
  refine count.withHistory (fun y hy _ => StrandCount.Queue.empty ?_) (fun done _ => ?_)
  · rw [path.start] at hy
    rw [List.mem_singleton.mp (show y ∈ [_] from hy)]
  · rw [path.start] at done
    cases done

theorem ReturnedOn.whole (h : Q.ReturnedOn ms ss n) (path : SelectedPrefix Q.code Q.env ms ss n)
    (reach : Q.Reached (ms n)) : StrandCount.Returned Q (ms n) := by
  intro y hy root
  obtain ⟨pending, kids, mode, holding, f, frames, u, s, st, evs, r, ⟨j, eq, rfl, _⟩, run, row⟩ := h y hy root
  have le : j ≤ n := by omega
  exact ⟨pending, kids, mode, holding, f, frames, _, s, st, evs, r,
    reach.earlier run.1 (path.run.reaches le (Nat.le_refl _)), run, row⟩

theorem CountOn.whole (h : Q.CountOn ms ss n) (path : SelectedPrefix Q.code Q.env ms ss n)
    (reach : Q.Reached (ms n))
    (past : StrandCount.Edged Q (ms n) → ∀ j, j < n → Q.premises (ms j)) :
    StrandCount.Count Q (fun _ => 0) (ms n) :=
  h.withHistory (fun _ _ q => ⟨StrandCount.ready_sub (fun edge => EdgedOn.of_whole edge (past edge))
    q.ready (fun _ _ _ => rfl), q.items⟩) fun _ returned => ReturnedOn.whole returned path reach

/-- The predecessor and its transport travel with the agreement proof. -/
inductive AgreedOn (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) : Nat → Prop
  | start : ms 0 = Machine.start Q.code → Q.AllAgree (ms 0) → Q.AllShare (ms 0) → AgreedOn Q ms ss 0
  | step {j : Nat} : AgreedOn Q ms ss j → Q.RealizesAt (ms j) → Q.SourceFacts (ms j) →
      stepAt Q.code Q.env (ms j) (ss j) = some (ms (j + 1)) →
      Q.Carries (ms j) (ss j) (ms (j + 1)) → Q.EntryNodes (ms (j + 1)) → (ms (j + 1)).statementsLive →
      Q.AllAgree (ms (j + 1)) → Q.AllShare (ms (j + 1)) → Q.OpenFit (ms (j + 1)) ∧ Q.CallerFit (ms (j + 1)) →
      AgreedOn Q ms ss (j + 1)

theorem AgreedOn.run (h : Q.AgreedOn ms ss n) : Q.AgreedRun (ms n) := by
  induction h with
  | start eq agree share =>
    rw [eq] at agree share ⊢
    exact .start agree share
  | step _ _ _ taken _ _ _ agree share fits ih => exact .step _ ih taken agree share fits

theorem AgreedOn.cut (h : Q.AgreedOn ms ss n) (le : i ≤ n) : Q.AgreedOn ms ss i := by
  induction h with
  | start eq agree share =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact .start eq agree share
  | @step j old row facts taken carries entry live agree share fits ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact ih (Nat.le_of_lt_succ lt)
    · exact .step old row facts taken carries entry live agree share fits

/-- The count and the agreement carry the same history, including at
a machine whose outgoing row has yet to be established. -/
structure ArrivalOn (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat) : Prop where
  inv : OtherStep.Inv (ms n)
  live : (ms n).statementsLive
  agreed : Q.AgreedOn ms ss n
  balance : Q.BalanceOn ms ss n

theorem ArrivalOn.initial (checks : Q.Static) (path : SelectedPrefix Q.code Q.env ms ss 0) :
    Q.ArrivalOn ms ss 0 := by
  refine ⟨?_, ?_, .start path.start ?_ ?_, .inl (CountOn.initial checks path)⟩
  · rw [path.start]
    exact OtherStep.Inv.start Q.code
  · rw [path.start]
    exact HeldLive.All.initial Q.code
  · rw [path.start]
    exact checks.toEntryChecks.agrees
  · rw [path.start]
    exact checks.toEntryChecks.shares

theorem ArrivalOn.nextLive (h : Q.ArrivalOn ms ss n)
    (taken : stepAt Q.code Q.env (ms n) (ss n) = some (ms (n + 1))) :
    OtherStep.Inv (ms (n + 1)) ∧ (ms (n + 1)).statementsLive :=
  ⟨(OtherStep.Inv.step h.inv taken).next, HeldLive.All.step h.live h.inv (BalanceOn.counted h.balance) taken⟩

/-- The structural induction uses the row at each actual turn. -/
theorem ArrivedOn.shape (h : Q.ArrivedOn ms ss n) :
    (Strands.StrandsShape Q.tc Q.prog Q.nodeOf (ms n) ∧ Strands.FramesOwn (ms n).strands) ∧
      ReleaseTrace (ms n) := by
  induction n with
  | zero =>
    rw [h.path.start]
    exact ⟨⟨Strands.start_shape h.onRun, Strands.start_framesOwn⟩, ReleaseTrace.initial Q.code⟩
  | succ n ih =>
    have before := h.cut (Nat.le_succ n)
    obtain ⟨shape, trace⟩ := ih before
    have here : Reaches Q.code Q.env (Machine.start Q.code) (ms n) → ∃ i < n + 1, ms n = ms i :=
      fun _ => ⟨n, Nat.lt_succ_self _, rfl⟩
    have taken := h.path.taken n (Nat.lt_succ_self _)
    exact ⟨step_inv1 h.onRun before.path.reaches here shape taken,
      ReleaseTrace.advance (R := Q) reachableWellFormed h.onRun before.path.reaches here shape.1 trace taken⟩

/-- A waiting strand remembers the turn of its call even after host production. -/
def HostOrigin (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource)
    (n : Nat) (x : Strand P) : Prop :=
  ∃ j < n, ∃ s st f callers store evs name args d ws next result,
    ss j = .strand s ∧ HostCalls.Made Q.code Q.env (ms j) s st f callers store evs name args d ws next ∧
    x = HostCalls.waiting st f callers ((ms j).counts f.origin).hostCalls d ws next result ∧
    (result = none ∨ result = some (Q.env.inputs.hostOutcome x.origin ((ms j).counts f.origin).hostCalls))

omit [DecidableEq T] in
theorem HostOrigin.later {x : Strand P} (h : Q.HostOrigin ms ss n x) : Q.HostOrigin ms ss (n + 1) x := by
  obtain ⟨j, lt, rest⟩ := h
  exact ⟨j, Nat.lt_succ_of_lt lt, rest⟩

omit [DecidableEq T] in
theorem HostOrigin.idle {x : Strand P} (h : Q.HostOrigin ms ss n x) : x.pending = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, made, rfl, _⟩ := h
  exact made.running.2.2.2.1

theorem ArrivedOn.hostOrigin (h : Q.ArrivedOn ms ss n) :
    ∀ x ∈ (ms n).strands, x.atHost → Q.HostOrigin ms ss n x := by
  induction n with
  | zero =>
    intro x mem waits
    rw [h.path.start] at mem
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at mem
    subst x
    obtain ⟨_, _, _, _, _, mode⟩ := waits
    cases mode
  | succ n ih =>
    have before := h.cut (Nat.le_succ n)
    have old := ih before
    have step := h.path.taken n (Nat.lt_succ_self _)
    intro x mem waits
    cases src : ss n with
    | terminate =>
      rw [src] at step
      rw [HeldLive.terminateStrands step] at mem
      exact (old x mem waits).later
    | host s =>
      rw [src] at step
      obtain ⟨y, k, d, ws, next, _, _, was, _, _, mode, strands⟩ := HostCalls.produced_strands step
      rw [strands] at mem
      rcases HostCalls.mem_setL mem with rfl | ⟨prev, _⟩
      · obtain ⟨j, lt, t, st, f, callers, store, evs, name, args, d', ws', p, out, source, made, eq, _⟩ :=
          old y was ⟨_, _, _, _, _, mode⟩
        subst y
        have same : (Mode.host ((ms j).counts f.origin).hostCalls d' ws' p out : Mode P) =
            .host k d ws next none := mode
        cases same
        exact ⟨j, Nat.lt_succ_of_lt lt, t, st, f, callers, store, evs, name, args, _, _, _, _, source, made,
          rfl, .inr rfl⟩
      · exact (old x prev waits).later
    | strand s =>
      rw [src] at step
      rcases HostCalls.step_waits_at h.onRun before.path.reaches (s := s) step
        (fun y hy wait => (old y hy wait).idle) mem waits (fun _ => ⟨n, Nat.lt_succ_self _, rfl⟩)
        before.shape.1.1 with ⟨prev, _⟩ | ⟨st, f, callers, store, evs, name, args, d, ws, next, made, eq⟩
      · exact (old x prev waits).later
      · exact ⟨n, Nat.lt_succ_self _, s, st, f, callers, store, evs, name, args, d, ws, next, none,
          src, made, eq, .inl rfl⟩

theorem ArrivedOn.hostValues (h : Q.ArrivedOn ms ss n) {x : Strand P} (mem : x ∈ (ms n).strands)
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : x.mode = .host k dest writes next produced) :
    Q.env.inputs.hostValues x.origin k writes = true ∧
      (produced = none ∨ produced = some (Q.env.inputs.hostOutcome x.origin k)) := by
  obtain ⟨j, lt, s, st, f, callers, store, evs, name, args, d, ws, p, out, _, made, rfl, given⟩ :=
    h.hostOrigin x mem ⟨_, _, _, _, _, mode⟩
  have same : (Mode.host ((ms j).counts f.origin).hostCalls d ws p out : Mode P) =
      .host k dest writes next produced := mode
  cases same
  exact ⟨HostCalls.supplied_at h.onRun made.running made.live made.row (fun _ => ⟨j, lt, rfl⟩), given⟩

/-- All the stack step needs at the source, including provenance of a
previously issued host call. -/
theorem ArrivedOn.stackSource (h : Q.ArrivedOn ms ss n) (lt : i < n) : StackOrder.Source Q (ms i) := by
  have pre := h.cut (Nat.le_of_lt lt)
  exact ⟨h.onRun.mono (fun _ eq => ⟨i, lt, eq⟩) (fun _ _ _ no => no.elim),
    pre.path.reaches, pre.shape.1.1, pre.shape.1.2, pre.hostValues⟩

theorem ArrivedOn.ordered (h : Q.ArrivedOn ms ss n) : StackOrder.Ordered Q (ms n) := by
  induction n with
  | zero =>
    rw [h.path.start]
    exact StackOrder.Ordered.atEntry (R := Q) h.onRun
  | succ n ih =>
    exact (ih (h.cut (Nat.le_succ n))).step (h.stackSource (Nat.lt_succ_self n))
      (h.path.taken n (Nat.lt_succ_self n))

theorem ArrivedOn.waitingPlaces (path : Q.ArrivedOn ms ss n) {st : Strand P} (mem : st ∈ (ms n).strands)
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : st.mode = .host k dest writes next produced) :
    ∃ f rest, st.frames = f :: rest ∧ ∀ q ∈ dest :: writes, ExitFacts.accessible f.act q.root := by
  obtain ⟨j, lt, s, x, f, callers, store, evs, name, args, d, ws, p, out, _, made, rfl, _⟩ :=
    path.hostOrigin st mem ⟨_, _, _, _, _, mode⟩
  have same : (Mode.host ((ms j).counts f.origin).hostCalls d ws p out : Mode P) =
      .host k dest writes next produced := mode
  cases same
  exact ⟨_, _, rfl, (path.cut (Nat.le_of_lt lt)).ordered.hostPlaces (path.stackSource lt)
    (st := x) (f := f) made.running made.row⟩

/-- Host production needs no row at the waiting machine. -/
theorem ArrivedOn.productionQuiet (path : Q.ArrivedOn ms ss n)
    {s t : StrandId} {other : Strand P} {u : Machine P}
    (step : stepAt Q.code Q.env (ms n) (.host s) = some u)
    (ne : t ≠ s) (lookup : (ms n).strand? t = some other) :
    OtherStrands.Quiet (StrandLocal.Readable t other.holding) (ms n) u := by
  refine OtherStrands.productionAt (R := Q) path.path.reaches path.shape.1.1 path.shape.1.2 ?_
    path.shape.2.1 step ne lookup
  intro st mem k dest writes next mode
  exact ⟨(path.hostValues mem mode).1, path.waitingPlaces mem mode⟩

theorem ArrivedOn.resumeQuiet (path : Q.ArrivedOn ms ss n)
    {s t : StrandId} {st other : Strand P} {u : Machine P}
    (step : stepBy Q.code Q.env (ms n) s = some u)
    (found : (ms n).strand? s = some st) (pending : st.pending = [])
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : st.mode = .host k dest writes next produced)
    (ne : t ≠ s) (lookup : (ms n).strand? t = some other) :
    OtherStrands.Quiet (StrandLocal.Readable t other.holding) (ms n) u := by
  obtain ⟨v, e, taken, rfl⟩ := ConsumeKeeps.stepBy_commit step
  have mem : st ∈ (ms n).strands := List.mem_of_find?_eq_some found
  have shape := path.shape.1.1.2.2 st mem
  obtain ⟨vals, given⟩ := path.hostValues mem mode
  have quiet := OtherStrands.resumeAt path.path.reaches path.shape.2.1 path.shape.1.2
    shape.redirect shape.within found pending mode vals given (path.waitingPlaces mem mode) ne lookup taken
  exact quiet.same rfl rfl rfl

/-- Waiting steps use the arrived stack and no row at this machine. -/
theorem ArrivedOn.waitingQuiet (path : Q.ArrivedOn ms ss n)
    {s t : StrandId} {st other : Strand P} {u : Machine P}
    (step : stepBy Q.code Q.env (ms n) s = some u)
    (found : (ms n).strand? s = some st) (pending : st.pending = [])
    (waiting : st.mode ≠ .run) (ne : t ≠ s) (lookup : (ms n).strand? t = some other)
    (busy : other.frames ≠ []) :
    OtherStrands.Quiet (StrandLocal.Readable t other.holding) (ms n) u := by
  obtain ⟨⟨shape, own⟩, trace⟩ := path.shape
  have here := shape.2.2 st (List.mem_of_find?_eq_some found)
  have source : OtherStrands.JoinSource Q (ms n) :=
    ⟨path.checks.names, trace.1, shape, own, path.ordered.results⟩
  have move := step
  obtain ⟨v, e, taken, rfl⟩ := ConsumeKeeps.stepBy_commit move
  rcases here.mode with mode | ⟨g, rest, ids, next, frames, mode, joins⟩ |
      ⟨g, rest, o, hd, seen, next, frames, mode, _, _⟩ | ⟨g, rest, k, dest, writes, produced, frames, mode⟩
  · exact (waiting mode).elim
  · exact (OtherStrands.joiningQuietAt source found mode frames pending joins ne lookup busy taken).same rfl rfl rfl
  · obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape taken
    obtain rfl := Option.some.inj (found.symm.trans found')
    simp only [stepStrand, live, found, going, supplied, pending, mode, Bool.false_eq_true, ↓reduceIte] at taken
    suffices OtherStrands.Quiet (StrandLocal.Readable t other.holding) (ms n) v from this.same rfl rfl rfl
    exact (OtherStrands.Quiet.refl trace.1).guarded taken
  · exact path.resumeQuiet step found pending mode ne lookup

/-- The no-handle check is used at the call, before the outcome is produced. -/
theorem ArrivedOn.hostBare (h : Q.ArrivedOn ms ss n)
    (bare : ∀ j, j < n → HostValuesHoldNoHandleAt Q (ms j))
    {x : Strand P} (mem : x ∈ (ms n).strands)
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : x.mode = .host k dest writes next produced) :
    (Q.env.inputs.hostOutcome x.origin k).handleList = [] ∧
      ∀ v ∈ Q.env.inputs.hostWrites x.origin k, v.handleList = [] := by
  obtain ⟨j, lt, s, st, f, callers, store, evs, name, args, d, ws, p, out, _, made, rfl, _⟩ :=
    h.hostOrigin x mem ⟨_, _, _, _, _, mode⟩
  have same : (Mode.host ((ms j).counts f.origin).hostCalls d ws p out : Mode P) =
      .host k dest writes next produced := mode
  have none_ := bare j lt s st f store evs (.host name args true d ws p) made.running made.row
  obtain ⟨_, outcome, written, _⟩ := CountHost.host_bare none_
  cases same
  exact ⟨outcome, written⟩

/-- The queue of a strand awaiting a delivery came from its own close.
The host may change the mode, but leaves the queue and frames intact. -/
theorem ArrivedOn.delivery (h : Q.ArrivedOn ms ss n) :
    ∀ y ∈ (ms n).strands, ∀ o d, .endOfLife o (some d) ∈ y.pending →
      y.pending = [.endOfLife o (some d)] ∧ ExitFacts.lifeReceiver Q y.frames (some d) [] := by
  induction n with
  | zero =>
    intro y mem o d due
    rw [h.path.start] at mem
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at mem
    subst mem
    cases due
  | succ n ih =>
    have before := h.cut (Nat.le_succ n)
    have old := ih before
    have step := h.path.taken n (Nat.lt_succ_self _)
    intro y mem o d due
    cases src : ss n with
    | terminate =>
      rw [src] at step
      rw [(HeldLive.terminateStrands step)] at mem
      exact old y mem o d due
    | host s =>
      rw [src] at step
      obtain ⟨st, _, _, _, _, _, _, was, _, _, _, strands⟩ := HostCalls.produced_strands step
      rw [strands] at mem
      rcases Strands.mem_setL mem with ⟨rfl, _⟩ | ⟨was', _⟩
      · exact old st was o d due
      · exact old y was' o d due
    | strand s =>
      rw [src] at step
      have byStep : stepBy Q.code Q.env (ms n) s = some (ms (n + 1)) := step
      obtain ⟨_, _, next⟩ := stepBy_next byStep
      obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape next
      have here : ∃ i < n + 1, ms n = ms i := ⟨n, Nat.lt_succ_self _, rfl⟩
      have left := Receivers.delivery_step (R := Q) h.onRun here before.path.reaches before.shape.1.1
        found byStep (fun fs dest => ExitFacts.lifeReceiver Q fs (some dest) [])
        (fun {f callers store evs handle dest k} run _ result =>
          .inr ⟨_, callers, dest, rfl, rfl, rfl, ExitHistory.close_receiver_at (R := Q) h.onRun here run result⟩)
        (fun o d owes => (old st (List.mem_of_find?_eq_some found) o d owes).1) y mem
      rcases left with ⟨was, _⟩ | plain | ⟨o', d', eq, receiver⟩
      · exact old y was o d due
      · exact (plain o d due).elim
      · rw [eq] at due
        cases List.mem_singleton.mp due
        exact ⟨eq, receiver⟩

/-- The description's delivery case only needs ownership of both values.
The live result binding is typed by frame agreement, the delivered object
by the close clause at this same source. -/
theorem ArrivedOn.deliveryValues (h : Q.ArrivedOn ms ss n)
    (agree : Q.AllAgree (ms n)) (facts : Q.SourceFacts (ms n)) (live : (ms n).ended = none)
    {st : Strand P} (mem : st ∈ (ms n).strands) (mode : st.mode = .run)
    {o : ObjId} {d : Place} {tail : List Pending} (due : st.pending = .endOfLife o (some d) :: tail)
    {ob : Obj} (look : (ms n).obj? o = some ob) {state : Held}
    (get : (ms n).store.get? ⟨ob.kind.root o, []⟩ = some state) :
    ∃ v w, (ms n).store.root? d.root = some (.owned v) ∧ state = .owned w := by
  obtain ⟨_, receiver⟩ := h.delivery st mem o d (by rw [due]; exact List.mem_cons_self)
  rcases receiver with no | ⟨f, callers, dest, eq, frames, _, x, tx, t, fn, j, b, place, point, body, decl, result, _, inside⟩
  · cases no
  have same := Option.some.inj eq
  subst dest
  subst d
  have fits := facts.contents.closeFit live st mem
  have variants : Q.tc.variants tx = [[], [t]] := by
    simp only [closeResult, Bool.and_eq_true, beq_iff_eq] at result
    exact result.1.1.1.1.1
  have whole : holdsFitExcept Q.tc (ms n).store t ⟨ob.kind.root o, []⟩ [] = true := by
    unfold deliveredStateFit at fits
    simpa [due, frames, Place.binding, point, body, decl, variants, look] using fits
  obtain ⟨w, rfl⟩ : ∃ w, state = .owned w := by
    cases state with
    | owned w => exact ⟨w, rfl⟩
    | ref | range => simp [holdsFitExcept, exemptUnder, get] at whole
  have stack := agree.2 live st.id st (strand?_of_nodup h.shape.1.1.1 mem)
  rw [Strand.awaited_run mode, frames] at stack
  obtain ⟨⟨fn', j', b', a, named, read, atNode, frame⟩, _⟩ := stack
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (named.symm.trans point))
  obtain rfl := Option.some.inj (read.symm.trans body)
  unfold frameAgrees fitsIn liveFit at frame
  simp only [Bool.and_eq_true, List.all_eq_true] at frame
  have fit := frame.1.1.1.1 x (inside a atNode)
  simp only [decl] at fit
  cases stored : (ms n).store.root? (.binding f.act x) with
  | none => simp [holdsFitExcept, exemptUnder, Place.binding, Store.get?_root, stored] at fit
  | some v =>
    cases v with
    | owned v => exact ⟨v, w, stored, rfl⟩
    | ref | range => simp [holdsFitExcept, exemptUnder, Place.binding, Store.get?_root, stored] at fit

/-- A binding release or a drop names the acting strand. An object release
names a dead object, whereas every held state is live. Neither fact needs
the extra conditions enabling occupancy and cleanup. -/
theorem ArrivedOn.pendingApart (path : Q.ArrivedOn ms ss n) (h : Q.ArrivalOn ms ss n)
    (live : (ms n).ended = none) {s t : StrandId} {st other : Strand P}
    (found : (ms n).strand? s = some st) (ne : t ≠ s) (lookup : (ms n).strand? t = some other) :
    OtherStrands.PendingApart s t st other := by
  have mem : st ∈ (ms n).strands := List.mem_of_find?_eq_some found
  have sid := ExitOthers.strand_id found
  rcases h.balance with count | done
  · have queue := count.queue st mem
    have ready := queue.ready
    refine ⟨?_, ?_, ?_⟩
    · intro o d tail due
      obtain ⟨_, receiver⟩ := path.delivery st mem o d (by rw [due]; exact List.mem_cons_self)
      obtain ⟨f, callers, x, frames, eq⟩ := receiver.root
      exact ⟨f.act, x, eq, (path.shape.1.2 st mem f (by rw [frames]; exact List.mem_cons_self)).1.trans sid⟩
    · intro p w tail due
      rw [due, StrandCount.Ready] at ready
      have item := queue.items (.release p w) (by rw [due]; exact List.mem_cons_self)
      rcases item with ⟨a, x, root⟩ | ⟨kind, o, rfl, _⟩
      · rw [root]
        exact OwedRetire.own_unread ((ready.1 a x root).1.trans sid) ne
      · cases kind with
        | frozen => exact id
        | word => exact id
        | shared =>
          intro held
          have listed : o ∈ StrandCount.releasing (ms n).strands := by
            refine List.mem_flatMap.mpr ⟨st, mem, ?_⟩
            rw [due]
            exact List.mem_filterMap.mpr ⟨_, List.mem_cons_self, StrandCount.stateOf_root .shared o w⟩
          have dead := (count.released o listed).1
          obtain ⟨ob, look, alive⟩ := h.live other (List.mem_of_find?_eq_some lookup) o (.inl held)
          simp [HandleCount.life, look, alive] at dead
    · intro a tail due
      rw [due, StrandCount.Ready] at ready
      exact ready.1.trans sid
  · rw [live] at done
    cases done.1

theorem ArrivedOn.pendingEffects (path : Q.ArrivedOn ms ss (n + 1)) (h : Q.ArrivalOn ms ss n)
    {s t : StrandId} {st other : Strand P} (source : ss n = .strand s)
    (found : (ms n).strand? s = some st) (due : st.pending ≠ [])
    (ne : t ≠ s) (lookup : (ms n).strand? t = some other) :
    StrandLocal.SameOn (StrandLocal.Readable t other.holding) (ms n).store (ms (n + 1)).store ∧
    ∃ new : List Event, (ms (n + 1)).trace = (ms n).trace ++ new.toArray ∧
      ∀ e ∈ new, StrandLocal.EvApart (StrandLocal.Readable t other.holding) e := by
  have step := path.path.taken n (Nat.lt_succ_self _)
  have later := (h.nextLive step).2
  rw [source] at step
  have taken : stepBy Q.code Q.env (ms n) s = some (ms (n + 1)) := step
  obtain ⟨_, _, next⟩ := stepBy_next taken
  have apart := (path.cut (Nat.le_succ n)).pendingApart h (stepStrand_next_shape next).1 found ne lookup
  exact ⟨OtherStrands.pendingReads taken found due ne lookup later apart,
    OtherStrands.pendingEvents taken found due ne lookup later apart h.agreed.run.agree.1⟩

theorem AgreedOn.caller (h : Q.AgreedOn ms ss n) (checks : Q.Static) : Q.CallerFit (ms n) := by
  cases h with
  | start eq _ _ =>
    rw [eq]
    exact ReturnPlaces.caller_initial checks.arguments
  | step _ _ _ _ _ _ _ _ _ fits => exact fits.2

/-- External termination changes the trace and status while keeping all
frames, the store and the live handle counts. -/
theorem ArrivalOn.terminate (h : Q.ArrivalOn ms ss n) (checks : Q.Static)
    (row : Q.RealizesAt (ms n)) (facts : Q.SourceFacts (ms n))
    (edge : Q.Carries (ms n) (ss n) (ms (n + 1))) (entry : Q.EntryNodes (ms (n + 1)))
    (taken : stepAt Q.code Q.env (ms n) (ss n) = some (ms (n + 1))) (src : ss n = .terminate) :
    Q.ArrivalOn ms ss (n + 1) := by
  obtain ⟨inv, live⟩ := h.nextLive taken
  have step := taken
  rw [src] at step
  obtain ⟨status, ended, record, strands, _, _, store, trace⟩ := stepAt_terminate step
  have kept := h.agreed.run.agree.1
  have closed : (ms (n + 1)).ended ≠ none := by rw [ended]; simp
  refine ⟨inv, live, .step h.agreed row facts taken edge entry live
    ⟨record.trans kept, fun going => (closed going).elim⟩ (fun going => (closed going).elim) ⟨?_, ?_⟩,
    .inr ⟨by rw [ended]; rfl, (BalanceOn.counted h.balance).terminate step,
      .inl ⟨_, by rw [trace kept, Array.toList_push]; exact List.mem_append_right _ List.mem_cons_self, status, rfl⟩⟩⟩
  · have fit := h.agreed.run.fits
    unfold OpenFit StateNamed at fit ⊢
    rw [strands, store]
    exact fit
  · unfold CallerFit
    rw [strands, store]
    exact h.agreed.caller checks

structure LandedOn (Q : Realized C P T) (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat) : Prop where
  arrived : Q.ArrivedOn ms ss n
  facts : ∀ j, j < n → Q.SourceFacts (ms j)
  arrivals : ∀ j, j ≤ n → Q.ArrivalOn ms ss j
  entries : ∀ j, j ≤ n → Q.EntryNodes (ms j)

theorem LandedOn.initial (h : Q.ArrivedOn ms ss 0) (entry : Q.EntryNodes (ms 0)) :
    Q.LandedOn ms ss 0 := by
  refine ⟨h, fun j lt => False.elim (Nat.not_lt_zero j lt), ?_, ?_⟩
  · intro j le
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ArrivalOn.initial h.checks h.path
  · intro j le
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact entry

theorem LandedOn.cut (h : Q.LandedOn ms ss n) (le : i ≤ n) : Q.LandedOn ms ss i :=
  ⟨h.arrived.cut le, fun _ lt => h.facts _ (Nat.lt_of_lt_of_le lt le),
    fun _ upto => h.arrivals _ (Nat.le_trans upto le), fun _ upto => h.entries _ (Nat.le_trans upto le)⟩

theorem LandedOn.count (h : Q.LandedOn ms ss n) (live : (ms n).ended = none) :
    Q.CountOn ms ss n := by
  rcases (h.arrivals n (Nat.le_refl _)).balance with count | done
  · exact count
  · simp [live] at done

end Realized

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

/-- Launch freedom reads no valuation. Range counts are separate from
the handle counts supplied by the ownership arrivals. -/
structure LandsOn (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) (ms : Nat → Machine SourcePt)
    (ss : Nat → StepSource) (n : Nat) : Prop extends StaticPremises w permits src env start received where
  landed : (w.realized src env start received).LandedOn ms ss n
  launchFree : PlainPoints.LaunchFree (R.started src start received) env (ms n)
  counted : ∀ i, i ≤ n → ∀ p h, (ms i).store.get? p = some h → h.counted

namespace LandsOn

variable (h : LandsOn w permits src env start received ms ss n)
include h

theorem cut (le : i ≤ n) : LandsOn w permits src env start received ms ss i := by
  refine ⟨h.toStaticPremises, h.landed.cut le, ?_, fun _ upto => h.counted _ (Nat.le_trans upto le)⟩
  rintro u ⟨reach, v, s, step, rest⟩
  have path : Reaches (R.started src start received) env (ms i) (ms n) :=
    h.landed.arrived.path.run.reaches le (Nat.le_refl _)
  exact h.launchFree u ⟨reach, v, s, step, rest.trans path⟩

theorem earlier (sub : (m :: xs) <:+ prior ms n) :
    ∃ i < n, m = ms i ∧ xs = prior ms i ∧ LandsOn w permits src env start received ms ss i ∧
      (w.realized src env start received).RealizesAt m ∧ (w.realized src env start received).SourceFacts m ∧
      (w.realized src env start received).Carries m (ss i) (ms (i + 1)) := by
  obtain ⟨i,lt,rfl,rfl⟩ := SelectedPrefix.strictSuffix sub
  exact ⟨i, lt, rfl, rfl, h.cut (Nat.le_of_lt lt), h.landed.arrived.rows i lt, h.landed.facts i lt,
    h.landed.arrived.edges i lt⟩

theorem suffix (sub : (m :: xs) <:+ ms n :: prior ms n) :
    ∃ i ≤ n, m = ms i ∧ xs = prior ms i ∧ LandsOn w permits src env start received ms ss i := by
  obtain ⟨i,le,rfl,rfl⟩ := SelectedPrefix.suffix sub
  exact ⟨i, le, rfl, rfl, h.cut le⟩

theorem handles (sub : (m :: xs) <:+ ms n :: prior ms n) : HandlesCountedIn m := by
  obtain ⟨j, _, rfl, _, atTurn⟩ := h.suffix sub
  exact Realized.BalanceOn.counted (atTurn.landed.arrivals j (Nat.le_refl _)).balance

theorem source : ∀ s act made earlier g strand store events c,
    CallRow R src (prior ms n) s act made earlier g strand store events c → R.InSource src g.point := by
  intro s act made earlier g strand store events c row
  obtain ⟨i, _, eq, _, atRow, realized, _, _⟩ := h.earlier row.before
  subst made
  obtain ⟨live, st, found, _, pending, mode, rest⟩ := row.ready
  apply SiteCode.has_of_ran h.contexts.sites _ row.row
  exact plainPoints_running (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once atRow.launchFree
    (PlainPoints.launchFreeAt_of_rows realized.rows) (s := s) (st := st)
    ⟨atRow.landed.arrived.path.reaches, live, found, pending, mode, rest⟩

theorem stored : ∀ u ∈ ms n :: prior ms n, ∀ p x, u.store.get? p = some x → x.counted := by
  intro u mem
  obtain ⟨_, _, eq⟩ := List.append_of_mem mem
  obtain ⟨i, le, rfl, _, _⟩ := h.suffix ⟨_, eq.symm⟩
  exact h.counted i le

end LandsOn

end Kernel
