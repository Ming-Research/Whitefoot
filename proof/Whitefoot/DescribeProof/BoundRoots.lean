module

public import Whitefoot.DescribeProof.AfterReturn
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.OwnProofs.BegunFrames
public import Whitefoot.OwnProofs.CallCover
public import Whitefoot.OwnProofs.ExitHoldRow
public import Whitefoot.OwnProofs.OwedRetire
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.OwnProofs.StartStore
public import Whitefoot.OwnProofs.StateHeld

/-!
# What the records of a caller's bindings select (part L8, #2187)

A return compares every reference the trace counts valid, also one whose
holder no longer has a value. So the store does not bound what it selects:
its record does. Each record of a frame's activation selects places that
activation may reach (`Within`, `tracking`). A callee's bindings are newer, so
the end of its scope leaves the caller's references as they were
(`returned_valid`), and no step made while the callee runs binds a reference of
the caller (`caller_quiet`).
-/

@[expose] public section


namespace Kernel.DescribeProof.BoundRoots

open ReadyArrivalsProof CallProof Others
open FrameSteps (Quiet bound_or_old bind_quiet row_quiet step_records production_silent)

section Records

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

/-- Check a root property where arguments are installed and at the last
binding of a row. Later steps need only preserve the record. -/
structure RecordRule (R : Realized C P Ty) (Z : ActId → Root → Prop) : Prop where
  installed : ∀ {m : Machine P} {a : ActId} {x : String} {v : Held} {ts : List Place},
    R.run.ReachedOver False R.run.SourceFacts m → m.store.root? (.binding a x) = some v →
    v.targets = some ts → ExitFacts.rootsOf ts v.support (Z a)
  written : ∀ {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {u : Store}
      {es : List RowEvent} {ctl : Control P} {x : String} {i : Nat} {ts : List Place} {b : RefSupport},
    R.run.Reached m → R.run.Running m s st f → R.result m st f = .ok u es ctl →
    RowEvent.refBind (.binding f.act x) ts b ∈ es →
    lastBind (m.afterRow s u es).trace (.binding f.act x) = some (i, ts, b) →
    ExitFacts.rootsOf ts b (Z f.act)

variable {Z : ActId → Root → Prop}

def Records (Z : ActId → Root → Prop) (t : History) (a : ActId) : Prop :=
  ∀ x i ts b, lastBind t (.binding a x) = some (i, ts, b) → ExitFacts.rootsOf ts b (Z a)

theorem Records.keep {t t' : History} {a : ActId} (h : Records Z t a) (quiet : Quiet a t t') : Records Z t' a :=
  fun x i ts b last => h x i ts b ((quiet x).symm.trans last)

/-- A row of the activation itself keeps it. -/
theorem Records.row (rule : RecordRule R Z) {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {u : Store}
    {es : List RowEvent} {ctl : Control P} (reach : R.run.Reached m) (run : R.run.Running m s st f)
    (res : R.result m st f = .ok u es ctl) (h : Records Z m.trace f.act) :
    Records Z (m.afterRow s u es).trace f.act := by
  intro x i ts b last
  have final := last
  rw [RowKept.trace_after _ (ExitHistory.recording reach)] at last
  rcases bound_or_old _ _ last with new | old
  · obtain ⟨e, he, eq⟩ := List.mem_map.mp new
    cases e with
    | access => cases eq
    | refBind r us c =>
      simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact rule.written reach run res he final
  · exact h x i ts b old

/-- The arguments a call or a transfer binds are all the records of the
activation it begins, and the store holds each. -/
private theorem entered (rule : RecordRule R Z) {N : Machine P} {u : Store} {act : ActId} {args : List (String × Held)}
    (reach : R.run.ReachedOver False R.run.SourceFacts N) (distinct : (args.map Prod.fst).Nodup) (store : N.store = bindArgs u act args)
    (passed : FrameSteps.Passed N.trace act args) : Records Z N.trace act := by
  intro x i ts b last
  obtain ⟨v, mem, targets, rfl⟩ := passed x i ts b last
  exact rule.installed reach (by rw [store]; exact Kernel.bindArgs_root distinct mem) targets

/-- It holds of each frame through a run. -/
def RecordRule.tracking (rule : RecordRule R Z) : FrameSteps.Tracking R.run R.run.SourceFacts where
  At _ t _ g _ := Records Z t g.act
  Wait _ t _ g _ := Records Z t g.act
  Closed _ := True
  keep hk k := Records.keep k (hk _ List.mem_cons_self).2
  keepWait hk k := Records.keep k (hk _ List.mem_cons_self).2
  children _ k := k
  childrenWait _ k := k
  move _ _ _ _ k := k
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial reach := by
    intro x i ts b last
    obtain ⟨y, v, root, arg, targets, rfl⟩ := StartState.last_argument last
    obtain rfl := (Root.binding.inj root).2
    exact rule.installed reach (Machine.start_arg (record := true) arg) targets
  landing {m s st f callers u es ctl} reach run stack res idle input := by
    have kept : Records Z (m.afterRow s u es).trace f.act := Records.row rule reach run res input
    rcases Hold.row_facts_cases reach run res with ⟨_, _, _, _, facts⟩ | library
    rotate_left
    · exact FrameSteps.Lands.library (library.control res) fun _ _ => kept
    have edge := facts.edge
    cases ctl
    case goto => exact kept
    case tail => exact True.intro
    case scopeExit => exact kept
    case call => exact kept
    case ret => exact True.intro
    case create => exact kept
    case close => exact kept
    case start => exact kept
    case join => exact ⟨kept, kept⟩
    case joinOne => exact ⟨kept, kept⟩
    case share => exact kept
    case input => exact kept
    case host => exact kept
    case endExecution => exact True.intro
    case atomicBegin => exact ⟨kept, kept⟩
    case atomicEnd => exact kept
    all_goals exact edge.elim
  call reach run _ res _ reachN store passed _ := by
    obtain ⟨_, _, _, _, _, distinct, _⟩ := call_entries reach.1 run res
    exact entered rule reachN distinct store passed
  tail reach run _ res _ reachN store passed _ := by
    obtain ⟨_, _, _, _, _, distinct, _⟩ := tail_entries reach.1 run res
    exact entered rule reachN distinct store passed
  start reach run stack res _ _ _ passed := by
    intro x i ts b last
    obtain ⟨v, mem, targets, _⟩ := passed x i ts b last
    have owned := (StateHeld.row_leaves atomicStackHolds reach run stack res).starts _ _ _ _ _ rfl _ mem
    rw [show v.targets = none from owned] at targets
    cases targets

/-- Each activation's records select only places it can reach. -/
abbrev Within := Records (ExitFacts.accessible ActOrder.machine)

def tracking (R : Realized C P Ty) : FrameSteps.Tracking R.run R.run.SourceFacts :=
  RecordRule.tracking (R := R) (Z := ExitFacts.accessible ActOrder.machine) {
    installed := fun reach root targets => StackOrder.targetsAt reach root targets
    written := fun reach run res mem _ => StackOrder.recordedByRow reach run res mem
  }

/-- It holds of every frame of a strand that runs. -/
theorem of_frame {m : Machine P} {s : StrandId} {st : Strand P} (reach : R.run.Reached m) (live : m.ended = none)
    (found : m.strand? s = some st) (mode : st.mode = .run) : ∀ g ∈ st.frames, Within m.trace g.act := by
  intro g mem
  obtain ⟨_, at_⟩ := ((FrameSteps.ready (tracking R) reach live (List.mem_of_find?_eq_some found)).running mode).mem g mem
  exact at_

/-- While the strand runs no row of activation `a`, no step binds one of its
references. -/
theorem caller_quiet (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.run.Reached n) {a : ActId}
    {s : StrandId} (own : a.1 = s) {x : Machine P} {later : List (Machine P)} (old : FrameStep.Allocated x a) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ g : Frame P, g.act = a →
        ¬ Ready n s g) →
      FrameStep.Allocated y a ∧ Quiet a x.trace y.trace := by
  intro before
  induction before with
  | nil =>
    intro y _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨old, fun _ => rfl⟩
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨old, fun _ => rfl⟩
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have live0 := running_of_stepAt step
    obtain ⟨there, quiet⟩ := ih y0 earlier shorter live0 fun n rest sub' =>
      none_ n rest (sub'.trans (List.suffix_cons _ _))
    have reach := good y0 (newest_reached earlier)
    have path := reach.2.2.1
    have inv := path.inv
    have rel := FrameStep.stepAt_rel inv step
    refine ⟨⟨Nat.lt_of_lt_of_le there.1 (rel.grow a.1).1, FrameStep.reservedGrow there.2 fun z => (rel.grow z).2⟩,
      quiet.trans ?_⟩
    cases from_ with
    | host t =>
      exact (production_silent step (fun x k d w n hx mode =>
        (HostCalls.supplied_waiting reach.1 path (List.mem_of_find?_eq_some hx) mode).1)).quiet a
    | terminate =>
      obtain ⟨_, ended, _⟩ := stepAt_terminate step
      rw [ended] at live
      cases live
    | strand t =>
      obtain ⟨u, effects, raw⟩ := stepBy_next step
      obtain rfl : y = commit u effects := ReplaySteps.commitOf step raw
      rcases step_records reach raw a with same | ⟨_, _, _, _, _, _, _, _, _, begins, _⟩ |
          ⟨st, f, _, _, _, run, _, eq, _⟩
      · exact same
      · exact (begins.fresh there).elim
      · obtain ⟨_, _, found, due, mode, callers, frames⟩ := run
        have ids := (FrameSteps.ready (tracking R) reach live0 (List.mem_of_find?_eq_some found)).ids f
          (by rw [frames]; exact List.mem_cons_self)
        change f.act.1 = st.id at ids
        have same : t = s := by
          rw [← ExitOthers.strand_id found, ← ids, ← eq, own]
        subst same
        obtain ⟨_, ⟨z, hz, active⟩, _⟩ := stepStrand_next_shape raw
        obtain rfl := Option.some.inj (found.symm.trans hz)
        have size := shorter.length_le
        simp only [List.length_cons] at size
        exact absurd ⟨live0, _, found, active, due, mode, callers, frames⟩
          (none_ y0 before (List.suffix_refl _) (by omega) f eq.symm)

end Records

/-! ## The trace of a return -/

section Return

open StrandLocal

/-- The roots a return neither ends nor writes. -/
def Beside (callee : ActId) (places : List Place) (r : Root) : Prop :=
  (∀ x, r ≠ .binding callee x) ∧ ∀ p ∈ places, r ≠ p.root

/-- The events after the callee's last row end its bindings and write the
destinations. A reference that names neither is valid after them where it was
before. -/
theorem valid_after {P : Type} {M : Machine P} {s o o' : StrandId} {callee : ActId} {places : List Place}
    {before after : History}
    (trace : after = Creation.appendEvents (Creation.appendEvents before s o (activationEnd M callee)) s o'
      (places.map fun p => .access { kind := .write, place := p }))
    {r : Root} (own : ∀ x, r ≠ .binding callee x) (apart : ∀ p ∈ places, r ≠ p.root)
    (selects : ∀ i ts b, lastBind before r = some (i, ts, b) → ∀ q, q ∈ ts ∨ q ∈ b.places →
      (∀ x, q.root ≠ .binding callee x) ∧ ∀ p ∈ places, q.root ≠ p.root) :
    refValid after r = refValid before r := by
  let new : List Event := (activationEnd M callee).map (fun k => ⟨s, k, o, false⟩) ++
    places.map fun p => ⟨s, .access { kind := .write, place := p }, o', false⟩
  have eq : after = before ++ new.toArray := by
    rw [trace]
    apply Array.ext'
    simp [Creation.appendEvents, new, Function.comp_def]
  have away : ∀ e ∈ new, EvApart (Beside callee places) e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨roots, rfl, mine⟩ := OwedRetire.activationEnd_own hk
      refine ⟨(fun _ _ _ eq => by cases eq), (fun _ eq => by cases eq), ?_, (fun _ eq => by cases eq), fun _ eq => by cases eq⟩
      intro rs eq q hq z
      cases eq
      obtain ⟨x, at_⟩ := mine q hq
      exact z.1 x at_
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      refine ⟨(fun _ _ _ eq => by cases eq), ?_, (fun _ eq => by cases eq), (fun _ eq => by cases eq), fun _ eq => by cases eq⟩
      intro a eq _ z
      cases eq
      exact z.2 p hp rfl
  have here : Beside callee places r := ⟨own, apart⟩
  rw [eq, Bool.eq_iff_iff]
  constructor
  · exact fun valid => (valid_since new before (fun e he q ts b kind same =>
      (away e he).1 q ts b kind (by rw [same]; exact here)) valid).1
  · intro valid
    obtain ⟨i, ts, b, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    exact (valid_extend (Z := Beside callee places) (fun q hq => selects i ts b last q (.inl hq))
      (fun q hq => selects i ts b last q (.inr hq)) here new last valid away).2

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- The machine after a call's row records references of the caller's bindings
only as that row left them. -/
private theorem called_quiet {P : Type} {env : Env} {m n : Machine P} {st : Strand P} {g : Frame P}
    {rest : List (Frame P)} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    {acc : List Access} {eff done : List Effect} {a : ActId} (ne : a ≠ (g.origin, (m.counts g.origin).acts))
    (step : applyControl env m st g rest (.call entry args dests resume) acc eff = .next n done) :
    Quiet a m.trace n.trace := by
  simp only [applyControl] at step
  cases step
  exact bind_quiet (x := ({ m with store := bindArgs m.store (g.origin, (m.counts g.origin).acts) args } : Machine P))
    rfl st.id (g.origin, (m.counts g.origin).acts) args [] (by simp) ne

/-- Between the events of a call's row and those of the callee's last, no step
binds a reference of the caller. -/
theorem return_quiet (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {entry resume : SourcePt} {given : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) :
    Quiet g.act (made.emit s (events.map RowEvent.toEvKind)).trace atEnd.trace := by
  let Q := w.realized src env start received
  have good : ∀ n, Reaches (R.started src start received) env (Machine.start (R.started src start received)) n →
      Q.run.Reached n := fun n reach => (h.runsAt free reach).source
  have reachMade := newest_reached (execution_suffix (m :: prior) made earlier ex
    (row.before.trans (List.suffix_cons m prior)))
  have goodMade := good made reachMade
  have own : g.act = f.readAct := (Others.read_ready (h.runsAt free reachMade).toLandsAt row.ready).symm.trans row.own
  have mine : g.act.1 = s := ready_own (h.runsAt free reachMade).toLandsAt row.ready
  obtain ⟨x, subx, step, livex, _⟩ := left_by (h.runsAt free (newest_reached ex)).toLandsAt ex ready arrives row
  obtain ⟨_, z, hz, _, due, mode, callers, frames⟩ := id row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans hz)
  have mem : strand ∈ made.strands := List.mem_of_find?_eq_some row.running
  have inFrames : g ∈ strand.frames := by rw [frames]; exact List.mem_cons_self
  have count := StackOrder.counted goodMade mem inFrames
  have origin : g.origin = g.act.1 := StackOrder.frameOrigin goodMade mem g inFrames
  have inv := FrameStep.inv_reaches reachMade (FrameStep.inv_start (R.started src start received))
  have allocated : FrameStep.Allocated made g.act := goodMade.2.2.1.allocated mem inFrames
  have first : Quiet g.act (made.emit s (events.map RowEvent.toEvKind)).trace x.trace := by
    obtain ⟨u, es, control, rfl⟩ := ReplaySteps.rowNextOfPlain (c := R.started src start received)
      step row.running due mode frames row.row rfl
    have ne : g.act ≠ (g.origin, ((ReplaySteps.rowMachine made strand.id store events).counts g.origin).acts) := by
      intro eq
      have number : g.act.2 = ((ReplaySteps.rowMachine made strand.id store events).counts g.origin).acts :=
        congrArg Prod.snd eq
      have same : (ReplaySteps.rowMachine made strand.id store events).counts g.origin = made.counts g.origin :=
        Machine.afterRow_counts _ _ _ _ _
      rw [same, origin] at number
      exact Nat.ne_of_lt count number
    have after := called_quiet ne control
    change Quiet g.act (made.afterRow strand.id store events).trace u.trace at after
    rw [FormsProof.afterRow_events, ExitOthers.strand_id row.running] at after
    exact after
  have rel := FrameStep.stepAt_rel inv (src := .strand s) step
  have later : FrameStep.Allocated x g.act :=
    ⟨Nat.lt_of_lt_of_le allocated.1 (rel.grow g.act.1).1,
      FrameStep.reservedGrow allocated.2 fun z => (rel.grow z).2⟩
  obtain ⟨under, n, rest, below, cs, returns_, size, stack, called⟩ := ends.returns
  have last := returns_.before.trans (List.suffix_cons m prior)
  have inside : (x :: made :: earlier) <:+ (n :: rest) := by
    refine List.suffix_of_suffix_length_le subx last ?_
    simp only [List.length_cons]
    omega
  have reachN := newest_reached (execution_suffix (m :: prior) n rest ex last)
  have between := (caller_quiet (R := Q) good mine later rest n (execution_suffix (m :: prior) n rest ex last)
    inside returns_.ready.1 (by
      intro y tail sub long g' same there
      have within := sub.trans ((List.suffix_cons n rest).trans returns_.before)
      have reachY := newest_reached (execution_suffix (m :: prior) y tail ex
        (within.trans (List.suffix_cons m prior)))
      refine row.last y tail within ?_ g' ((Others.read_ready (h.runsAt free reachY).toLandsAt there).trans (same.trans own)) there
      simp only [List.length_cons] at long
      omega)).2
  obtain ⟨store', events', ran, rfl⟩ := returns_.row
  have apart : g.act ≠ k.act := by
    intro eq
    have order := StackOrder.activationOrder (good n reachN) (List.mem_of_find?_eq_some returns_.running)
    rw [stack] at order
    have lt := ((List.pairwise_cons.mp order).1 below List.mem_cons_self).2
    rw [called, eq] at lt
    exact Nat.lt_irrefl _ lt
  obtain ⟨live, z, found, _, due', mode', frames'⟩ := returns_.ready
  obtain rfl := Option.some.inj (found.symm.trans returns_.running)
  exact first.trans (between.trans (row_quiet (R := Q.run) (good n reachN)
    ⟨⟨Realized.run_at.mpr reachN, rfl, Realized.run_calm⟩, live, found, due', mode', frames'⟩ ran s apart))

/-- After the callee's last row each reference of the caller's bindings still
selects only what the caller may reach. -/
theorem return_within (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {caller : ActId}
    {earlier : List (Machine SourcePt)} {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s caller earlier k rs atEnd) : Within atEnd.trace caller := by
  let Q := w.realized src env start received
  obtain ⟨under, n, rest, below, cs, returns_, _, stack, called⟩ := ends.returns
  have reachN := newest_reached (execution_suffix (m :: prior) n rest ex
    (returns_.before.trans (List.suffix_cons m prior)))
  have good : Q.run.Reached n := (h.runsAt free reachN).source
  obtain ⟨store, events, ran, rfl⟩ := returns_.row
  have mem : below ∈ under.frames := by rw [stack]; exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨live, z, found, _, due, mode, frames⟩ := returns_.ready
  obtain rfl := Option.some.inj (found.symm.trans returns_.running)
  have apart : caller ≠ k.act := by
    intro eq
    have order := StackOrder.activationOrder good (List.mem_of_find?_eq_some found)
    rw [stack] at order
    have lt := ((List.pairwise_cons.mp order).1 below List.mem_cons_self).2
    rw [called, eq] at lt
    exact Nat.lt_irrefl _ lt
  have before : Within n.trace caller := called ▸ of_frame (R := Q) good live found mode below mem
  exact before.keep (row_quiet (R := Q.run) good ⟨⟨Realized.run_at.mpr reachN, rfl, Realized.run_calm⟩, live, found, due, mode, frames⟩ ran s apart)

/-- The next arrival counts a reference of the caller valid where the callee's
last row left it valid, unless it stands at a destination of the call or
selects one. -/
theorem returned_valid (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {entry resume : SourcePt} {given : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) {x : String}
    (apart : ∀ p ∈ dests, Root.binding g.act x ≠ p.root)
    (selects : ∀ i ts b, lastBind atEnd.trace (.binding g.act x) = some (i, ts, b) → ∀ q, q ∈ ts ∨ q ∈ b.places →
      ∀ p ∈ dests, q.root ≠ p.root) :
    refValid m.trace (.binding g.act x) = refValid atEnd.trace (.binding g.act x) := by
  obtain ⟨_, higher, _, _, _, _, _, _, _, _, M, o, o', _, trace⟩ := returned_writes h free ex ready arrives row ends
  have written : ∀ p ∈ (dests.zip (rs.map Held.owned)).map Prod.fst, p ∈ dests := by
    intro p hp
    obtain ⟨⟨_, _⟩, mem, rfl⟩ := List.mem_map.mp hp
    exact (List.of_mem_zip mem).1
  refine valid_after (M := M) (callee := k.act) (places := (dests.zip (rs.map Held.owned)).map Prod.fst)
    (by simpa [List.map_map, Function.comp_def] using trace) ?_ (fun p hp => apart p (written p hp)) ?_
  · intro y eq
    exact Nat.ne_of_lt higher (congrArg Prod.snd (Root.binding.inj eq).1)
  · intro i ts b last q hq
    refine ⟨fun y eq => ?_, fun p hp => selects i ts b last q hq p (written p hp)⟩
    have near := return_within h free ex ends x i ts b last
    have near : ExitFacts.accessible ActOrder.machine g.act q.root := hq.elim (near.1 q) (near.2 q)
    rw [eq] at near
    exact Nat.not_le_of_lt higher near.le

theorem reached_plain (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) :
    m.Plain :=
  FormsProof.machine_plain h.static
    (fun u source before step => h.contexts.places u m source before (free u before) step) reach

/-- A reserved name is selected by no record the callee's last row left, since
the next arrival's trace has none that selects it. -/
theorem returned_unreferred (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {entry resume : SourcePt} {given : List (String × Held)} {dests : List Place}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd) {act : ActId} {name : String}
    (hidden : ¬ OpenName name) {r : Root} {i : Nat} {ts : List Place} {b : RefSupport}
    (last : lastBind atEnd.trace r = some (i, ts, b)) {q : Place} (mem : q ∈ ts ∨ q ∈ b.places) :
    q.root ≠ .binding act name := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, M, o, o', _, trace⟩ := returned_writes h free ex ready arrives row ends
  obtain ⟨e, at_, kind⟩ := FormsProof.last_event last
  have below : i < atEnd.trace.size := by
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp at_
    exact lt
  have there : m.trace[i]? = some e := by
    rw [trace]
    unfold Creation.appendEvents
    rw [Array.append_assoc, Array.getElem?_append_left below]
    exact at_
  exact FormsProof.reserved_unreferred (BoundRoots.reached_plain h free (newest_reached ex)) hidden i e there
    r ts b kind q mem

end Return

end Kernel.DescribeProof.BoundRoots
