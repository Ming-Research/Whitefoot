import Fixtures.SafetyControls
import Fixtures.SecondCaseControls
import Whitefoot.SafetyProof.ArrivalPaths
import Whitefoot.SafetyProof.RunCovered
import Whitefoot.SecondCaseProof.Parses
import Whitefoot.SecondCaseWalk

/-!
# The second program's source execution gives the edges the safety proof asks for

`reader` reads the second whole program, a conformance case
(`Whitefoot/SecondCase.lean`), and accepts it. `walked` follows the rows of its
source and takes the edges between each two machines, each checked by itself
against the store of the machine it reaches (`Fixtures/PathChecks.lean`). No
check asks whether a state covers an arrival. The execution calls two functions,
each of which goes back to its loop's header, and returns from both: the walk
counts the edges that end an iteration and the returns.

`paths` then gives `ArrivalPaths` of every execution of the program, `recorded`
the run `RunsCovered` speaks of with everything else it asks, and `covered` and
`runs_covered` what the two conclude. None has an open premise. The controls at
the end change one stored value, or what one call returned.
-/

namespace SecondCaseRuns.SourceWalk
open Kernel OwnFixture StateProof ReadyArrivalsProof EntryReturnInstances

open PathInstances (SameBase)

open LoweredWalk (Trail newTrail moveTrail newTrail_good moveTrail_good entryOf route sameHistory)

/-! ## The program and its reader -/

/-- The program: the conformance case's one record. -/
def program : SourceProgram where
  stdRoot := ["std"]
  main := .graph []
  records := [(([], "main.wf"), .source, secondCaseBytes)]

def reader : Reader :=
  SafetyControls.readerOver secondCaseStateSetting (secondCaseStateParams secondCaseSource) secondCaseDerives
    ValidityDigest.ofTrace secondCaseCode

private theorem modules : SafetyControls.isAccept (Modules.check reader.moduleParams 1 (fun _ => none) [] reader.instances
    (fun _ => false) (reader.modules program)) = true := by
  decide +kernel

private theorem record :
    (canonical secondCaseTree secondCaseBytes && (giveFailures secondCaseTree).isEmpty) = true := by
  decide +kernel

private theorem flow :
    ((incompleteFlow secondCaseParams secondCaseSource secondCaseSym (statesOf secondCaseSym secondCaseDerives)).isEmpty &&
      (missingCalls secondCaseParams (secondCaseStateParams secondCaseSource) secondCaseSource secondCaseSym).isEmpty &&
      (unformedCalls secondCaseSym (statesOf secondCaseSym secondCaseDerives)).isEmpty &&
      (unformedSteps secondCaseSym secondCaseDerives (statesOf secondCaseSym secondCaseDerives)).isEmpty) = true := by
  decide +kernel

private theorem judged :
    ((callRejections secondCaseSym secondCaseDerives).isEmpty &&
      (stateRejections (secondCaseStateParams secondCaseSource) secondCaseSource secondCaseSym secondCaseDerives).isEmpty &&
      (sourceRejections secondCaseParams secondCaseSource firstCaseTyping).isEmpty) = true := by
  decide +kernel

/-- The reader accepts the program. -/
theorem accepted : reader.Accepts program := by
  have flow := flow
  have judged := judged
  have record := record
  simp only [Bool.and_eq_true, List.isEmpty_iff] at flow judged record
  exact {
    binds := rfl
    records := by
      intro r mem
      have eq : r = (([], "main.wf"), RecordKind.source, secondCaseBytes) := List.mem_singleton.mp mem
      subst eq
      obtain ⟨toks, derived⟩ := secondCaseParses
      exact ⟨secondCaseTree, toks, derived, record.1, record.2⟩
    modules := SafetyControls.eq_accept modules
    ownership := rfl
    calls := by
      intro f mem
      exact absurd mem List.not_mem_nil
    complete := ⟨flow.1.1.1, flow.1.1.2, flow.1.2, flow.2⟩
    headers := secondCaseRules.headers
    requirements := judged.1.1
    states := judged.1.2
    contexts := judged.2
    certificates := by
      intro l mem
      exact absurd mem List.not_mem_nil }

theorem reads : reader.Reads program := secondCaseReadingTrue _

/-! ## The edges of its execution -/

abbrev M := Machine SourcePt
abbrev F := Frame SourcePt
abbrev start : M := Machine.start secondCaseCode

/-- What the row at `prev` returns. Where a return made a call in place, its
activation stands there with the value the call gave. -/
def returned (prev : M) (id : StrandId) : Option Owned := do
  let strand ← prev.strand? id
  let f ← strand.frames.head?
  let .ok _ _ (.ret [v]) := execRow strand.reach (Code.rowAt secondCaseCode f.point f.act) prev.store [] | none
  return v

/-- The number of a function's body in `secondCaseProg`, whose row its edges keep. -/
def bodyOf (fn : String) : Nat :=
  if fn == "fill" then 1 else if fn == "total" then 2 else 0

def arrivalAt (m : M) (records : ArrivalState SourcePt) (id : StrandId) (f : F) : ArrivalAt secondCaseStateSetting :=
  arrivalRead secondCaseStateSetting ValidityDigest.ofTrace referentBinding (some records) id f m

def trailFor (old : List Trail) (f : F) : Option Trail := old.find? fun t => decide (t.act = f.readAct)

/-- The trail of the frame `f` at `m`, from the trails before it. -/
def trailOf (prev m : M) (records : ArrivalState SourcePt) (old : List Trail) (id : StrandId) (f : F) :
    Option Trail :=
  match trailFor old f with
  | none => newTrail m (arrivalAt m records id f) f.readAct (bodyOf f.point.fn) f.point
  | some t => moveTrail m (arrivalAt m records id f) (returned prev id) f.point t

def moveTrails (prev m : M) (records : ArrivalState SourcePt) :
    List (StrandId × F) → List Trail → Option (List Trail)
  | [], ts => some ts
  | (id, f) :: fs, ts =>
    (trailOf prev m records ts id f).bind fun t =>
      moveTrails prev m records fs (t :: ts.filter fun t' => !decide (t'.act = f.readAct))

/-- Whether the edges to the frame's point end an iteration of the loop its
activation is in. -/
def iterates (old : List Trail) (x : StrandId × F) : Bool :=
  (trailFor old x.2).any fun t => t.stand.visit.any fun v =>
    (route t.stand.point 8 (SPt.of x.2.point)).any fun q => decide (q = v.1)

/-- Whether the frame's activation goes on after one it called returned. -/
def resumes (prev : M) (old : List Trail) (x : StrandId × F) : Bool :=
  (trailFor old x.2).isSome && ((returned prev x.1).isSome &&
    ((prev.strand? x.1).bind (·.frames.head?)).any fun f => decide (f.readAct ≠ x.2.readAct))

/-- The frame's trail stands at the arrival the records give it. -/
def standsAt (m : M) (records : ArrivalState SourcePt) (trails : List Trail) (x : StrandId × F) : Bool :=
  match trailFor trails x.2, records.get (recordKey x.1 x.2) with
  | some t, some r =>
    decide (t.stand.point = SPt.of x.2.point) && (sameStore r.entry t.store && (r.took.isEmpty && (r.opened.isEmpty &&
      (sameStore t.stand.arrival.store m.store &&
        sameHistory t.stand.arrival.history (ValidityDigest.ofTrace m.trace)))))
  | _, _ => false

structure Moment where
  current : M
  records : ArrivalState SourcePt
  trails : List Trail
  ok : Bool
  iterations : Nat
  returns : Nat

/-- The evidence at `m`, from the trails at the machine before it. -/
def visitMoment (prev m : M) (records : ArrivalState SourcePt) (old : List Trail) (ok : Bool)
    (iterations returns : Nat) : Moment :=
  match moveTrails prev m records (readyOf m) old with
  | some trails => ⟨m, records, trails, ok && (m.members.isEmpty && (readyOf m).all (standsAt m records trails)),
      iterations + (readyOf m).countP (iterates old), returns + (readyOf m).countP (resumes prev old)⟩
  | none => ⟨m, records, old, false, iterations, returns⟩

def firstMoment : Moment :=
  visitMoment start start
    (arrivalsInto secondCaseSym.joinOf secondCaseSym.preds secondCaseSym.opens [] (startArrivals start) start) [] true 0 0

def nextMoment (k : Moment) (m : M) : Moment :=
  visitMoment k.current m
    (arrivalsInto secondCaseSym.joinOf secondCaseSym.preds secondCaseSym.opens k.records (stepArrivals k.current m) m)
    k.trails k.ok k.iterations k.returns

/-- The execution ends with status zero, after each of its two loops went back
to its header four times and each of its two calls returned. -/
def lastMoment (k : Moment) (m : M) : Bool :=
  k.ok && (decide (m.ended = some [.owned (exitStatusValue 0)]) && (k.iterations == 8 && k.returns == 2))

/-- The evidence is there at each machine of the one execution that reads
nothing of its environment. -/
theorem walked : walk secondCaseCode ({} : Env).unordered (checked secondCaseCode) nextMoment lastMoment 88
    firstMoment start = true := by
  decide +kernel

/-! ## The evidence at a machine of any execution -/

variable {env : Env} {m prev : M} {records : ArrivalState SourcePt} {old : List Trail} {ok : Bool} {i r : Nat}

theorem moveTrails_good : ∀ {fs : List (StrandId × F)} {old new : List Trail},
    (∀ t ∈ old, t.Good) → moveTrails prev m records fs old = some new → ∀ t ∈ new, t.Good
  | [], _, _, good, h => by
    cases h
    exact good
  | (id, f) :: fs, old, new, good, h => by
    obtain ⟨t, one, rest⟩ := Option.bind_eq_some_iff.1 h
    refine moveTrails_good (fun u mem => ?_) rest
    rcases List.mem_cons.1 mem with rfl | mem
    · unfold trailOf at one
      split at one
      · exact newTrail_good one
      · rename_i t' found
        exact moveTrail_good (good t' (List.mem_of_find?_eq_some found)) one
    · exact good u (List.mem_filter.1 mem).1

/-- What a moment's flag says: its trails are paths of edges, each ready frame
has one that stands at its arrival, and the machine has no overlap member. -/
def Moment.Sound (k : Moment) : Prop :=
  k.ok = true → (∀ t ∈ k.trails, t.Good) ∧ k.current.members = [] ∧
    ∀ x ∈ readyOf k.current, standsAt k.current k.records k.trails x = true

theorem visit_sound (good : ok = true → ∀ t ∈ old, t.Good) : (visitMoment prev m records old ok i r).Sound := by
  intro h
  cases moved : moveTrails prev m records (readyOf m) old with
  | none => simp [visitMoment, moved] at h
  | some trails =>
    simp only [visitMoment, moved, Bool.and_eq_true, List.isEmpty_iff] at h ⊢
    exact ⟨moveTrails_good (good h.1) moved, h.2.1, List.all_eq_true.1 h.2.2⟩

theorem visit_ok (h : (visitMoment prev m records old ok i r).ok = true) : ok = true := by
  unfold visitMoment at h
  split at h
  · exact (Bool.and_eq_true_iff.1 h).1
  · exact absurd h Bool.false_ne_true

theorem visit_current : (visitMoment prev m records old ok i r).current = m ∧
    (visitMoment prev m records old ok i r).records = records := by
  unfold visitMoment
  split <;> exact ⟨rfl, rfl⟩

/-- A flag that is false stays false, so it is true wherever the walk is. -/
theorem moment_ok {n : Nat} {k : Moment}
    (here : walk secondCaseCode ({} : Env).unordered (checked secondCaseCode) nextMoment lastMoment n k m = true) :
    k.ok = true := by
  induction n generalizing k m with
  | zero =>
    rw [walk_zero] at here
    cases here
  | succ n ih =>
    rw [walk_succ] at here
    have h := (Bool.and_eq_true_iff.1 here).2
    cases next : nextMachines secondCaseCode ({} : Env).unordered m with
    | nil =>
      simp only [next, List.isEmpty_nil, ↓reduceIte, lastMoment, Bool.and_eq_true] at h
      exact h.1
    | cons x rest =>
      simp only [next, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.and_eq_true] at h
      exact visit_ok (ih h.1)

/-- The evidence at a machine of an execution, by its position in it. -/
theorem moment_at {ms : List M} (ex : Execution secondCaseCode env ms) :
    ∀ (i : Nat) (x : M), (fromStart ms)[i]? = some x → x.ended = none →
    ∃ (n : Nat) (k : Moment), walk secondCaseCode ({} : Env).unordered (checked secondCaseCode) nextMoment lastMoment n k
        x = true ∧ k.current = x ∧
      (arrivalRecords secondCaseSym.joinOf secondCaseSym.preds secondCaseSym.opens (fromStart ms))[i]? = some k.records ∧
      k.Sound
  | 0, x, at_, _ => by
    rw [(execution_steps ex).1] at at_
    cases at_
    refine ⟨88, firstMoment, walked, visit_current.1, ?_, visit_sound fun _ _ none => absurd none List.not_mem_nil⟩
    rw [arrivalRecords_zero (execution_steps ex).1]
    exact congrArg some visit_current.2.symm
  | i + 1, y, at_, live => by
    obtain ⟨x, before⟩ := prev_some at_
    obtain ⟨src, step⟩ := (execution_steps ex).2 i x y before at_
    have open_ := running_of_stepAt step
    obtain ⟨n, k, here, current, records, sound⟩ := moment_at ex i x before open_
    cases n with
    | zero =>
      rw [walk_zero] at here
      cases here
    | succ n =>
      have free := (checked_parts x (walk_reaches here (.refl _))).1
      obtain ⟨id, strandStep⟩ := stepAt_strand_of step live fun t => produceStep_none (readsEnv_free free t) open_
      have same := stepBy_empty (readsEnv_free free id) (stepBy_open strandStep)
      refine ⟨n, nextMoment k y, walk_step (s := .strand id) here same, visit_current.1, ?_,
        visit_sound fun ok => (sound ok).1⟩
      rw [arrivalRecords_succ before at_ records, ← current]
      exact congrArg some visit_current.2.symm

private theorem read_eq {s : StrandId} {f : F} {rec_ : ArrivalRecord SourcePt} {act : ActId} {first : Store}
    {before : ValidityDigest} {b : ArrivalAt secondCaseStateSetting} (found : records.get (recordKey s f) = some rec_)
    (entry : rec_.entry = first) (took : rec_.took = []) (opened : rec_.opened = []) (same : f.readAct = act)
    (base : SameBase (PathInstances.entryArrival act first before) b) (store : b.store = m.store)
    (history : @Eq ValidityDigest b.history (ValidityDigest.ofTrace m.trace)) : arrivalAt m records s f = b := by
  obtain ⟨base, place, joins⟩ := base
  cases b
  dsimp only [PathInstances.entryArrival] at base place joins store history
  subst base place joins store history entry same
  simp only [arrivalAt, arrivalRead, Option.bind_some, found, Option.map_some, Option.getD_some, took, opened] <;> rfl

/-- A ready frame of any execution of the program's rows has a path of edges to
its arrival and the recorded run over them. -/
theorem frame_stands {xs : List M} (ex : Execution secondCaseCode env (m :: xs)) {s : StrandId} {f : F}
    (ready : Ready m s f) :
    m.members = [] ∧ ∃ row inside inputs,
      StatePath secondCaseSym secondCaseDerives row f.readAct (fun _ => False) inside (SPt.of f.point)
        (reader.reading program m xs s f) inputs ∧
      SymRun secondCaseStateSetting secondCaseSym secondCaseDerives (PathInstances.Seen secondCaseSym secondCaseDerives)
        (SPt.of f.point) (reader.reading program m xs s f) inputs := by
  obtain ⟨_, k, here, current, records, sound⟩ := moment_at ex xs.length m (fromStart_last m xs) ready.1
  obtain ⟨good, members, stand⟩ := sound (moment_ok here)
  rw [current] at members stand
  have mem : (s, f) ∈ readyOf m := by
    obtain ⟨live, st, found, run, empty, mode, rest, frames⟩ := ready
    have same : st.id = s := StepWalk.found_id found
    have open_ : ¬ (m.ended.isSome = true) := by simp [live]
    unfold readyOf
    rw [ite_eq_right open_]
    refine List.mem_filterMap.2 ⟨st, List.mem_of_find?_eq_some found, ?_⟩
    simp [run, empty, mode, frames, same]
  have h := stand _ mem
  have read : reader.reading program m xs s f = arrivalAt m k.records s f := by
    have records : reader.recordsOf program (m :: xs) = some k.records := records
    unfold Reader.reading
    rw [records]
    rfl
  unfold standsAt at h
  split at h
  · rename_i t r trail record
    simp only [sameHistory, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨point, entry, took, opened, store, history⟩ := h
    have same : t.act = f.readAct := by simpa using List.find?_some trail
    obtain ⟨_, inside, prior, _, reached⟩ := good t (List.mem_of_find?_eq_some trail)
    rw [read, read_eq record (sameStore_eq entry) took opened same.symm reached.shares (sameStore_eq store) history]
    have path := reached.path
    have run := reached.run
    rw [same, point] at path
    rw [point] at run
    exact ⟨members, _, inside, prior, path, run⟩
  · cases h

/-! ## What the safety proof asks -/

variable {received : EntryStart.Formed {}} {xs : List M}

/-- An execution of the reader's program is one of its rows. -/
theorem execution_rows (ex : Execution (reader.started program {} received) env (m :: xs)) :
    Execution secondCaseCode env.unordered (m :: xs) :=
  SafetyControls.execution_unordered _
    ((executionFrom_start _).mp ((executionFrom_started (c := reader.started program {} received) _).mpr ex))

private theorem plain : Machine.asStatements (reader.code program) = id := rfl

/-- The edges that led to each arrival, of every execution of the program. -/
theorem paths (env : Env) (received : EntryStart.Formed {}) : ArrivalPaths reader program env {} received where
  reads := reads
  paths := by
    intro _ m prior ex _ s f ready _
    simp only [plain, List.map_id, id_eq] at ready ⊢
    obtain ⟨_, row, inside, inputs, path, _⟩ := frame_stands (execution_rows ex) ready
    exact ⟨row, _, inside, inputs, path⟩

/-- Each arrival of the program's executions ends a run that keeps the evidence
at its headers, which is what `RunsCovered` takes besides the program's own
conditions: `accepted`, `reads`, the setting's laws and a sound derivation. -/
theorem recorded (ex : Execution (reader.started program {} received) env (m :: xs)) {s : StrandId} {f : F}
    (ready : Ready m s f) :
    ∃ inputs, reader.Run program (SPt.of f.point) (reader.reading program m xs s f) inputs := by
  obtain ⟨_, _, _, inputs, _, run⟩ := frame_stands (execution_rows ex) ready
  exact ⟨inputs, run.weaken fun _ _ _ seen => seen⟩

theorem runs_covered (ex : Execution (reader.started program {} received) env (m :: xs)) {s : StrandId} {f : F}
    (ready : Ready m s f) :
    ∃ st, reader.stateAt program (SPt.of f.point) = some st ∧
      Covers secondCaseStateSetting st (reader.reading program m xs s f) := by
  obtain ⟨_, run⟩ := recorded ex ready
  obtain ⟨st, v, lookup, _, cover, _⟩ :=
    runsCovered reader program accepted reads secondCaseRules.laws secondCaseRules.sound _ _ _ run
  exact ⟨st, lookup, v, cover⟩

theorem raceFree (env : Env) (received : EntryStart.Formed {}) :
    RaceFreeRuns (reader.started program {} received) env := by
  intro m reach
  exact (safeRunsUnderEnv SourceCodeK SourcePt secondCaseCode env (secondCaseSafe env) m
    (SafetyControls.reaches_nil (reaches_started.mp reach))).2

/-- Every arrival of the program's executions is covered, by `ArrivalPaths` alone. -/
theorem covered (ex : Execution (reader.started program {} received) env (m :: xs)) (none_ : NoneTaken m) :
    ArrivalsCoveredIn (reader.setting program) (reader.symbolic program) (reader.derives program) (reader.history program)
      (reader.symbolic program).joinOf (reader.symbolic program).preds (reader.symbolic program).opens referentBinding SPt.of
      (reader.InSource program) ((m :: xs).map (Machine.asStatements (reader.code program))) :=
  (paths env received).covered accepted secondCaseRules.laws secondCaseRules.sound (raceFree env received) ex none_

#print axioms paths
#print axioms recorded
#print axioms runs_covered
#print axioms covered

/-! ## What the evidence refuses -/

/-- The moments of the execution, each before the machine after it. -/
def momentsFrom : Nat → Moment → List Moment
  | 0, k => [k]
  | n + 1, k => k ::
    match nextMachines secondCaseCode ({} : Env).unordered k.current with
    | m :: _ => momentsFrom n (nextMoment k m)
    | [] => []

/-- The evidence at the machine after the first two moments `at_` picks, with
that machine's store changed by `store`, and by `before` the store of the
machine before it, whose row gives what a call returned. -/
def after (at_ : Moment → Moment → Bool) (store before : ActId → Store → Store) : Option Bool := do
  let all := momentsFrom 88 firstMoment
  let (k, next) ← (all.zip (all.drop 1)).find? fun x => at_ x.1 x.2
  let (_, f) ← (readyOf next.current).head?
  let prev := match (readyOf k.current).head? with
    | some (_, g) => { k.current with store := before g.act k.current.store }
    | none => k.current
  return (nextMoment { k with current := prev } { next.current with store := store f.act next.current.store }).ok

def same (_ : ActId) (s : Store) : Store := s

def holding (x : String) (z : Int) (act : ActId) (s : Store) : Store := LoweredWalk.Controls.withInt s act x z

/-- `fill` computes the value of `v` in its first iteration, which is 3. -/
def sums (k _ : Moment) : Bool :=
  (readyOf k.current).any fun x => x.2.point.fn == "fill" && x.2.point.pos == [0, 0, 0]

/-! DIAGNOSTIC -/
def sh (p : SPt) : String := s!"{p.fn}{p.pos}/{p.phase}/{p.tag}"
def actName : Act LoweredWalk.T → String
  | .lit .. => "lit" | .read .. => "read" | .readThrough .. => "readThrough" | .row .. => "row"
  | .construct .. => "construct" | .form .. => "form" | .declare x .. => "declare " ++ x | .write x .. => "write " ++ x
  | .through x .. => "through " ++ x | .branch .. => "branch" | .leave x => "leave " ++ x | .binder .. => "binder"
  | .measureAt .. => "measureAt" | .measureThrough .. => "measureThrough" | .own .. => "own" | _ => "other"

open PathInstances StatementInstances in
def pinSteps (history : HistoryOf LoweredWalk.T) (later : SValuation) : State LoweredWalk.T → List (Act LoweredWalk.T) →
    ArrivalAt LoweredWalk.T → SValuation → String
  | _, [], _, _ => " end"
  | st, act :: acts, a, c =>
    let batch := supplied st act later
    let head := s!" [{actName act} pins={pinsB st act batch} makes={State.makesPinned st act} take={(takeAct history later st (c.supply batch) a act).isSome}]"
    match pinAct history later st act a c with
    | some x => head ++ pinSteps history later (st.perform act) acts x.1 x.2
    | none => head ++ " STOP"

open PathInstances in
def actsInfo (m : M) (later : SValuation) (body : Body String) (act : ActId) (st : State LoweredWalk.T)
    (acts : List (Act LoweredWalk.T)) (z : Stand LoweredWalk.T) : String :=
  s!"acts={acts.map actName} rooted={acts.all rooted} support={supportB (LoweredWalk.historyAt m) later body act st acts z.arrival z.value}" ++
  s!" apart={rowsApartHeld z.arrival.entry body act} split={(splitWrite acts).map fun x => (x.1.map actName, x.2.2.map actName)}" ++
  pinSteps (LoweredWalk.historyAt m) later st acts z.arrival z.value

open PathInstances StatementInstances EntryReturnInstances in
def edgeInfo (m : M) (later : SValuation) (body : Body String) (act : ActId) (z : Stand LoweredWalk.T) (q : SPt) : String :=
  let at_ := fun p => stateAt secondCaseSym secondCaseDerives p
  let h := LoweredWalk.historyAt m
  match SymCode.into secondCaseSym q with
  | .step p acts => s!"step from {sh p} " ++ match at_ p with
    | none => "no state"
    | some st => actsInfo m later body act st acts z ++ match actsFrom h later body act st acts z.arrival z.value, at_ q with
      | some x, some t => s!" settled={State.settled t (st.applyAll acts) x.1 x.2 (fun _ => false) []}"
      | _, _ => " no acts"
  | .header e eacts hd => s!"header from {sh e} next={(SymCode.nextInputs secondCaseSym q).map fun x => sh x.1} visit={z.visit.map fun v => sh v.1} " ++
    match (SymCode.nextInputs secondCaseSym q).find? (fun x => decide (x.1 = z.point)), at_ z.point, at_ e, at_ q, z.visit with
    | some input, some st, some est, some t, some (_, prev) =>
      actsInfo m later body act st input.2 z ++
      match actsFrom h later body act st input.2 z.arrival z.value with
      | none => " no acts"
      | some x =>
        let enter := est.applyAll eacts
        let inp := st.applyAll input.2
        s!" no={hd.invariants.isEmpty} plain={hd.summaries.isEmpty} binder={binderB hd enter x.1 true} unwritten={unwrittenB enter hd prev x.1} next={nextB enter hd prev x.1} own={hd.counted.all fun k => (inp.formal? k.next).isNone} ends={endpointsB (nextBatchState inp hd) hd x.1} cuts={headerCutsB body.row enter inp hd x.1 x.2} pinned={headerPinned t enter hd x.1 x.2}"
    | _, _, _, _, _ => "missing"
  | .continuation p before info after => s!"call from {sh p} before={before.map actName} after={after.map actName} ens={info.contract.ensures.length} carried={info.carriedPosts.length} own={(later.own info.result).isSome}" ++
    match at_ p, at_ q with
    | some st, some t =>
      actsInfo m later body act st before z ++
      match actsFrom h later body act st before z.arrival z.value with
      | none => " no acts"
      | some x =>
        let mid := st.applyAll before
        let w : Owned := match later.own info.result with | some (.owned o) => o | _ => .unit
        match takenFrom m.store (writtenPlaces mid info x.2 x.1.store) x.1.store with
        | none => " no left"
        | some left =>
          let back : ArrivalAt LoweredWalk.T := { x.1 with store := left }
          let result : RootEntry LoweredWalk.T.toRelSetting :=
            { name := info.contract.result, root := .binding ([], 0) info.contract.result, held := .owned w, ty := info.resultTy }
          let params := paramsOf mid info x.2
          let v := StatementInstances.placed ((renewed mid x.2 later).supply
            (writtenInputs mid info back ++ [(info.result, some result.held)])) back
          let cont := callContinuation LoweredWalk.T mid info
          s!" known={mid.known.length} typed={LoweredWalk.T.typed w info.resultTy} returned={returnedB mid info x.2 x.1 back params result} args={argsB mid info x.2 params} inputs={inputsB mid info back v} keeps={keepsB mid x.2 v} held={sameHeld (contentIn (evalAll _ v cont) info.result) (some result.held)} settled={State.settled cont mid back v (CallInfo.regionNew info mid) [info.result]} after={after.all rooted && (splitWrite after).isNone} params={params.length}" ++
          pinSteps h later cont after back v ++
          match pinActs h later cont after back v with
          | some y => s!" end={State.settled t (cont.applyAll after) y.1 y.2 (fun _ => false) []}"
          | none => " none"
    | _, _ => "no state"
  | .entry .. => "entry"
  | _ => "other"

def edgesInfo (m : M) (later : SValuation) (body : Body String) (act : ActId) (r : Option Owned) :
    List SPt → PathInstances.Stand LoweredWalk.T → String
  | [], z => match PathInstances.readsTo secondCaseSym secondCaseDerives z m.store (ValidityDigest.ofTrace m.trace) with
    | some _ => " reads"
    | none => " NO READS"
  | q :: qs, z => match LoweredWalk.edgeTo later body act m r z q with
    | some y => s!" ok {sh q};" ++ edgesInfo m later body act r qs y
    | none => s!" FAIL {sh q}: result={r.isSome} " ++ edgeInfo m later body act z q

def info (k : Moment) (m : M) : String :=
  let next := nextMoment k m
  String.join ((readyOf m).map fun (id, f) =>
    s!"{sh (SPt.of f.point)} it={next.iterations} ret={next.returns} ok={next.ok} members={m.members.length} stands={standsAt m next.records next.trails (id, f)}" ++
    if next.ok || !k.ok then "" else
      match trailFor k.trails f with
      | none => " new trail"
      | some t =>
        let a := arrivalAt m next.records id f
        let path := if t.wit.last == f.point then [] else LoweredWalk.sourcePath t.wit.last f.point
        s!"\n  at {sh t.stand.point} last={sh (SPt.of t.wit.last)} path={path.map fun p => sh (SPt.of p)} arrive={(secondCaseSym.arrive t.wit.last f.point).length}" ++
        match path with
        | [] => " none"
        | q :: _ => match LoweredWalk.edgeWitness a t.act (returned k.current id) t.wit q with
          | none => " no witness"
          | some w =>
            let rt := route t.stand.point 8 (SPt.of q)
            s!" route={rt.map sh}" ++
              edgesInfo m (witnessValuation secondCaseSource a t.act q w) t.body t.act (returned k.current id) rt t.stand)

def trace : Nat → Moment → String
  | 0, _ => ""
  | n + 1, k => match nextMachines secondCaseCode ({} : Env).unordered k.current with
    | m :: _ => "\n" ++ info k m ++ trace n (nextMoment k m)
    | [] => "\nend"

#eval! IO.println (trace 88 firstMoment)

#guard after sums same same == some true
#guard after sums (holding (binderName "v" [0, 0, 0]) 3) same == some true
#guard after sums (holding (binderName "v" [0, 0, 0]) 4) same == some false

/-- The edge that ends the first iteration of `fill`, whose counter is then 1. -/
def goesBack (_ next : Moment) : Bool := next.iterations == 1

#guard after goesBack same same == some true
#guard after goesBack (holding (binderName "i" [0, 0]) 1) same == some true
#guard after goesBack (holding (binderName "i" [0, 0]) 0) same == some false

/-- The return of `total`, which keeps the 18 it gives while its scope ends. -/
def givesSum (_ next : Moment) : Bool := next.returns == 2

#guard after givesSum same same == some true
#guard after givesSum same (holding (hiddenName "ret0" [2]) 18) == some true
#guard after givesSum same (holding (hiddenName "ret0" [2]) 19) == some false

end SecondCaseRuns.SourceWalk
