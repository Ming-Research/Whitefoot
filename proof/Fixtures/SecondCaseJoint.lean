import Fixtures.EntryReturnChecks
import Fixtures.SecondCaseNodes
import Fixtures.SecondCasePath
import Fixtures.SecondCaseQuiet
import Whitefoot.CertStatements
import Whitefoot.SecondCaseOwnership

/-!
# The joint induction on the second program's lowered execution

`nodeB` and `standsAt` are the evidence at one machine: what its strands show
(`quietB`), what the row of each running frame does, the trail of the edges its
activation took and, at a subscript, the operands of the question and nothing
of its truth. `moment_at` matches each machine of an execution under any
environment to that evidence by its position and its records, so a loop's visits
of one node are kept apart. No check here asks whether a state covers an
arrival, whether an answer is true, whether the code realizes its bodies or
whether there is a race: `Joint` concludes them.

A returning row stands after the exit of its scopes, where the source has no
point. The coverage is said of the other running frames. No question is asked
at a returning row (`asked_stays`), so the answers are said of every frame.
-/

namespace SecondCaseRuns.LoweredWalk
open Kernel StateProof OwnFixture SecondCaseBody ReadyArrivalsProof PathInstances JointInduction EntryReturnInstances

/-! ## The evidence at one machine -/

/-- What a question at a subscript reads: the bound it is translated to, the
index in the frame of the arrival, which holds an integer, and the two
operands of the question in the store. The bound itself is not decided. -/
def operandB (m : M) (f : F) (b : Body String) (st : S) (a : A) (q : Query String) : Bool :=
  match q.toObligation b f.point.2 st with
  | none => false
  | some o => isBound o && (frameReads secondCaseStateSetting (a.frameOf st) (.name "i" :: o.rootReads) &&
      (((a.frameOf st).lookup "i").all (fun e => ownedB e.held) &&
        boundOperands (a.frameOf st) m.store f.act (valuation m f) q))

def operandsB (m : M) (f : F) (st : S) (a : A) : Bool :=
  match secondCaseProg[f.point.1]? with
  | none => false
  | some b => secondCaseIndices.all fun u =>
    !(u.fn == f.point.1 && u.node == f.point.2) || u.questions.all (operandB m f b st a)

def sameHistory (a b : ValidityDigest) : Bool := decide (a = b)

/-- The trail of a running frame's activation stands at the arrival the records
give it. -/
def standsAt (m : M) (records : ArrivalState Pt) (trails : List Trail) (s : Strand Pt) (f : F) : Bool :=
  returns f.point ||
    match trails.find? (fun t => decide (t.act = f.act)), records.get (recordKey s.id f), secondCasePointOf f.point,
        secondCaseStateAt f.point.1 f.point.2 with
    | some t, some r, some p, some st =>
      decide (f.act = (s.id, f.point.1)) && (decide (t.fn = f.point.1) && (decide (t.stand.point = p) &&
        (decide (r.last = f.point) && (sameStore r.entry t.store && (r.took.isEmpty && (r.opened.isEmpty &&
          (sameStore t.stand.arrival.store m.store &&
            (sameHistory t.stand.arrival.history (ValidityDigest.ofTrace m.trace) &&
              operandsB m f st t.stand.arrival))))))))
    | _, _, _, _ => false

structure Moment where
  current : M
  records : ArrivalState Pt
  trails : List Trail
  ok : Bool

/-- The evidence at `m`, from the trails at the machine before it. -/
def visitMoment (prev m : M) (records : ArrivalState Pt) (old : List Trail) (ok : Bool) : Moment :=
  match moveTrails prev m records (readyOf m) old with
  | some trails => ⟨m, records, trails, ok && runningAll m (standsAt m records trails)⟩
  | none => ⟨m, records, old, false⟩

def firstMoment : Moment :=
  visitMoment start start (arrivalsInto reading.joinOf reading.preds reading.opens [] (startArrivals start) start) [] true

def nextMoment (k : Moment) (m : M) : Moment :=
  visitMoment k.current m
    (arrivalsInto reading.joinOf reading.preds reading.opens k.records (stepArrivals k.current m) m) k.trails k.ok

/-- The execution ends by the root's normal return with status zero. -/
def lastMoment (k : Moment) (m : M) : Bool :=
  k.ok && (decide (m.ended = some [(.owned (exitStatusValue 0))]) && !m.endedByHost)

/-- The evidence is there at each machine of the one execution that reads
nothing of its environment. -/
def Enumerated : Prop := walk secondCaseLowered inputs nodeB nextMoment lastMoment 128 firstMoment start = true

/-- The part of the evidence that reads the history. `nodesWalked` has the
other part. -/
theorem historyWalked :
    walk secondCaseLowered inputs (fun _ => true) nextMoment lastMoment 128 firstMoment start = true := by
  decide +kernel

theorem enumerated : Enumerated :=
  walk_join (fun _ node _ => node) 128 () firstMoment start nodesWalked historyWalked

/-! ## The evidence at a machine of any execution -/

variable {env : Env} {m : M} {s : StrandId} {strand : Strand Pt} {f : F} {xs : List M}

theorem Enumerated.passed (walked : Enumerated) (env : Env) : Passed env :=
  .of_walk walked (fun _ h => h) env

/-- What a moment's flag says: its trails are paths of edges and each running
frame has one that stands at its arrival. -/
def Moment.Sound (k : Moment) : Prop :=
  k.ok = true → (∀ t ∈ k.trails, t.Good) ∧ runningAll k.current (standsAt k.current k.records k.trails) = true

theorem visit_sound {prev : M} {records : ArrivalState Pt} {old : List Trail} {ok : Bool}
    (good : ok = true → ∀ t ∈ old, t.Good) : (visitMoment prev m records old ok).Sound := by
  intro h
  cases moved : moveTrails prev m records (readyOf m) old with
  | none => simp [visitMoment, moved] at h
  | some trails =>
    simp only [visitMoment, moved, Bool.and_eq_true] at h ⊢
    exact ⟨moveTrails_good (good h.1) moved, h.2⟩

theorem visit_ok {prev : M} {records : ArrivalState Pt} {old : List Trail} {ok : Bool}
    (h : (visitMoment prev m records old ok).ok = true) : ok = true := by
  unfold visitMoment at h
  split at h
  · exact (Bool.and_eq_true_iff.1 h).1
  · exact absurd h Bool.false_ne_true

theorem visit_current {prev : M} {records : ArrivalState Pt} {old : List Trail} {ok : Bool} :
    (visitMoment prev m records old ok).current = m ∧ (visitMoment prev m records old ok).records = records := by
  unfold visitMoment
  split <;> exact ⟨rfl, rfl⟩

/-- A flag that is false stays false, so it is true wherever the walk is. -/
theorem moment_ok {n : Nat} {k : Moment}
    (walked : walk secondCaseLowered inputs nodeB nextMoment lastMoment n k m = true) : k.ok = true := by
  induction n generalizing k m with
  | zero =>
    rw [walk_zero] at walked
    cases walked
  | succ n ih =>
    rw [walk_succ] at walked
    have h := (Bool.and_eq_true_iff.1 walked).2
    cases next : nextMachines secondCaseLowered inputs m with
    | nil =>
      simp only [next, List.isEmpty_nil, ↓reduceIte, lastMoment, Bool.and_eq_true] at h
      exact h.1
    | cons x rest =>
      simp only [next, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.and_eq_true] at h
      exact visit_ok (ih h.1)

/-- The evidence at a machine of an execution, by its position in it. -/
theorem moment_at (walked : Enumerated) {ms : List M} (ex : Execution secondCaseLowered env ms) :
    ∀ (i : Nat) (x : M), (fromStart ms)[i]? = some x → x.ended = none →
    ∃ (n : Nat) (k : Moment), walk secondCaseLowered inputs nodeB nextMoment lastMoment n k x = true ∧
      k.current = x ∧
      (arrivalRecords reading.joinOf reading.preds reading.opens (fromStart ms))[i]? = some k.records ∧ k.Sound
  | 0, x, at_, _ => by
    rw [(execution_steps ex).1] at at_
    cases at_
    refine ⟨128, firstMoment, walked, visit_current.1, ?_, visit_sound fun _ _ none => absurd none List.not_mem_nil⟩
    rw [arrivalRecords_zero (execution_steps ex).1]
    exact congrArg some visit_current.2.symm
  | i + 1, y, at_, live => by
    obtain ⟨x, before⟩ := prev_some at_
    obtain ⟨src, step⟩ := (execution_steps ex).2 i x y before at_
    have open_ := running_of_stepAt step
    obtain ⟨n, k, here, current, records, sound⟩ := moment_at walked ex i x before open_
    cases n with
    | zero =>
      rw [walk_zero] at here
      cases here
    | succ n =>
      have free := (quiet_of (Bool.and_eq_true_iff.1 (walk_reaches here (.refl _))).1).free
      obtain ⟨id, strandStep⟩ := stepAt_strand_of step live fun t => produceStep_none (readsEnv_free free t) open_
      have same := stepBy_empty (readsEnv_free free id) (stepBy_open strandStep)
      refine ⟨n, nextMoment k y, walk_step (s := .strand id) here same, visit_current.1, ?_,
        visit_sound fun ok => (sound ok).1⟩
      rw [arrivalRecords_succ before at_ records, ← current]
      exact congrArg some visit_current.2.symm

/-! ## The instance -/

/-- The arrival of a frame, from the records at the machine's position. -/
def arrivalOf (m : M) (xs : List M) (s : StrandId) (f : F) : Option A :=
  ((arrivalRecords reading.joinOf reading.preds reading.opens (fromStart (m :: xs)))[xs.length]?).bind fun w =>
    reading.readAt w s f m

def rowOf (fn : Nat) : List RowEntry := ((secondCaseProg[fn]?).map (·.row)).getD []

/-- The running frame whose activation has number `d`, which is its function's
too, stands before a node that does not return, at a point and an arrival that
edges of the source's code lead to. -/
def FrameStands (env : Env) (m : M) (xs : List M) (s : StrandId) (d : Nat) (p : SPt) (a : A)
    (prior : SValuation → Prop) : Prop :=
  ∃ strand f, RunningFrame secondCaseLowered env m s strand f ∧ returns f.point = false ∧ f.act = (s, d) ∧
    f.point.1 = d ∧ secondCasePointOf f.point = some p ∧ arrivalOf m xs s f = some a ∧
      ∃ inside, StatePath secondCaseSym secondCaseDerives (rowOf d) (s, d) (fun _ => False) inside p a prior

/-- What the program says at each stage. No row compares two arguments, so the
separation of arguments asks nothing. -/
def parts (env : Env) : Parts Pt secondCaseStateSetting where
  code := secondCaseSym
  derive := secondCaseDerives
  row _ d := rowOf d
  act s d := (s, d)
  alive _ _ _ _ := False
  stands := FrameStands env
  frames m _ := m.members = [] ∧ m.objects = [] ∧ (m.ended = none → Quiet m)
  separate _ _ := True
  incoming m xs := ∀ s strand f, RunningFrame secondCaseLowered env m s strand f → returns f.point = false →
    ∃ p a prior st, FrameStands env m xs s f.point.1 p a prior ∧ secondCasePointOf f.point = some p ∧
      arrivalOf m xs s f = some a ∧ secondCaseStateAt f.point.1 f.point.2 = some st ∧ operandsB m f st a = true
  answers m _ := ProvesHoldsAt secondCaseLowered env secondCaseCells secondCasePr { node := some } valuation m
  outgoing m _ := ∀ s strand f, RunningFrame secondCaseLowered env m s strand f → rowB m strand f = true

private theorem read_eq {records : ArrivalState Pt} {r : ArrivalRecord Pt} {act : ActId} {first : Store}
    {before : ValidityDigest} {b : A} (found : records.get (recordKey s f) = some r) (last : r.last = f.point)
    (entry : r.entry = first) (took : r.took = []) (opened : r.opened = []) (same : f.act = act)
    (base : SameBase (entryArrival act first before) b) (unmarked : b.saved = none) (store : b.store = m.store)
    (history : @Eq ValidityDigest b.history (ValidityDigest.ofTrace m.trace)) :
    reading.readAt records s f m = some b := by
  have read : reading.readAt records s f m =
      some (arrivalRead secondCaseStateSetting reading.history reading.referent (some records) s f m) := by
    unfold ArrivalReading.readAt
    simp [found, last, guard]
  rw [read]
  obtain ⟨base, place, joins⟩ := base
  cases b
  dsimp only [entryArrival] at base place joins store history unmarked
  subst base place joins store history entry same unmarked
  simp only [arrivalRead, Option.bind_some, found, Option.map_some, Option.getD_some, took, opened] <;> rfl

theorem frame_stands (walked : Enumerated) (ex : Execution secondCaseLowered env (m :: xs))
    (run : RunningFrame secondCaseLowered env m s strand f) (stays : returns f.point = false) :
    ∃ p a prior st, FrameStands env m xs s f.point.1 p a prior ∧ secondCasePointOf f.point = some p ∧
      arrivalOf m xs s f = some a ∧ secondCaseStateAt f.point.1 f.point.2 = some st ∧ operandsB m f st a = true := by
  obtain ⟨_, k, here, current, records, sound⟩ := moment_at walked ex xs.length m (fromStart_last m xs) run.2.1
  obtain ⟨good, stand⟩ := sound (moment_ok here)
  rw [current] at stand
  have h := runningAll_at stand run
  have found : m.strands.find? (·.id == s) = some strand := run.2.2.1
  obtain rfl : strand.id = s := by simpa using List.find?_some found
  unfold standsAt at h
  rw [stays, Bool.false_or] at h
  split at h
  · rename_i t r p st trail record point state
    simp only [sameHistory, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨act, fn, at_, last, entry, took, opened, store, history, operands⟩ := h
    have same : t.act = f.act := by simpa using List.find?_some trail
    obtain ⟨body, inside, prior, _, reached⟩ := good t (List.mem_of_find?_eq_some trail)
    have arrival : arrivalOf m xs strand.id f = some t.stand.arrival := by
      unfold arrivalOf
      rw [records, Option.bind_some]
      exact read_eq record last (sameStore_eq entry) took opened same.symm reached.shares reached.unmarked (sameStore_eq store) history
    have row : t.body.row = rowOf f.point.1 := by simp [rowOf, ← fn, body]
    have path := reached.path
    rw [row, same, act, at_] at path
    exact ⟨p, t.stand.arrival, prior, st, ⟨strand, f, run, stays, act, rfl, point, arrival, inside, path⟩, point,
      arrival, state, operands⟩
  · cases h

/-! ## The answers -/

/-- The state of a node that does not return is the state of its point. -/
theorem state_at {fn j : Nat} {p : SPt} {st : S} (stays : returns (fn, j) = false)
    (point : secondCasePointOf (fn, j) = some p) (h : secondCaseStateAt fn j = some st) :
    stateAt secondCaseSym secondCaseDerives p = some st := by
  unfold secondCaseStateAt secondCaseStateIn at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨q, point', s', found, b, body, n, node, h⟩ := h
  obtain rfl := Option.some.inj (point.symm.trans point')
  split at h
  · rename_i evs
    simp [returns, body, node, evs] at stays
  · obtain rfl := Option.some.inj (show some s' = some st from h)
    exact found

private theorem asked : (secondCaseIndices.all fun u => !returns (u.fn, u.node)) = true := by decide +kernel

/-- Each yes is one of the questions of a subscript, at a node that does not
return. -/
theorem asked_stays {fn j : Nat} {q : Query String} (yes : secondCasePr fn j q = true) :
    returns (fn, j) = false ∧ ∃ u ∈ secondCaseIndices, (u.fn == fn && u.node == j) = true ∧ q ∈ u.questions := by
  unfold secondCasePr secondCasePrIn at yes
  obtain ⟨u, mem, at_⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 yes).1
  obtain ⟨site, question⟩ := Bool.and_eq_true_iff.1 at_
  have h := List.all_eq_true.1 asked u mem
  obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 site
  rw [beq_iff_eq] at e1 e2
  rw [e1, e2] at h
  exact ⟨by simpa using h, u, mem, site, List.contains_iff_mem.1 question⟩

private abbrev bound : Obligation := .entails [] (.rel (.cmp .lt (.name "i") (.lit 64 false 4)))

private theorem bound_eq {o : Obligation} (h : isBound o = true) : o = bound := by
  unfold isBound at h
  split at h
  · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.1 h
    rw [rel_term_beq_eq _ _ hl, rel_term_beq_eq _ _ hr]
  · cases h

private theorem bound_uses : (bound.readUses.all fun u => u.root == "i" && u.selection.isNone) = true := by
  decide +kernel

/-- The one derivation is sound at a covered arrival, so the bound holds
there. The operands carry it to the store. -/
private theorem holds_of_covered {st : S} {a : A} {v : SValuation} {b : Body String} {q : Query String} {w : Valuation}
    (stores : StoresFold a) (cov : CoversUnder secondCaseStateSetting st a v) (evidence : operandB m f b st a q = true)
    (derived : ∀ o, q.toObligation b f.point.2 st = some o → secondCaseDerives st o = true)
    (keys : KeyVals (valuation m f) w) : q.holds secondCaseCells w m.store f.act = true := by
  unfold operandB at evidence
  split at evidence
  · cases evidence
  · rename_i o made
    simp only [Bool.and_eq_true] at evidence
    obtain ⟨is, reads, owned, operands⟩ := evidence
    obtain rfl := bound_eq is
    have frame : a.frameOf st = pointFrame secondCaseStateSetting st v a := by
      simp only [ArrivalAt.frameOf, pointFrame, ArrivalAt.rootEntry_eq_pointEntry cov]
    obtain ⟨name, reads⟩ := Bool.and_eq_true_iff.1 (show (readHolds secondCaseStateSetting.toRelSetting (a.frameOf st)
      (.name "i") && frameReads secondCaseStateSetting (a.frameOf st) bound.rootReads) = true from reads)
    rw [frame] at name reads owned operands
    have holds := secondCaseRules.sound st bound _ v (derived _ made) (StateProof.coversUnder_models cov) reads
      ⟨fun r mem _ => by
        obtain ⟨p, place, _⟩ := cov.2.2.2.1 r mem
        simp [cov.2.1, place], fun u mem => by
        obtain ⟨root, plain⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 bound_uses u mem)
        have root := eq_of_beq root
        have plain := Option.isNone_iff_eq_none.1 plain
        refine ⟨?_, fun _ is => by
          rw [plain] at is
          cases is⟩
        unfold ReadUse.available
        rw [plain]
        dsimp only
        rw [root]
        refine ⟨name, fun e found _ => ?_⟩
        rw [found] at owned
        exact ownedB_sound (h := e.held) owned⟩ (StateProof.constantsInStore_stores stores rfl rfl)
    have less : Holds secondCaseRelSetting (pointFrame secondCaseStateSetting st v a)
        (.rel (.cmp .lt (.name "i") (.lit 64 false 4))) := holds fun _ none => absurd none List.not_mem_nil
    cases q with
    | ltLen offset base =>
      simp only [boundOperands, Bool.and_eq_true, beq_iff_eq] at operands
      obtain ⟨⟨index, length⟩, names⟩ := operands
      have all : ∀ i ∈ offset :: base.steps.flatMap StepR.syms, w i = valuation m f i := fun i mem =>
        keys i (by simpa using List.all_eq_true.1 names i mem)
      have length' : lenOf secondCaseCells w m.store f.act base = some 4 := by
        rw [← length]
        unfold lenOf
        rw [concretize_congr base fun i mem => all i (List.mem_cons_of_mem _ mem)]
      have lt : Int.ofNat (valuation m f offset) < 4 :=
        of_decide_eq_true ((holds_cmp_ints (op := .lt) index (evalInt_lit (b := 64) (s := false) (z := 4))).1 less)
      simp only [Query.holds, all _ List.mem_cons_self, length', decide_eq_true_eq]
      exact Int.ofNat_lt.1 lt
    | _ => simp [boundOperands] at operands

/-! ## The steps -/

theorem steps (walked : Enumerated) (env : Env) : JointSteps (parts env) secondCaseLowered env where
  frames m xs ex _ _ := by
    have passed := walked.passed env
    have reach := execution_reaches ex _ m (fromStart_last m xs)
    exact ⟨passed.members reach, passed.objects reach, fun live => (passed.open_ m reach live).2⟩
  counted m xs ex _ _ _ :=
    (walked.passed env).counted (execution_reaches ex _ m (fromStart_last m xs))
  race m _ _ xs ex _ _ _ _ _ :=
    (walked.passed env).race m (execution_reaches ex _ m (fromStart_last m (_ :: xs)))
  separate _ _ _ _ _ _ _ _ _ := trivial
  incoming _ _ ex _ _ _ _ _ _ _ := fun _ _ _ run stays => frame_stands walked ex run stays
  path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ here := by
    obtain ⟨_, _, _, _, _, _, _, _, inside, path⟩ := here
    exact ⟨inside, path⟩
  answers _ _ _ _ _ _ _ _ _ _ incoming arrived := by
    intro s strand f fn j run point v keys q yes
    apply Query.answer_of_holds
    have at_ : f.point = (fn, j) := Option.some.inj point
    obtain ⟨rfl, rfl⟩ : fn = f.point.1 ∧ j = f.point.2 := by
      rw [at_]
      exact ⟨rfl, rfl⟩
    obtain ⟨stays, u, mem, site, question⟩ := asked_stays yes
    obtain ⟨p, a, prior, st, stands, here, _, state, operands⟩ := incoming s strand f run stays
    obtain ⟨_, t, w, _, record⟩ := arrived s f.point.1 p a prior stands
    obtain rfl : t = st := Option.some.inj (record.lookup.symm.trans (state_at stays here state))
    unfold operandsB at operands
    split at operands
    · cases operands
    · rename_i b body
      have h := List.all_eq_true.1 operands u mem
      rw [site, Bool.not_true, Bool.false_or] at h
      refine holds_of_covered record.measured.stores record.measured.covered (List.all_eq_true.1 h q question)
        (fun o made => ?_) keys
      have derived := secondCase_fromState _ _ q yes
      simpa only [prOfStates, state, body, made] using derived
  outgoing m _ _ _ _ _ _ _ _ _ _ _ _ := fun s strand f run => (walked.passed env).rows m s strand f run

/-- **The joint invariant of the second program**, at every machine an
execution under any environment reaches and on every history that ends there:
no race, the handles in order, each arrival covered at one valuation that types
what is measured there, and each answer true. -/
theorem joined (walked : Enumerated) (ex : Execution secondCaseLowered env (m :: xs)) :
    Joint (parts env) m xs := by
  refine joint (steps walked env) secondCaseRules ex fun x mem => ?_
  rw [(walked.passed env).members (execution_reaches ex _ m (fromStart_last m xs))] at mem
  cases mem

/-- A running row is the outgoing stage at the end of its own execution. -/
theorem runningRows (walked : Enumerated) (env : Env) : RunningRows env := by
  intro m s strand f run
  obtain ⟨xs, ex⟩ := execution_of_reaches run.1
  exact (joined walked ex).outgoing s strand f run

/-- The answers at every frame, from the invariant. -/
theorem answered (walked : Enumerated) (env : Env) :
    FrameAnswersThroughout secondCaseLowered env secondCaseCells secondCasePr { node := some } valuation := by
  intro m s strand f fn j run
  obtain ⟨xs, ex⟩ := execution_of_reaches run.1
  exact (joined walked ex).answers s strand f fn j run

theorem raceFree (walked : Enumerated) (reach : Reaches secondCaseLowered env start m) : ¬ Race m.trace := by
  obtain ⟨xs, ex⟩ := execution_of_reaches reach
  exact (joined walked ex).free

/-- Each running frame before a node that does not return is covered. -/
theorem coveredAt (walked : Enumerated) (ex : Execution secondCaseLowered env (m :: xs))
    (run : RunningFrame secondCaseLowered env m s strand f) (stays : returns f.point = false) :
    ∃ p a st v, secondCasePointOf f.point = some p ∧ arrivalOf m xs s f = some a ∧
      stateAt secondCaseSym secondCaseDerives p = some st ∧ CoversUnder secondCaseStateSetting st a v ∧
        Extend.MeasuresTyped secondCaseStateSetting st v := by
  obtain ⟨p, a, prior, _, stands, point, arrival, _, _⟩ := (joined walked ex).incoming s strand f run stays
  obtain ⟨_, st, v, _, record⟩ := (joined walked ex).arrived s f.point.1 p a prior stands
  exact ⟨p, a, st, v, point, arrival, record.lookup, record.measured.covered, record.measured.typed⟩

/-- The execution that reads nothing of its environment ends normally with
status zero. -/
theorem endsNormally (walked : Enumerated) : ∃ m, Reaches secondCaseLowered inputs start m ∧
    Final secondCaseLowered inputs m ∧ m.ended = some [(.owned (exitStatusValue 0))] ∧ m.endedByHost = false := by
  obtain ⟨m, reach, final⟩ := walk_ends walked (.refl _)
  obtain ⟨w, path⟩ := reaches_iff_path.mp reach
  have h := walk_final walked path final
  simp only [lastMoment, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨m, reach, final, h.2.1, h.2.2⟩

end SecondCaseRuns.LoweredWalk
