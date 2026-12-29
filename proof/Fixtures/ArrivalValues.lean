import Fixtures.Examples
import Fixtures.HeaderIdentities
import Whitefoot.DescribeProof.SiteBegins
import Whitefoot.DescribeProof.ClauseReads.PassedReferences
import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.WalkClosure
import Whitefoot.SecondCaseOwnership
import Whitefoot.CallProof.KeyAnswers

/-! # Reading captured values at an arrival -/

namespace Kernel.ArrivalValues

open ReadyArrivalsProof DescribeProof

def reading (R : Reader) (src : SourceProgram) : ArrivalReading (R.setting src) SourcePt :=
  ⟨R.history src, (R.symbolic src).joinOf, (R.symbolic src).preds, (R.symbolic src).opens, referentBinding⟩

/-- A running frame uses its actual activation record, even at a node
where no question was asked. -/
theorem aligned {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {y : Strand SourcePt} {f : Frame SourcePt}
    {node : SourcePt → Option (Nat × Nat)} {atNode : Nat → Nat → Option (State (R.setting src))}
    {i j : Nat} (ex : Execution (R.started src start received) env (m :: prior))
    (run : RunningFrame (R.started src start received) env m s y f)
    (point : node f.point = some (i, j))
    (same : atNode i j = R.stateAt src (SPt.of f.point))
    (cov : ∃ st, R.stateAt src (SPt.of f.point) = some st ∧ Covers (R.setting src) st (R.reading src m prior s f)) :
    ∃ st, (reading R src).aligned node atNode m s f prior = some (i, j, st, R.reading src m prior s f) ∧
      Covers (R.setting src) st (R.reading src m prior s f) := by
  have ready := ClauseReads.ready_of_running run
  obtain ⟨r, record⟩ := Option.isSome_iff_exists.mp (Others.ready_recorded ex ready)
  have last := SiteSteps.newest_last ex ready record
  obtain ⟨st, state, cover⟩ := cov
  refine ⟨st, ?_, cover⟩
  unfold Others.recordOf at record
  cases hw : R.recordsOf src (m :: prior) with
  | none => rw [hw] at record; cases record
  | some w =>
    rw [hw] at record
    change w.get (s, f.readAct) = some r at record
    have rd : (reading R src).readAt w s f m = some (R.reading src m prior s f) := by
      simp [ArrivalReading.readAt, Reader.reading, hw, recordKey, record, last, reading, guard]
    change (arrivalRecords (reading R src).joinOf (reading R src).preds (reading R src).opens
      (fromStart (m :: prior)))[prior.length]? = some w at hw
    simp [ArrivalReading.aligned, point, same, state, hw, rd]

theorem running {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {y : Strand SourcePt} {f : Frame SourcePt}
    (run : RunningFrame (R.started src start received) env m s y f)
    (source : R.InSource src f.point)
    (cov : ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of
      (R.InSource src) (m :: prior)) :
    ∃ st, R.stateAt src (SPt.of f.point) = some st ∧ Covers (R.setting src) st (R.reading src m prior s f) := by
  have mem := (readyOf_iff (strandIds_nodup run.1)).mpr (ClauseReads.ready_of_running run)
  exact cov _ (mem_readyArrivals (fromStart_last m prior) mem) source

/-- The ordinal of a turn on a given execution can be recovered from
its machine. This makes no uniqueness claim about histories. -/
theorem oneRun {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}
    (run : RunTo c env ms n) (v : Nat → Frame P → Valuation) :
    ∃ val : Machine P → Frame P → Valuation, ∀ i ≤ n, val (ms i) = v i := by
  classical
  have inc : ∀ i < n, (ms i).taken < (ms (i + 1)).taken := by
    intro i hi
    obtain ⟨s, step⟩ := run.2 i hi
    have earlier : RunTo c env ms i := ⟨run.1, fun j hj => run.2 j (Nat.lt_trans hj hi)⟩
    exact StrandSteps.taken_lt (execution_reaches (PrefixInduction.actual earlier) _ _ (fromStart_last _ _)) step
  have grows : ∀ j ≤ n, ∀ i < j, (ms i).taken < (ms j).taken := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      have lt := inc j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Nat.lt_trans (ih (by omega) i h) lt
      · exact lt
  refine ⟨fun m => v (Classical.epsilon fun j => j ≤ n ∧ ms j = m), ?_⟩
  intro i hi
  have unique : ∀ j, j ≤ n ∧ ms j = ms i → j = i := by
    rintro j ⟨hj, eq⟩
    rcases Nat.lt_trichotomy j i with h | h | h
    · exact False.elim ((Nat.ne_of_lt (grows i hi j h)) (congrArg Machine.taken eq))
    · exact h
    · exact False.elim ((Nat.ne_of_lt (grows j hj i h)) (congrArg Machine.taken eq.symm))
  have ex : ∃ j, j ≤ n ∧ ms j = ms i := ⟨i, hi, rfl⟩
  exact congrArg v (unique _ (Classical.epsilon_spec ex))

/-- The established ownership interface can consume the rows and
transports on just the steps that were taken. -/
theorem onRun {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
    {ms : Nat → Machine P} {n : Nat} (static : R.Static)
    (rows : ∀ i, i < n → R.RealizesAt (ms i))
    (edges : ∀ i, i < n → ∀ src, stepAt R.code R.env (ms i) src = some (ms (i + 1)) →
      R.Carries (ms i) src (ms (i + 1))) :
    RealizesOn (fun m => ∃ i < n, m = ms i)
      (fun u s v => ∃ i < n, u = ms i ∧ v = ms (i + 1) ∧ stepAt R.code R.env u s = some v)
      R.code R.env R.tc R.pr R.prog R.nodeOf R.val := by
  apply static.realizes
  · rintro _ ⟨i, hi, rfl⟩
    exact rows i hi
  · rintro _ src _ ⟨i, hi, rfl, rfl, step⟩
    exact edges i hi src step

open Probe

/-- Two different predecessors even with no overlap. The child's
control step leaves no event. -/
def fork : Script := ⟨[
  [fun _ => .finish (.start (1, 0) [] none (0, 1)),
   fun a => .write (Place.binding a "x") (.owned (u8 2)) (.finish (.goto (0, 2)))],
  [fun _ => .finish (.goto (1, 1))]]⟩

def walk (ss : List StrandId) : Option (Machine Pt) :=
  ss.foldl (fun m s => m.bind fun x => stepBy fork {} x s) (some (Machine.start fork))

def sameEnd : Option Bool := do
  let left ← walk [[], [], [0]]
  let right ← walk [[], [0], []]
  return Machine.compareWith
    (Strand.compareWith (fun _ => Mode.sameB) Pending.sameB (fun x y => x.isNone && y.isNone))
    (fun x y => x.isEmpty && y.isEmpty) left right

#guard sameEnd == some true
#guard (walk [[], []]).map (·.trace.size) != (walk [[], [0]]).map (·.trace.size)

def a : ActId := ([], 0)
def xs := Place.binding a "xs"
def elem (i : Nat) := xs.below [Layout.slots, i]
def store (lo : Nat) : Store :=
  { roots := [(xs.root, .owned (.fullArray [OwnFixture.u 1, OwnFixture.u 2])),
      (.binding a "r", .range xs.run [elem lo]), (.binding a "c", .ref (elem 1)),
      (.binding a "d", .ref (elem 0))] }

def holders : List (Holder String) :=
  [{ name := "r", targets := [.path HeaderIdentity.range] },
   { name := "c", targets := [(.cover ⟨.binding "xs", [.index "Array<u64>" 0]⟩ (0, "c") [] false :
       Loc String).atHeader 2 "c"] },
   { name := "d", targets := [.path ((⟨.binding "xs", [.range "Array<u64>" 0 1, .index "Range<u64>" 2]⟩ :
       RPlace String).atHeader 2 "d")] }]

def values (lo : Nat) : Valuation
  | .header _ "r" _ _ e => lo + e
  | .header _ "c" .. => 1
  | .header _ "d" _ [.range] 1 => 2
  | _ => 0

def selected (lo : Nat) (v : Valuation) :=
  holders.map (holderSelected OwnFixture.cells v (store lo) a)

#guard selected 0 (values 0) == [true, true, true]
#guard selected 1 (values 1) == [true, true, true]
#guard selected 1 (values 0) == [false, true, true]
#guard selected 0 (fun _ => 0) == [false, false, false]

def located (lo : Nat) (v : Valuation) :=
  holders.map (holderLocated OwnFixture.cells v (store lo)
    (fun r => if r == xs.root then some "Array<u64>" else none) a)

#guard located 0 (values 0) == [true, true, true]
#guard located 1 (values 0) == [false, true, true]

/-- Empty ranges at distinct offsets have the same held value. -/
def emptyAt (n : Nat) : Valuation := fun _ => n

def emptyStore : Store :=
  { roots := [(xs.root, .owned (.fullArray [OwnFixture.u 1, OwnFixture.u 2])),
    (.binding a "r", .range xs.run [])] }

#guard [0, 1, 3].map (fun n => holderSelected OwnFixture.cells (emptyAt n) emptyStore a
  { name := "r", targets := [.path HeaderIdentity.range] }) == [true, true, false]

section Controls

variable {σ : StateSetting} {P : Type} [BEq P] [PointReading P]
  (r : ArrivalReading σ P) (m : Machine P) (s : StrandId) (f : Frame P)

example (w : ArrivalState P) (missing : w.get (recordKey s f) = none) :
    r.readAt w s f m = none := by
  simp [ArrivalReading.readAt, missing]

example (w : ArrivalState P) (recAt : ArrivalRecord P)
    (found : w.get (recordKey s f) = some recAt) (wrong : (recAt.last == f.point) = false) :
    r.readAt w s f m = none := by
  simp [ArrivalReading.readAt, found, wrong, guard]

example (node : P → Option (Nat × Nat)) (lookup : Nat → Nat → Option (State σ))
    (prior : List (Machine P)) (i j : Nat) (st : State σ) (arr : ArrivalAt σ)
    (mapped : node f.point = some (i, j)) (wrong : lookup i j ≠ some st) :
    r.aligned node lookup m s f prior ≠ some (i, j, st, arr) := by
  intro eq
  cases hs : lookup i j with
  | none => simp [ArrivalReading.aligned, mapped, hs] at eq
  | some other =>
    cases hw : (arrivalRecords r.joinOf r.preds r.opens (fromStart (m :: prior)))[prior.length]? with
    | none => simp [ArrivalReading.aligned, mapped, hs, hw] at eq
    | some w =>
      cases hr : r.readAt w s f m with
      | none => simp [ArrivalReading.aligned, mapped, hs, hw, hr] at eq
      | some a =>
        simp [ArrivalReading.aligned, mapped, hs, hw, hr] at eq
        exact wrong (hs.trans (congrArg some eq.1))

example {st : State σ} {arr : ArrivalAt σ} {u v : SValuation}
    (cov : CoversUnder σ st arr u) (changed : v.took ≠ u.took) : ¬ CoversUnder σ st arr v :=
  fun other => changed (other.1.trans cov.1.symm)

example {st : State σ} {arr : ArrivalAt σ} {u : SValuation} (cov : CoversUnder σ st arr u) :
    ModelsUnder σ st (arr.frameOf st) u :=
  ArrivalAt.models_of_covers ⟨u, cov⟩

example {T : Type} (derive : State σ → Obligation → Bool) (heads : Nat → Nat → Option String)
    (b : Body T) (st : State σ) (q : Query T) (o : Obligation)
    (translated : q.toObligation b 0 st = some o) (failed : derive st o = false) :
    prOfStates derive heads [b] (fun _ _ => some st) 0 0 q ≠ true := by
  intro yes
  exact Bool.false_ne_true (failed.symm.trans yes)

example {C T : Type} [Code C P] [DecidableEq T] (c : C) (env : Env) (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (node : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (prior : List (Machine P))
    (ex : Execution c env (m :: prior)) (ordered : NoneTaken m) :
    StateAnswersAt c env tc pr node val m := by
  exact provesHoldsOfCover C P T σ r c env tc

end Controls

open HeaderIdentity in
#guard (Query.le 5 5 : Query String).toObligation body 3 (head true) |>.isSome

open HeaderIdentity in
#guard !answer (head true) (.ne (identity 0) (identity 1))

open HeaderIdentity in
#guard !prOfStates ObligationProblem.derives heads [] (fun _ _ => some (head true)) 0 3
  (.le Element.subscript Element.subscript : Query String)

open HeaderIdentity in
#guard !prOfStates ObligationProblem.derives heads [body] (fun _ _ => none) 0 3
  (.le Element.subscript Element.subscript)

end Kernel.ArrivalValues
