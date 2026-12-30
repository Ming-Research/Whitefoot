import Whitefoot.ConcurrencyProof.PlainPoints
import Fixtures.Examples
import Fixtures.HeaderIdentities
import Whitefoot.ArrivalValues
import Fixtures.LaunchedRuns
import Whitefoot.SafetyProof.SelectedLanding
import Whitefoot.QueryReads
import Whitefoot.WalkClosure

/-! # Reading captured values at an arrival -/

namespace Kernel.ArrivalValues

open ReadyArrivalsProof

/-- The established ownership interface can consume the rows and
transports on just the steps that were taken. -/
theorem onRun {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
    {ms : Nat → Machine P} {n : Nat} (static : R.run.Static)
    (rows : ∀ i, i < n → R.run.RealizesAt (ms i))
    (edges : ∀ i, i < n → ∀ src, stepAt R.code R.env (ms i) src = some (ms (i + 1)) →
      R.run.Carries (ms i) src (ms (i + 1))) :
    R.run.RealizesOn (fun m => ∃ i < n, m = ms i)
      (fun u s v => ∃ i < n, u = ms i ∧ v = ms (i + 1) ∧ stepAt R.code R.env u s = some v) := by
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

private def order (parentFirst : Bool) : Nat → StrandId
  | 0 => []
  | 1 => if parentFirst then [] else [0]
  | _ => if parentFirst then [0] else []

private def turn (first : Bool) (i : Nat) : Machine Pt :=
  (walk ((List.range i).map (order first))).getD (Machine.start fork)

private theorem scheduled (first : Bool) :
    SelectedPrefix fork {} (turn first) (fun i => .strand (order first i)) 3 := by
  refine ⟨rfl, fun i lt => ?_⟩
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases' with rfl | rfl | rfl <;> cases first <;> rfl

/-- Use the earlier trace size as a test value, without claiming that
the script captures it. Giving both final turns the same new value
must not change what a cut of either history reads. -/
theorem retained (first : Bool) :
    ∃ v : Machine Pt → Frame Pt → Valuation,
      v (Machine.start fork) = (fun _ _ => (turn first 0).trace.size) ∧
      (∀ f x, v (turn first 2) f x = (turn first 2).trace.size) ∧
      (∀ f x, v (turn first 3) f x = 0) ∧
      (∀ f x, v (turn first 2) f x ≠ (turn (!first) 2).trace.size) := by
  have path := scheduled first
  have earlier := path.cut (k := 2) (by decide)
  have initial := earlier.cut (k := 0) (by decide)
  obtain ⟨old, saved⟩ := oneRun earlier.run (fun i _ _ => (turn first i).trace.size)
  obtain ⟨v, same, last⟩ := extendValues (earlier.extend (path.taken 2 (by decide))) old (fun _ _ => 0)
  have kept := (same 2 (by decide)).trans (saved 2 (by decide))
  have start := (same 0 (by decide)).trans (saved 0 (by decide))
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · rw [← initial.start]; exact start
  · rw [kept]; exact fun _ _ => rfl
  · rw [last]; exact fun _ _ => rfl
  · rw [kept]
    intro f x
    change (turn first 2).trace.size ≠ (turn (!first) 2).trace.size
    cases first <;> decide +kernel


def a : ActId := ([], 0)
def xs := Place.binding a "xs"
def elem (i : Nat) := xs.below [Layout.slots, i]
def store (lo : Nat) : Store :=
  { roots := [(xs.root, .owned (.fullArray [OwnFixture.u 1, OwnFixture.u 2])),
      (.binding a "r", .range (xs.run.advance lo) [elem lo]), (.binding a "c", .ref (elem 1)),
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

/-- Empty ranges retain their offset even when their lists of slots agree. -/
def emptyAt (n : Nat) : Valuation := fun _ => n

def emptyStore (lo : Nat) : Store :=
  { roots := [(xs.root, .owned (.fullArray [OwnFixture.u 1, OwnFixture.u 2])),
    (.binding a "r", .range (xs.run.advance lo) [])] }

#guard [0, 1, 3].map (fun n => holderSelected OwnFixture.cells (emptyAt n) (emptyStore n) a
  { name := "r", targets := [.path HeaderIdentity.range] }) == [true, true, false]

#guard !holderSelected OwnFixture.cells (emptyAt 1) (emptyStore 0) a
  { name := "r", targets := [.path HeaderIdentity.range] }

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
  exact fun eq => wrong (alignedState mapped eq)

example {st : State σ} {arr : ArrivalAt σ} {u v : SValuation}
    (cov : CoversUnder σ st arr u) (changed : v.took ≠ u.took) : ¬ CoversUnder σ st arr v :=
  fun other => changed (other.1.trans cov.1.symm)

example {st : State σ} {arr : ArrivalAt σ} {u : SValuation} (cov : CoversUnder σ st arr u) :
    ModelsUnder σ st (arr.frameOf st) u :=
  ArrivalAt.modelsUnder_of_coversUnder cov

example {T : Type} (derive : State σ → Obligation → Bool) (heads : Nat → Nat → Option String)
    (b : Body T) (st : State σ) (q : Query T) (o : Obligation)
    (translated : q.toObligation b 0 st = some o) (failed : derive st o = false) :
    prOfStates derive heads [b] (fun _ _ => some st) 0 0 q ≠ true := by
  intro yes
  obtain ⟨body, hb, branch⟩ := prOfStates_yes (st := st) (by rfl) yes
  simp at hb
  subst body
  simp [translated, failed] at branch

/-- The type of CallArrival.answers on this turn, with no condition on
the other ways to reach the machine. -/
example {C T : Type} [Code C P] [DecidableEq T] {c : C} {env : Env} (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (node : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) {ms : Nat → Machine P} {n : Nat}
    (run : RunTo c env ms n) (ordered : NoneTaken (ms n))
    (prog : OwnProgram T) (derive : State σ → Obligation → Bool) (heads : Nat → Nat → Option String)
    (lookup : Nat → Nat → Option (State σ))
    (origin : ∀ i j (q : Query T), q.isApart = false → pr i j q = true →
      prOfStates derive heads prog lookup i j q = true)
    (frames : Execution c env (ms n :: PrefixInduction.prior ms n) → NoneTaken (ms n) →
      ∀ sid y g i j, RunningFrame c env (ms n) sid y g → node g.point = some (i, j) →
      ∃ st a u, r.aligned node lookup (ms n) sid g (PrefixInduction.prior ms n) = some (i, j, st, a) ∧
        CoversUnder σ st a u ∧ AnswerLaws tc prog derive heads pr (ms n) g i j st a u (val (ms n) g)) :
    StateAnswersAt c env tc pr node val (ms n) :=
  answersAt r _ origin (frames (PrefixInduction.actual run) ordered)

end Controls

open HeaderIdentity in
#guard (Query.le 5 5 : Query String).toObligation body 3 (head true) |>.isSome

open HeaderIdentity in
#guard !answer (head true) (.ne (identity 0) (identity 1))

open HeaderIdentity in
#guard !prOfStates ObligationProblem.derives HeaderIdentity.heads [] (fun _ _ => some (head true)) 0 3
  (.le Element.subscript Element.subscript : Query String)

open HeaderIdentity in
#guard !prOfStates ObligationProblem.derives HeaderIdentity.heads [body] (fun _ _ => (none : Option StateCounter.Cx)) 0 3
  (.le Element.subscript Element.subscript)

def changeKeys (v : Valuation) : Valuation := fun i => if i.keyed then v i + 1 else v i

example (v : Valuation) : KeyVals v (changeKeys v) := by
  intro i plain
  simp [changeKeys, plain]

#guard changeKeys (values 0) (HeaderIdentity.Element.subscript (g := "$keys")) == 1

open HeaderIdentity in
#guard answer (head true) (.le 5 5)

namespace Endpoint

open HeaderIdentity StateCounter

/-- The upper endpoint of the re-slice is read at the first event.
The same derived comparison needs that binding even when both sides agree. -/
def goal : Stated := .rel (.cmp .le (.name "hi") (.name "hi"))

#guard match (Query.le 5 5 : Query String).toObligation body 3 (head true) with
  | some (.entails [] (.rel (.cmp .le (.name "hi") (.name "hi")))) => true
  | _ => false

def atPoint (present : Bool) :=
  (arriveCx (if present then [("hi", .owned (.int 64 false 1))] else [])).frameOf (head true)

#guard frameReads cx (atPoint true) ((head true).readsFor [goal])
#guard !frameReads cx (atPoint false) (Obligation.entails [] goal).rootReads

example : frameReads cx (atPoint true) (Obligation.entails [] goal).rootReads = true :=
  goalReads (head true) goal (by decide +kernel)

end Endpoint

open HeaderIdentity in
#guard (Query.le Element.subscript Element.subscript : Query String).toObligation body 3 Element.head |>.isNone

open HeaderIdentity in
#guard answer Element.head (.le Element.subscript Element.subscript) &&
  (Query.le Element.subscript Element.subscript : Query String).holds OwnFixture.cells
    (changeKeys (values 0)) (store 0) a

/-- Even in-order execution can launch a group. -/
example : (∀ m, Reaches ParallelCaseRealizes.code {} (Machine.start ParallelCaseRealizes.code) m →
    NoneTaken m) ∧ ¬ LaunchesNone ParallelCaseRealizes.code {} :=
  ⟨LaunchedRuns.case_inOrder.1, LaunchedRuns.case_launches⟩

/-- Every predecessor edge in the ownership run must be the indexed edge. -/
example {C P T : Type} [Code C P] {R : Realized C P T} {ms : Nat → Machine P}
    {ss : Nat → StepSource} {n : Nat} (path : SelectedPrefix R.code R.env ms ss n)
    {u v : Machine P} {src : StepSource} (edge : (R.selected ms ss n).Crossed (ms n) u src v) :
    SelectedPrefix.Edge ms ss n u src v :=
  Realized.Selected.crossed path (Nat.le_refl _) edge

example (first : Bool) :
    ¬ SelectedPrefix.Edge (turn first) (fun i => .strand (order first i)) 3
      (turn first 2) (.strand (order (!first) 2)) (turn first 3) := by
  rintro ⟨j, lt, eq, src, _⟩
  have same := ArrivalValues.index_eq (scheduled first).run (i := 2) (by decide) (Nat.le_of_lt lt) eq.symm
  subst j
  cases first <;> cases src

/-- The provider supplies rows and captures on this schedule only. -/
example {C P T : Type} [Code C P] [PointReading P] [DecidableEq T] {Q : Realized C P T}
    {ms : Nat → Machine P} {ss : Nat → StepSource} {n : Nat}
    (path : SelectedPrefix Q.code Q.env ms ss n) (free : Q.MemberFree)
    (checks : Q.run.Static)
    (constants : constantsHeld Q.tc Q.prog (Machine.start Q.code).store = true)
    (turns : ∀ i < n, Q.TurnInputs (ms i))
    (kept : ∀ i < n, CapturesKeptOn Q.code Q.env Q.tc Q.pr Q.prog Q.nodeOf Q.val (ms i) (ms (i+1)) (ss i))
    (entries : ∀ i < n, Q.run.EntryNodes (ms (i+1))) :
    ∀ i ≤ n, (Q.selected ms ss i).Arrival (ms i) := by
  have inputs : Q.InputsOn ms ss n := ⟨path, free, checks, constants, turns, kept, entries⟩
  exact fun i le => (inputs.cut le).arrival (Nat.le_refl i)

#print axioms Kernel.PlainPoints.overlap_unrealized
#print axioms Kernel.Realized.Selected.crossed_iff
#print axioms Kernel.Realized.InputsOn.frame

end Kernel.ArrivalValues

namespace Kernel.ArrivalValues
open PrefixInduction ReadyArrivalsProof DescribeProof

theorem reader {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
    {n : Nat} (static : StaticPremises w permits src env start received)
    (inputs : (w.realized src env start received).InputsOn ms ss n)
    (ranges : ∀ i, i ≤ n → ∀ p h, (ms i).store.get? p = some h → h.counted) :
    (∀ s act made earlier g strand store events c,
      CallRow R src (prior ms n) s act made earlier g strand store events c → R.InSource src g.point) ∧
    (∀ u ∈ ms n :: prior ms n, ∀ p x, u.store.get? p = some x → x.counted) ∧
    (∀ m xs, (m :: xs) <:+ ms n :: prior ms n → HandlesCountedIn m) := by
  have land : LandsOn w permits src env start received ms ss n := ⟨static, inputs, ranges⟩
  exact ⟨land.source, land.stored, fun _ _ sub => land.handles sub⟩

#print axioms Kernel.Realized.InputsOn.normalReturn
#print axioms Kernel.Realized.InputsOn.delivery
#print axioms Kernel.Realized.InputsOn.releases
#print axioms Kernel.Realized.InputsOn.dropClean
#print axioms Kernel.terminalHandles
#print axioms Kernel.SeqRun.releaseStopsExcluded
#print axioms Kernel.ArrivalValues.reader
#print axioms Kernel.Witness.jointOn
#print axioms Kernel.Witness.extendJoint
#print axioms Kernel.Realized.InputsOn.otherEffects
#print axioms Kernel.Realized.InputsOn.extendValues

end Kernel.ArrivalValues
