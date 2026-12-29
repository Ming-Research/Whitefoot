import Fixtures.Examples
import Fixtures.HeaderIdentities
import Whitefoot.ArrivalValues
import Whitefoot.QueryReads
import Whitefoot.SafetyProof.SelectedLanding
import Whitefoot.WalkClosure

/-! # Reading captured values at an arrival -/

namespace Kernel.ArrivalValues

open ReadyArrivalsProof

/-- A row is due only at a turn that actually supplied a step. -/
example {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
    {ms : Nat → Machine P} {n : Nat} (run : RunTo R.code R.env ms n)
    (sources : Nat → StepSource)
    (taken : ∀ i, i < n → stepAt R.code R.env (ms i) (sources i) = some (ms (i + 1)))
    (checks : R.Static) (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (rows : ∀ i, i < n → R.RealizesAt (ms i))
    (edges : ∀ i, i < n → R.Carries (ms i) (sources i) (ms (i + 1))) :
    R.ArrivedOn ms sources n :=
  ⟨⟨run.1, taken⟩, checks, constants, rows, edges⟩

section

variable {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
  {ms : Nat → Machine P} {sources : Nat → StepSource} {n : Nat}

/-- Normal termination must identify the actual last row, including its source. -/
example (count : R.CountOn ms sources n)
    (done : (ms n).ended.isSome = true) (y : Strand P) (hy : y ∈ (ms n).strands) (root : y.id = []) :
    ∃ f, y.frames = [f] ∧ ∃ j s st evs r, n = j + 1 ∧ sources j = .strand s ∧
      R.RealizesAt (ms j) ∧ R.SourceFacts (ms j) ∧ RunningFrame R.code R.env (ms j) s st f ∧
      R.result (ms j) st f = .ok (ms n).store evs (.ret r) := by
  obtain ⟨f, frames, u, s, st, evs, r, ⟨j, eq, rfl, src, row, facts⟩, run, result⟩ :=
    (count.final done y hy root).2.2.2.2
  exact ⟨f, frames, j, s, st, evs, r, eq, src, row, facts, run, result⟩

/-- The queue must respond to release evidence at the selected turns. -/
example (count : R.CountOn ms sources n)
    (y : Strand P) (hy : y ∈ (ms n).strands) : StrandCount.Ready (R.EdgedOn ms n) y.id (ms n).store y.pending :=
  (count.queue y hy).ready

end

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

end Kernel.ArrivalValues

#print axioms Kernel.Realized.CountOn.whole
#print axioms Kernel.Realized.AgreedOn.run
#print axioms Kernel.Realized.ArrivedOn.releaseQueue
#print axioms Kernel.Realized.ArrivalOn.terminate
#print axioms Kernel.Realized.ArrivedOn.shape

namespace Kernel.ArrivalValues

/-- The two owned values read by the description of a delivery. -/
example {C P T : Type} [Code C P] [DecidableEq T] {Q : Realized C P T}
    {ms : Nat → Machine P} {ss : Nat → StepSource} {n i : Nat}
    (land : Q.LandedOn ms ss n) (lt : i < n) (live : (ms i).ended = none)
    {st : Strand P} (mem : st ∈ (ms i).strands) (mode : st.mode = .run)
    {o : ObjId} {d : Place} {tail : List Pending} (due : st.pending = .endOfLife o (some d) :: tail)
    {ob : Obj} (look : (ms i).obj? o = some ob) {state : Held}
    (get : (ms i).store.get? ⟨ob.kind.root o, []⟩ = some state) :
    ∃ v w, (ms i).store.root? d.root = some (.owned v) ∧ state = .owned w := by
  have history := (land.arrivals i (Nat.le_of_lt lt)).agreed.run
  exact (land.arrived.cut (Nat.le_of_lt lt)).deliveryValues history.agree (land.facts i lt)
    live mem mode due look get

#print axioms Kernel.Realized.ArrivedOn.deliveryValues

/-- Only the earlier rows of this execution supply the host values. -/
example {C P T : Type} [Code C P] [DecidableEq T] {Q : Realized C P T}
    {ms : Nat → Machine P} {ss : Nat → StepSource} {n : Nat}
    (h : Q.ArrivedOn ms ss n) {x : Strand P} (mem : x ∈ (ms n).strands)
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : x.mode = .host k dest writes next produced) :
    Q.env.inputs.hostValues x.origin k writes = true ∧
      (produced = none ∨ produced = some (Q.env.inputs.hostOutcome x.origin k)) :=
  h.hostValues mem mode

#print axioms Kernel.Realized.ArrivedOn.hostValues

/-- Another strand's queued work preserves readable roots and adds no
event that binds a reference in the observing strand. -/
example {C P T : Type} [Code C P] [DecidableEq T] {Q : Realized C P T}
    {ms : Nat → Machine P} {ss : Nat → StepSource} {n : Nat}
    (path : Q.ArrivedOn ms ss (n + 1)) (h : Q.ArrivalOn ms ss n)
    {s t : StrandId} {st other : Strand P} (source : ss n = .strand s)
    (found : (ms n).strand? s = some st) (due : st.pending ≠ [])
    (ne : t ≠ s) (lookup : (ms n).strand? t = some other) :
    StrandLocal.SameOn (StrandLocal.Readable t other.holding) (ms n).store (ms (n + 1)).store ∧
    ∃ new : List Event, (ms (n + 1)).trace = (ms n).trace ++ new.toArray ∧
      ∀ e ∈ new, StrandLocal.EvApart (StrandLocal.Readable t other.holding) e :=
  path.pendingEffects h source found due ne lookup

#print axioms Kernel.Realized.ArrivedOn.pendingEffects

/-- A waiting call reaches only roots accessible to the caller, even
when the only rows supplied are the earlier turns of the chosen run. -/
example {C P T : Type} [Code C P] [DecidableEq T] {Q : Realized C P T}
    {ms : Nat → Machine P} {ss : Nat → StepSource} {n : Nat}
    (path : Q.ArrivedOn ms ss n) {st : Strand P} (mem : st ∈ (ms n).strands)
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : st.mode = .host k dest writes next produced) :
    ∃ f rest, st.frames = f :: rest ∧ ∀ q ∈ dest :: writes, ExitFacts.accessible f.act q.root :=
  path.waitingPlaces mem mode

#print axioms Kernel.Realized.ArrivedOn.waitingPlaces

/-- The host writes for another strand. Only the prefix up to the
waiting machine is supplied, with no row at that machine. -/
example {C P T : Type} [Code C P] [DecidableEq T] {Q : Realized C P T}
    {ms : Nat → Machine P} {ss : Nat → StepSource} {n : Nat}
    (path : Q.ArrivedOn ms ss n) {s t : StrandId} {other : Strand P} {u : Machine P}
    (step : stepAt Q.code Q.env (ms n) (.host s) = some u)
    (ne : t ≠ s) (lookup : (ms n).strand? t = some other) :
    StrandLocal.SameOn (StrandLocal.Readable t other.holding) (ms n).store u.store ∧
    ∃ new : List Event, u.trace = (ms n).trace ++ new.toArray ∧
      ∀ e ∈ new, StrandLocal.EvApart (StrandLocal.Readable t other.holding) e := by
  have quiet := path.productionQuiet step ne lookup
  obtain ⟨new, eq, apart⟩ := quiet.events
  exact ⟨OtherStrands.same_of_quiet path.path.reaches step quiet, new, eq, fun e he => (apart e he).1⟩

#print axioms Kernel.Realized.ArrivedOn.productionQuiet

/-- Resuming a waiting call also protects the observing strand. -/
example {C P T : Type} [Code C P] [DecidableEq T] {Q : Realized C P T}
    {ms : Nat → Machine P} {ss : Nat → StepSource} {n : Nat}
    (path : Q.ArrivedOn ms ss n) {s t : StrandId} {st other : Strand P} {u : Machine P}
    (step : stepBy Q.code Q.env (ms n) s = some u)
    (found : (ms n).strand? s = some st) (pending : st.pending = [])
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : st.mode = .host k dest writes next produced)
    (ne : t ≠ s) (lookup : (ms n).strand? t = some other) :
    OtherStrands.Quiet (StrandLocal.Readable t other.holding) (ms n) u :=
  path.resumeQuiet step found pending mode ne lookup

#print axioms Kernel.Realized.ArrivedOn.resumeQuiet

end Kernel.ArrivalValues
