import Fixtures.Examples
import Fixtures.HeaderIdentities
import Whitefoot.ArrivalValues
import Whitefoot.OwnProofs.CapturePrefix
import Whitefoot.OwnProofs.CaptureTransport
import Whitefoot.QueryReads
import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.WalkClosure

/-! # Reading captured values at an arrival -/

namespace Kernel.ArrivalValues

open ReadyArrivalsProof

/-- The ordinal of a turn on a given execution can be recovered from
its machine. This makes no uniqueness claim about histories. -/
theorem oneRun {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}
    (run : RunTo c env ms n) (v : Nat → Frame P → Valuation) :
    ∃ val : Machine P → Frame P → Valuation, ∀ i ≤ n, val (ms i) = v i := by
  let outside : Machine P → Frame P → Valuation := fun _ _ _ => 0
  exact ⟨CapturePrefix.valuation ms n v outside, fun _ hi => CapturePrefix.valuation_at run hi v outside⟩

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

open CaptureTransport

namespace Combining

def picked : String → Option (Loc String)
  | "r" => some (.path ⟨.binding "xs", [.range "Array<u64>" 0 1]⟩)
  | "c" => some (.cover ⟨.binding "xs", [.index "Array<u64>" 2]⟩ (0, "c") [] false)
  | "d" => some (.path ⟨.binding "xs", [.range "Array<u64>" 3 4, .index "Range<u64>" 5]⟩)
  | _ => none

def prior (lo hi : Nat) : Valuation
  | .at 0 => lo
  | .at 1 => hi
  | .at 2 => 1
  | .at 4 => 2
  | _ => 0

#guard located 1 (combine 2 picked (prior 1 2)) == [true, true, true]
#guard selected 1 (combine 2 picked (prior 0 1)) == [false, true, true]

def empty (n : Nat) : Bool :=
  let v := combine 2 picked (prior n n)
  v (HeaderIdentity.identity 0) == n && v (HeaderIdentity.identity 1) == n &&
    holderSelected OwnFixture.cells v emptyStore a { name := "r", targets := [.path HeaderIdentity.range] }

#guard [0, 1, 3].map empty == [true, true, false]

/-- Two source occurrences reach the same shape and the same empty value. -/
def arm (right : Bool) : String → Option (Loc String)
  | "r" => some (.path ⟨.binding "xs", [if right then .range "Array<u64>" 2 3 else .range "Array<u64>" 0 1]⟩)
  | _ => none

def offsets : Valuation
  | .at 2 | .at 3 => 1
  | .header .. => 7
  | _ => 0

def matchesArm (right : Bool) (v : Valuation) : Bool :=
  [0, 1].all fun e => v (HeaderIdentity.identity e) == offsets (.at ((if right then 2 else 0) + e))

#guard [false, true].all fun right =>
  let v := combine 2 (arm right) offsets
  holderSelected OwnFixture.cells v emptyStore a { name := "r", targets := [.path HeaderIdentity.range] } &&
    matchesArm right v && !matchesArm (!right) v

def incoming (n : Nat) : Loc String :=
  .path ⟨.binding "xs", [.range "Array<u64>" (.at n) (.at (n + 1))]⟩

example (right : Bool) :
    let v := combine 2 (arm right) offsets
    let n := if right then 2 else 0
    v (HeaderIdentity.identity 0) = offsets (.at n) ∧
      v (HeaderIdentity.identity 1) = offsets (.at (n + 1)) ∧
      holderLocated OwnFixture.cells v emptyStore
        (fun r => if r == xs.root then some "Array<u64>" else none) a
        { name := "r", targets := [.path HeaderIdentity.range] } = true := by
  let n := if right then 2 else 0
  let x : Holder String := { name := "r", targets := [.path HeaderIdentity.range] }
  have hit : arm right x.name = some (incoming n) := by cases right <;> rfl
  have keep : Joins.Retains 2 x x := ⟨fun _ h => h, fun _ h => h⟩
  have result := together (old := offsets) (tc := OwnFixture.cells) (s := emptyStore) (act := a)
    (rt := fun r => if r == xs.root then some "Array<u64>" else none)
    (held := .range xs.run []) (ts := []) (v := combine 2 (arm right) offsets)
    (fun _ _ _ _ => rfl) hit rfl rfl
    (by simp [Joins.Resolved, incoming, Loc.known]) (by cases right <;> rfl)
    (by cases right <;> rfl) (by cases right <;> exact List.mem_cons_self) keep
  obtain ⟨agree, _, _, _, _, _, _, _, _, located⟩ := result
  change Joins.HeaderAgree _ _ _ _ _ [] [.range "Array<u64>" (.at n) (.at (n + 1))] at agree
  rw [Joins.HeaderAgree] at agree
  exact ⟨agree.1 0 (.at n) rfl, agree.1 1 (.at (n + 1)) rfl, located⟩

/- A different step kind at the same depth is outside this renewal. -/
#guard let i := Sym.header 2 "r" (.binding "xs") [.index] 0
       combine 2 (arm true) offsets i == offsets i

/-- A simultaneous swap reads both old names. -/
def index (g : String) : Sym := .header 2 g (.binding "xs") [.index] 0

def swap (g : String) : Option (Loc String) :=
  some (.path ⟨.binding "xs", [.index "Array<u64>" (index (if g == "r" then "c" else "r"))]⟩)

#guard let v := combine 2 swap (fun i => if i == index "r" then 1 else 0)
       v (index "r") == 0 && v (index "c") == 1

end Combining

namespace EmptyRangePrefix

open Combining

def source : Body String :=
  { locals := [("r", "Range<u64>", .ref)]
    syms := [(.at 0, "lo0"), (.at 1, "hi0"), (.at 2, "lo1"), (.at 3, "hi1")] }

def bindRange (act : ActId) (n next : Nat) : Row Probe.Pt :=
  OwnFixture.captureRow source act
    (OwnFixture.at_ "xs" [.range "Array<u64>" (.at n) (.at (n + 1))]) fun keys sel =>
    .write (Place.binding act "r") (sel.capture keys) (.finish (.goto (0, next)))

/-- Both inputs reach the same join and loop head, through distinct formation rows. -/
def code : Script := ⟨[[
  fun act => .finish (.input (Place.binding act "choice") (0, 1)),
  fun act =>
    let branch : Row Probe.Pt := .read (Place.binding act "choice") fun choice =>
      match choice with
      | .owned (.int _ _ 0) => .finish (.goto (0, 2))
      | _ => .finish (.goto (0, 3))
    .write (Place.binding act "xs") (.owned (.fullArray [OwnFixture.u 1, OwnFixture.u 2]))
      (.write (Place.binding act "lo0") (.owned (OwnFixture.u 0))
      (.write (Place.binding act "hi0") (.owned (OwnFixture.u 0))
        (.write (Place.binding act "lo1") (.owned (OwnFixture.u 1))
          (.write (Place.binding act "hi1") (.owned (OwnFixture.u 1)) branch)))),
  fun act => bindRange act 0 4,
  fun act => bindRange act 2 4,
  fun act => OwnFixture.captureRow source act (OwnFixture.via "r") fun keys sel =>
    .write (Place.binding act "alias") (sel.capture keys) (.finish (.goto (0, 5))),
  fun _ => .finish (.goto (0, 6)),
  fun act => bindRange act 2 5
]]⟩

def runSteps (right : Bool) (n : Nat) : Option (Machine Probe.Pt) :=
  let value := OwnFixture.u (if right then 1 else 0)
  let env : Env := { inputs := { inputValue := fun _ _ => .owned value } }
  (List.range n).foldl (fun m _ => m.bind fun now => stepBy code env now [])
    (some (Machine.start code))

def captured (m : Machine Probe.Pt) : Bool :=
  ["r", "alias"].all fun name =>
    match m.store.root? (.binding a name) with
    | some held => held.targets == some [] && held.base == some xs.run
    | none => false

#guard [false, true].all fun right => (runSteps right 4).any captured

def readOperand (m : Machine Probe.Pt) (st : Strand Probe.Pt) (f : Frame Probe.Pt)
    (accesses : List Access) (i occurrence : Nat) : Option Nat := do
  let (_, name) ← source.syms.find? (fun p => p.1 == .at occurrence)
  let access ← accesses[i]?
  guard (access.kind == .read && access.place == Place.binding f.act name)
  let store ← rowStoreBefore code m st f i
  let .owned (.int 64 false n) ← store.get? access.place | none
  guard (0 ≤ n)
  return n.toNat

/-- Read the two operands of the row the execution actually entered. -/
def formation (m : Machine Probe.Pt) : Option (Nat × Nat × Nat) := do
  let st ← m.strand? []
  let f ← st.frames.head?
  let occurrence ← match f.point with
    | (0, 2) => some 0
    | (0, 3) => some 2
    | _ => none
  let .ok _ events _ := execRow st.reach (code.rowOf f.point f.act) m.store []
    | none
  let accesses := RowEvent.accesses events
  let lo ← readOperand m st f accesses 0 occurrence
  let hi ← readOperand m st f accesses 1 (occurrence + 1)
  return (occurrence, lo, hi)

def arrived (right : Bool) : Option Bool := do
  let before ← runSteps right 2
  let (occurrence, lo, hi) ← formation before
  let after ← runSteps right 4
  let st ← after.strand? []
  let frame ← st.frames.head?
  let header := frame.point.2
  let path := incoming occurrence
  let arms : List (List (Holder String)) := [0, 2].map fun n => [{ name := "r", targets := [incoming n] }]
  let joined : AState String := { holders := joinEdges arms }
  let id (endPoint : Nat) := Sym.header header "r" (.binding "xs") [.range] endPoint
  let holder : Holder String := { name := "r", targets := [path.atHeader header "r"] }
  let actual : Valuation := fun s =>
    if s == Sym.at occurrence then lo else if s == Sym.at (occurrence + 1) then hi else 0
  let val := combine header (fun name => if name == "r" then some path else none) actual
  let exchanged := combine header (arm (!right)) Combining.offsets
  return frame.point == (0, 5) && captured after &&
    occurrence == (if right then 2 else 0) &&
    lo == (if right then 1 else 0) && hi == lo &&
    (joined.holders.flatMap (·.targets)).contains path &&
    (resolve joined (OwnFixture.via "r")).contains path &&
    val (id 0) == lo && val (id 1) == hi &&
    holderSelected OwnFixture.cells val after.store a holder &&
    holderSelected OwnFixture.cells exchanged after.store a holder &&
    val (id 1) - val (id 0) == exchanged (id 1) - exchanged (id 0) &&
    exchanged (id 0) != lo && exchanged (id 1) != hi

#guard arrived false == some true
#guard arrived true == some true

end EmptyRangePrefix

namespace WaitingValues

open CapturePrefix

def calls : Script := ⟨[
  [fun _ => .finish (.call (1, 0) [] [] (0, 1)),
   fun _ => .finish (.ret [statusOwned 0])],
  [fun _ => .finish (.goto (1, 1)),
   fun _ => .finish (.goto (1, 2)),
   fun _ => .finish (.ret [])]
]⟩

/-- The caller waits across two actual callee steps. The sampled symbol is
unused by all the rows, so selection alone could miss a changed value. -/
def throughCall : Option (List Nat) := do
  let start := Machine.start calls
  let first ← stepBy calls {} start []
  let second ← stepBy calls {} first []
  let third ← stepBy calls {} second []
  let returned ← stepBy calls {} third []
  let caller ← returned.strand? []
  let frame ← caller.frames.head?
  guard (frame.point == (0, 1) && frame.act == a)
  let entered := nextValues start first (fun _ _ => 0) (fun _ _ => 11)
  let waiting := nextValues first second entered (fun _ _ => 18)
  let stillWaiting := nextValues second third waiting (fun _ _ => 19)
  let resumed := nextValues third returned stillWaiting (fun _ _ => 17)
  return [entered, waiting, stillWaiting, resumed].map fun values => values a (.at 99)

#guard throughCall == some [11, 11, 11, 17]

end WaitingValues

end Kernel.ArrivalValues
