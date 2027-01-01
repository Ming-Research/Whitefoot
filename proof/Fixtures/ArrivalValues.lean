import Whitefoot.ArrivalDemands
import Whitefoot.OwnProofs.RowPart
import Whitefoot.ConcurrencyProof.PlainPoints
import Fixtures.Examples
import Fixtures.HeaderIdentities
import Whitefoot.ArrivalValues
import Fixtures.LaunchedRuns
import Whitefoot.SafetyProof.SelectedLanding
import Whitefoot.QueryReads
import Whitefoot.OwnProofs.CapturePrefix
import Whitefoot.OwnProofs.CaptureTransport
import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.StateProof.Header.CapturePositions
import Whitefoot.WalkClosure
import Whitefoot.MachineKeyProof

/-! # Reading captured values at an arrival -/

namespace Kernel.ArrivalValues

open ReadyArrivalsProof

/-- The ordinal of a turn on a given execution can be recovered from
its machine. This makes no uniqueness claim about histories. -/
theorem capturePrefixRun {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}
    (run : RunTo c env ms n) (v : Nat → Frame P → Valuation) :
    ∃ val : Machine P → Frame P → Valuation, ∀ i ≤ n, val (ms i) = v i := by
  let outside : Machine P → Frame P → Valuation := fun _ _ _ => 0
  exact ⟨CapturePrefix.valuation ms n v outside, fun _ hi => CapturePrefix.valuation_at run hi v outside⟩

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

def order (parentFirst : Bool) : Nat → StrandId
  | 0 => []
  | 1 => if parentFirst then [] else [0]
  | _ => if parentFirst then [0] else []

def turn (first : Bool) (i : Nat) : Machine Pt :=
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
  obtain ⟨old, saved⟩ := capturePrefixRun earlier.run (fun i _ _ => (turn first i).trace.size)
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


/-! A demand is a number required at a machine, frame and symbol by
some history. Close demands under both directions of every required
equality first. In particular a caller that stays suspended has an
equality for every symbol. -/
namespace Histories

private def plain (m : Machine Pt) : Bool :=
  m.walks.isEmpty && m.strands.all fun x =>
    x.mode.sameB .run && x.pending.isEmpty && x.resultRelease.isNone

private theorem fixed (m : Machine Pt) (h : plain m = true) :
    m.fixUp (fun _ _ => {}) (fun _ => []) = m := by
  simp only [plain, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    Option.isNone_iff_eq_none] at h
  apply MachineKey.Fixed.equal
  constructor
  · simp [h.1]
  · intro x hx
    rw [Mode.eq_of_sameB (h.2 x hx).1.1]
    trivial
  · intro x hx
    simp [MachineKey.Queue, (h.2 x hx).1.2]
  · intro x hx
    simp [MachineKey.ResultWalk, (h.2 x hx).2]

theorem endpoint : turn true 3 = turn false 3 := by
  have key : (turn true 3).sameKeyB (turn false 3) = true := by decide +kernel
  exact (fixed _ (show plain (turn true 3) = true by decide +kernel)).symm.trans
    ((fixUp_of_sameKeyB _ _ key).trans (fixed _ (show plain (turn false 3) = true by decide +kernel)))

/-- The two schedules have the very same endpoint. The earlier trace
sizes are deliberately artificial requirements, not captured operands. -/
theorem conflicting (f : Frame Pt) (i : Sym) :
    ¬ ∃ v : Machine Pt → Frame Pt → Valuation,
      ∀ first, v (turn first 3) f i = (turn first 2).trace.size := by
  rintro ⟨v, h⟩
  have left := h true
  rw [endpoint] at left
  exact (show (turn true 2).trace.size ≠ (turn false 2).trace.size by decide +kernel)
    (left.symm.trans (h false))

/-- Force just one source value. The other source must acquire it
through the common successor, even when it has no direct demand.
This tests propagation on the two schedules, not a capture by fork. -/
private def testLinks : Links Pt := fun m f u g _ =>
  f = g ∧ ∃ first, m = turn first 2 ∧ u = turn first 3

theorem shared (f : Frame Pt) (i : Sym) :
    ∃ v : Machine Pt → Frame Pt → Valuation,
      (∀ first, v (turn first 2) f i = 7 ∧ v (turn first 3) f i = 7) ∧
      (∀ m g j, j ≠ i → v m g j = 0) := by
  let need : Demand Pt := fun m g j n => m = turn true 2 ∧ g = f ∧ j = i ∧ n = 7
  have all : ∀ m g j n, Closed testLinks need m g j n → j = i ∧ n = 7 := by
    intro m g j n h
    induction h with
    | direct h => exact h.2.2
    | forward _ _ ih => exact ih
    | backward _ _ ih => exact ih
  have compatible : Compatible testLinks need := fun m g j n k h h' =>
    (all m g j n h).2.trans (all m g j k h').2.symm
  obtain ⟨v, hit, same, empty⟩ := solve compatible
  have source := hit (turn true 2) f i 7 (.direct ⟨rfl, rfl, rfl, rfl⟩)
  have step (first : Bool) := same (turn first 2) f (turn first 3) f i ⟨rfl, first, rfl, rfl⟩
  have last : ∀ first, v (turn first 3) f i = 7 := by
    have left := (step true).trans source
    intro first
    cases first
    · rwa [← endpoint]
    · exact left
  exact ⟨v, fun first => ⟨(step first).symm.trans (last first), last first⟩,
    fun m g j diff => empty m g j fun n h => diff (all m g j n h).1⟩

/-- Each requirement starts at its own predecessor. They cannot both
propagate to the common endpoint. As in conflicting, the numbers are
test inputs only. -/
theorem conflictAfterTransport (f : Frame Pt) (i : Sym) :
    ¬ Compatible testLinks (fun m g j n => g = f ∧ j = i ∧
      ∃ first, m = turn first 2 ∧ n = (turn first 2).trace.size) := by
  intro compatible
  obtain ⟨v, hits, _, _⟩ := solve compatible
  apply conflicting f i
  refine ⟨v, fun first => hits _ _ _ _ ?_⟩
  exact .forward (m := turn first 2) (f := f) ⟨rfl, first, rfl, rfl⟩
    (.direct ⟨rfl, rfl, first, rfl, rfl⟩)

#print axioms conflictAfterTransport
#print axioms shared
#print axioms assignment
#print axioms conflicting

end Histories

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

namespace SlotEdits

open Histories

private def slot := Place.binding a "r"
private def initial (h : Held) : Store := { acts := [a], roots := [(slot.root, h)] }
private def emptyRange (i : Nat) : Held := .range (xs.run.advance i) []
private def changeSlot (claim : Bool) (h : Held) : Row Unit :=
  if claim then .claim slot (fun _ => some h) (fun _ => .finish (.goto ()))
  else .write slot h (.finish (.goto ()))

private theorem claimStep (old new : Held) :
    execRow {} (changeSlot true new) (initial old) [] =
      .ok ((initial old).setRoot slot.root (some new))
        [.access { kind := .write, place := slot, claim := true } (some new)] (.goto ()) := by
  have read : (initial old).get? slot = some old := by
    change (({ acts := [a] } : Store).setRoot slot.root (some old)).root? slot.root = _
    exact Store.root?_setRoot_self _ _ _
  let access : Access := { kind := .write, place := slot, claim := true }
  have move : RowAdvance {} (changeSlot true new) (initial old) access [.access access (some new)]
      (.finish (.goto ())) ((initial old).setRoot slot.root (some new)) :=
    .claim (p := slot) (u := fun _ => some new) (k := fun _ => .finish (.goto ()))
      (old := old) rfl rfl read rfl rfl
  exact move.runs []

private def edits (claim : Bool) (old new : Held) : Prop :=
  match execRow {} (changeSlot claim new) (initial old) [] with
  | .ok _ es _ => RangeEdits (initial old) slot.root es
  | _ => False

/-- Include successful execution in the negative controls. -/
private def changed (claim : Bool) (old new : Held) : Bool :=
  match execRow {} (changeSlot claim new) (initial old) [] with
  | .ok st _ _ => st.root? slot.root == some new
  | _ => false

#guard [false, true].all fun claim =>
  changed claim (.owned (u8 1)) (.owned (u8 2)) &&
  changed claim (.owned (u8 1)) (emptyRange 0) &&
  changed claim (emptyRange 0) (emptyRange 1) &&
  changed claim (emptyRange 1) (.owned (u8 1))

example (claim : Bool) : edits claim (.owned (u8 1)) (.owned (u8 2)) := by
  have plain (flag : Bool) (v : Option Held) (safe : (v.bind Held.targets).isNone = true) :
      RangeEdits (initial (.owned (u8 1))) slot.root
        [.access { kind := .write, place := slot, claim := flag } v] := by
    right
    refine ⟨rfl, ?_, ?_⟩
    · intro ts support mem
      cases List.mem_singleton.mp mem
    · intro acc value mem _
      cases List.mem_singleton.mp mem
      exact safe
  cases claim
  · exact plain false none rfl
  · unfold edits
    rw [claimStep]
    exact plain true (some (.owned (u8 2))) rfl

private theorem refused (claim : Bool) (old new : Held)
    (diff : rangeInfo (some new) ≠ rangeInfo (some old)) : ¬ edits claim old new := by
  unfold edits
  cases ok : execRow {} (changeSlot claim new) (initial old) [] with
  | ok st es ctl =>
    intro safe
    have same := RangeEdits.info safe ok
    have got : st.root? slot.root = some new := by
      cases claim with
      | false =>
        cases ok
        exact Store.root?_setRoot_self _ _ _
      | true =>
        rw [claimStep] at ok
        cases ok
        exact Store.root?_setRoot_self _ _ _
    rw [got] at same
    exact diff same
  | stuck => exact id

example (claim : Bool) : ¬ edits claim (.owned (u8 1)) (emptyRange 0) :=
  refused claim _ _ (by decide)

example (claim : Bool) : ¬ edits claim (emptyRange 0) (emptyRange 1) :=
  refused claim _ _ (by decide)

example (claim : Bool) : ¬ edits claim (emptyRange 1) (.owned (u8 1)) :=
  refused claim _ _ (by decide)

end SlotEdits

/-- Even an empty capture determines both inputs for a direct slice. -/
theorem empty_agree (n : Nat) (v w : Valuation)
    (left : holderSelected OwnFixture.cells v (emptyStore n) a
      { name := "r", targets := [.path HeaderIdentity.range] } = true)
    (right : holderSelected OwnFixture.cells w (emptyStore n) a
      { name := "r", targets := [.path HeaderIdentity.range] } = true) :
    v (HeaderIdentity.identity 0) = w (HeaderIdentity.identity 0) ∧
    v (HeaderIdentity.identity 1) = w (HeaderIdentity.identity 1) := by
  have read (z : Valuation) (h : holderSelected OwnFixture.cells z (emptyStore n) a
      { name := "r", targets := [.path HeaderIdentity.range] } = true) :
      locHolds OwnFixture.cells z (emptyStore n) a (.path HeaderIdentity.range)
        [] (some (xs.run.advance n)) = true := by
    change [Loc.path HeaderIdentity.range].any (fun l =>
      locHolds OwnFixture.cells z (emptyStore n) a l [] (some (xs.run.advance n))) = true at h
    simpa using h
  let p : RPlace String := ⟨.binding "xs", []⟩
  exact Histories.rangeAgreement (tc := OwnFixture.cells) (st := emptyStore n) (act := a)
    (p := p) (p' := p) (t := "Array<u64>") (left := .one xs) (right := .one xs)
    (n := 0) (ts := []) (base := some (xs.run.advance n)) rfl rfl rfl rfl (read v left) (read w right)

#print axioms empty_agree

/-- The generated header identity used in the empty-range check is
within the scope of the simultaneous renewal theorem. -/
example : Histories.DirectTargets (holders.headD { name := "missing", targets := [] }) := by
  intro l mem
  change l ∈ [Loc.path HeaderIdentity.range] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact .inr ⟨2, "xs", "Array<u64>", .at 0, .at 1, rfl⟩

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
  answersAt r _ origin (fun s y g i j runFrame point _ =>
    frames (PrefixInduction.actual run) ordered s y g i j runFrame point)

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

/-- The state may stop before the range. The delivered path still
records both endpoints and the index of the element below it. -/
example (v : Valuation) :
    let ss : List (StepR String) := [.range "Array<u64>" 3 4, .index "Range<u64>" 5]
    ((headerSteps 2 "d" (.binding "xs") [] ss).flatMap StepR.syms).map (combine 2 picked v) =
      [v (.at 3), v (.at 4), v (.at 5)] := by
  let l : Loc String := .path ⟨.binding "xs", [.range "Array<u64>" 3 4, .index "Range<u64>" 5]⟩
  exact converted_positions (equations 2 "d" picked v l rfl)

#guard located 1 (combine 2 picked (prior 1 2)) == [true, true, true]
#guard selected 1 (combine 2 picked (prior 0 1)) == [false, true, true]

def empty (n : Nat) : Bool :=
  let v := combine 2 picked (prior n n)
  v (HeaderIdentity.identity 0) == n && v (HeaderIdentity.identity 1) == n &&
    holderSelected OwnFixture.cells v (emptyStore n) a { name := "r", targets := [.path HeaderIdentity.range] }

#guard [0, 1, 3].map empty == [true, true, false]

/-- Two source occurrences reach the same shape with empty values that start at
different offsets. -/
def arm (right : Bool) : String → Option (Loc String)
  | "r" => some (.path ⟨.binding "xs", [if right then .range "Array<u64>" 2 3 else .range "Array<u64>" 0 1]⟩)
  | _ => none

def offsets : Valuation
  | .at 2 | .at 3 => 1
  | .header .. => 7
  | _ => 0

/-- Where the range of an arm starts. -/
def armStart (right : Bool) : Nat := if right then 1 else 0

def matchesArm (right : Bool) (v : Valuation) : Bool :=
  [0, 1].all fun e => v (HeaderIdentity.identity e) == offsets (.at ((if right then 2 else 0) + e))

#guard [false, true].all fun right =>
  let v := combine 2 (arm right) offsets
  holderSelected OwnFixture.cells v (emptyStore (armStart right)) a
      { name := "r", targets := [.path HeaderIdentity.range] } &&
    matchesArm right v && !matchesArm (!right) v

def incoming (n : Nat) : Loc String :=
  .path ⟨.binding "xs", [.range "Array<u64>" (.at n) (.at (n + 1))]⟩

example (right : Bool) :
    let v := combine 2 (arm right) offsets
    let n := if right then 2 else 0
    v (HeaderIdentity.identity 0) = offsets (.at n) ∧
      v (HeaderIdentity.identity 1) = offsets (.at (n + 1)) ∧
      holderLocated OwnFixture.cells v (emptyStore (armStart right))
        (fun r => if r == xs.root then some "Array<u64>" else none) a
        { name := "r", targets := [.path HeaderIdentity.range] } = true := by
  let n := if right then 2 else 0
  let x : Holder String := { name := "r", targets := [.path HeaderIdentity.range] }
  have hit : arm right x.name = some (incoming n) := by cases right <;> rfl
  have keep : Joins.Retains 2 x x := ⟨fun _ h => h, fun _ h => h⟩
  have result := together (old := offsets) (tc := OwnFixture.cells) (s := emptyStore (armStart right)) (act := a)
    (rt := fun r => if r == xs.root then some "Array<u64>" else none)
    (held := .range (xs.run.advance (armStart right)) []) (ts := []) (v := combine 2 (arm right) offsets)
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
open OwnFixture (Lowered at_ via B u bool nd lit)

def bindRange (n : Nat) : Ev String :=
  .formRef "r" (at_ "xs" [.range "Array<u64>" (.at n) (.at (n + 1))])

def source : Body String :=
  { locals := [("choice", "bool", .own), ("xs", "Array<u64>", .own),
      ("lo0", "u64", .own), ("hi0", "u64", .own), ("lo1", "u64", .own), ("hi1", "u64", .own),
      ("r", "Range<u64>", .ref), ("alias", "Range<u64>", .ref)]
    syms := [(.at 0, "lo0"), (.at 1, "hi0"), (.at 2, "lo1"), (.at 3, "hi1"),
      (.at 4, "lo1"), (.at 5, "hi1")]
    nodes := [
      nd [.input "choice" "bool"] [1],
      nd [.init "xs" (.leaf (lit (.fullArray [u 1, u 2]))),
        .init "lo0" (.leaf (lit (u 0))), .init "hi0" (.leaf (lit (u 0))),
        .init "lo1" (.leaf (lit (u 1))), .init "hi1" (.leaf (lit (u 1))),
        .branch (B "choice")] [3, 2],
      nd [bindRange 0] [4],
      nd [bindRange 2] [4],
      nd [.formRef "alias" (via "r")] [5],
      nd [] [6],
      nd [bindRange 4, .scopeExit []] [] (some 5)] }

/-- Both inputs reach the same join and loop head, through distinct formation rows. -/
def code : Lowered :=
  { prog := [source]
    nodeFacts := [(2, 0), (3, 2), (6, 4)].flatMap fun (j, n) =>
      [((0, j), .le (.at n) (.at (n + 1))), ((0, j), .leLen (.at (n + 1)) (B "xs"))] }

def runSteps (right : Bool) (n : Nat) : Option (Machine Probe.Pt) :=
  let env : Env := { inputs := { inputValue := fun _ _ => .owned (bool right) } }
  (List.range n).foldl (fun m _ => m.bind fun now => stepBy code env now [])
    (some (Machine.start code))

/-- Both references hold an empty range, `r` from offset `own` and `alias` from
offset `other`. -/
def captured (own other : Nat) (m : Machine Probe.Pt) : Bool :=
  [("r", own), ("alias", other)].all fun (name, start) =>
    match m.store.root? (.binding a name) with
    | some held => held.targets == some [] && held.base == some (xs.run.advance start)
    | none => false

#guard [false, true].all fun right => (runSteps right 4).any (captured (armStart right) (armStart right))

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
  let node ← source.nodes[f.point.2]?
  let some (.formRef "r" ⟨.binding "xs", [.range "Array<u64>" (.at occurrence) (.at upper)]⟩) :=
    node.evs.head? | none
  guard (upper == occurrence + 1)
  let .ok _ events _ := execRow st.reach (code.rowAt f.point f.act) m.store [] | none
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
  let (joined, _) ← OwnFixture.entryAt OwnFixture.cells code 0 4
  let (summarized, rebound) ← OwnFixture.entryAt OwnFixture.cells code 0 header
  let id (endPoint : Nat) := Sym.header header "r" (.binding "xs") [.range] endPoint
  let holder ← summarized.holders.find? (·.name == "r")
  let alias ← summarized.holders.find? (·.name == "alias")
  let actual : Valuation := fun s =>
    if s == Sym.at occurrence then lo else if s == Sym.at (occurrence + 1) then hi else 0
  let val := combine header (fun name => if name == "r" then some path else none) actual
  let exchanged := combine header (arm (!right)) Combining.offsets
  return frame.point == (0, 5) && captured lo lo after &&
    occurrence == (if right then 2 else 0) &&
    lo == (if right then 1 else 0) && hi == lo &&
    (resolve joined (via "r")).contains path && alias.targets.contains path &&
    rebound.contains "r" && !rebound.contains "alias" &&
    holder.targets.contains (path.atHeader header "r") &&
    val (id 0) == lo && val (id 1) == hi &&
    holderSelected OwnFixture.cells val after.store a holder &&
    holderSelected OwnFixture.cells val after.store a alias &&
    !holderSelected OwnFixture.cells exchanged after.store a holder &&
    val (id 1) - val (id 0) == exchanged (id 1) - exchanged (id 0) &&
    exchanged (id 0) != lo && exchanged (id 1) != hi

#guard arrived false == some true
#guard arrived true == some true

/-- The backedge renews r with the new endpoints. The alias continues to
use the one chosen before the first visit, even when both references are
equal as held values, as they are where the first choice starts at 1 too. -/
def reentered (right : Bool) : Option Bool := do
  let entry ← runSteps right 2
  let (first, originalLo, originalHi) ← formation entry
  let back ← runSteps right 5
  let (last, lo, hi) ← formation back
  let next ← runSteps right 6
  let st ← next.strand? []
  let f ← st.frames.head?
  let (state, _) ← OwnFixture.entryAt OwnFixture.cells code 0 f.point.2
  let alias ← state.holders.find? (·.name == "alias")
  let holder ← state.holders.find? (·.name == "r")
  let given : Valuation := fun
    | .at n =>
      if n == first then originalLo else if n == first + 1 then originalHi
      else if n == last then lo else if n == last + 1 then hi else 0
    | _ => 0
  let pick := fun name => if name == "r" then some (incoming last) else none
  let val := combine f.point.2 pick given
  let id (endpoint : Nat) := Sym.header f.point.2 "r" (.binding "xs") [.range] endpoint
  return f.point == (0, 5) && captured 1 originalLo next && last == 4 &&
    alias.targets.contains (incoming first) &&
    holderSelected OwnFixture.cells val next.store a holder &&
    holderSelected OwnFixture.cells val next.store a alias &&
    val (id 0) == 1 && val (id 1) == 1 &&
    val (.at first) == originalLo && val (.at (first + 1)) == originalHi

#guard reentered false == some true
#guard reentered true == some true

end EmptyRangePrefix

namespace SavedExtent

/-- The source state's range may have no endpoint values. Its extent
still counts the selected elements, including when the range is empty. -/
def extent (captured : Option (List Place)) : Option Int := do
  let saved := ({} : State StateCounter.cx).addValue "saved" .own StateCounter.EqualExtents.refTy
  let st := saved.addValue "length" (.extent "saved") RelProbe.u64
  guard st.WellFormed
  let val : SValuation :=
    { base := fun _ => none
      took := fun _ => none
      place := fun _ => none
      own := fun name => if name == "saved" then captured.map (fun es => .range xs.run es) else none }
  let count ← st.extentOf "saved"
  contentIndex (evalAll StateCounter.cx val st) count

#guard extent (some []) == some 0
#guard extent (some [elem 1]) == some 1
#guard extent (some [elem 0, elem 1]) == some 2
#guard (extent none).isNone

end SavedExtent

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
  let ms := fun i => [start, first, second, third, returned][i]?.getD returned
  let values := valuesAlong ms (fun _ _ => 0) (fun i _ _ _ => [11, 18, 19, 17][i]?.getD 0)
  return [1, 2, 3, 4].map fun i => values i a (.at 99)

#guard throughCall == some [11, 11, 11, 17]

end WaitingValues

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
