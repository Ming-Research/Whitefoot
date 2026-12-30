import Whitefoot.SafetyPremises.Launched
import Whitefoot.WalkTests
import Fixtures.DispatchValues
import Fixtures.ParallelCaseRealizes

/-!
# The facts the safety theorem takes of executions with parallel groups

`InOrderGroupsGiveFacts` and `OverlappedGroupsGiveFacts` are open. Here their
conclusions (`LaunchedRunFacts`) are decided at every machine three small
programs reach, with the members run in order and overlapped:

- the conformance case `par1-pos-two-calls-write-two-bindings`, whose code is
  the generated one;
- `choosing`: each member's function dispatches on a value it is passed;
- `guarded`: the group stands inside an atomic statement with a guard, and its
  members write bindings of the launching function.

No member waits, so a permitted choice may overlap each group [WAIT-1, PAR-1].
In order the facts are theorems. Overlapped, the members interleave in many
ways, so the same tests run as guards to spare the kernel's memory; `stops_of`
and `values_of` say what a test that passes gives. Each check fails on a
program changed in one respect. The runs show the conclusions of these programs
alone, and not that a program meets `ChapterPremises`.

The case also shows that `LaunchesNone` fails of it, so what takes that premise
(`DescribePremises.unlaunched`, #2253) says nothing of the case.
-/

namespace Probe.LaunchedRuns

open Kernel

/-! ## The tests -/

section

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-- Whether every machine an execution reaches passes a test, no sequence of
steps being `n` long. -/
def everywhere (c : C) (env : Env) (test : Machine P → Bool) (n : Nat) : Bool :=
  walk c env test (fun _ _ => ()) (fun _ _ => true) n () (Machine.start c)

theorem everywhere_at {test : Machine P → Bool} {n : Nat} (all : everywhere c env test n = true) {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) : test m = true :=
  walk_reaches all reach

/-- The reasons the strands of a machine are stuck for. -/
def reasons (c : C) (env : Env) (m : Machine P) : List String :=
  m.strands.filterMap fun st =>
    match stepStrand c env m st.id with
    | .stop (.stuck why) => some why
    | _ => none

theorem mem_reasons {m : Machine P} {s : StrandId} {why : String}
    (stuck : stepStrand c env m s = .stop (.stuck why)) : why ∈ reasons c env m := by
  cases found : m.strand? s with
  | none =>
    exfalso
    unfold stepStrand at stuck
    split at stuck
    · cases stuck
    · rw [found] at stuck
      cases stuck
  | some st =>
    have look : m.strands.find? (·.id == s) = some st := found
    have id : st.id = s := by simpa using List.find?_some look
    refine List.mem_filterMap.mpr ⟨st, List.mem_of_find?_eq_some look, ?_⟩
    simp only [id, stuck]

/-- Whether a reason is of none of the three kinds: typing's, an atomic
statement's beginning and a guard's. -/
def fine (why : String) : Bool :=
  decide (stuckOwner why ≠ some .typing) && decide (why ∉ statementStops) && decide (why ∉ guardStops)

/-- Whether no strand of a machine is stuck for a reason of the three kinds. -/
def runsOn (c : C) (env : Env) (m : Machine P) : Bool := (reasons c env m).all fine

theorem stops_of {n : Nat} (all : everywhere c env (runsOn c env) n = true) :
    StopsExcluded c env .typing ∧ StatementsAreDefined c env ∧ GuardsAreDefined c env := by
  have at_ : ∀ (m : Machine P) (s : StrandId) (why : String), Reaches c env (Machine.start c) m →
      stepStrand c env m s = .stop (.stuck why) →
      (stuckOwner why ≠ some .typing ∧ why ∉ statementStops) ∧ why ∉ guardStops := by
    intro m s why reach stuck
    have here := List.all_eq_true.mp (everywhere_at all reach) why (mem_reasons stuck)
    unfold fine at here
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using here
  exact ⟨fun m s why reach stuck => (at_ m s why reach stuck).1.1,
    fun _ m s why reach stuck => (at_ m s why reach stuck).1.2,
    fun _ m s why reach stuck => (at_ m s why reach stuck).2⟩

/-- Whether the root's frame is about to launch a group. -/
def launching (c : C) (m : Machine P) : Bool :=
  match m.ended, m.strand? [] with
  | none, some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ (.overlap _ _ _) => true
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem launches_of {n : Nat} (some_ : anyWithin c env (launching c) n (Machine.start c) = true) :
    ¬ LaunchesNone c env := by
  intro never
  obtain ⟨m, reach, here⟩ := anyWithin_reaches some_
  unfold launching at here
  split at here
  · rename_i live strand
    split at here
    · rename_i pending mode frames
      split at here
      · rename_i ran
        exact never m [] _ _ ⟨reach, live, strand, pending, mode, _, frames⟩ _ _ _ _ _ ran
      · cases here
    · cases here
  · cases here

/-- Whether a machine has taken no site. -/
def ordered (m : Machine P) : Bool := m.members.all fun x => !x.2.taken

theorem ordered_of {n : Nat} (all : everywhere c env ordered n = true) {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) : NoneTaken m := by
  intro x mem
  simpa using List.all_eq_true.mp (everywhere_at all reach) x mem

/-- Whether a machine has taken a site. -/
def overlapped (m : Machine P) : Bool := m.members.any fun x => x.2.taken

theorem overlapped_of {n : Nat} (some_ : anyWithin c env overlapped n (Machine.start c) = true) :
    ∃ m : Machine P, Reaches c env (Machine.start c) m ∧ MembersOverlapped m := by
  obtain ⟨m, reach, here⟩ := anyWithin_reaches some_
  exact ⟨m, reach, List.any_eq_true.mp here⟩

/-- Whether an execution can end with a status. -/
def exits (c : C) (env : Env) (n : Nat) : Bool := anyWithin c env (·.ended.isSome) n (Machine.start c)

/-- Whether some machine has a strand stuck for one of the given reasons. -/
def stopsFor (c : C) (env : Env) (named : String → Bool) (n : Nat) : Bool :=
  anyWithin c env (fun m => (reasons c env m).any named) n (Machine.start c)

end

/-! ## The conformance case -/

theorem case_launches : ¬ LaunchesNone ParallelCaseRealizes.code {} :=
  launches_of (n := 60) (by decide +kernel)

theorem case_inOrder : (∀ m : Machine SourcePt, Reaches ParallelCaseRealizes.code {} (Machine.start ParallelCaseRealizes.code) m →
      NoneTaken m) ∧
    StopsExcluded ParallelCaseRealizes.code {} .typing ∧ StatementsAreDefined ParallelCaseRealizes.code {} ∧
      GuardsAreDefined ParallelCaseRealizes.code {} :=
  ⟨fun _ => ordered_of (n := 60) (by decide +kernel), stops_of (n := 60) (by decide +kernel)⟩

theorem case_overlapped : ∃ m : Machine SourcePt, Reaches ParallelCaseRealizes.code overlapTaken
    (Machine.start ParallelCaseRealizes.code) m ∧ MembersOverlapped m :=
  overlapped_of (n := 60) (by decide +kernel)

#guard everywhere ParallelCaseRealizes.code overlapTaken (runsOn ParallelCaseRealizes.code overlapTaken) 60

/-! ## Members that dispatch on a value -/

/-- Go on from the place the reference in binding `x` names. -/
def into (x : String) (k : Place → Row Pt) (a : ActId) : Row Pt :=
  .read (v a x) fun h =>
    match h with
    | .ref p _ => k p
    | _ => .outside "not a reference to one place"

/-- The dispatch of `choose` on the value it was passed. -/
def select : Held → Row Pt
  | .owned x => if x.intValue = some 1 then .finish (.goto (1, 2)) else .finish (.goto (1, 3))
  | _ => .outside whyReturnRef

/-- `choose(slot: &x, value: x)` beside `choose(slot: &y, value: y)`, with `x`
holding `first` and `y` 2. `choose` writes 5 through `slot` where its value is
1, and 6 where it is not. -/
def choosing (first : Owned) : Script := ⟨[[
  fun a => .write (v a "x") (.owned first) (.finish (.goto (0, 1))),
  fun a => .write (v a "y") (.owned (u8 2)) (.finish (.goto (0, 2))),
  fun a => .finish (.overlap [((0, 3), [("%x", .ref (v a "x"))]), ((0, 4), [("%y", .ref (v a "y"))])] [] (0, 5)),
  into "%x" fun p => .read p fun h => .finish (.call (1, 0) [("slot", .ref p), ("x", h)] [] (0, 6)),
  into "%y" fun p => .read p fun h => .finish (.call (1, 0) [("slot", .ref p), ("x", h)] [] (0, 6)),
  fun _ => .finish (.ret [statusOwned 0]),
  fun _ => .finish (.ret [])],
 [fun _ => .finish (.goto (1, 1)),
  fun a => .consume (v a "x") select,
  into "slot" fun p => .write p (.owned (u8 5)) (.finish (.ret [])),
  into "slot" fun p => .write p (.owned (u8 6)) (.finish (.ret []))]]⟩

/-- `choose` as chapter 9 reads it: its node 1 is a match on a `u8`. -/
def chooseFn : Fn DispatchValues.Cell Unit :=
  { name := "choose", boundary := ⟨[], [], [], false, [], [], false⟩, body := some DispatchValues.body }

def prog : Prog DispatchValues.Cell Unit := [chooseFn]

theorem choose_named : prog.fn? "choose" = some chooseFn := by
  simp [prog, Prog.fn?, chooseFn]

def real : Realization DispatchValues.Cell Pt where
  site pt := if pt.1 = 1 then some ("choose", pt.2) else none
  entry _ := some (1, 0)
  states _ _ := { tc := DispatchValues.cells, pr := fun _ => false, resolve := fun _ => none, opened := [] }
  val _ _ := fun _ => 0
  variantOf _ _ := none
  okTag := 0
  errTag := 1
  operand _ a := DispatchValues.operandAt a

/-- Whether each strand at the match hands over a `u8` there. -/
def typedThere (m : Machine Pt) : Bool :=
  m.strands.all fun st =>
    match st.frames.head? with
    | some fr => if fr.point = (1, 1) then DispatchValues.handsByte st.reach m.store fr.act else true
    | none => true

theorem values_of {c : Script} {env : Env} {n : Nat} (all : everywhere c env typedThere n = true) :
    ValuesWellTyped DispatchValues.cells c prog real env := by
  intro m s st fr fn i f b t reached _ look _ _ _ head site named hasBody _ _ operand
  have strand : st ∈ m.strands := List.mem_of_find?_eq_some look
  have there := everywhere_at all reached
  have site : (if fr.point.1 = 1 then some ("choose", fr.point.2) else none) = some (fn, i) := site
  split at site
  · rename_i one
    cases site
    cases Option.some.inj (choose_named.symm.trans named)
    cases hasBody
    obtain ⟨node, rfl⟩ := DispatchValues.at_match operand
    have point : fr.point = (1, 1) := Prod.ext one node
    have here := List.all_eq_true.mp there st strand
    rw [head] at here
    simp only [point, ↓reduceIte] at here
    exact DispatchValues.handsByte_typed here
  · cases site

theorem choosing_inOrder : ¬ LaunchesNone (choosing (u8 1)) {} ∧
    (∀ m : Machine Pt, Reaches (choosing (u8 1)) {} (Machine.start (choosing (u8 1))) m → NoneTaken m) ∧
    ValuesWellTyped DispatchValues.cells (choosing (u8 1)) prog real {} ∧
    StopsExcluded (choosing (u8 1)) {} .typing ∧ StatementsAreDefined (choosing (u8 1)) {} ∧
      GuardsAreDefined (choosing (u8 1)) {} :=
  ⟨launches_of (n := 30) (by decide +kernel), fun _ => ordered_of (n := 30) (by decide +kernel),
    values_of (n := 30) (by decide +kernel), stops_of (n := 30) (by decide +kernel)⟩

theorem choosing_overlapped :
    ∃ m : Machine Pt, Reaches (choosing (u8 1)) overlapTaken (Machine.start (choosing (u8 1))) m ∧ MembersOverlapped m :=
  overlapped_of (n := 30) (by decide +kernel)

#guard everywhere (choosing (u8 1)) overlapTaken typedThere 30
#guard everywhere (choosing (u8 1)) overlapTaken (runsOn (choosing (u8 1)) overlapTaken) 30

/-- Whether some strand is at point `pt` of a function a member called. -/
def reachesPoint (c : Script) (env : Env) (pt : Pt) : Bool :=
  anyWithin c env (fun m => m.strands.any fun st => st.frames.head?.any (·.point == pt)) 30 (Machine.start c)

-- Both arms run under each choice, and each execution can end.
#guard [{}, overlapTaken].all fun env =>
  reachesPoint (choosing (u8 1)) env (1, 2) && reachesPoint (choosing (u8 1)) env (1, 3) && exits (choosing (u8 1)) env 30
-- A `u64` where the match reads a `u8` is found.
#guard [{}, overlapTaken].all fun env =>
  reachesPoint (choosing (.int 64 false 1)) env (1, 1) && !everywhere (choosing (.int 64 false 1)) env typedThere 30

/-! ## A group inside a guarded atomic statement -/

/-- `atomic s = &h` with the guard `s^ == 1`, whose block runs `store(slot: &x)`
beside `store(slot: &y)`. The statement reads its handle in `handle`, its header
reads the words `words` gives of the object before its point, and `last` is the
row after the group. -/
def guarded (handle : String) (words : ObjId → List Place) (last : ObjId → Control Pt) : Script := ⟨[[
  fun a => .finish (.create .shared Owned.handles (u8 1) (v a "h") (0, 1)),
  fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 2))),
  fun a => .write (v a "y") (.owned (u8 0)) (.finish (.goto (0, 3))),
  fun a => .read (v a handle) fun h =>
    match h with
    | .owned (.handle o) => .write (v a "s") (.ref ⟨.state o, []⟩) (.finish (.atomicBegin o
        { words := words o, test := fun _ => .read ⟨.state o, []⟩ fun s => .result (decide (s = .owned (u8 1))) } (0, 4)))
    | _ => .outside "an atomic statement's handle place that holds no handle",
  fun a => .finish (.overlap [((0, 5), [("%x", .ref (v a "x"))]), ((0, 6), [("%y", .ref (v a "y"))])] [] (0, 7)),
  into "%x" fun p => .finish (.call (1, 0) [("slot", .ref p)] [] (0, 10)),
  into "%y" fun p => .finish (.call (1, 0) [("slot", .ref p)] [] (0, 10)),
  into "s" fun p =>
    match p.root with
    | .state o => .finish (last o)
    | _ => .outside "not a state",
  fun a => .finish (.scopeExit ["h"] [(v a "h", Owned.handles)] (0, 9)),
  fun _ => .finish (.ret [statusOwned 0]),
  fun _ => .finish (.ret [])],
 [into "slot" fun p => .write p (.owned (u8 5)) (.finish (.ret []))]]⟩

/-- The program: no word read by the guard, and the statement ends after the
group. -/
def guardedGroup : Script := guarded "h" (fun _ => []) fun _ => .atomicEnd (0, 8)

theorem guarded_inOrder : ¬ LaunchesNone guardedGroup {} ∧
    (∀ m : Machine Pt, Reaches guardedGroup {} (Machine.start guardedGroup) m → NoneTaken m) ∧
    StopsExcluded guardedGroup {} .typing ∧ StatementsAreDefined guardedGroup {} ∧ GuardsAreDefined guardedGroup {} :=
  ⟨launches_of (n := 30) (by decide +kernel), fun _ => ordered_of (n := 30) (by decide +kernel),
    stops_of (n := 30) (by decide +kernel)⟩

theorem guarded_overlapped :
    ∃ m : Machine Pt, Reaches guardedGroup overlapTaken (Machine.start guardedGroup) m ∧ MembersOverlapped m :=
  overlapped_of (n := 30) (by decide +kernel)

#guard everywhere guardedGroup overlapTaken (runsOn guardedGroup overlapTaken) 30

-- Each execution can end, with the group run inside the statement.
#guard [{}, overlapTaken].all fun env => exits guardedGroup env 30

/-- `guardedGroup` with the handle read where a `u8` is. -/
def wrongHandle : Script := guarded "x" (fun _ => []) fun _ => .atomicEnd (0, 8)

/-- `guardedGroup` with a header that reads the state as a one-word cell. -/
def wrongWord : Script := guarded "h" (fun o => [⟨.state o, []⟩]) fun _ => .atomicEnd (0, 8)

/-- `guardedGroup` with a second statement begun inside the first, after the
group. -/
def nested : Script := guarded "h" (fun _ => []) fun o => .atomicBegin o {} (0, 8)

-- Each change is found by its own kind of reason, and by the whole test.
#guard [{}, overlapTaken].all fun env =>
  stopsFor wrongHandle env (fun why => stuckOwner why == some .typing) 30 &&
    stopsFor wrongWord env guardStops.contains 30 && stopsFor nested env statementStops.contains 30 &&
    [wrongHandle, wrongWord, nested].all fun c => !everywhere c env (runsOn c env) 30

end Probe.LaunchedRuns

namespace Kernel

theorem transferLaunchedFacts {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} (other : Witness R)
    (h : LaunchedRunFacts w src env start received) : LaunchedRunFacts other src env start received :=
  ⟨h.typing, h.values, h.statements, h.guards⟩

#print axioms transferLaunchedFacts

end Kernel
