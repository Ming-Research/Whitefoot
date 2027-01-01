module

public meta import Whitefoot.SyntaxProof.WorkedData
public import Whitefoot.SyntaxProof.WorkedData
public import Whitefoot.OpTable
public import Whitefoot.Prelude.Boundary
public import Whitefoot.SourceViews
public import Whitefoot.Arrivals
public import Whitefoot.Concurrency
public import Whitefoot.StateCode
public import Whitefoot.Release

/-!
# The first concurrent case: its statement

Part L14 covers chapter 1's safety statement, stated first of this one
program.

The program `tests/programs/bound_context_block_end.wf` starts a context that
waits at an atomic statement's guard until its starter sets the shared cell,
and joins the context's unused result at the end of the loop body [WAIT-3].
This file states, of that one program, that its bytes derive one tree, that
the judgments of chapter 12 accept it, that two schedules are reachable and
no execution passes both (proved in `FirstCaseSchedules.lean`), that no
execution has a stuck strand or a race, that no execution stops with every
strand that has not completed waiting, that every execution that stops and
that the host did not terminate has ended with status 0 after each handle of
the shared object and that object's end of life, and that every fair
execution the host never terminates ends with status 0 after the events in
their order. The host may terminate an execution at any point, with a status
of its own [HOST-2], so those two say nothing of an execution it terminates. The three middle statements are proved in
`FirstCaseSafety.lean`, from one walk of every interleaving
(`FirstCaseWalk.lean`). Acceptance and execution
start from the same parsed program: `firstCaseSource` is `readSource` of the
tree `FirstCaseParses` names, the views of `sourceRejections` read it and the
rows of `firstCaseCode` run it, one start state, one step relation (`stepAt`)
and one set of events. Where a judgment or a parameter waits for a later
part, the value that stands in for it is here with its rule and owner, and
`research/investigations/places-and-progress/FIRST-CASE.md` lists each with
the premises each statement rests on.

The tree is a literal, computed once from the bytes by the model's own
judgment when this file is elaborated (`lit%`): the kernel checks facts of a
literal and cannot run the judgment itself (`SyntaxProof/WorkedData.lean`).
`lake exe runs` compares the literal bytes with the file and the literal tree
with the judgment's tree.
-/

@[expose] public section


namespace Kernel

/-- The lines of `tests/programs/bound_context_block_end.wf`, without their
line ends. -/
def firstCaseLines : List String := [
  "fn wait_until_set(cell: Shared<u64>) -> result: unit pure waits {",
  "  doc \"Waits for the starter to set the cell before completing.\";",
  "  atomic value = &cell when value^ != 0_u64 {",
  "    set value^ = 2_u64;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  doc \"Enables a spawned context's guard before joining its unused result at the loop body's end [WAIT-3].\";",
  "  let cell = shared_new::<u64>(value: 0_u64);",
  "  for @once (index in 0_u64..1_u64) {",
  "    let handle = shared_share::<u64>(shared: &cell);",
  "    let pending = spawn wait_until_set(cell: move handle);",
  "    atomic value = &cell {",
  "      set value^ = 1_u64;",
  "    }",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

/-- The lines of `tests/conformance/cases/wait3-neg-callee-does-not-wait.wf`,
the case WAIT-3 refuses, without their line ends. -/
def refusedCaseLines : List String := [
  "fn weigh(weight: u8) -> result: u8 pure {",
  "  return weight;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let weight = spawn weigh(weight: 7_u8);",
  "  return std::process::exit_status(code: weight);",
  "}"
]

/-- The bytes of a program's lines: each line followed by its LF (byte 10).
The bytes are taken line by line: the kernel, which checks a byte literal
against this, would otherwise join every line into one string and decode it,
which takes gigabytes of memory
(`research/investigations/test-economy/proof-memory.md`). -/
def linesBytes (lines : List String) : Bytes := lines.flatMap (fun l => bytesOf l ++ [10])

/-- The items of the derivation tree the model's judgment gives a program's
bytes, evaluated only natively, to compute the literals below. -/
def judgedItems (bs : Bytes) : List Tree :=
  match judgeRecord .source bs with
  | .derived t _ => t.kids
  | _ => []

/-- The first case's bytes, as a literal. -/
def firstCaseBytes : Bytes := nats% linesBytes firstCaseLines

/-- The items of the first case's derivation tree, as a literal. -/
def firstCaseItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes firstCaseLines))

/-- The first case's derivation tree. -/
def firstCaseTree : Tree := .node "program" (CTree.toTreeList firstCaseItems)

/-- The refused case's bytes, as a literal. -/
def refusedCaseBytes : Bytes := nats% linesBytes refusedCaseLines

/-- The items of the refused case's derivation tree, as a literal. -/
def refusedCaseItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes refusedCaseLines))

/-- The refused case's derivation tree. -/
def refusedCaseTree : Tree := .node "program" (CTree.toTreeList refusedCaseItems)

/-- The first case as the views and the rows read it. -/
def firstCaseSource : Source := readSource firstCaseTree

/-- The refused case as the views read it. -/
def refusedCaseSource : Source := readSource refusedCaseTree

/-- The value of `std::process::ExitStatus` reporting a code. -/
def exitStatusValue (c : Int) : Owned := .agg false 0 (.full (.int 8 false c) .nil)

/-- The cells chapter 7 reads of the types of the first case and of the
programs beside it, by the types' spellings, standing for chapter 6's (L3,
#762) [TYPE-12, OWN-15]: the integers and `unit` are copy primitives, the exit
status is a copy struct of a `u8`, and a `Shared` handle has no copy, its
release is an action of its own and its state is of the type it names. -/
def firstCaseCells : TypeCells String where
  copy t := t == "u64" || t == "u8" || t == "unit" || t == "std::process::ExitStatus"
  dropStatus _ := .allowed
  fields t := if t == "std::process::ExitStatus" then ["u8"] else []
  variants _ := []
  elem _ := none
  window _ := false
  subscript _ := { injective := true, reads := false, slot := fun _ _ i => i }
  rangeKind _ := none
  pageSize _ := 0
  segmentExtent _ _ _ := none
  segmented _ := false
  handle t := t == "Shared<u64>" || t == "Shared<u8>"
  primitive t := t == "u64" || t == "u8" || t == "unit"
  scalar t v :=
    (t == "u64" && v.isInt 64 false) || (t == "u8" && v.isInt 8 false) || (t == "unit" && v.isUnit)
  releaseAction t := t == "Shared<u64>" || t == "Shared<u8>"
  word := "u64"
  size _ := none
  noValue _ := false
  object t :=
    if t == "Shared<u64>" then some (.shared, "u64") else if t == "Shared<u8>" then some (.shared, "u8") else none

/-- The derived release's walk of a `u64`, which is the walk of every type of
`firstCaseCells` without owned parts (`firstCaseWalk_of`). -/
def firstCaseWalk : Owned → List ObjId := releaseWalk firstCaseCells "u64"

theorem firstCaseWalk_of {t : String} (h : t ≠ "std::process::ExitStatus") :
    releaseWalk firstCaseCells t = firstCaseWalk := by
  have fields : firstCaseCells.fields t = [] := by simp [firstCaseCells, h]
  funext v
  cases v with
  | agg a tag ps =>
    show walkParts (walkF firstCaseCells (Owned.agg a tag ps).size) (firstCaseCells.fields t) ps =
      walkParts (walkF firstCaseCells (Owned.agg a tag ps).size) (firstCaseCells.fields "u64") ps
    rw [fields]
    rfl
  | _ => rfl

/-- The walk of the release of a call's result by the spelling of its type, for
the types of `firstCaseCells` without owned parts; none for any other type. -/
def firstCaseResultWalk (t : String) : Option (Owned → List ObjId) :=
  if firstCaseCells.primitive t || firstCaseCells.handle t then some (releaseWalk firstCaseCells t) else none

/-- Whether a declared result's type has copy, for the types of
`firstCaseCells`; none for any other type. -/
def firstCaseCopies (g : SourceFn) (i : Nat) : Option Bool :=
  (g.resultTypes[i]?).bind fun t =>
    if firstCaseCells.copy t then some true else if firstCaseCells.handle t then some false else none

/-- The bindings of the first case that are live on an edge that leaves their
scope, each with its function and type: every own binding but `handle`, which
the start consumes. Each `value` is a reference and has no release. -/
def firstCaseLive : List ((String × String) × String) :=
  [(("wait_until_set", "cell"), "Shared<u64>"), (("main", binderName "cell" [0]), "Shared<u64>"),
   (("main", hiddenName "lower" [1]), "u64"), (("main", hiddenName "upper" [1]), "u64"),
   (("main", binderName "index" [1, 0]), "u64"), (("main", binderName "pending" [1, 0, 1]), "unit")]

/-- The releases an edge owes by a list of the bindings live on it [STOR-3]. -/
def releasesOf (live : List ((String × String) × String)) (pt : SourcePt) (act : ActId) (gone : List String) :
    List (Place × (Owned → List ObjId)) :=
  gone.filterMap fun b => (live.find? (·.1 == (pt.fn, b))).map fun e =>
    (Place.binding act b, releaseWalk firstCaseCells e.2)

/-- The parameters the rows of the first case run with, each standing in for
the part that will give it. -/
def firstCaseParams : RowParams where
  -- Part L5's operation table (`tableOperation`),
  -- and the row of the host function `std::process::exit_status`, which
  -- appendix B declares [HOST-1]: an exit status reporting its `u8` code.
  operation := fun row targs xs =>
    match row, targs, xs with
    | "std::process::exit_status", [], [.int 8 false c] => .ok (exitStatusValue c)
    | _, _, _ => tableOperation row targs xs
  -- PRE-1 gives the object operation. For this program the only created
  -- state is a u64, whose derived walk its creation gives.
  callee := fun src path =>
    match path with
    | [n] =>
      if (src.fn? n).isSome then .function n
      else if let some op := Prelude.objectOp n firstCaseWalk then .object op
      else .unresolved s!"the callee {n} is outside the first case's resolution"
    | ["std", "process", "exit_status"] => .operation "std::process::exit_status"
    | p => .unresolved s!"the callee {"::".intercalate p} is outside the first case's resolution"
  -- Part L4's releases [STOR-3] (`releaseParam`,
  -- `Interface/Constructs.lean`): each own binding live on the edge takes
  -- its release, also where the release does no work.
  release := releasesOf firstCaseLive
  -- Part L4's liveness [WIN-4]: every assignment of the first case, the
  -- counted binder's update among them, is over a `u64` its target holds.
  displaced := fun _ _ _ => some (.held firstCaseWalk)
  -- Part L3's properties, and part L4's releases of a call statement's
  -- results, by the results' declared types.
  copyResult := firstCaseCopies
  discarded := fun _ g => g.resultTypes.mapM firstCaseResultWalk
  handleWalk := firstCaseWalk
  -- Part L4's path steps: the first case selects no field.
  step := fun _ _ => none
  -- Part L6's `propagate` [ERR-3]: the first case propagates nothing.
  outcome := fun _ _ => .error "the first case propagates nothing"
  -- Part L3's typing [SHARE-1, SHARE-2]: both atomic statements of the
  -- first case name a `Shared<u64>` handle, which is not read-only.
  readOnlyTarget := fun _ _ _ => some false
  settles := fun _ _ _ => some false

/-- The first case's types, as part L3's property table and part L4's owned
parts give them [TYPE-12, OWN-15]: `u64` (0), `Shared<u64>` (1), a handle to
a `u64` state whose owned parts are its own and the state's; and any other
type (2), which the first case does not write. -/
def firstCaseTypes : TypeTable where
  facts := fun t =>
    match t with
    | 0 => { name := "u64" }
    | 1 => { name := "Shared<u64>", sharedAccess := true, handleTo := some 0 }
    | _ => { name := "a type outside the first case", placesAsState := false }
  parts := fun t =>
    match t with
    | 0 => [0]
    | 1 => [1, 0]
    | _ => [t]

/-- What the views of the first case read of typing, parts L3 and L4 (#762):
its type table; `u64` as the one type argument it writes; a `Shared` handle
at both atomic statements; a guard that reaches the `u64` state; no function
whose declared boundary reaches a one-word cell; and a result type with the drop property, `unit`. -/
def firstCaseTyping : SourceTyping where
  table := firstCaseTypes
  typeOf := fun t => if t == "u64" then 0 else 2
  handle := fun _ _ _ => .shared
  atomicWrites := fun _ _ _ => []
  externalState := fun _ _ _ => false
  settles := fun _ _ _ => false
  guardReaches := fun fn _ => if fn == "wait_until_set" then [0] else []
  reachesCell := fun _ => false
  resultDrops := fun _ => true

/-- The first case's code: the construct table's rows over its source, each
statement position's data read off the derivation tree (`posInfo`). -/
def firstCaseCode : SourceCodeK := { source := firstCaseSource, params := firstCaseParams }

/-- The environment of an execution of the first case: every order of its
inputs open and a trusted base that reports no exhaustion, as
`Env.unordered` makes them. -/
def firstCaseEnv : Env := {}

/-- Strand `s` is at the atomic statement on `o`: it has begun the statement,
which has not taken effect. -/
def AtAtomic {P : Type} (m : Machine P) (s : StrandId) (o : ObjId) : Prop :=
  ∃ (st : Strand P) (h : Atomic) (seen : List (Held × Nat)) (next : P),
    m.strand? s = some st ∧ st.mode = .atomic o h seen next

/-- The state of the shared object `o` holds the `u64` `n`. -/
def StateHolds {P : Type} (m : Machine P) (o : ObjId) (n : Int) : Prop :=
  m.store.get? ⟨.state o, []⟩ = some (.owned (.int 64 false n))

/-- Whether events of a trace satisfy the tests in order, each a later event
than the one before. -/
def eventsInOrder (t : List Event) : List (Event → Bool) → Bool
  | [] => true
  | p :: ps =>
    match t.dropWhile (!p ·) with
    | _ :: rest => eventsInOrder rest ps
    | [] => false

/-- Whether an event is the root context's or the started context's atomic
effect. -/
def isAtomicEffectOf (s : StrandId) (e : Event) : Bool :=
  e.strand == s && (match e.kind with
    | .atomicEffect _ _ => true
    | _ => false)

/-- The events of an execution of the first case in their order: the start
of the context; the root context's atomic effect, which sets the state to
1; the started context's, which sets it to 2; the end of one of the started
context's handles; the join; the end of life of the shared object, when the
root context's return releases its last handle; and the end. -/
def firstCaseOrder : List (Event → Bool) :=
  [ fun e => e.strand == [] && e.kind == .start [0],
    isAtomicEffectOf [],
    isAtomicEffectOf [0],
    fun e => e.strand == [0] && (match e.kind with | .handleEnd _ => true | _ => false),
    fun e => e.strand == [] && e.kind == .join [0],
    fun e => e.strand == [] && (match e.kind with | .endOfLife _ _ => true | _ => false),
    fun e => e.kind == .ended ]

/-- The first case's bytes derive one tree, `firstCaseTree`, by the
syntactic stages of chapter 3 [GRAM-1, GRAM-2]. -/
def FirstCaseParses : Prop :=
  ∃ toks, judgeRecord .source firstCaseBytes = .derived firstCaseTree toks

/-- The first case is accepted as far as the model judges it: its bytes
derive its tree, the tree has no delivery GIVE-1 refuses, and chapter 12's
judgments of its starting call [WAIT-3], its atomic statements [SHARE-2] and
its shared object's type argument [SHARE-1], read from that tree, give no
rejection. The judgments of parts L3, L4, L6 and L13 that the model does not
yet run on a source are premises the record lists (`FIRST-CASE.md`). -/
def FirstCaseAccepted : Prop :=
  FirstCaseParses ∧ giveFailures firstCaseTree = [] ∧
    sourceRejections firstCaseParams firstCaseSource firstCaseTyping = []

/-- Whether an event is strand `s`'s begin of an atomic statement. -/
def isAtomicBeginOf (s : StrandId) (e : Event) : Bool :=
  e.strand == s && (match e.kind with
    | .atomicBegin _ => true
    | _ => false)

/-- The step from `m` to `m'` is a step of the started context `[0]` at
which it begins its first atomic statement: the trace before it holds no
begin of that context's, and the trace after it does. -/
def BeginsAtomic (env : Env) (m m' : Machine SourcePt) : Prop :=
  stepBy firstCaseCode env m [0] = some m' ∧
    m.trace.toList.any (isAtomicBeginOf [0]) = false ∧
    m'.trace.toList.any (isAtomicBeginOf [0]) = true

/-- The first schedule, at the started context's begin step: after it the
state of the object the statement names holds 0, the root context's atomic
statement has not taken effect, and the started context's next step waits
at its statement. -/
def ChildWaitsAtZero (env : Env) (m m' : Machine SourcePt) : Prop :=
  BeginsAtomic env m m' ∧ m'.trace.toList.any (isAtomicEffectOf []) = false ∧
    ∃ o, AtAtomic m' [0] o ∧ StateHolds m' o 0 ∧
      stepStrand firstCaseCode env m' [0] = .stop (.waits (.atomic o))

/-- The second schedule, at the started context's begin step: before it the
root context's atomic statement has taken effect, and the state of the
object the started context's statement names holds 1 before the step and
after it. -/
def ChildBeginsAtOne (env : Env) (m m' : Machine SourcePt) : Prop :=
  BeginsAtomic env m m' ∧ m.trace.toList.any (isAtomicEffectOf []) = true ∧
    ∃ o, AtAtomic m' [0] o ∧ StateHolds m o 1 ∧ StateHolds m' o 1

/-- Two schedules of the first case are reachable with every order open,
and they are two executions: (a) the started context begins its atomic
statement while the state is 0 and waits there (`ChildWaitsAtZero`); (b) the
root context's atomic statement has set the state to 1 before the started
context begins its own (`ChildBeginsAtOne`); and, in every order of the
inputs, no machine comes after both a step of (a) and a step of (b), so no
execution passes both. -/
def FirstCaseReachable : Prop :=
  (∃ m m' : Machine SourcePt, Reaches firstCaseCode firstCaseEnv (Machine.start firstCaseCode) m ∧
      ChildWaitsAtZero firstCaseEnv m m') ∧
    (∃ m m' : Machine SourcePt, Reaches firstCaseCode firstCaseEnv (Machine.start firstCaseCode) m ∧
      ChildBeginsAtOne firstCaseEnv m m') ∧
    ∀ (env : Env) (a a' b b' n : Machine SourcePt),
      Reaches firstCaseCode env (Machine.start firstCaseCode) a → ChildWaitsAtZero env a a' →
      Reaches firstCaseCode env (Machine.start firstCaseCode) b → ChildBeginsAtOne env b b' →
      Reaches firstCaseCode env a' n → Reaches firstCaseCode env b' n → False

/-- No execution of the first case, in any order of its inputs, has a stuck
strand or a race: what SAFE-1 and SAFE-3 state of an accepted program, of
this one. `SafeRuns` reads every execution under `env.unordered`, which
opens every order and reports no exhaustion, for every host outcome, input
value and overlap choice `env` gives. -/
def FirstCaseSafe : Prop :=
  ∀ env, SafeRuns firstCaseCode env

/-- The stop of an execution that [EXEC-8] names, with no further step and no
end: no strand steps, the execution has not ended, and every strand that has
not completed waits, at least one of them, for an atomic statement or for
another strand, none for a host outcome. -/
def AllWait {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) : Prop :=
  Final c env m ∧ m.ended = none ∧
    (∃ s w, w ≠ Wait.host ∧ stepStrand c env m s = .stop (.waits w)) ∧
    ∀ st ∈ m.strands, st.completed = true ∨
      ∃ w, w ≠ Wait.host ∧ stepStrand c env m st.id = .stop (.waits w)

/-- No execution of the first case, in any order of its inputs, reaches the
stop in which every strand that has not completed waits (`AllWait`). This
says nothing of strands that wait on one another while another strand still
steps, nor of any other program, of which the language promises no freedom
from deadlock. It follows from `FirstCaseEnds`. -/
def FirstCaseNoStall : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches firstCaseCode env.unordered (Machine.start firstCaseCode) m →
      ¬ AllWait firstCaseCode env.unordered m

/-- Whether an event is the end of life of object `o`. -/
def isEndOfLifeOf (o : ObjId) (e : Event) : Bool :=
  match e.kind with
  | .endOfLife o' _ => o' == o
  | _ => false

/-- Whether an event is the end of a handle of object `o`. -/
def isHandleEndOf (o : ObjId) (e : Event) : Bool :=
  match e.kind with
  | .handleEnd o' => o' == o
  | _ => false

/-- Whether a trace ends the execution, and each object it creates has an end
of life after every end of a handle of it and before the end of the
execution [EXEC-2]. -/
def lifeEndsBeforeEnd (t : List Event) : Bool :=
  match t.findIdx? (fun e => e.kind == .ended) with
  | none => false
  | some k =>
    t.all fun x =>
      match x.kind with
      | .create o =>
        match t.findIdx? (isEndOfLifeOf o) with
        | some l => l < k && (t.drop l).all fun y => !isHandleEndOf o y
        | none => false
      | _ => true

/-- Every execution of the first case, in any order of its inputs, that
reaches a machine at which no source steps, and that the host did not end
by terminating it, has ended there with status 0, and its trace has the
shared object's end of life after every end of a handle of it and before the
end of the execution [EXEC-2, EXEC-8]. It says nothing of an execution the
host terminates: the host may terminate it at any point, and the status it
ends with is the host's [HOST-2]. -/
def FirstCaseEnds : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches firstCaseCode env.unordered (Machine.start firstCaseCode) m →
      Final firstCaseCode env.unordered m → m.endedByHost = false →
        m.ended = some [(.owned (exitStatusValue 0))] ∧ lifeEndsBeforeEnd m.trace.toList = true

/-- Every fair execution of the first case with every order of its inputs
open and no exhaustion (`env.unordered`) passes a machine whose shared
object's state holds 1 and a later one whose state holds 2, then ends with
status 0, and its trace holds the events of `firstCaseOrder` in that order
[WAIT-2, WAIT-3, SHARE-3, EXEC-2]. An atomic statement's event carries no
value, so the values are read from the stores. The end of life of the shared
object before the end says that every handle of it ended first. It speaks
only of executions the host never terminates: the host may terminate an
execution at any point, with a status of its own [HOST-2]. -/
def FirstCaseProgress : Prop :=
  ∀ (env : Env) (ms : Nat → Machine SourcePt) (sched : Nat → StepSource),
    ms 0 = Machine.start firstCaseCode → Fair firstCaseCode env.unordered ms sched →
    (∀ n, (ms n).endedByHost = false) →
    ∃ (i j n : Nat) (o : ObjId), i < j ∧ j < n ∧
      StateHolds (ms i) o 1 ∧ StateHolds (ms j) o 2 ∧
      (ms n).ended = some [(.owned (exitStatusValue 0))] ∧
      eventsInOrder (ms n).trace.toList firstCaseOrder = true

/-- The value of the guard of strand `s`'s begun atomic statement at `m`: its
test on the state then and on the words it has read, as `atomicStep` takes
it; `none` where the strand is at no atomic statement or the test is not
defined. -/
def guardValue {P : Type} (m : Machine P) (s : StrandId) : Option Bool :=
  match m.strand? s with
  | some st =>
    match st.mode with
    | .atomic o h seen _ =>
      match evalTest (h.held o) (h.test (seen.map (·.1))) m.store [] with
      | .ok (b, _) => some b
      | .error _ => none
    | _ => none
  | none => none

/-- Across every step of the root context `[]` of an execution of `c`, in any
order of its inputs, a started context `[0]` that waits at its atomic
statement on `o` keeps its record, and every binding of each of its frames'
activations keeps its value; where the step writes or consumes the state of
`o`, the guard of that statement goes from false to true. -/
def WaitingChildKept {C P : Type} [Code C P] (c : C) : Prop :=
  ∀ (env : Env) (m m' : Machine P) (o : ObjId),
    Reaches c env.unordered (Machine.start c) m → AtAtomic m [0] o →
    stepBy c env.unordered m [] = some m' →
    m'.strand? [0] = m.strand? [0] ∧
    (∀ ch, m.strand? [0] = some ch → ∀ f ∈ ch.frames, ∀ name,
      m'.store.root? (.binding f.act name) = m.store.root? (.binding f.act name)) ∧
    ((∃ e ∈ stepEvents m m', ∃ a, e.kind = .access a ∧ a.writes = true ∧ a.place.root = .state o) →
      guardValue m [0] = some false ∧ guardValue m' [0] = some true)

/-- An execution of `c` under `env` reaches such a step: the started context
`[0]`, with `k` frames, waits at its atomic statement on `o` with its guard
false, and the root context's step writes the state of `o` and makes the
guard true. -/
def WaitingChildMet {C P : Type} [Code C P] (c : C) (env : Env) (k : Nat) : Prop :=
  ∃ (m m' : Machine P) (o : ObjId),
    Reaches c env (Machine.start c) m ∧ AtAtomic m [0] o ∧ stepBy c env m [] = some m' ∧
    (∃ e ∈ stepEvents m m', ∃ a, e.kind = .access a ∧ a.writes = true ∧ a.place.root = .state o) ∧
    guardValue m [0] = some false ∧ guardValue m' [0] = some true ∧
    ∃ ch, m.strand? [0] = some ch ∧ ch.frames.length = k

/-- `WaitingChildKept` of the first case: its root context's steps keep the
context it started, waiting at its guard, and its write of the shared state
makes that guard true. -/
def FirstCaseWaitingChildKept : Prop := WaitingChildKept firstCaseCode

/-- `WaitingChildMet` of the first case: one execution reaches the root
context's write while the started context, in its one frame, waits at its
guard. -/
def FirstCaseWaitingChildMet : Prop := WaitingChildMet firstCaseCode firstCaseEnv 1

end Kernel
