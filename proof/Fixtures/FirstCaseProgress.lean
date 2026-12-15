import Whitefoot.FirstCaseProgress
import Fixtures.BoundContextSchedules

/-!
# A control of the first case's progress

`FirstCaseProgress` says that every fair execution of the first concurrent
case ends with status 0 after the shared state held 1 and then 2. Its
control is the same program with one statement more, `let early = pending;`
between the starting call and the root context's atomic statement. That
statement names `pending`, so WAIT-3 puts the join of the started context
before it, and so before the root context's write: the started context waits
at its guard for a write that comes only after the join, and the root
context waits at the join for the started context. The rows derive that join
from the source, as they derive the first case's; no row is written by hand.

The guards check, natively, that the variant's literal tree is the one the
model's judgment derives from its bytes, that chapter 12's views pass it as
they pass the first case, and that the interpreter's execution stops with
the root context waiting at the join, the started context at its atomic
statement, and no atomic effect of the root context. The variant is built
as a literal, as the first case is, so that the kernel can follow it too.

Two kernel theorems walk every interleaving of the variant (`walk`,
`Walk.lean`) with the code, environment, test at each machine, carried phase
and number of steps of the first case's walk (`FirstCaseWalk.lean`), and
differ in the test where no strand has a step alone. With the first case's
test, the one its progress reads, the walk is false
(`earlyJoin_progress_walk_false`); with the test that the execution has not
ended, the root context waits at the join, the started context waits at its
atomic statement and the root context's atomic statement never took effect,
it is true (`earlyJoin_stops_walk`). So every interleaving of the variant
stops there, and the first walk is false for its test where no strand has a
step: that test tells the variant's ends from the first case's.
-/

namespace FirstCaseProgressProbe

open Kernel

/-- The first case's lines with `let early = pending;` after the starting
call. -/
def earlyJoinLines : List String := [
  "fn wait_until_set(cell: Shared<u64>) -> result: unit pure waits {",
  "  doc \"Waits for the starter to set the cell before completing.\";",
  "  atomic value = &cell when value^ != 0_u64 {",
  "    set value^ = 2_u64;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  doc \"Joins the started context before setting the cell its guard waits for.\";",
  "  let cell = shared_new::<u64>(value: 0_u64);",
  "  for @once (index in 0_u64..1_u64) {",
  "    let handle = shared_share::<u64>(shared: &cell);",
  "    let pending = spawn wait_until_set(cell: move handle);",
  "    let early = pending;",
  "    atomic value = &cell {",
  "      set value^ = 1_u64;",
  "    }",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

/-- The variant's bytes, as a literal. -/
def earlyJoinBytes : Bytes := nats% linesBytes earlyJoinLines

/-- The items of the variant's derivation tree, as a literal. -/
def earlyJoinItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes earlyJoinLines))

/-- The variant's derivation tree. -/
def earlyJoinTree : Tree := .node "program" (CTree.toTreeList earlyJoinItems)

/-- The variant as the views and the rows read it. -/
def earlyJoinSource : Source := readSource earlyJoinTree

/-- The variant's code: the construct table's rows over its source, with the
first case's parameters. -/
def earlyJoinCode : SourceCodeK := { source := earlyJoinSource, params := firstCaseParams }

-- The literal bytes are the lines', and the literal tree is the tree the
-- model's judgment derives from them.
#guard earlyJoinBytes == linesBytes earlyJoinLines
#guard match judgeRecord .source earlyJoinBytes with
  | .derived t _ => Tree.same t earlyJoinTree
  | _ => false

-- Chapter 12's views pass the variant, as they pass the first case.
#guard sourceRejections firstCaseParams earlyJoinSource firstCaseTyping == []

-- The execution stops: the root context waits at the join of the started
-- context, which waits at its atomic statement, and the root context's
-- atomic statement never took effect.
#guard match Kernel.run earlyJoinCode firstCaseEnv 2000 with
  | .stopped stops m =>
    m.ended.isNone && stops.any (fun (s, x) => s == [] && x == .waits (.join [0])) &&
      stops.any (fun (s, x) => s == [0] && (match x with
        | .waits (.atomic _) => true
        | _ => false)) &&
      !(m.trace.toList.any (isAtomicEffectOf []))
  | _ => false

-- The first case's own execution ends with status 0: the variant differs
-- from it only in the statement that moves the join.
#guard match Kernel.run firstCaseCode firstCaseEnv 2000 with
  | .ended h _ => h == .owned (exitStatusValue 0)
  | _ => false

/-! ## Every interleaving of the variant -/

/-- Whether a strand's next step waits at the join of the started context. -/
def stepWaitsAtJoin : StrandStep SourcePt → Bool
  | .stop (.waits (.join [0])) => true
  | _ => false

/-- Whether a strand's next step waits at an atomic statement. -/
def stepWaitsAtAtomic : StrandStep SourcePt → Bool
  | .stop (.waits (.atomic _)) => true
  | _ => false

/-- The test where no strand has a step: the execution has not ended, the
root context waits at the join of the started context, which waits at its
atomic statement, and the root context's atomic statement never took
effect. -/
def stoppedAtJoinAndGuard (_ : Nat) (m : Machine SourcePt) : Bool :=
  m.ended.isNone &&
    stepWaitsAtJoin (stepStrand earlyJoinCode firstCaseEnv.unordered m []) &&
    stepWaitsAtAtomic (stepStrand earlyJoinCode firstCaseEnv.unordered m [0]) &&
    !(m.trace.toList.any (isAtomicEffectOf []))

/-- The variant's walk with the first case's test where no strand has a step
is false. -/
theorem earlyJoin_progress_walk_false :
    walk earlyJoinCode firstCaseEnv.unordered (envFree earlyJoinCode) firstCasePhase
      firstCaseEndsWell firstCaseWalkSteps 0 (Machine.start earlyJoinCode) = false := by
  decide +kernel

/-- The same walk with the test that both contexts wait and the root
context's atomic statement never took effect is true. -/
theorem earlyJoin_stops_walk :
    walk earlyJoinCode firstCaseEnv.unordered (envFree earlyJoinCode) firstCasePhase
      stoppedAtJoinAndGuard firstCaseWalkSteps 0 (Machine.start earlyJoinCode) = true := by
  decide +kernel

#standard_axioms_only FirstCaseProgressProbe.earlyJoin_progress_walk_false
  FirstCaseProgressProbe.earlyJoin_stops_walk

end FirstCaseProgressProbe
