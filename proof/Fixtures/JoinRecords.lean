import Fixtures.DescribeCounterexamples
import Whitefoot.DescribeProof.Runs

/-!
# The input a join took, over two rounds of a loop

`JoinsTake.took` (`Whitefoot/DescribeStatements.lean`) says that the last
arrival of the way of a step took what the machine's record says. The way
starts where the activation stood before the step (`Reader.StartsFrom`), and
this file shows why it must: a run that reads an earlier arrival reads every
longer execution too (`Traced.later`), and `Settles` compares the entry
store, the places and the store, not what the joins took.

`took_needs_the_last_arrival` says that the statement for a way from any run
of the activation is false wherever a later arrival at a point settles from
an earlier one and their records differ. The loop below has such arrivals:
the join takes its first input in the first round and its second in the next,
while everything the state after it reads is the same in both. That a run
reads the first round's arrival is a premise of the theorem, since for the
executions of an accepted program it is what #1909 proves.
-/

namespace JoinRecords

open Kernel DescribeCounterexamples

/-- `JoinsTake.took` for a way of any length from any run of the activation. -/
def TookFromAnyRun (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ start a0 from0 last to_,
    R.Traced src s f.readAct (m :: prior) start a0 from0 →
    SymChain (R.symbolic src) (R.derives src) (fun _ _ => True) start a0 from0 (SPt.of f.point) last to_ →
    R.Run src (SPt.of f.point) last to_ →
    Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f) →
    (R.reading src m prior s f).took = last.took

theorem took_needs_the_last_arrival {R : Reader} {src : SourceProgram} {m m1 : Machine SourcePt}
    {prior more before : List (Machine SourcePt)} {s : StrandId} {f f1 : Frame SourcePt}
    {inputs : SValuation → Prop} (split : m :: prior = more ++ m1 :: before) (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) (act : f1.readAct = f.readAct) (point : f1.point = f.point)
    (read : R.Traced src s f1.readAct (m1 :: before) (SPt.of f1.point) (R.reading src m1 before s f1) inputs)
    (settles : Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs (R.reading src m1 before s f1)
      (R.reading src m prior s f))
    (differ : (R.reading src m prior s f).took ≠ (R.reading src m1 before s f1).took) :
    ¬ TookFromAnyRun R src m prior := by
  intro took
  have later := DescribeProof.traced_later read more
  rw [← split, act, point] at later
  exact differ (took s f ready arrives _ _ _ _ _ later (.nil _ _ _) (DescribeProof.traced_run later) settles)

def choosing : Source := mainWith [
  "  let n = 0_u64;",
  "  loop {",
  "    if n == 0_u64 {",
  "      let x = 1_u64;",
  "    } else {",
  "      let y = 1_u64;",
  "    }",
  "    set n = 1_u64;",
  "    let z = n;",
  "  }"]

/-- The point of `let z = n;`. -/
def after : SourcePt := { fn := "main", pos := [1, 0, 2] }

def joinNames : List String := (ReturnedOperationsProbe.sym choosing).joins.map (·.2)

def atAfter : List (ArrivalAt firstCaseStateSetting) :=
  ((arrivals choosing).filter (·.1 == after.pos)).map (·.2)

/-- What an arrival holds at each root of the state there. -/
def seen (a : ArrivalAt firstCaseStateSetting) : List (String × Option Place × Option Held) :=
  ((stateAt (ReturnedOperationsProbe.sym choosing) firstCaseDerives (SPt.of after)).map fun st =>
    st.roots.map fun r => (r.1, a.place r.1, (a.place r.1).bind a.store.get?)).getD []

/-- Whether two arrivals hold the same at every root of the state. -/
def alike (a b : ArrivalAt firstCaseStateSetting) : Bool :=
  !(seen a).isEmpty && (seen a).length == (seen b).length &&
    ((seen a).zip (seen b)).all fun ((r, p, h), (r', p', h')) => r == r' && p == p' && h.isSome && sameHeld h h'

-- The state is alike in the first two rounds, and the join took another input.
#guard joinNames.length == 1
#guard
  match atAfter with
  | a :: b :: _ => alike a b && joinNames.map a.took == [some 0] && joinNames.map b.took == [some 1]
  | _ => false

-- Nothing the symbolic code leaves out explains the difference.
#guard ReturnedOperationsProbe.flow choosing == []

/-- For each arrival at the join, where the activation stood before it and
the input recorded. -/
def atJoin : List (SPos × List (Option Nat)) :=
  let xs := arrivals choosing
  (xs.zip (xs.drop 1)).filterMap fun ((p, _), (q, a)) =>
    if q == [1, 0, 1] then some (p, joinNames.map a.took) else none

-- The point the activation stood at last is in the arm this round took, and
-- the input recorded is that point's: from the arm of the round before, the
-- second arrival's record does not follow.
#guard atJoin.take 2 == [([1, 0, 0, 0, 0], [some 0]), ([1, 0, 0, 1, 0], [some 1])]
#guard
  let c := ReturnedOperationsProbe.sym choosing
  c.joins.map (fun j => (j.1.pos, (c.preds j.1).map (·.pos))) ==
    [([1, 0, 1], [[1, 0, 0, 0, 0], [1, 0, 0, 1, 0]])]

end JoinRecords
