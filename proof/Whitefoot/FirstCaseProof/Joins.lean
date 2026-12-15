import Whitefoot.FirstCase

/-!
# The first case's join, by the kernel's evaluation

WAIT-3 places the join of `pending`, the starting call `main` binds, at the
end of the counted loop's body: after the root context's atomic statement
and before the loop's update. These theorems check, by the kernel's own
evaluation of the rows of `firstCaseCode`, where that join is and that it is
the only one the rows' first steps make:

- the atomic statement's block ends at the statement's completion (phase 7),
  which goes to its edge (phase 8), and that edge goes to the join point of
  `pending` (`firstCase_atomic_edge`);
- the join point joins `pending` and goes to phase 6, whose edge ends the
  scope of `pending` and `handle` and goes to the counted loop's update
  (`firstCase_join_row`);
- over every statement position of both functions and phases 0 to 9, the
  only point whose row's first control, after the writes that come first,
  joins is that join point (`firstCase_join_scan`);
- neither function starts a call as a whole statement
  (`firstCase_no_whole_starts`).

That the last two together cover every row of the code is a reading of
`sourceRowWith` (`Rows.lean`), which no theorem states: a `joinOne` is made
only by its arm for phase 5, a row whose first control the scan reads at
every position; a `join` is made only by `returnWith` when `startsWhole`
holds of the function's body, which it does not here, also where a
continuation reaches it, which the scan does not read; and the rows of an
activation other than the root's first differ from those the scan reads
only in their places.
-/

namespace Kernel

/-- The control a row ends with when the only steps before it are writes. -/
def Row.control? {P : Type} : Row P → Option (Control P)
  | .finish c => some c
  | .write _ _ r => r.control?
  | _ => none

/-- Whether a row's first control, after the writes that come first, joins:
one started context or every one. -/
def Row.joinsFirst {P : Type} (r : Row P) : Bool :=
  match r.control? with
  | some (.join _) | some (.joinOne _ _) => true
  | _ => false

/-- The row at a point of the first case, for the root context's first
activation. -/
def firstCaseRow (q : SourcePt) : Row SourcePt := Code.rowAt firstCaseCode q ([], 0)

/-- The binding `pending` of the root context's first activation. -/
def firstCasePending : Place := Place.binding ([], 0) (binderName "pending" [1, 0, 1])

/-- The points of a code, at every statement position of a source's
functions and phases 0 to 9, whose row for the root context's first
activation joins first. -/
def joinPointsOf {C : Type} [Code C SourcePt] (c : C) (src : Source) : List SourcePt :=
  src.fns.flatMap fun f => f.positions.flatMap fun p =>
    (List.range 10).filterMap fun ph =>
      let q : SourcePt := { fn := f.name, pos := p, phase := ph }
      if (Code.rowAt c q ([], 0)).joinsFirst then some q else none

/-- The points of the first case's code, at every statement position of
both functions and phases 0 to 9, whose row joins first. -/
def firstCaseJoinPoints : List SourcePt := joinPointsOf firstCaseCode firstCaseSource

/-- The atomic statement of `main` at `[1, 0, 2]` completes into the join
point of `pending`: its block's last statement goes to the statement's end
(phase 7), whose row completes the statement and goes to its edge
(phase 8), and the edge goes to phase 5 of the starting call at
`[1, 0, 1]`, the statement's successor. -/
theorem firstCase_atomic_edge :
    ((firstCaseSource.fn? "main").bind fun f => (posInfo f [1, 0, 2, 0, 0]).map (·.next)) =
        some (some (([1, 0, 2], 7), [])) ∧
      (match firstCaseRow { fn := "main", pos := [1, 0, 2], phase := 7 } with
        | .finish (.atomicEnd next) => next == ({ fn := "main", pos := [1, 0, 2], phase := 8 } : SourcePt)
        | _ => false) = true ∧
      ((firstCaseSource.fn? "main").bind fun f => (posInfo f [1, 0, 2]).map (·.next)) =
        some (some (([1, 0, 1], 5), [])) ∧
      (match (firstCaseRow { fn := "main", pos := [1, 0, 2], phase := 8 }).control? with
        | some (.goto next) | some (.scopeExit _ _ next) => next == ({ fn := "main", pos := [1, 0, 1], phase := 5 } : SourcePt)
        | _ => false) = true := by
  decide +kernel

/-- The join point of `pending` joins it and goes to phase 6, whose edge
ends the scope of `pending` and `handle`, releases nothing, and goes to
phase 3 of the `for` statement at `[1]`, its update. -/
theorem firstCase_join_row :
    (match firstCaseRow { fn := "main", pos := [1, 0, 1], phase := 5 } with
      | .finish (.joinOne dest next) => dest == firstCasePending && next == ({ fn := "main", pos := [1, 0, 1], phase := 6 } : SourcePt)
      | _ => false) = true ∧
    (match firstCaseRow { fn := "main", pos := [1, 0, 1], phase := 6 } with
      | .finish (.scopeExit ends [] next) =>
        ends == [Root.binding ([], 0) (binderName "pending" [1, 0, 1]), Root.binding ([], 0) (binderName "handle" [1, 0, 0])] &&
          next == ({ fn := "main", pos := [1], phase := 3 } : SourcePt)
      | _ => false) = true ∧
    ((firstCaseSource.fn? "main").bind fun f => (posInfo f [1]).map (·.stmt.prod)) = some "for_stmt" := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Over every statement position of both functions of the first case and
phases 0 to 9, the only point whose row's first control joins is the join
point of `pending`. That this scan and `firstCase_no_whole_starts` together
cover every row that can join is a reading of `sourceRowWith`, which no
theorem states (the module's doc). -/
theorem firstCase_join_scan : firstCaseJoinPoints = [{ fn := "main", pos := [1, 0, 1], phase := 5 }] := by
  decide +kernel

/-- The first case's functions are `wait_until_set` and `main`, and neither
starts a call as a whole statement, so no return joins every context its
activation started [WAIT-3]. That a `join` is made only where `startsWhole`
holds is a reading of `sourceRowWith`, which no theorem states (the
module's doc). -/
theorem firstCase_no_whole_starts :
    firstCaseSource.fns.map (fun f => (f.name, startsWhole f.body)) = [("wait_until_set", false), ("main", false)] := by
  decide +kernel

end Kernel
