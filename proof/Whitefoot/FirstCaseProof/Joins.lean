import Whitefoot.FirstCase
import Whitefoot.SourceRowsProof

/-!
# The first case's join, by the kernel's evaluation

WAIT-3 places the join of `pending`, the starting call `main` binds, at the
end of the counted loop's body: after the root context's atomic statement
and before the loop's update. The kernel evaluates the rows of
`firstCaseCode` to check where that join is:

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

`firstCase_rows_join_only` proves that the two scans cover every row of the
code, including its continuations and the rows of every activation. The
construct rows' join conditions come from `sourceRowWith_joins`.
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
ends the scope of `pending` and `handle`, releases `pending`, and goes to
phase 3 of the `for` statement at `[1]`, its update. -/
theorem firstCase_join_row :
    (match firstCaseRow { fn := "main", pos := [1, 0, 1], phase := 5 } with
      | .finish (.joinOne dest next) => dest == firstCasePending && next == ({ fn := "main", pos := [1, 0, 1], phase := 6 } : SourcePt)
      | _ => false) = true ∧
    (match firstCaseRow { fn := "main", pos := [1, 0, 1], phase := 6 } with
      | .finish (.scopeExit ends [(owed, _)] next) =>
        owed == firstCasePending &&
        ends == [Root.binding ([], 0) (binderName "pending" [1, 0, 1]), Root.binding ([], 0) (binderName "handle" [1, 0, 0])] &&
          next == ({ fn := "main", pos := [1], phase := 3 } : SourcePt)
      | _ => false) = true ∧
    ((firstCaseSource.fn? "main").bind fun f => (posInfo f [1]).map (·.stmt.prod)) = some "for_stmt" := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Over every statement position of both functions of the first case and
phases 0 to 9, the only point whose row's first control joins is the join
point of `pending`. See `firstCase_rows_join_only` for the scan's coverage
of `joinOne`. -/
theorem firstCase_join_scan : firstCaseJoinPoints = [{ fn := "main", pos := [1, 0, 1], phase := 5 }] := by
  decide +kernel

/-- The first case's functions are `wait_until_set` and `main`, and neither
starts a call as a whole statement. `firstCase_rows_join_only` uses this
fact to exclude a `join` of every context an activation started [WAIT-3]. -/
theorem firstCase_no_whole_starts :
    firstCaseSource.fns.map (fun f => (f.name, startsWhole f.body)) = [("wait_until_set", false), ("main", false)] := by
  decide +kernel

/-- The fuel of `positionsIn` suffices when every block left at zero fuel
is empty. -/
private def positionFuelSuffices : Nat → List Tree → Bool
  | 0, ss => ss.isEmpty
  | fuel + 1, ss => ss.all fun s => (blocksOf s).all (positionFuelSuffices fuel)

private theorem indexed_mem_zip {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : (i, x) ∈ (List.range xs.length).zip xs := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have bound : i < ((List.range xs.length).zip xs).length := by simpa
  have mem := List.getElem_mem bound
  simpa [List.getElem_zip] using mem

private theorem stmtAt_mem_positionsIn (fuel : Nat) (ss : List Tree) (b pos : SPos) {s : Tree}
    (covered : positionFuelSuffices fuel ss = true) (found : stmtAt ss pos = some s) :
    b ++ pos ∈ positionsIn fuel ss b := by
  induction fuel generalizing ss b pos with
  | zero =>
    have empty : ss = [] := by cases ss <;> simp_all [positionFuelSuffices]
    subst ss
    cases pos with
    | nil => simp [stmtAt] at found
    | cons i tail => cases tail <;> simp [stmtAt] at found
  | succ fuel ih =>
    simp only [positionFuelSuffices] at covered
    cases pos with
    | nil => simp [stmtAt] at found
    | cons i tail =>
      simp only [positionsIn]
      cases tail with
      | nil =>
        have get : ss[i]? = some s := found
        exact List.mem_flatMap.mpr ⟨(i, s), indexed_mem_zip get, List.mem_cons_self⟩
      | cons k rest =>
        cases hs : ss[i]? with
        | none => simp [stmtAt, hs] at found
        | some outer =>
          cases hb : (blocksOf outer)[k]? with
          | none => simp [stmtAt, hs, hb] at found
          | some block =>
            simp only [stmtAt, hs, hb] at found
            have blocks := List.all_eq_true.mp covered outer (List.mem_of_getElem? hs)
            have enough := List.all_eq_true.mp blocks block (List.mem_of_getElem? hb)
            have inside := ih block ((b ++ [i]) ++ [k]) rest enough found
            refine List.mem_flatMap.mpr ⟨(i, outer), indexed_mem_zip hs, List.mem_cons_of_mem _ ?_⟩
            exact List.mem_flatMap.mpr ⟨(k, block), indexed_mem_zip hb, by simpa [List.append_assoc] using inside⟩

private theorem firstCase_position_fuel :
    (firstCaseSource.fns.all fun f => positionFuelSuffices ((f.body.map (·.tokens.length)).sum + 1) f.body) = true := by
  decide +kernel

private theorem firstCase_position_mem {f : SourceFn} {pos : SPos} {pi : PosInfo}
    (hf : f ∈ firstCaseSource.fns) (hp : posInfo f pos = some pi) : pos ∈ f.positions := by
  have covered := List.all_eq_true.mp firstCase_position_fuel f hf
  cases found : stmtAt f.body pos with
  | none => simp [posInfo, found] at hp
  | some s =>
    exact stmtAt_mem_positionsIn _ _ [] _ covered found

/-- Every row of the first case can join only one context at a point in the
join scan, even after a read or a consumption and in any activation. -/
theorem firstCase_rows_join_only (pt : SourcePt) (act : ActId) :
    RowFinishes (fun c => match c with
      | .join _ => False
      | .joinOne _ _ => pt ∈ firstCaseJoinPoints
      | _ => True) (Code.rowAt firstCaseCode pt act) := by
  refine (sourceRowWith_joins (fun q _ => q) firstCaseParams firstCaseSource posInfo pt act).mono ?_
  intro c hc
  cases c with
  | join _ =>
    obtain ⟨f, hf, whole⟩ := hc
    have mem := List.mem_of_find?_eq_some hf
    have pair := List.mem_map_of_mem (f := fun g : SourceFn => (g.name, startsWhole g.body)) mem
    rw [firstCase_no_whole_starts, whole] at pair
    simp at pair
  | joinOne _ _ =>
    obtain ⟨f, pi, hf, hi, phase, ordinary, same⟩ := hc
    have mem := List.mem_of_find?_eq_some hf
    have name : f.name = pt.fn := by simpa using List.find?_some hf
    obtain ⟨dest, next, root⟩ := same ([], 0)
    have joins : (firstCaseRow pt).joinsFirst = true := by
      change (sourceRowWith (fun q _ => q) firstCaseParams firstCaseSource posInfo pt ([], 0)).joinsFirst = true
      rw [root]
      rfl
    have eq : ({ fn := f.name, pos := pt.pos, phase := pt.phase } : SourcePt) = pt := by
      rw [name]
      change { pt with caller := none } = pt
      rw [← ordinary]
    unfold firstCaseJoinPoints joinPointsOf
    refine List.mem_flatMap.mpr ⟨f, mem, List.mem_flatMap.mpr ⟨pt.pos, firstCase_position_mem mem hi, ?_⟩⟩
    refine List.mem_filterMap.mpr ⟨pt.phase, List.mem_range.mpr (by rw [phase]; decide), ?_⟩
    dsimp only
    rw [eq, show (Code.rowAt firstCaseCode pt ([], 0)).joinsFirst = true from joins]
    rfl
  | _ => trivial

end Kernel
