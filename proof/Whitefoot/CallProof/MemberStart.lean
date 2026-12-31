module

public import Whitefoot.SourceLaunches
public import Whitefoot.CallProof.Launches
public import Whitefoot.ConcurrencyProof.LateSteps
public import Whitefoot.RowCover

/-! # A taken member's first frame and store [PAR-1, WAIT-2] -/

@[expose] public section


namespace Kernel.CallProof

open EndOf ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P}
  {p j : Nat} {st : Strand P} {g : Frame P} {members : List (P × List (String × Held))}
  {cells : List Cell} {next : P} {y : StrandId} {k : MemberKey}

theorem MemberLaunch.running (L : MemberLaunch c env ms p j st g members cells next y k) :
    ∃ fs store evs, Launch.Running c env (ms j) st g fs store evs (.overlap members cells next) := by
  obtain ⟨here, pend, mode, ⟨fs, frames⟩, store, evs, row⟩ := L.site
  obtain ⟨_, _, hs⟩ := stepBy_next L.begins.begins.step
  obtain ⟨live, ⟨st', here', active⟩, room⟩ := stepStrand_next_shape hs
  obtain rfl := Option.some.inj (here.symm.trans here')
  exact ⟨fs, store, evs, live, here, active, room, pend, mode, frames, row⟩

/-- No scheduling assumption. The frame is runnable as soon as the
launch finishes, even when a sibling takes the next step. -/
theorem MemberLaunch.first (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (more : j + 1 < p) :
    FirstRuns c env ms j (y, 0) (j + 1) := by
  obtain ⟨_, _, _, ready⟩ := L.running
  have ok := Launch.reachedValid (run.started (Nat.le_of_lt L.begins.lt))
  have left := Launch.takenExact ready L.choice L.begins.begins.step
  have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some ready.lookup)).1
    (List.getElem?_eq_getElem L.index)
  obtain ⟨_, step⟩ := run.2 _ more
  refine ⟨Nat.lt_succ_self _, ⟨_, _, _, ⟨run.started L.begins.lt, LateSteps.goingBefore step, child,
    rfl, rfl, [], rfl⟩, ?_⟩, fun _ _ _ _ gt less => by omega⟩
  exact congrArg (fun z => (z, 0)) L.id.symm

/-- A strand has only one first activation. Recover the launch and
member index even when it was found at a different endpoint. -/
theorem MemberLaunch.same (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) {i st' g' members' cells' next' k'}
    (R : MemberLaunch c env ms p i st' g' members' cells' next' y k') :
    i = j ∧ st' = st ∧ g' = g ∧ members' = members ∧ cells' = cells ∧ next' = next ∧ k' = k := by
  obtain ⟨time, id_, frame⟩ := begins_once run R.begins.begins R.begins.lt L.begins.begins L.begins.lt
  subst i g'
  have look := R.site.1
  rw [id_] at look
  have eq := Option.some.inj (look.symm.trans L.site.1)
  subst st'
  obtain ⟨_, _, _, _, _, _, row⟩ := L.site
  obtain ⟨_, _, _, _, _, _, other⟩ := R.site
  rw [row] at other
  cases other
  have index : k'.index = k.index := by
    have h := R.id.symm.trans L.id
    simpa using h
  have org := R.origin.trans L.origin.symm
  have count := R.count.trans L.count.symm
  have taken := R.begins.taken.trans L.begins.taken.symm
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases k
  cases k'
  rw [MemberKey.mk.injEq]
  exact ⟨org, count, index, taken⟩

section
variable {code : Started SiteCode} {path : Nat → Machine SourcePt} {parent : Strand SourcePt}
  {frame : Frame SourcePt} {entries : List (SourcePt × List (String × Held))} {pc : SourcePt}

/-- For source sites the row finishes immediately and copies are
installed alongside the arguments. Outside the new bindings the store agrees with the launch store. -/
theorem MemberLaunch.installed (L : MemberLaunch code env path p j parent frame entries cells pc y k) :
    Launch.Installed (path j) (path (j + 1)) frame.origin true entries (Launch.copies cells) (path j).store := by
  obtain ⟨fs, store, evs, ready⟩ := L.running
  have row := ready.row
  obtain ⟨_, _, _, _, finish⟩ := SiteCode.launch_row (c := code.code) row
  change execRow parent.reach (Code.rowAt code.code frame.point frame.act) (path j).store [] = _ at row
  rw [finish] at row
  change RowResult.ok (path j).store [] (.overlap entries cells pc) = _ at row
  cases row
  have ok := Launch.reachedValid L.begins.begins.running.1
  have left := Launch.takenExact ready L.choice L.begins.begins.step
  have lookup := left.parentAt (List.mem_of_find?_eq_some ready.lookup) rfl
  exact (Launch.takenLaunch ok ready L.choice L.begins.begins.step lookup rfl).1

theorem MemberLaunch.argument (L : MemberLaunch code env path p j parent frame entries cells pc y k)
    (name : String) (apart : ∀ arg ∈ Launch.copies cells, arg.1 ≠ name) :
    (path (j + 1)).store.root? (.binding (y, 0) name) =
      (bindArgs {} (y, 0) (entries[k.index]'L.index).2).root? (.binding (y, 0) name) := by
  have h := L.installed.argsAll k.index _ (List.getElem?_eq_getElem L.index) name apart
  have id_ := L.id
  subst y
  exact h

end
end Kernel.CallProof
