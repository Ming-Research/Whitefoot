module

public import Whitefoot.ThirdCaseProof.Scan

/-! Each comparison prefix identifies its own suffix of the checked run.
Thus every reachable prefix inherits the checks at its current machine. -/

@[expose] public section

namespace Kernel.HeapCase

variable {l : Linked} {env : Env} {start : EntryStart} {m n : M} {tail run : List M}

theorem rootCheck_sound (h : rootCheck m = true) (start : EntryStart) :
    Solo (extend start m) ∧ (extend start m).originOf [] = [] ∧ RootTrace (extend start m) := by
  simp only [rootCheck, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨strands, origin⟩, events⟩ := h
  refine ⟨⟨?_, ?_⟩, origin, ?_⟩
  · intro s ne
    apply List.find?_eq_none.mpr
    intro st mem
    have root := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp strands st mem)).1
    simp [root, ne]
  · intro st here
    have mem : st ∈ m.strands := List.mem_of_find?_eq_some here
    have mode := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp strands st mem)).2
    cases eq : st.mode <;> simp [eq] at mode ⊢
  · simp only [RootTrace, extend, Array.toList_append, List.all_append, events, Bool.and_true]
    simp [initialEvents]

/-- The scan has already consumed one unit for this machine. -/
theorem scan_step {k : Nat} {prev : List M} (args : start.args = [])
    (checked : scan l env start.act.2 (k+1) m prev = some run) :
    Solo (extend start m) ∧ RootTrace (extend start m) ∧ Ready l env (extend start m) ∧
    ((m.ended.isSome ∧ run = m :: prev ∧ advance l env (extend start m) = none) ∨
      (m.ended = none ∧ ∃ next, advance l env (extend start m) = some (extend start next) ∧
        scan l env start.act.2 k next (m :: prev) = some run)) := by
  rw [scan] at checked
  split at checked
  · rename_i root
    obtain ⟨solo, origin, trace⟩ := rootCheck_sound root start
    refine ⟨solo, trace, ?_⟩
    split at checked
    · rename_i ended
      refine ⟨Or.inl ended, Or.inl ⟨ended, (Option.some.inj checked).symm, ?_⟩⟩
      cases he : m.ended with
      | none => simp [he] at ended
      | some vs => simp [advance, stepStrand, show (extend start m).ended = some vs from he]
    · rename_i live
      split at checked
      · rename_i x es step
        split at checked
        · rename_i good
          obtain ⟨valid, order⟩ := Bool.and_eq_true_iff.mp good
          have real := extend_step args valid step
          refine ⟨Or.inr ⟨origin, _, _, real, of_decide_eq_true order⟩,
            Or.inr ⟨by simpa using live, commit x es, ?_, checked⟩⟩
          simp only [advance, real, extend_commit]
        · cases checked
      · cases checked
  · cases checked

theorem prefix_scan (args : start.args = []) (full : comparison l env start = some run)
    (p : Prefix l env start m tail) :
    ∃ k x xs, tail.length + k + 1 = 100 ∧ m = extend start x ∧ tail = xs.map (extend start) ∧
      scan l env start.act.2 (k+1) x xs = some run := by
  induction p with
  | initial => exact ⟨99, _, [], rfl, (extend_base l start).symm, rfl, full⟩
  | more pre next ih =>
    obtain ⟨k, x, xs, len, rfl, rfl, checked⟩ := ih
    rcases (scan_step args checked).2.2.2 with ⟨_, _, stopped⟩ | ⟨_, y, actual, rest⟩
    · rw [stopped] at next
      cases next
    · cases k with
      | zero => cases rest
      | succ k =>
        exact ⟨k, y, x :: xs, by simp only [List.length_cons]; omega,
          Option.some.inj (next.symm.trans actual), rfl, rest⟩

theorem prefix_properties (args : start.args = []) (full : comparison l env start = some run)
    (p : Prefix l env start m tail) :
    tail.length ≤ 100 ∧ Solo m ∧ Ready l env m ∧ RootTrace m := by
  obtain ⟨k, x, xs, len, rfl, _, checked⟩ := prefix_scan args full p
  obtain ⟨solo, trace, ready, _⟩ := scan_step args checked
  exact ⟨by omega, solo, ready, trace⟩

end Kernel.HeapCase

namespace Kernel
open HeapCase

theorem thirdCaseNeverStuck : ThirdCaseNeverStuck := by
  intro env allowed start _ args
  obtain ⟨run, full⟩ := Option.isSome_iff_exists.mp (comparison_complete allowed args)
  refine ⟨linkedProgram env.inputs, link_program env.inputs, ?_⟩
  intro m reach
  obtain ⟨xs, p⟩ := compareReach (fun _ _ h => (prefix_properties args full h).2.1) reach
  exact p.safe fun _ _ h =>
    let props := (prefix_properties args full h).2
    ⟨props.1, props.2.1⟩

theorem thirdCaseRaceFree : ThirdCaseRaceFree := by
  intro env allowed start _ args
  obtain ⟨run, full⟩ := Option.isSome_iff_exists.mp (comparison_complete allowed args)
  refine ⟨linkedProgram env.inputs, link_program env.inputs, ?_⟩
  intro m reach
  obtain ⟨xs, p⟩ := compareReach (fun _ _ h => (prefix_properties args full h).2.1) reach
  exact p.raceFree fun _ _ h => (prefix_properties args full h).2.2.2

theorem thirdCaseProgress : ThirdCaseProgress := by
  intro env allowed start _ args
  obtain ⟨run, full⟩ := Option.isSome_iff_exists.mp (comparison_complete allowed args)
  refine ⟨linkedProgram env.inputs, link_program env.inputs, 100 + 1, ?_⟩
  intro m tail ex
  have p := compareExecution (fun _ _ h => (prefix_properties args full h).2.1) ex
  exact p.progress (bound := 100) fun _ _ h =>
    let props := prefix_properties args full h
    ⟨props.1, props.2.1, props.2.2.1⟩

#print axioms thirdCaseNeverStuck
#print axioms thirdCaseRaceFree
#print axioms thirdCaseProgress

end Kernel
