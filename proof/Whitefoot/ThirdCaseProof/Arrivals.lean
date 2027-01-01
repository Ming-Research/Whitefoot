module

public import Whitefoot.ThirdCaseProof.Simulation
public import Whitefoot.DescribeProof.Runs

/-! Transfer coverage from the comparison to each execution. The last
machine added by external termination contributes no arrival. -/

@[expose] public section

namespace Kernel.HeapCase
open Prelude.LinkedPoints

variable {l : Linked} {env : Env} {start : EntryStart} {run : List M}

theorem scan_suffix {k : Nat} {prev : List M} {m : M}
    (args : start.args = []) (checked : scan l env start.act.2 (k+1) m prev = some run) :
    ∃ more, run = more ++ m :: prev := by
  induction k generalizing m prev with
  | zero =>
    rcases (scan_step args checked).2.2.2 with ⟨_, eq, _⟩ | ⟨_, _, _, rest⟩
    · exact ⟨[], eq⟩
    · cases rest
  | succ k ih =>
    rcases (scan_step args checked).2.2.2 with ⟨_, eq, _⟩ | ⟨_, n, _, rest⟩
    · exact ⟨[], eq⟩
    · obtain ⟨more, rfl⟩ := ih rest
      exact ⟨more ++ [n], by rw [List.append_assoc]; rfl⟩

def projected (l : Linked) (xs : List (Machine SourcePt)) :=
  let c := sym l
  arrivalsOf setting ValidityDigest.ofTrace c.joinOf c.preds c.opens referentBinding xs

private theorem arrivalsAt_append (xs ys : List (Machine SourcePt)) (j : Nat) (lt : j < xs.length) :
    arrivalsAt (xs ++ ys) j = arrivalsAt xs j := by
  cases j with
  | zero => rw [arrivalsAt, arrivalsAt, List.getElem?_append_left lt]
  | succ i =>
      rw [arrivalsAt, arrivalsAt, List.getElem?_append_left (show i < xs.length by omega),
      List.getElem?_append_left lt]

private theorem project_append (l : Linked) (xs ys : List (Machine SourcePt))
    {x} (h : x ∈ projected l xs) : x ∈ projected l (xs ++ ys) := by
  obtain ⟨j, hj, mem⟩ := List.mem_flatMap.mp h
  have lt := List.mem_range.mp hj
  refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by rw [List.length_append]; omega), ?_⟩
  simp only [List.getElem?_append_left lt, arrivalsAt_append xs ys j lt, DescribeProof.arrivalRecords_append xs ys j lt]
  exact mem

private theorem project_ended (l : Linked) (xs : List (Machine SourcePt))
    (nonempty : xs ≠ []) (m : Machine SourcePt) (ended : m.ended.isSome)
    {x} (h : x ∈ projected l (xs ++ [m])) : x ∈ projected l xs := by
  obtain ⟨j, hj, mem⟩ := List.mem_flatMap.mp h
  have lt := List.mem_range.mp hj
  simp only [List.length_append, List.length_cons, List.length_nil] at lt
  by_cases prev : j < xs.length
  · refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr prev, ?_⟩
    simp only [List.getElem?_append_left prev, arrivalsAt_append xs [m] j prev, DescribeProof.arrivalRecords_append xs [m] j prev] at mem
    exact mem
  · have eq : j = xs.length := by omega
    have atEnd : (xs ++ [m])[j]? = some m := by
      rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have empty : arrivalsAt (xs ++ [m]) j = [] := by
      cases j with
      | zero => exact absurd (List.length_eq_zero_iff.mp eq.symm) nonempty
      | succ i =>
        rw [arrivalsAt, atEnd]
        cases (xs ++ [m])[i]? <;> simp [stepArrivals, ended]
    simp [atEnd, empty] at mem

theorem prefix_arrival (args : start.args = []) (full : comparison l env start = some run)
    {m : M} {tail : List M} (p : Prefix l env start m tail) {x}
    (h : x ∈ arrivals l (m :: tail)) : x ∈ arrivals l (run.map (extend start)) := by
  obtain ⟨k, a, xs, _, rfl, rfl, checked⟩ := prefix_scan args full p
  obtain ⟨more, rfl⟩ := scan_suffix args checked
  change x ∈ projected l (((more ++ a :: xs).map (extend start)).reverse.map machineOf)
  rw [List.map_append, List.reverse_append, List.map_append]
  exact project_append l _ _ h

theorem execution_arrival (args : start.args = []) (full : comparison l env start = some run)
    {ms : List M} (ex : ExecutionFrom l.code env (startWith l.code start) ms)
    {x} (h : x ∈ arrivals l ms) : x ∈ arrivals l (run.map (extend start)) := by
  cases ms with
  | nil => cases ex
  | cons m tail =>
    cases compareExecution (fun _ _ p => (prefix_properties args full p).2.1) ex with
    | ordinary pre => exact prefix_arrival args full pre h
    | @terminated a b xs pre stop =>
      apply prefix_arrival args full pre
      change x ∈ projected l ((b :: a :: xs).reverse.map machineOf) at h
      rw [List.reverse_cons, List.map_append, List.map_singleton] at h
      exact project_ended l ((a :: xs).reverse.map machineOf) (by simp) (machineOf b)
        (terminate_shape stop).1 h

end Kernel.HeapCase
