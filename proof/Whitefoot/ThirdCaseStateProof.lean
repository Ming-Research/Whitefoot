module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Whitefoot.ArrayRows
import all Init.Data.String.Defs
public import Whitefoot.ThirdCaseChecks
public import Whitefoot.DescribeProof.ClauseReads.Invariants

/-! State acceptance of the heap program. The header keeps the capacity
while the append changes the length and the next slot. The callee's four
reads use its own entry requirement. -/

@[expose] public section

namespace Kernel
namespace HeapCase

set_option maxHeartbeats 4000000

private def linked := link thirdCaseSource (normal 12).inputs

private theorem present : linked.isSome := by decide +kernel

private def heap := linked.get present

private theorem linked_heap : linked = some heap :=
  (Option.some_get present).symm

private def code := sym heap

private theorem listed {α : Type} {xs : List α} {f : α → Option Bool}
    (checks : xs.filterMap f = [true]) {x : α} (mem : x ∈ xs) :
    (f x).getD true = true := by
  cases h : f x with
  | none => rfl
  | some b =>
    have hb : b ∈ xs.filterMap f := List.mem_filterMap.mpr ⟨x, mem, h⟩
    rw [checks] at hb
    exact List.mem_singleton.mp hb

/-- Every header lookup is a table entry. The default transfer is a step,
so the finite check covers even a point not known in advance. -/
private theorem headers_of_checks (c : SrcCode setting) (hs : headerChecks c 1 = [true]) :
    HeadersAccepted setting c derives := by
  intro q e acts h st into state
  have mem := DescribeProof.into_mem into (by intros; contradiction)
  unfold headerChecks at hs
  have good := listed hs mem
  simp only [Option.getD_some, state, Option.any_some, Bool.and_eq_true,
    Option.isNone_iff_eq_none] at good
  exact good.2

private theorem sites :
    code.owedCalls.map (fun x => x.2.2.callee) =
      ["box_slots_new#0", "place_back#1", "total", exitFn.name] := by decide +kernel

private theorem declarations :
    ["box_slots_new#0", "place_back#1", "total", exitFn.name].all
      (fun n => (declared heap.src n).isSome) := by decide +kernel

private theorem settled : complete heap code := by decide +kernel

private theorem headers : headerChecks code 1 = [true] := by decide +kernel

private theorem local_result : localChecks code = [true] := by decide +kernel

private theorem room : requirements code "place_back#1" = [true] := by decide +kernel

private theorem length_result : requirements code "total" = [true] := by decide +kernel

private theorem bounds : bound code 0 ∧ bound code 1 ∧ bound code 2 ∧ bound code 3 := by
  decide +kernel

private theorem calls_ok : callRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem states_ok :
    stateRejections (stateParams heap) heap.src code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem read_checks (l : Linked) (c : SrcCode setting)
    (ok : stateRejections (stateParams l) l.src c derives = []) :
    invariantRejections c derives = [] ∧ subscriptRejections c derives = [] := by
  simp only [stateRejections, List.append_eq_nil_iff] at ok
  exact ⟨ok.1.1.1.2, ok.1.1.1.1.1.1.1.2⟩

end HeapCase
open HeapCase

theorem thirdCaseComplete : ThirdCaseComplete := by
  refine ⟨heap, linked_heap, settled, ?_, ?_⟩
  · have h := congrArg List.length sites
    rw [List.length_map] at h
    exact h
  · intro n hn
    refine ⟨List.all_eq_true.mp declarations n hn, ?_⟩
    rw [← sites] at hn
    exact List.mem_map.mp hn

theorem thirdCaseHeaders : ThirdCaseHeaders :=
  ⟨heap, linked_heap, headers, headers_of_checks code headers⟩

theorem thirdCaseLocal : ThirdCaseLocal :=
  ⟨heap, linked_heap, local_result, (read_checks heap code states_ok).1⟩

theorem thirdCaseRoom : ThirdCaseRoom :=
  ⟨heap, linked_heap, room⟩

theorem thirdCaseLength : ThirdCaseLength :=
  ⟨heap, linked_heap, length_result⟩

theorem thirdCaseBounds : ThirdCaseBounds :=
  ⟨heap, linked_heap, bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2,
    (read_checks heap code states_ok).2⟩

theorem thirdCaseStates : ThirdCaseStates :=
  ⟨heap, linked_heap, calls_ok, states_ok⟩

end Kernel
