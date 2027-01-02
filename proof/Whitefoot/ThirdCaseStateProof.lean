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
namespace HeapCase.StateProof

set_option Elab.async false

private def linked := link thirdCaseSource (normal 12).inputs

private theorem present : linked.isSome := by decide +kernel

private def heap := linked.get present

private theorem linked_heap : linked = some heap :=
  (Option.some_get present).symm

private def code := sym heap

private theorem sites :
    code.owedCalls.map (fun x => x.2.2.callee) =
      ["box_slots_new#0", "place_back#1", "total", exitFn.name] := by decide +kernel

private theorem declarations :
    ["box_slots_new#0", "place_back#1", "total", exitFn.name].all
      (fun n => (declared heap.src n).isSome) := by decide +kernel

private theorem settled : complete heap code := by decide +kernel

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
  have mem := DescribeProof.into_mem into (by intro _ _ eq; cases eq)
  unfold headerChecks at hs
  have good := listed hs mem
  simp only [Option.getD_some, state, Option.any_some, Bool.and_eq_true,
    Option.isNone_iff_eq_none] at good
  exact good.2

private theorem headers : headerChecks code 1 = [true] := by decide +kernel

private theorem local_result : localChecks code = [true] := by decide +kernel

private theorem room : requirements code "place_back#1" = [true] := by decide +kernel

private theorem length_result : requirements code "total" = [true] := by decide +kernel

private theorem calls_ok : callRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem bound0 : bound code 0 := by decide +kernel

private theorem bound1 : bound code 1 := by decide +kernel

private theorem bound2 : bound code 2 := by decide +kernel

private theorem bound3 : bound code 3 := by decide +kernel

open ObligationProblem in
/-- The counted back edge adds one with ordinary addition. Evaluate the
row's entailments using the proved equality for the same derivation. -/
private theorem row_ok : rowRejections (stateParams heap) code derives = [] := by
  apply List.isEmpty_iff.mp
  simp only [rowRejections, judgeRowAct, HeapCase.derives, ObligationProblem.derives,
    derivesHolds, derivesHeld, derivesFrom, derivesSelected, derivesStated, derivesWith, derivesValues, proves, Der.provedBy_eq_fast]
  decide +kernel

private theorem subscript_ok : subscriptRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem payload_ok : payloadRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem range_ok : rangeRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem exit_ok : exitRejections (stateParams heap) heap.src code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem invariant_ok : invariantRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem typeInvariant_ok : typeInvariantRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem entry_ok : entryRejections code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem formation_ok : formationRejections heap.src code derives = [] :=
  List.isEmpty_iff.mp (by decide +kernel)

private theorem states_ok :
    stateRejections (stateParams heap) heap.src code derives = [] := by
  simp only [stateRejections, List.append_eq_nil_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨row_ok, subscript_ok⟩, payload_ok⟩, range_ok⟩, exit_ok⟩,
    invariant_ok⟩, typeInvariant_ok⟩, entry_ok⟩, formation_ok⟩

end HeapCase.StateProof

open HeapCase HeapCase.StateProof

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
  ⟨heap, linked_heap, local_result, invariant_ok⟩

theorem thirdCaseRoom : ThirdCaseRoom :=
  ⟨heap, linked_heap, room⟩

theorem thirdCaseLength : ThirdCaseLength :=
  ⟨heap, linked_heap, length_result⟩

theorem thirdCaseBounds : ThirdCaseBounds :=
  ⟨heap, linked_heap, bound0, bound1, bound2, bound3, subscript_ok⟩

theorem thirdCaseStates : ThirdCaseStates :=
  ⟨heap, linked_heap, calls_ok, states_ok⟩

end Kernel
