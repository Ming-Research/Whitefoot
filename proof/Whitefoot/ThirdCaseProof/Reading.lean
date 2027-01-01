module

import all Init.ShareCommon
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Defs
public import Whitefoot.ThirdCaseProof.Bodies

@[expose] public section

namespace Kernel.HeapCase

set_option maxHeartbeats 4000000

def readingProgram : Linked := (link thirdCaseSource (normal 12).inputs).get (by decide +kernel)

theorem link_eq : link thirdCaseSource (normal 12).inputs = some readingProgram :=
  (Option.some_get _).symm

/-- Recognize the two measured relations. Neither invariant type needs
a decision procedure for equality of arbitrary certificates. -/
private def grown : List HeaderInvariant → Bool
  | [.rel n (.cmp .eq (.measure (.field (.name b) i) m) (.name a))] =>
    decide ((n, b, i, m, a) = ("grown", "built", "inner", "len", "at"))
  | _ => false

private theorem grown_eq {hs : List HeaderInvariant} (h : grown hs = true) :
    hs = [.rel "grown" (.cmp .eq (.measure (.field (.name "built") "inner") "len") (.name "at"))] := by
  unfold grown at h
  split at h <;> simp_all

private def filled : Option LocalInvariant → Bool
  | some ⟨n, .cmp .ge (.measure (.field (.name b) i) m) (.lit w false z), none, 0⟩ =>
    decide ((n, b, i, m, w, z) = ("complete", "built", "inner", "len", 64, 4))
  | _ => false

private theorem filled_eq {i : Option LocalInvariant} (h : filled i = true) :
    i = some ⟨"complete", .cmp .ge (.measure (.field (.name "built") "inner") "len") (.lit 64 false 4),
      none, 0⟩ := by
  unfold filled at h
  split at h <;> simp_all

private def headerOK (f : SourceFn) (x : SPos × Tree) : Bool :=
  ((x.2.stmt.kids.filter (·.prod == "header_invariant")).mapM RelRead.headerInvariant).any fun hs =>
    let actual := (stateParams readingProgram).headerInvariants f x.1
    let expected := hs.map (HeaderInvariant.measures setting.toRelSetting
      (scopeNameTy readingProgram.src readingProgram.prm (stateParams readingProgram) f (headerScope f x.1 x.2)))
    (actual.isEmpty && expected.isEmpty) || (grown actual && grown expected)

private def localOK (f : SourceFn) (x : SPos × Tree) : Bool :=
  let actual := (stateParams readingProgram).localInvariant f x.1
  if x.2.stmt.prod = "invariant_stmt" then
    (RelRead.localInvariant x.2.stmt).any fun i =>
      filled actual && filled (some (i.measures setting.toRelSetting
        (scopeNameTy readingProgram.src readingProgram.prm (stateParams readingProgram) f (scopeAt f x.1))))
  else actual.isNone

private theorem statements :
    readingProgram.src.fns.all (fun f => (statementsOf f).all fun x =>
      (headerOK f x && localOK f x) &&
      (x.2.stmt.kids.find? (·.prod == "apart_clause")).isNone) = true := by
  decide +kernel

private theorem headers : HeadersRead readingProgram.src readingProgram.prm (stateParams readingProgram) := by
  intro f hf x hx
  have ok := List.all_eq_true.mp (List.all_eq_true.mp statements f hf) x hx
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  unfold headerOK at h
  obtain ⟨hs, read, agree⟩ := (Option.any_eq_true _ _).mp h
  refine ⟨hs, read, ?_⟩
  rcases Bool.or_eq_true_iff.mp agree with empty | measured
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp empty
    exact (List.isEmpty_iff.mp a).trans (List.isEmpty_iff.mp b).symm
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp measured
    exact (grown_eq a).trans (grown_eq b).symm

private theorem locals : LocalsRead readingProgram.src readingProgram.prm (stateParams readingProgram) := by
  intro f hf x hx
  have ok := List.all_eq_true.mp (List.all_eq_true.mp statements f hf) x hx
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  unfold localOK at h
  dsimp only at h
  split
  · rename_i yes
    rw [ite_eq_left yes] at h
    obtain ⟨i, read, agree⟩ := (Option.any_eq_true _ _).mp h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp agree
    exact ⟨i, read, (filled_eq a).trans (filled_eq b).symm⟩
  · rename_i no
    rw [ite_eq_right no] at h
    exact Option.isNone_iff_eq_none.mp h

theorem reading : ThirdCaseReading :=
  ⟨readingProgram, link_eq, headers, locals, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- No source construct here consumes a concurrency typing answer. -/
theorem contextInputs :
    startingCallsOf readingProgram.prm readingProgram.src firstCaseTyping = [] ∧
    atomicStmtsOf readingProgram.prm readingProgram.src firstCaseTyping = [] ∧
    shareCasesOf readingProgram.prm readingProgram.src firstCaseTyping = [] ∧
    repeatableBodiesOf readingProgram.prm readingProgram.src firstCaseTyping = [] :=
  by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply List.isEmpty_iff.mp <;> decide +kernel

theorem contexts : ThirdCaseContexts := by
  refine ⟨readingProgram, link_eq, ?_, ?_, ?_⟩
  · obtain ⟨starts, atoms, shares, reps⟩ := contextInputs
    simp [sourceRejections, starts, atoms, shares, reps]
  · intro f hf x hx
    have ok := List.all_eq_true.mp (List.all_eq_true.mp statements f hf) x hx
    rw [Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp ok).2]
    rfl
  · intro f hf x hx
    have ok := List.all_eq_true.mp (List.all_eq_true.mp statements f hf) x hx
    exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp ok).2

/-- The linked source names the same two specializations, local helper
and process function as the calls of main. -/
theorem linkedCalls :
    (sym readingProgram).owedCalls.map (fun (_, _, i) => i.callee) =
      ["box_slots_new#0", "place_back#1", "total", exitFn.name] := by
  decide +kernel

/-- Match the linked call sites, including the nested loop body, to the
ownership events in source order. The same view map checks their rows. -/
theorem callSites :
    (sym readingProgram).owedCalls.map (fun (p, _, i) => (p.fn, p.pos, i.callee)) =
      ([([0] : SPos), [1, 0, 0], [3], [4]].zip
        ((mainBody false).nodes.flatMap fun n => n.evs.filterMap fun e =>
          e.callee?.map viewMap.name)).map (fun pair => ("main", pair)) ∧
    ((mainBody false).nodes.flatMap fun n => n.evs.filterMap Ev.callee?) = [2, 3, 1, 4] := by
  decide +kernel

end Kernel.HeapCase
