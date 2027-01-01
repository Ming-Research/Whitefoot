module

public import Whitefoot.MachineKeyProof
public import Whitefoot.FirstCaseDivision

/-! # The functions of the first case and its guarded division variant -/

@[expose] public section


namespace Kernel

/-- Each value of a list an optional map gives comes from one of its inputs. -/
private theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hz⟩
    · obtain ⟨w, hw, eq⟩ := mapM_some_mem hzs y hy
      exact ⟨w, List.mem_cons_of_mem _ hw, eq⟩

theorem firstCase_walks (src : Source) : firstCaseParams.Walks src firstCaseWalk where
  create := by
    intro path k w eq
    simp only [firstCaseParams] at eq
    repeat' split at eq
    all_goals cases eq
    rename_i h
    exact Prelude.objectOp_create h
  release := by
    intro pt act gone e he
    obtain ⟨b, _, some_⟩ := List.mem_filterMap.mp he
    obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp some_
    have types : ∀ x ∈ firstCaseLive, x.2 ≠ "std::process::ExitStatus" := by decide
    exact firstCaseWalk_of (types x (List.mem_of_find?_eq_some found))
  remaining := by simp [firstCaseParams]
  resultRelease := by simp [firstCaseParams]
  target := by simp [firstCaseParams]
  displaced := by
    intro pt act w eq
    simp only [firstCaseParams, Option.some.injEq, TargetValue.held.injEq] at eq
    exact eq.symm
  discarded := by
    intro pt g ws eq w hw
    simp only [firstCaseParams] at eq
    obtain ⟨t, _, walk⟩ := mapM_some_mem eq w hw
    unfold firstCaseResultWalk at walk
    split at walk
    · rename_i known
      obtain rfl := Option.some.inj walk
      refine firstCaseWalk_of fun status => ?_
      subst status
      revert known
      decide
    · cases walk
  handleWalk := rfl
  parts := by simp [firstCaseParams]

theorem firstCase_codeFixed :
    CodeFixed firstCaseCode (atomicHeaderAt firstCaseParams firstCaseSource) firstCaseWalk :=
  codeFixed_of_rows (sourceRowsFixed firstCaseCode (firstCase_walks _)) (fun _ h => absurd h List.not_mem_nil)

theorem guardedDivision_codeFixed :
    CodeFixed guardedDivisionCode (atomicHeaderAt firstCaseParams guardedDivisionCode.source) firstCaseWalk :=
  codeFixed_of_rows (sourceRowsFixed guardedDivisionCode (firstCase_walks _)) (fun _ h => absurd h List.not_mem_nil)

end Kernel
