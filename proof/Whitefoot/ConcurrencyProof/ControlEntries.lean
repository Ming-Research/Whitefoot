module

public import Whitefoot.SourceRowsProof.Operands

/-!
# The entries and the join site of a row

The entries a control names, the join site of a binding statement, and the controls
of the rows that start a call or hold a part.
-/

@[expose] public section

namespace Kernel.AtomicInside

variable {body : List Tree} {c pos : SPos} {t : Tree}

/-- The join site of the starting call a binding statement binds, as `stmtRow` finds it. -/
def siteOf (body : List Tree) (pos : SPos) (s : Tree) : Option (String × List Nat × Option Nat) :=
  match spawnBinding? s, blockAt body pos.dropLast with
  | some (x, _), some ss =>
    some (x, joinsAt body pos.dropLast ss
      (siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x)),
      siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x))
  | _, _ => none

/-- The entries a control names. -/
def entries {P : Type} : Control P → List P
  | .call e _ _ _ => [e]
  | .tail e _ _ => [e]
  | .start e _ _ _ _ => [e]
  | .overlap ms _ _ => ms.map (·.1)
  | _ => []

section Rows

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}
  {p : SourcePt} {s : Tree} {pi : PosInfo}

theorem of_startTargetRow {Q : Control SourcePt → Prop} {t : CallTarget} {as : List Tree} {dest : Option Place}
    {resume : Option SourcePt}
    (h : ∀ e args r walk, t.kind = .supplied e → resume = some r → Q (.start e args dest r walk)) :
    RowFinishes Q (startTargetRow (fun q _ => q) prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine RowFinishes.of_withAtoms fun hs => RowFinishes.of_withPassed fun args => ?_
  split
  · exact .outside _
  · cases kind : t.kind with
    | supplied entry =>
      cases resume with
      | none => exact .outside _
      | some r => exact .finish _ (h _ _ _ _ kind rfl)
    | host fn writes ends => cases resume <;> exact .outside _

theorem of_holdRow {Q : Control SourcePt → Prop} {m : PartMove} {second : Nat}
    (h : ∀ rest, Q (.scopeExit [] rest { p with phase := second })) :
    RowFinishes Q (holdRow (fun q _ => q) prm src p act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ (h _)
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

end Rows

end Kernel.AtomicInside
