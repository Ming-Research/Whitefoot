module

public import Whitefoot.TypeProof.InputArgumentBindings
public import Whitefoot.TypeProof.InputConstSlots

/-! # The argument reports of a module's input: covered roots (#1660)

Every name token of every root `constRoots` lists for a kept declaration is
covered in its record, so a lookup of the name reads alike in both programs.
The roots are the declaration's header types, the applications its calls,
destructurings, initializers, binding header and entries write, its const
parameters' types and its literals' suffixes. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Site WTok)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
variable {u0 : Modules.BoundUnit}

theorem tokCov_name {f : FileId} {r : Modules.RecordView} {q : Modules.Path} {k : Nat}
    (h : SourceRecord.roleCovered f r (groupUse q none default) = true) : TokCov f r (.name q k) :=
  List.all_eq_true.mpr fun x hx => by
    rw [List.mem_singleton.mp hx]
    exact nominal_covered rfl rfl rfl h

/-- The tokens after a position of a root are covered, and so is the name at
the position. -/
def RowCov (f : FileId) (r : Modules.RecordView) (w : Modules.TyW) : Prop :=
  ∀ j tok rest, w.drop j = tok :: rest →
    (∀ t ∈ rest, TokCov f r t) ∧ (∀ q k, tok = .name q k → TokCov f r tok)

theorem rowCov_full {f : FileId} {r : Modules.RecordView} {w : Modules.TyW}
    (h : ∀ t ∈ w, TokCov f r t) : RowCov f r w := by
  intro j tok rest hd
  have m : tok ∈ w.drop j := by
    rw [hd]
    exact List.mem_cons_self
  refine ⟨fun t ht => ?_, fun _ _ _ => h tok (List.mem_of_mem_drop m)⟩
  have mt : t ∈ w.drop j := by
    rw [hd]
    exact List.mem_cons_of_mem _ ht
  exact h t (List.mem_of_mem_drop mt)

theorem rowCov_head {f : FileId} {r : Modules.RecordView} {hd : WTok} {tl : Modules.TyW}
    (htl : ∀ t ∈ tl, TokCov f r t) (hhd : ∀ q k, hd = .name q k → TokCov f r hd) :
    RowCov f r (hd :: tl) := by
  intro j tok rest e
  cases j with
  | zero =>
    simp only [List.drop_zero, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨htl, hhd⟩
  | succ j =>
    rw [List.drop_succ_cons] at e
    exact (rowCov_full htl) j tok rest e

/-- Every root of a kept declaration is covered after its first position, and
its first position too where it is a name. -/
theorem roots_cov (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) :
    ∀ row ∈ sc.d.constRoots, RowCov sc.f (p.view sc.f) row.2.1 := by
  intro row hrow
  have ok := constRoots_ok P.C P.L P.hm h row hrow
  unfold RowOK at ok
  cases hw : row.2.1 with
  | nil =>
    intro j tok rest e
    simp at e
  | cons head tail =>
    obtain ⟨hh, ht⟩ := ok head tail hw
    exact rowCov_head ht fun q k e => by
      subst e
      exact tokCov_name hh

end Kernel.L3.ModuleInput
