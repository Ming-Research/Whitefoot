import Fixtures.Views
import Whitefoot.TypeProof.ViewSources

/-! # The typed view of one concrete program

`main` calls `g::<u8>()`. Both premises of `viewOf_accepted` are
proved here for this program, so its view holds under no hypothesis. -/

namespace Kernel.Modules.Fixtures.Views.Concrete

open Kernel.L3
open Chapter6Testing

/-! `cbv` needs an equation of the argument readers without a side condition,
and their last cases have one: that no earlier case applies. These are those
equations at the two forms the program reaches. -/

@[cbv_eval]
theorem expandItemAt_prim (depth : Nat) (sc : NameScope) (pt : Point) (site : Site) (k : String)
    (rest : TyW) : expandItemAt depth sc pt site (.prim k :: rest) =
      pure ((elabTy sc pt site (.prim k :: rest)).map fun a => [XArg.ty a]) := by
  simp only [expandItemAt]

@[cbv_eval]
theorem resolveFnsAt_ty (depth : Nat) (sc : NameScope) (pt : Point) (site : Site) (fuel : Nat) (t : Ty)
    (rest : List XArg) : resolveFnsAt depth sc pt site fuel (.ty t :: rest) =
      (do
        let more ← resolveFnsAt depth sc pt site fuel rest
        return more.map (.ty t :: ·)) := by
  simp only [resolveFnsAt]

private def items : List ItemView :=
  [unitGeneric "g" [{ name := "T" }] 60, unitGeneric "main" [] 150 [callStmt "g" [tyP "u8"] 152]]

private def source := program items

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem passes : ∃ sel, ModulesPass fixtureParams l3Fixture sel source bound :=
  (clean_iff (bundleFormat (items := items) rfl (by decide +kernel)) rfl).mp (by cbv)

set_option maxHeartbeats 1800000 in
private theorem given : ExternalResults fixtureParams l3Fixture source := by
  unfold ExternalResults
  cbv

/-- The program has an entry, so its view speaks of at least one instance. -/
theorem entered : Entry fixtureParams l3Fixture source entry := by
  refine ⟨{ name := "main", path := ⟨.pkg, ["main"]⟩, site := default },
    ⟨List.mem_cons_self, rfl, ?_⟩, rfl, ?_⟩
  · exact ⟨constructedFile, _, rfl, rfl⟩
  · intro m hm
    change m ∈ [bundleModule] at hm
    rw [List.mem_singleton.mp hm]
    rfl

theorem view : ViewOf encoding fixtureParams l3Fixture source := by
  obtain ⟨_, passed⟩ := passes
  exact ViewProof.viewOf_accepted passed given

#print axioms view

-- The call the view relates, and the record that holds it.
#guard written l3Fixture source (root entry) ==
  [(cat 152 157, ⟨.decl bundleModule "g", [(Ty.u8).toTyRef 0], []⟩)]
#guard recorded l3Fixture source (root entry) == written l3Fixture source (root entry)

end Kernel.Modules.Fixtures.Views.Concrete
