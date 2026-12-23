import Fixtures.Views
import Whitefoot.TypeProof.ViewSources

/-! # The typed view of one concrete program

`main` calls `g::<u8>()`. Every premise of `viewOf_of_constructions` is
proved here for this program, so its view holds under no hypothesis. -/

namespace Kernel.Modules.Fixtures.Views.Concrete

open Kernel.L3
open Chapter6Testing

/-- Each construction the declaration writes names an identity with a
header. This runs the lookup `Construction` states at every written call. -/
def constructionsHeaded (sc : NameScope) : Bool :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  let headed := fun (pt : Point) (c : CallW) =>
    match (Id.run ((Kernel.resolveCallee cx pt c).run {})).1 with
    | some (.construct id _) => (nominalHeader sc id).isSome
    | _ => true
  sc.d.writtenCalls.all (fun (i, c) => headed (some i) c) && sc.d.initializerCalls.all (headed none)

theorem constructionKnown_of {sc : NameScope} (ok : constructionsHeaded sc = true) :
    ConstructionKnown sc := by
  obtain ⟨written, initial⟩ := Bool.and_eq_true_iff.mp ok
  rintro s id xs ⟨pt, c, place, _, ⟨variant, callee⟩, _⟩
  rcases place with ⟨i, rfl, mem⟩ | ⟨rfl, mem⟩
  · have one := List.all_eq_true.mp written _ mem
    simp only [callee] at one
    exact one
  · have one := List.all_eq_true.mp initial _ mem
    simp only [callee] at one
    exact one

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

private theorem known : ∀ m ∈ source.unitModules, ∀ f d, (f, d) ∈ moduleDecls source m →
    ConstructionKnown (NameScope.of fixtureParams l3Fixture source m f d) := by
  have all : (source.unitModules.all fun m => (moduleDecls source m).all fun (f, d) =>
      constructionsHeaded (NameScope.of fixtureParams l3Fixture source m f d)) = true := by cbv
  intro m hm f d hd
  exact constructionKnown_of (List.all_eq_true.mp (List.all_eq_true.mp all m hm) (f, d) hd)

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
  exact ViewProof.viewOf_of_constructions passed given known

#print axioms view

-- The call the view relates, and the record that holds it.
#guard written l3Fixture source (root entry) ==
  [(cat 152 157, ⟨.decl bundleModule "g", [(Ty.u8).toTyRef 0], []⟩)]
#guard recorded l3Fixture source (root entry) == written l3Fixture source (root entry)

-- The check of `known` finds a construction whose name has no header.
#guard
  let p := program [unitGeneric "main" [] 150
    [stmt (.call (callW (here "Run") (cat 152 157) (member := some "v"))) (cat 152 158)]]
  !(moduleDecls p bundleModule).all fun (f, d) =>
    constructionsHeaded (NameScope.of fixtureParams l3Fixture p bundleModule f d)

end Kernel.Modules.Fixtures.Views.Concrete
