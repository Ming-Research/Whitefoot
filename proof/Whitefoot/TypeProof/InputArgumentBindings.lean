import Whitefoot.TypeProof.InputArgumentReports
import Whitefoot.TypeProof.ExpansionRuns

/-! # The argument reports of a module's input: bindings (#1660)

`bindingFaults` reads a binding's interface by a lookup, the interface's
expanded parameters in the scope it is found in, and the binding's own
application. Each is a read `ExpansionSteps` and `ExpansionRuns` compare in
kept scopes. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef Site)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
variable {u0 : Modules.BoundUnit}

/-- A kept scope's expanded parameters agree in both programs. -/
theorem expandParams_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) :
    expandParams (onto (read p m).program sc) sc.d.header.generics =
      expandParams sc sc.d.header.generics := by
  obtain ⟨n, f, d, ret, rfl⟩ := h
  exact params_eq P.C P.L P.E ret

/-- The expanded parameters of the scope a covered lookup's declaration is
read in. -/
theorem found_params (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) {r : DeclRef}
    {i : DeclView} (reach : Reached p m r i) :
    ((scopeOf (onto (read p m).program sc) r i).map fun dst => expandParams dst i.header.generics).getD [] =
      ((scopeOf sc r i).map fun dst => expandParams dst i.header.generics).getD [] := by
  rw [scopeOf_onto h.p_eq reach]
  cases hs : scopeOf sc r i with
  | none => rfl
  | some dst =>
    have sd : dst.d = i := scope_binding hs
    have key := expandParams_onto P (Reached.kept h.prog reach hs)
    rw [sd] at key
    simpa using key

theorem bindingFaults_onto (P : Prem pr l3 p m u0) {sc : NameScope} (h : Kept pr l3 p m sc) :
    bindingFaults (onto (read p m).program sc) sc.d = bindingFaults sc sc.d := by
  have fmt := P.C.source
  have sp : Supply p m := supply fmt P.hm
  unfold bindingFaults
  cases hb : sc.d.bindsTo with
  | none => rfl
  | some x =>
    obtain ⟨q, args⟩ := x
    dsimp only
    obtain ⟨tcov, gcov⟩ := kept_args fmt h hb
    have bcov : SourceRecord.roleCovered sc.f (p.view sc.f)
        (bindUse q (sc.d.sitesAt 0 0 sc.d.site).argument) = true := nominal_covered rfl rfl rfl gcov
    have flat : ∀ w ∈ args, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := fun w hw => tokCov_of (tcov w hw)
    have hx : (expandArgs (onto (read p m).program sc) none (sc.d.sitesAt 0 0 sc.d.site).argument args).1 =
        (expandArgs sc none (sc.d.sitesAt 0 0 sc.d.site).argument args).1 :=
      congrArg Prod.fst (args_agree P.L fmt sp h none _ flat).1
    rw [lookup_onto P.L h bcov]
    cases hl : lookup sc (bindUse q (sc.d.sitesAt 0 0 sc.d.site).argument) with
    | error miss => rfl
    | ok found =>
      cases found with
      | «local» l => rfl
      | target t cls =>
        cases t with
        | decl r i =>
          have reach := target_reached P.L h bcov hl
          dsimp only
          rw [found_params P h reach, hx]
        | _ => rfl

end Kernel.L3.ModuleInput
