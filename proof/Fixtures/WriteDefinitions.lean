import Whitefoot.CallProof.WriteDefinitions

/-! # Which declaration can be external to a member? [PAR-2] -/

namespace WriteDefinitions
open Kernel Kernel.CallProof

example {f : SourceFn} {loop p : SPos} {s : Tree} {name : String}
    (header : stmtAt f.body loop = some s)
    (pos : p ∈ (SoloMember.iteration loop).positions f) (decl : name ∈ declaredBy f p) :
    (declaredInside (.iteration loop) f).contains name = true := by
  cases inside : (declaredInside (.iteration loop) f).contains name with
  | true => rfl
  | false =>
    obtain ⟨_, bad⟩ := external_statement pos decl inside
      (by intro q eq; cases eq; exact ⟨s, header⟩)
    cases bad

example {ctx : MemberCtx} {p : SPos} {name : String} {i : Nat}
    (bound : (declaredBy ctx.f p)[i]? = some name) (outer : ctx.inner.contains name = false) :
    ∃ u, (ctx.declares p .write)[i]? = some u ∧ u.own = false ∧ u.defines = true ∧
      u.use.writes = true ∧ ∃ key, u.place = some key ∧ key.place = ⟨.binding name, []⟩ :=
  declared_binding_at bound outer

end WriteDefinitions
