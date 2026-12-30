import Whitefoot.Prelude.LinkedSource
import Whitefoot.SuppliedConditions

/-!
# Reading a host boundary at the selected call

The caller and token offset select a host function before any arguments are
installed. Its parameter order and range modes come from that function and
the declaration at the same lookup.
-/

namespace Kernel

theorem Prelude.linked_host {prm : RowParams} {tc : TypeCells Ty} {apps : List Prelude.Application}
    {fns : List (Fn Ty RelClause)} {calls : List ((String × Nat) × Prelude.CallName)}
    {caller : String} {offset : Nat} {t : CallTarget} {fn : HostFn} {names : List String}
    (target : (Prelude.linkedParams prm tc apps fns calls).target caller offset = some t)
    (host : t.kind = .host fn names false) :
    ∃ f, calls.lookup (caller, offset) = some (.host f false) ∧
      t = Prelude.hostTarget tc f false ∧ f.name = fn ∧
      (f.boundary.row.filter (·.cat == .writes)).map (·.root) = names := by
  simp only [Prelude.linkedParams] at target
  split at target
  · split at target <;> cases target
    cases host
  · rename_i f ends found
    cases target
    change TargetKind.host f.name ((f.boundary.row.filter (·.cat == .writes)).map (·.root)) ends =
      .host fn names false at host
    obtain ⟨name, writes, done⟩ := TargetKind.host.inj host
    subst ends
    exact ⟨f, found, rfl, name, writes⟩
  · cases target

namespace DeclarationAgrees

variable {R : Reader} {src : SourceProgram} {t : CallTarget} {sig : EntrySig (R.setting src)}
  {ty : (R.setting src).Ty} {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}

/-- Both reference modes erase to a reference in the body. Recover the
distinction before that erasure, directly from the target's parameters. -/
theorem boundary_parameters {T K : Type} {b : Boundary T K}
    (decl : DeclarationAgrees R src t sig ty written d)
    (params : t.params = b.params.map fun p => (p.name, p.mode)) :
    sig.params.map (·.1) = b.params.map (·.name) ∧
    sig.params.map (·.2.2) = b.params.map (·.mode != .owned) ∧
    ∀ p ∈ b.params, (p.mode == .rangeRef) = (sig.ranges.lookup p.name).isSome := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [decl.params.1, params, List.map_map, Function.comp_def]
  · simp only [decl.modes, params, List.map_map, Function.comp_def]
  · intro p hp
    exact (decl.ranges (p.name, p.mode) (by rw [params]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)).symm

end DeclarationAgrees
end Kernel
