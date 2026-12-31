module

public import Whitefoot.ReadProgram.ComponentsProof
public import Whitefoot.ReadRecords.GraphsProof

public import Whitefoot.ReadProgram.BoundaryInputs

@[expose] public section


namespace Kernel.ReadProgram
namespace BoundaryGraph

theorem reach {Q : Type} (g : BoundaryGraph) (J : Judges Q) (start : List BNode) {a b : BNode}
    (ha : a ∈ start) (path : Relation.TransGen (fun x y => y ∈ (g.judges J).next x) a b) :
    b ∈ (g.judges J).reach start := by
  refine boundary_reach _ _ ?_ ha path
  intro x y hy
  change y ∈ (g.edges.lookup x).getD [] at hy
  cases h : g.edges.lookup x with
  | none => simp [h] at hy
  | some ys => exact List.mem_map.mpr ⟨(x, ys), ReadRecords.mem_of_lookup h, rfl⟩

end BoundaryGraph
end Kernel.ReadProgram
