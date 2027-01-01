module

public import Whitefoot.Rows

/-!
# Saved operands at return-list collection

The expression index is the source ordinal, including items without a
save. Only collection needs the complete list in reverse declaration order.
-/

@[expose] public section

namespace Kernel

def ListedItem.operandRoots (item : ListedItem) (pos : SPos) : List String :=
  item.move?.toList.flatMap fun m => (item.names pos m).map Prod.snd

def listedOperandEnds (scope : List (String × String)) (pos : SPos) (es : List Tree) : List String :=
  (es.zipIdx.flatMap fun (e, i) => (listedItem scope i e).operandRoots pos).reverse

def listedEndsAt (f : SourceFn) (pos : SPos) : List String :=
  ((stmtAt f.body pos).map fun s =>
    listedOperandEnds (scopeAt f pos) pos (s.stmt.kids.filter (·.prod == "expr"))).getD []

theorem ListedItem.mem_operandRoots {item : ListedItem} {pos : SPos} {r : String} :
    r ∈ item.operandRoots pos ↔ ∃ m, item.move? = some m ∧
      ∃ x ∈ m.held, r = binderName (listedKey item.index x.1) pos := by
  unfold operandRoots
  constructor
  · intro h
    obtain ⟨m, hm, mem⟩ := List.mem_flatMap.mp h
    rw [names, List.map_map] at mem
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
    exact ⟨m, Option.mem_toList.mp hm, x, hx, eq.symm⟩
  · rintro ⟨m, hm, x, hx, rfl⟩
    refine List.mem_flatMap.mpr ⟨m, Option.mem_toList.mpr hm, ?_⟩
    rw [names, List.map_map]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

end Kernel
