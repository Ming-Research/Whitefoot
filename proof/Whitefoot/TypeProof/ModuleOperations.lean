module

public import Whitefoot.TypeProof.InputTables
public import Whitefoot.TypeProof.Interfaces
public import Whitefoot.TypeProof.RootRows

/-!
# The operation results the typing rules read (#1559)

Both typing rules read an operation's result from its row of the operation
table. `moduleOperationSources` proves the shared statement
`ModuleOperationSources` of `TypeProof/Interfaces.lean`. A row reads the
inventory only at its operand types, where a module's restricted input and
the program's inventory agree (`InputInventory.opRowType_eq`), and a result
names no program nominal that the type arguments and the operand types do
not name. The latter holds because each row's Result type is a type
argument, an operand type or a fixed prelude template around one
(`RootRows.rowType`).
-/

@[expose] public section


namespace Kernel.L3.ModuleOperations

/-- Each nominal a type names, at any depth, is one that a list of types
names, or is no program nominal. -/
def Origin (xs : List Ty) (t : Ty) : Prop :=
  ∀ e ∈ t.namedIn, e ∈ Ty.namedInList xs ∨ ∀ m k, e.1 ≠ DeclId.program m k

private theorem namedInList_eq (ts : List Ty) : Ty.namedInList ts = ts.flatMap Ty.namedIn := by
  induction ts <;> simp [Ty.namedInList, *]

theorem origin_mem {xs : List Ty} {t : Ty} (h : t ∈ xs) : Origin xs t := by
  intro e he
  left
  rw [namedInList_eq]
  exact List.mem_flatMap.mpr ⟨t, h, he⟩

theorem origin_leaf {xs : List Ty} {t : Ty} (h : t.namedIn = []) : Origin xs t := by
  intro e he
  rw [h] at he
  cases he

theorem origin_prelude {xs ts : List Ty} {n : String} {cs : List CArg}
    (h : ∀ u ∈ ts, Origin xs u) : Origin xs (Ty.prelude n ts cs) := by
  intro e he
  rw [Ty.prelude, Ty.namedIn, namedInList_eq] at he
  rcases List.mem_cons.mp he with rfl | he
  · exact Or.inr fun m k eq => by cases eq
  · obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp he
    exact h u hu e he

private theorem origin_nullary {xs : List Ty} {n : String} : Origin xs (Ty.prelude n) :=
  origin_prelude (by simp)

private theorem origin_result {xs : List Ty} {t e : Ty} (ht : Origin xs t) (he : Origin xs e) :
    Origin xs (Ty.result t e) := by
  show Origin xs (Ty.prelude "Result" [t, e])
  refine origin_prelude fun u hu => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ht
  · exact he

/-- The fixed Result templates of the scalar rows name no program nominal. -/
theorem originFixed (xs : List Ty) : RootRows.Fixed (Origin xs) where
  bool := origin_nullary
  u32 := origin_leaf rfl
  overflow _ h := origin_result h origin_nullary
  divError _ h := origin_result h origin_nullary
  narrowError _ h := origin_result h origin_nullary

/-- No row of the operation table gives a Result type naming a program
nominal that its type arguments and operand types do not name. -/
theorem opRowType_origin {inv : Inventory} {ctx : List Bound} {op : String} {ts us : List Ty}
    {t : Ty} (h : opRowType inv ctx op ts us = some t) : Origin (ts ++ us) t :=
  RootRows.rowType (originFixed _) h (fun _ hu => origin_mem (List.mem_append_left _ hu))
    (fun _ hu => origin_mem (List.mem_append_right _ hu))

end Kernel.L3.ModuleOperations

namespace Kernel

open L3.ModuleOperations in
/-- A module's restricted input reads every operation at known operands as
the program does, and a result's program nominals come from the type
arguments and the operand types. -/
theorem moduleOperationSources : ModuleOperationSources := by
  intro pr l3 p m tables
  refine ⟨fun ctx op ts us known =>
    L3.InputInventory.opRowType_eq (L3.ModuleInput.agree tables) ctx op ts us known,
    fun inv ctx op ts us t get n k named => ?_⟩
  obtain ⟨e, he, id⟩ := List.mem_map.mp named
  rcases opRowType_origin get e he with inside | other
  · exact List.mem_map.mpr ⟨e, inside, id⟩
  · exact (other n k id).elim

end Kernel
