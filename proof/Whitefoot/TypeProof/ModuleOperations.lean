import Whitefoot.TypeProof.Interfaces
import Whitefoot.TypeProof.RootRows

/-!
# The operation results the typing rules read (#1559)

Both typing rules read an operation's result through `L3Params.readResult`,
which keeps the supplied result only where every program nominal it names,
at any depth, is named by the written type arguments or the operand types.
`moduleOperationSources` proves the shared statement `ModuleOperationSources`
of `TypeProof/Interfaces.lean` for every supplier, one that `externalAt`
refuses included: a result read is the supplied one and names no other
program nominal, and a supplier that agrees with a row of the operation
table is read unchanged. The latter holds because each row's Result type is
a type argument, an operand type or a fixed prelude template around one
(`RootRows.rowType`).
-/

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

theorem origin_prelude {xs ts : List Ty} {n : String} {cs : List CArg} {fas : List FnTy} {fs : List FnTy}
    (h : ∀ u ∈ ts, Origin xs u) : Origin xs (Ty.prelude n ts cs fas fs) := by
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

theorem programNamesFrom_of_origin {xs : List Ty} {t : Ty} (h : Origin xs t) :
    t.programNamesFrom xs = true := by
  unfold Ty.programNamesFrom
  rw [List.all_eq_true]
  rintro ⟨d, rest⟩ he
  rcases h _ he with hin | hnot
  · cases d with
    | program m k =>
      show (Ty.namedInList xs).any (fun y => y.1 == DeclId.program m k) = true
      exact List.any_eq_true.mpr ⟨_, hin, by simp⟩
    | prelude _ => rfl
    | host _ => rfl
  · cases d with
    | program m k => exact (hnot m k rfl).elim
    | prelude _ => rfl
    | host _ => rfl

theorem origin_of_programNamesFrom {xs : List Ty} {t : Ty} (h : t.programNamesFrom xs = true)
    {n : Modules.ModId} {k : String} (hk : DeclId.program n k ∈ t.namedIn.map Prod.fst) :
    DeclId.program n k ∈ (Ty.namedInList xs).map Prod.fst := by
  obtain ⟨⟨d, rest⟩, he, hfst⟩ := List.mem_map.mp hk
  have hid : d = DeclId.program n k := hfst
  subst hid
  have hany : (Ty.namedInList xs).any (fun y => y.1 == DeclId.program n k) = true :=
    List.all_eq_true.mp h _ he
  obtain ⟨y, hy, hyeq⟩ := List.any_eq_true.mp hany
  exact List.mem_map.mpr ⟨y, hy, beq_iff_eq.mp hyeq⟩

end Kernel.L3.ModuleOperations

namespace Kernel

open L3.ModuleOperations in
/-- Both operation reads keep every result of an actual row and give only
supplied results whose program nominals come from the type arguments and
the operand types, whatever the supplier. -/
theorem moduleOperationSources : ModuleOperationSources := by
  intro l3
  refine ⟨fun op ts us t h => ?_, fun inv ctx op ts us h => ?_⟩
  · obtain ⟨hs, hp⟩ := L3Params.readResult_eq_some h
    exact ⟨hs, fun _ _ hk => origin_of_programNamesFrom hp hk⟩
  · cases hr : opRowType inv ctx op ts us with
    | none =>
      rw [hr] at h
      simp [L3Params.readResult, h]
    | some t =>
      rw [hr] at h
      simp [L3Params.readResult, h, programNamesFrom_of_origin (opRowType_origin hr)]

end Kernel
