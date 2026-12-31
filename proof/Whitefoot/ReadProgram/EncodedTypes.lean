module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadProgram.NamesProof

/-! # Two types of the program with one encoding are one type -/

@[expose] public section


namespace Kernel.ReadProgram

theorem encodedId_injective {a b : DeclId} (h : encodedId a = encodedId b) : a = b := by
  cases a <;> cases b <;>
    simp only [encodedId, DeclId.program.injEq, DeclId.prelude.injEq, true_and, reduceCtorEq] at h
  · rw [h]
  all_goals exact nominalName_injective (fun _ e => nomatch e) (fun _ e => nomatch e) h

mutual
theorem encodedTy_injective : ∀ (a b : Ty), encodedTy a = encodedTy b → a = b
  | .named d ts cs fs, b, h => by
    cases b <;> simp only [encodedTy, Ty.named.injEq, reduceCtorEq] at h
    obtain ⟨id, tys, rfl, rfl⟩ := h
    rw [encodedId_injective id, encodedTys_injective _ _ tys]
  | .run _ e, b, h => by
    cases b <;> simp only [encodedTy, Ty.run.injEq, reduceCtorEq] at h
    obtain ⟨rfl, elem⟩ := h
    rw [encodedTy_injective _ _ elem]
  | .int .., b, h => by cases b <;> simp_all [encodedTy]
  | .float _, b, h => by cases b <;> simp_all [encodedTy]
  | .unit, b, h => by cases b <;> simp_all [encodedTy]
  | .param _, b, h => by cases b <;> simp_all [encodedTy]

theorem encodedTys_injective : ∀ (as bs : List Ty), encodedTys as = encodedTys bs → as = bs
  | [], bs, h => by cases bs <;> simp_all [encodedTys]
  | a :: as, bs, h => by
    cases bs <;> simp only [encodedTys, List.cons.injEq, reduceCtorEq] at h
    rw [encodedTy_injective _ _ h.1, encodedTys_injective _ _ h.2]
end

theorem encodedMT_injective {a b : MT} (h : encodedMT a = encodedMT b) : a = b := by
  match a, b, h with
  | .owned _, .owned _, h => rw [encodedTy_injective _ _ (MT.owned.inj h)]
  | .ref (.one _), .ref (.one _), h => rw [encodedTy_injective _ _ (RefKind.one.inj (MT.ref.inj h))]
  | .ref (.run ..), .ref (.run ..), h =>
    obtain ⟨rfl, elem⟩ := RefKind.run.inj (MT.ref.inj h)
    rw [encodedTy_injective _ _ elem]
  | .unread _, .unread _, h => rw [MT.unread.inj h]
  | .ref (.one _), .ref (.run ..), h => cases h
  | .ref (.run ..), .ref (.one _), h => cases h
  | .owned _, .ref (.one _), h | .owned _, .ref (.run ..), h | .owned _, .unread _, h => cases h
  | .ref (.one _), .owned _, h | .ref (.run ..), .owned _, h | .unread _, .owned _, h => cases h
  | .ref (.one _), .unread _, h | .ref (.run ..), .unread _, h => cases h
  | .unread _, .ref (.one _), h | .unread _, .ref (.run ..), h => cases h

end Kernel.ReadProgram
