module

public import Whitefoot.TypeProof.Domains

/-! # The tokens of a written type

`SourceRecord.arguments`, `typeTokens` and `signature` judge a whole stream.
`SourceToken` is what each requires of one token, for the proofs that read a
stream token by token. -/

@[expose] public section


namespace Kernel
namespace L3

open Modules (WTok TyW Param)

/-- What `SourceRecord.arguments` requires of one token. -/
def SourceToken : WTok → Prop
  | .prim kw => (primTy kw).isSome = true
  | .name q _ => SourceRecord.typePath q = true
  | .const c => SourceRecord.constArgument c = true
  | .fnArg q _ a => SourceRecord.callablePath q a = true
  | .run => True

theorem arguments_tokens {w : TyW} {n : Nat} (h : SourceRecord.arguments n w = true) :
    ∀ t ∈ w, SourceToken t := by
  induction w generalizing n with
  | nil => intro t m; cases m
  | cons t w ih =>
    cases n with
    | zero => simp [SourceRecord.arguments] at h
    | succ n =>
      rw [List.forall_mem_cons]
      cases t <;> simp only [SourceRecord.arguments, Bool.and_eq_true] at h
      all_goals first
        | exact ⟨h.1, ih h.2⟩
        | contradiction

theorem typeTokens_tokens {w : TyW} (h : SourceRecord.typeTokens w = true) : ∀ t ∈ w, SourceToken t := by
  cases w with
  | nil => contradiction
  | cons t w =>
    rw [List.forall_mem_cons]
    cases t <;> simp only [SourceRecord.typeTokens, Bool.and_eq_true, List.isEmpty_iff] at h
    all_goals first
      | exact ⟨h.1, arguments_tokens h.2⟩
      | exact ⟨h.1, by rw [h.2]; intro t m; cases m⟩
      | contradiction

theorem signature_tokens {ps rs : List Param} {p : Param} (h : SourceRecord.signature ps rs = true)
    (m : p ∈ ps ++ rs) : ∀ t ∈ p.ty, SourceToken t := by
  obtain ⟨pars, results⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
  rcases List.mem_append.mp m with hp | hr
  · have good := List.all_eq_true.mp pars p hp
    unfold SourceRecord.parameter at good
    split at good
    · rename_i ts eq
      rw [eq, List.forall_mem_cons]
      exact ⟨True.intro, typeTokens_tokens (Bool.and_eq_true_iff.mp good).2⟩
    · exact typeTokens_tokens (Bool.and_eq_true_iff.mp good).2
  · exact typeTokens_tokens (Bool.and_eq_true_iff.mp (List.all_eq_true.mp results p hr)).2

end L3
end Kernel
