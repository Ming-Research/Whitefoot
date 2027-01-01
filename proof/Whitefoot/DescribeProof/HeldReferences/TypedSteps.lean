module

public import Whitefoot.DescribeProof.ReferencesSelect.Leads

/-! # Types of occupied parts below a typed value [TYPE-12] -/

@[expose] public section

namespace Kernel.DescribeProof.HeldReferences

open StateProof ReferencesSelect

variable {σ : StateSetting}

/-- What a value holds at a step of its type is of the type of the step. -/
theorem step_typed (laws : StateLaws σ) {a c : Owned} {ty el : σ.Ty} {t : Path} (typed : σ.typed a ty = true)
    (step : TypeStep σ a.tag? ty t el) (at_ : a.at? t = some c) : σ.typed c el = true := by
  cases step with
  | field f i _ hf =>
    refine laws.parts (fun _ => none) a ty [.field f] [i] el c typed ?_ at_
    simp [walkPath, hf, at_]
  | payload vn f vs i _ hv hf c1 c2 =>
    refine laws.parts (fun _ => none) a ty [.payload vn f] [i] el c typed ?_ at_
    simp [walkPath, hv, hf, at_, c1, c2]
  | slot k _ he => exact laws.slots_typed ty el a c k typed he at_
  | entry k _ he => exact laws.entries_typed ty el a c k typed he at_

/-- What a value holds where steps of its type lead is of the type they lead to. -/
theorem leads_typed (laws : StateLaws σ) {tags : Path → Option Nat} {ty el : σ.Ty} {q : Path}
    (way : TypeLeads σ tags ty q el) : ∀ {a c : Owned}, tags = tagsIn a → σ.typed a ty = true → a.at? q = some c →
      σ.typed c el = true := by
  induction way with
  | nil _ _ =>
    intro a c _ typed at_
    rw [Writes.at_nil] at at_
    obtain rfl := Option.some.inj at_
    exact typed
  | cons t q mid el step _ ih =>
    intro a c eq typed at_
    subst eq
    rw [rel_at?_append] at at_
    obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 at_
    have tag : tagsIn a [] = a.tag? := by simp only [tagsIn, Writes.at_nil, Option.bind_some]
    rw [tag] at step
    exact ih (tagsIn_below hb) (step_typed laws typed step hb) hc

end Kernel.DescribeProof.HeldReferences
