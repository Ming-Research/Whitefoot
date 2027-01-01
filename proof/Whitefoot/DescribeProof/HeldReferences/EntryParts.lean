module

public import Whitefoot.StateProof.Fits
public import Whitefoot.StateTypes

/-! # The type and capture of an entries operand [PRE-1, TYPE-12] -/

@[expose] public section

namespace Kernel.DescribeProof.HeldReferences

open StateProof

variable {σ : StateSetting}

/-- What the formation of selected entries says of the map, of its entries and of the run. -/
theorem entries_parts (laws : StateLaws σ) {S : State σ} {name len map set : String} {t : σ.Ty} {e : Term}
    (formed : (Act.entries name len map set t e : Act σ).formedIn S = true) {u : SValuation} {a b : ArrivalAt σ}
    (taken : ActTaken σ S u a b (.entries name len map set t e)) :
    ∃ tr ty0 target el p ms q ss, ∃ keys : Prelude.KeySet, S.tyOf (S.canon map) = some tr ∧
      σ.referent tr = some ty0 ∧ σ.referent t = some target ∧ σ.entry ty0 = some el ∧ σ.element target = some el ∧
      σ.slotsPath ty0 = [Layout.slots] ∧ contentIn (evalAll σ u S) (S.canon map) = some (.ref p ms) ∧
      u.own name = some (.range p.keyedBase (keys.keys.map p.entry) (ms ++ ss ++ [q])) ∧
      placesApart (keys.keys.map p.entry) = true ∧ entryTy σ ty0 = some el ∧
      σ.entryElement target = some el := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨_, _, types⟩, _⟩ := formed
  unfold State.entriesFormed at types
  obtain ⟨tc, cells, types⟩ := (Option.any_eq_true _ _).1 types
  obtain ⟨ty0, type0, types⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 types).2
  obtain ⟨keyed, types⟩ := Bool.and_eq_true_iff.1 types
  obtain ⟨el, elemMap, types⟩ := (Option.any_eq_true _ _).1 types
  obtain ⟨el', viewed, same⟩ := (Option.any_eq_true _ _).1 types
  obtain rfl := laws.same_ty _ _ same
  obtain ⟨target, refers, viewed⟩ := Option.bind_eq_some_iff.1 viewed
  obtain ⟨tr, typed0, refers0⟩ := Option.bind_eq_some_iff.1 type0
  obtain ⟨_, p, ms, q, ss, keys, refers', content, _, _, _, _, captured, own, _⟩ := mapEntriesAt_parts taken.2.2
  obtain rfl := Option.some.inj (refers.symm.trans refers')
  simp only [captureTyped, Bool.and_eq_true] at captured
  obtain ⟨e0, element, _⟩ := (Option.any_eq_true _ _).1 captured.2
  obtain ⟨entry, eq, layout⟩ := laws.entries_viewed tc ty0 target _ e0 cells keyed elemMap viewed element
  exact ⟨tr, ty0, target, e0, p, ms, q, ss, keys, typed0, refers0, refers, entry, element, layout, content, own,
    captured.1.1.2, by simp [entryTy, cells, keyed, elemMap, eq],
    by simp [StateSetting.entryElement, cells, viewed, eq]⟩

end Kernel.DescribeProof.HeldReferences
