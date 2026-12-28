import Whitefoot.OwnProofs.SlotOfFit
import Whitefoot.StateProof.Basics

/-! # The readonly number table of a keyed selection -/

namespace Kernel.StateProof

variable {σ : StateSetting}

/-- The fixed table of a map that fits supplies exactly the number
selected by a valid KeySet. This uses no element of the selection, so
also applies to a capture of zero entries [PRE-1, MSR-1]. -/
theorem entries_word {T : Type} {tc : TypeCells T} {t el : T} {s : Store} {m : Place}
    {heap : Bool} {tag : Nat} {ps : Parts} {ks : Prelude.KeySet} {keys : List Place}
    {view : σ.Ty} (decl : σ.entriesLength view [.field "len"] = true)
    (valid : ks.valid = true) (elem : tc.elem t = some el) (keyed : tc.keyed t = true)
    (stored : ownedAt s m = some (.agg heap tag ps))
    (fit : fitsTy tc t (.agg heap tag ps) = true) :
    let w : EntriesWord := ⟨m, ks.keys.length, keys⟩
    EntriesWord.ofView σ view ((Sel.entries m ks).capture keys) [.field "len"] = some w ∧
    w.inMap (.agg heap tag ps) = true ∧ ownedAt s w.place = some w.value := by
  unfold Prelude.KeySet.valid at valid
  have bound : ks.keys.length < 2 ^ 64 := (of_decide_eq_true (Bool.and_eq_true_iff.1 valid).1).2.2.1
  obtain ⟨cap, slots, rfl, _⟩ := keyed_fit_except (ex := []) fit rfl elem keyed
  have number : (Owned.agg heap tag (RowKept.mapParts cap slots)).at? [Layout.lengths, ks.keys.length] =
      some (.int 64 false ks.keys.length) := rfl
  have table : (Owned.agg heap tag (RowKept.mapParts cap slots)).at? [Layout.lengths] =
      some (.keyed (.nil (.map true))) := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [EntriesWord.ofView, decl, Sel.entries, Sel.capture, Place.keyedBase, bound]
    rfl
  · simp [EntriesWord.inMap, table, number, EntriesWord.value]
  · change ownedAt s ⟨m.root, m.path ++ [Layout.lengths, ks.keys.length]⟩ = _
    rw [ownedAt_suffix, stored]
    exact number

end Kernel.StateProof
