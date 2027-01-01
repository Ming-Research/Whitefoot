module

public import Whitefoot.DescribeProof.WaysKept.Paths
public import Whitefoot.StateProof.Header.Names
public import Whitefoot.StateProof.PlacesAgree
public import Whitefoot.ConcurrencyProof.CopyEntries
public import Whitefoot.OwnProofs.WordPlaces

/-! # Paths to a selected length in two stores (#2316) -/

@[expose] public section


namespace Kernel.WaysKept

open StateProof StateProof.HeaderPlaces StateProof.PlacesAgree

variable {σ : StateSetting} {s t : Store} {h : Held} {w : EntriesWord}

/-- Only the fixed number table of a map which supplied this reference
has to remain intact. Its entries may change. -/
def TablesKept (s t : Store) (h : Held) : Prop :=
  ∀ w : EntriesWord, w.held = h → ∀ a, ownedAt s w.map = some a → w.inMap a = true →
    ownedAt t (w.map.below [Layout.lengths]) = some (.keyed (.nil (.map true)))

namespace MapPaths

theorem inMap_iff {a : Owned} : w.inMap a = true ↔
    a.at? [Layout.lengths] = some (.keyed (.nil (.map true))) := by
  constructor
  · unfold EntriesWord.inMap
    split <;> simp_all
  · intro eq
    have hit : a.at? ([Layout.lengths] ++ [w.count]) = some w.value := by
      rw [rel_at?_append, eq]
      rfl
    unfold EntriesWord.inMap
    rw [eq]
    exact beq_iff_eq.mpr hit

theorem held_inj {u : EntriesWord} (eq : w.held = u.held) : w = u := by
  obtain ⟨m, n, ks⟩ := w
  obtain ⟨p, k, ls⟩ := u
  obtain ⟨places, rfl⟩ := Held.ref.inj eq
  have one : (m.below [Layout.lengths]).below [n] = (p.below [Layout.lengths]).below [k] := by
    rw [below_twice, below_twice]
    exact places
  obtain ⟨maps, rfl⟩ := below_one_inj one
  obtain ⟨rfl, _⟩ := below_one_inj maps
  rfl

end MapPaths
end Kernel.WaysKept
