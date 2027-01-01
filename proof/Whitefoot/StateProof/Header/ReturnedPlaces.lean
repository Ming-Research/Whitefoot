module

public import Whitefoot.StateProof.Header.HeadsAbove
public import Whitefoot.StateProof.CallWrites.Fold
public import Whitefoot.StateProof.CallWrites.Observed

/-!
# Places kept by the writes of a call [STATE-3, STATE-6]

Use the description of the complete row in `CallWrites.Became`. At and below a
written place the version is the returned store's. Every other value keeps how it is
stored. So each value of the version is of the kind it had or of the kind the
returned store has there. This includes overlapping
entries of the row, in either order. The windows a table row then gives are
followed in `WindowPlaces.lean`.
-/

@[expose] public section


namespace Kernel.StateProof

open NamedPlaces Kernel.StateProof.CallWrites

variable {σ : StateSetting} {o x y : Owned}

theorem call_kinds {Q : Path → Prop} (mixed : Mixed Q o x y) (due : ∀ p, Q p → Due Q o x p) (r : Path) :
    kindAt (some y) r = kindAt (some o) r ∨ kindAt (some y) r = kindAt (some x) r := by
  by_cases taken : ∃ d, Q d ∧ d <+: r
  · obtain ⟨d, hd, dr⟩ := taken
    obtain ⟨a, ha, ad, takes⟩ := taken_at due hd
    exact .inr (kindAt_of_at (mixed.under a r ha takes (ad.trans dr)))
  · exact .inl (kindAt_of_layout (mixed.parents r fun q hq pre => taken ⟨q, hq, pre⟩))

namespace SavedInput

variable {locs : List HeaderLoc} {root : String} {projection : Option String} {base : Option Place}
  {parent : Option Held} {ty refTy : Option σ.Ty} {g : Held} {cs : List (Option Owned)}

/-- The writes named by the row give one more content with the same
witness, even where they fill or empty a slot. -/
theorem NamesHeld.written {input old new : Option Held} {Q : Path → Prop}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs)
    (before : ownedOf old ∈ cs) (post : ownedOf input ∈ cs)
    (became : Became Q Q input new old) :
    NamesHeld σ locs root projection base parent ty refTy g (ownedOf new :: cs) := by
  rcases became with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨w, z, m, rfl, returned, rfl, mixed, due⟩
  · refine n.weaken (fun _ h => h) fun c hc => ?_
    rcases List.mem_cons.1 hc with rfl | mem
    · exact before
    · exact mem
  · refine n.weaken (fun _ h => h) fun c hc => ?_
    rcases List.mem_cons.1 hc with rfl | mem
    · exact post
    · exact mem
  · rw [returned] at post
    refine n.add (fun _ _ => rfl) fun p hp q way r i s eq k each => ?_
    rcases call_kinds mixed due r with same | same
    · exact same.trans (each _ before)
    · exact same.trans (each _ post)

end SavedInput
end Kernel.StateProof
