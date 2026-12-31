module

public import Whitefoot.StateProof.Header.Lookup
public import Whitefoot.DescribeProof.VersionsKept

/-! # Replay when the input is the entering version [STATE-5] -/

@[expose] public section


namespace Kernel.StateProof.HeaderLookup

private theorem keepHeader {a b : Owned} {d : Need} (h : Holds d a) (same : SameParts a b)
    (leaf : ∀ i rest, d ≠ .childAt i rest) : Holds d b := by
  cases same with
  | keyed => cases h
  | agg _ _ _ _ _ size =>
    cases h with
    | tag => exact .tag
    | count n => exact .count (size.symm.trans n)
    | room lt => exact .room (by rw [← size]; exact lt)
    | childAt => exact absurd rfl (leaf _ _)

theorem Holds.mixed {a b c : Owned} {d : Need} (ha : Holds d a) (hb : Holds d b)
    (m : Mix a b c) : Holds d c := by
  induction d generalizing a b c with
  | childAt i rest ih =>
    cases ha with
    | @childAt hp t ps _ u _ hu h =>
      cases hb with
      | @childAt k s qs _ v _ hv h' =>
        obtain ⟨hp', t', cs, rfl⟩ : ∃ hp' t' cs, c = .agg hp' t' cs := by
          rcases m.header with head | head <;> have e := head.1 <;>
            cases c <;> simp [Owned.tag?] at e ⊢
        have part := m.step i
        rw [at_part, at_part, at_part, hu, hv] at part
        rcases part with eq | eq | ⟨_, _, w, eu, ev, eq, mix⟩
        · exact .childAt eq h
        · exact .childAt eq h'
        · cases eu
          cases ev
          exact .childAt eq (ih h h' mix)
  | _ =>
    cases m with
    | left => exact ha
    | right => exact hb
    | parts _ _ _ shape _ _ _ _ =>
      rcases shape with same | same
      · exact keepHeader ha same (by intros; simp)
      · exact keepHeader hb same (by intros; simp)

/-- A holder can keep its path across an inner loop even if that
loop has no summary of the holder. -/
theorem entering_lookup {σ : StateSetting} {idx : String → Option Int} {path : SPath}
    {base : Place} {ty : σ.Ty} {proj : Option (Projection σ)} {g : Held} {ds : List Need} {y x : Owned}
    (lk : Lookup σ idx path base ty proj g ds y x) (pj : Bool) (cs : List ChangedPlace) :
    Lookup σ idx path base ty proj g ds (headerOverlay σ pj y x ty cs) x := by
  have mix := headerOverlay_mix (σ := σ) pj y x ty cs
  exact ⟨fun d hd => (lk.version d hd).mixed (lk.store d hd) mix, lk.store, lk.resolve⟩

end Kernel.StateProof.HeaderLookup
