module

public import Whitefoot.DescriptorBorrow

@[expose] public section


namespace Kernel

theorem descriptor_shape {cells : Tree → Option SelectorCells} {p : Tree} {d : DescriptorBorrow}
    (found : descriptorBorrow? cells p = some d) :
    ∃ s, p.kids.getLast? = some s ∧
      ((∃ o f, s.kids = [.leaf o,.leaf f] ∧ d.index = none ∧ d.base = .node p.prod p.kids.dropLast) ∨
       (∃ o a c, s.kids = [.leaf o,.node "atom" a,.leaf c] ∧ d.index = some (.node "atom" a) ∧
         (d.base = .node p.prod p.kids.dropLast ∨ ∃ u dot f, p.kids.dropLast.getLast? = some u ∧
          u.kids = [.leaf dot,.leaf f] ∧ d.base = .node p.prod p.kids.dropLast.dropLast))) := by
  unfold descriptorBorrow? at found
  obtain ⟨s,last,h⟩ := Option.bind_eq_some_iff.mp found
  refine ⟨s,last,?_⟩
  dsimp only at h
  split at h
  · rename_i o f kids
    refine Or.inl ⟨o,f,kids,?_⟩
    iterate 3 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨rfl,rfl⟩
  · rename_i o a c kids
    refine Or.inr ⟨o,a,c,kids,?_⟩
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at h
    split at h
    · cases h
      exact ⟨rfl,.inl rfl⟩
    · obtain ⟨u,prev,h⟩ := Option.bind_eq_some_iff.mp h
      try dsimp only at h
      split at h
      · rename_i dot f pair
        iterate 3 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        exact ⟨rfl,.inr ⟨u,dot,f,prev,pair,rfl⟩⟩
      · contradiction
  · contradiction

/-- The selector of a descriptor may be one by its form. -/
theorem descriptor_step {cells : Tree → Option SelectorCells} {p : Tree} {d : DescriptorBorrow}
    (found : descriptorBorrow? cells p = some d) :
    ∃ s, p.kids.getLast? = some s ∧ ((∃ o f, s.kids = [.leaf o, .leaf f] ∧ f.text = "all") ∨
      ∃ o a c, s.kids = [.leaf o, .node "atom" a, .leaf c]) := by
  unfold descriptorBorrow? at found
  obtain ⟨s, last, h⟩ := Option.bind_eq_some_iff.mp found
  refine ⟨s, last, ?_⟩
  dsimp only at h
  split at h
  · rename_i o f kids
    obtain ⟨_, named, _⟩ := Option.bind_eq_some_iff.mp h
    have both : (o.text == "." && f.text == "all") = true := by
      unfold guard at named
      split at named <;> first | assumption | cases named
    rw [Bool.and_eq_true] at both
    exact .inl ⟨o, f, kids, eq_of_beq both.2⟩
  · rename_i o a c kids
    exact .inr ⟨o, a, c, kids⟩
  · contradiction

end Kernel
