module

public import Whitefoot.SyntaxProof.DeliveryLeaves

/-!
# The two judgments agree on every statement, value form and arm

A conditional, a match, a loop, a counted loop, an atomic statement and a
binding of a value form agree when the blocks they hold agree (`QS`); an arm
when its block does (`QA`); a value form when each of its arms or branches
does (`QV`). Induction over `W` gives each from reachability, the place of
deliveries and a delivering path of each nested value form (`w_mot`), and
`judge_iff` reads `judgeInitializer` and `pathsDeliver` of a value form from
its branches.
-/

@[expose] public section


namespace Kernel

namespace DeliveryProof

/-! ## Children of each form -/

theorem size_leaf (t : Tok) : size (.leaf t) = 1 := rfl

/-- The children of a node outside `T` are inert, and those of `T` are
children. -/
def Active (kids T : List Tree) : Prop := (∀ z ∈ T, z ∈ kids) ∧ ∀ z ∈ kids, z ∈ T ∨ inert z = true

theorem active_del {kids T : List Tree} (h : Active kids T) (g : Nat) :
    0 < fsum (deliveries g) kids ↔ ∃ z ∈ T, 0 < deliveries g z := by
  rw [fsum_pos]
  constructor
  · rintro ⟨z, hz, hp⟩
    rcases h.2 z hz with hT | hi
    · exact ⟨z, hT, hp⟩
    · rw [deliveries_inert g z hi] at hp
      exact absurd hp (Nat.lt_irrefl 0)
  · rintro ⟨z, hz, hp⟩
    exact ⟨z, h.1 z hz, hp⟩

theorem active_brk {kids T : List Tree} (h : Active kids T) (lbl : Option String) (g : Nat)
    (N : List (Option String)) :
    kids.any (breaksTo lbl g N) = true ↔ ∃ z ∈ T, breaksTo lbl g N z = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z, hz, hp⟩
    rcases h.2 z hz with hT | hi
    · exact ⟨z, hT, hp⟩
    · rw [breaksTo_inert lbl g N z hi] at hp
      cases hp
  · rintro ⟨z, hz, hp⟩
    exact ⟨z, h.1 z hz, hp⟩

theorem active_form1 {A S : List Tree} {o c : Tok} (hA : Quiet A) :
    Active (A ++ .leaf o :: (S ++ [.leaf c])) S := by
  refine ⟨fun z hz => List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr
    (List.mem_append.mpr (Or.inl hz))))), fun z hz => ?_⟩
  rcases List.mem_append.mp hz with h | h
  · exact Or.inr (hA z h)
  rcases List.mem_cons.mp h with rfl | h
  · exact Or.inr rfl
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  rw [List.mem_singleton.mp h]
  exact Or.inr rfl

theorem active_formElse {A S S2 : List Tree} {o c e o2 c2 : Tok} (hA : Quiet A) :
    Active (A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2]))) (S ++ S2) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rcases List.mem_append.mp hz with h | h
    · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl h)))))
    · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr
        (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
          (List.mem_append.mpr (Or.inl h)))))))))))))
  · rcases List.mem_append.mp hz with h | h
    · exact Or.inr (hA z h)
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append.mpr (Or.inl h))
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append.mpr (Or.inr h))
    rw [List.mem_singleton.mp h]
    exact Or.inr rfl

theorem active_formElif {A S : List Tree} {o c e : Tok} {z : Tree} (hA : Quiet A) :
    Active (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z])) (S ++ [z]) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases List.mem_append.mp hw with h | h
    · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl h)))))
    · rw [List.mem_singleton.mp h]
      simp
  · rcases List.mem_append.mp hw with h | h
    · exact Or.inr (hA w h)
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append.mpr (Or.inl h))
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    rw [List.mem_singleton.mp h]
    exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))

theorem active_let {A B : List Tree} {v : Tree} (hA : Quiet A) (hB : Quiet B) : Active (A ++ v :: B) [v] := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [List.mem_singleton.mp hw]
    exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  · rcases List.mem_append.mp hw with h | h
    · exact Or.inr (hA w h)
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (List.mem_singleton.mpr rfl)
    · exact Or.inr (hB w h)

/-- A child that is inert or a statement node. -/
def Bland (z : Tree) : Prop := inert z = true ∨ ∃ y, z = .node "stmt" [y]

theorem bland_form1 {A S : List Tree} {o c : Tok} (hA : Quiet A) (hS : Wrapped S) :
    ∀ z ∈ A ++ .leaf o :: (S ++ [.leaf c]), Bland z := by
  intro z hz
  rcases (active_form1 (o := o) (c := c) (S := S) hA).2 z hz with h | h
  · exact Or.inr (hS z h)
  · exact Or.inl h

theorem bland_formElse {A S S2 : List Tree} {o c e o2 c2 : Tok} (hA : Quiet A) (hS : Wrapped S)
    (hS2 : Wrapped S2) :
    ∀ z ∈ A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2])), Bland z := by
  intro z hz
  rcases (active_formElse (o := o) (c := c) (e := e) (o2 := o2) (c2 := c2) (S := S) (S2 := S2) hA).2 z hz with
    h | h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inr (hS z h)
    · exact Or.inr (hS2 z h)
  · exact Or.inl h

theorem bland_preElif {A S : List Tree} {o c e : Tok} (hA : Quiet A) (hS : Wrapped S) :
    ∀ z ∈ A ++ .leaf o :: (S ++ [.leaf c, .leaf e]), Bland z := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact Or.inl (hA z h)
  rcases List.mem_cons.mp h with rfl | h
  · exact Or.inl rfl
  rcases List.mem_append.mp h with h | h
  · exact Or.inr (hS z h)
  rcases List.mem_cons.mp h with rfl | h
  · exact Or.inl rfl
  rw [List.mem_singleton.mp h]
  exact Or.inl rfl

theorem elif_split (A S : List Tree) (o c e : Tok) (z : Tree) :
    A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]) = (A ++ .leaf o :: (S ++ [.leaf c, .leaf e])) ++ [z] := by
  simp

theorem bland_ifv {z : Tree} (h : Bland z) : (z.prod == "if_stmt" || z.prod == "value_if") = false := by
  rcases h with h | ⟨y, rfl⟩
  · obtain ⟨h1, h2, _⟩ := inert_prod h
    rw [h1, h2]
    rfl
  · first | rfl | decide | simp [Tree.prod]

theorem bland_if {z : Tree} (h : Bland z) : (z.prod == "if_stmt") = false := by
  rcases h with h | ⟨y, rfl⟩
  · exact (inert_prod h).1
  · first | rfl | decide | simp [Tree.prod]

theorem bland_vif {z : Tree} (h : Bland z) : (z.prod == "value_if") = false := by
  rcases h with h | ⟨y, rfl⟩
  · exact (inert_prod h).2.1
  · first | rfl | decide | simp [Tree.prod]

/-- The arms among a match's children. -/
theorem filter_arms {A arms : List Tree} {o c : Tok} (hA : Quiet A) (harm : ∀ a ∈ arms, a.prod = "arm") :
    (A ++ Tree.leaf o :: (arms ++ [Tree.leaf c])).filter (·.prod == "arm") = arms := by
  have e : A ++ Tree.leaf o :: (arms ++ [Tree.leaf c]) = (A ++ [Tree.leaf o]) ++ (arms ++ [Tree.leaf c]) := by
    simp
  have h1 : ∀ z ∈ A ++ [Tree.leaf o], (z.prod == "arm") = false := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact (inert_prod (hA z h)).2.2.2.1
    · rw [List.mem_singleton.mp h]
      first | rfl | decide | simp [Tree.prod]
  have h2 : ∀ z ∈ arms, (z.prod == "arm") = true := by
    intro z hz
    rw [harm z hz]
    first | rfl | decide
  have h3 : ∀ z ∈ [Tree.leaf c], (z.prod == "arm") = false := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    first | rfl | decide | simp [Tree.prod]
  rw [e, List.filter_append, filter_skip h1, List.filter_append, filter_keep h2, filter_skip h3] <;> simp

theorem sizeL_form1 (A S : List Tree) (o c : Tok) :
    sizeL (A ++ .leaf o :: (S ++ [.leaf c])) = sizeL A + sizeL S + 2 := by
  have h1 := sizeL_append A (.leaf o :: (S ++ [.leaf c]))
  have h2 := sizeL_cons (.leaf o) (S ++ [.leaf c])
  have h3 := sizeL_append S [.leaf c]
  have h4 := sizeL_cons (.leaf c) []
  have h5 := sizeL_nil
  have h6 := size_leaf o
  have h7 := size_leaf c
  omega

theorem sizeL_formElse (A S S2 : List Tree) (o c e o2 c2 : Tok) :
    sizeL (A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2]))) =
      sizeL A + sizeL S + sizeL S2 + 5 := by
  have h1 := sizeL_append A (.leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2])))
  have h2 := sizeL_cons (.leaf o) (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2]))
  have h3 := sizeL_append S (.leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2]))
  have h4 := sizeL_cons (.leaf c) (.leaf e :: .leaf o2 :: (S2 ++ [.leaf c2]))
  have h5 := sizeL_cons (.leaf e) (.leaf o2 :: (S2 ++ [.leaf c2]))
  have h6 := sizeL_cons (.leaf o2) (S2 ++ [.leaf c2])
  have h7 := sizeL_append S2 [.leaf c2]
  have h8 := sizeL_cons (.leaf c2) []
  have h9 := sizeL_nil
  have := size_leaf o
  have := size_leaf c
  have := size_leaf e
  have := size_leaf o2
  have := size_leaf c2
  omega

theorem sizeL_formElif (A S : List Tree) (o c e : Tok) (z : Tree) :
    sizeL (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z])) = sizeL A + sizeL S + size z + 3 := by
  have h1 := sizeL_append A (.leaf o :: (S ++ [.leaf c, .leaf e, z]))
  have h2 := sizeL_cons (.leaf o) (S ++ [.leaf c, .leaf e, z])
  have h3 := sizeL_append S [.leaf c, .leaf e, z]
  have h4 := sizeL_cons (.leaf c) [.leaf e, z]
  have h5 := sizeL_cons (.leaf e) [z]
  have h6 := sizeL_cons z []
  have h7 := sizeL_nil
  have := size_leaf o
  have := size_leaf c
  have := size_leaf e
  omega

theorem sizeL_formLet (A B : List Tree) (v : Tree) : sizeL (A ++ v :: B) = sizeL A + size v + sizeL B := by
  have h1 := sizeL_append A (v :: B)
  have h2 := sizeL_cons v B
  omega

/-! ## Paths through a loop and a binding -/

theorem loop_through {X : List (Nat × PathEnd)} :
    (∃ p ∈ X.filterMap loopOut, p.2 = .through) ↔ ∃ q ∈ X, q.2 = .breakTo 0 := by
  constructor
  · rintro ⟨p, hp, hpe⟩
    obtain ⟨q, hq, hg⟩ := List.mem_filterMap.mp hp
    exact ⟨q, hq, ((loopOut_spec q p hg).2.1).mp hpe⟩
  · rintro ⟨⟨k, e⟩, hq, hqe⟩
    have he : e = .breakTo 0 := hqe
    subst he
    exact ⟨(k, .through), List.mem_filterMap.mpr ⟨(k, .breakTo 0), hq, rfl⟩, rfl⟩

theorem loop_delivers {X : List (Nat × PathEnd)} :
    (∃ p ∈ X.filterMap loopOut, p.2 = .delivers) ↔ ∃ q ∈ X, q.2 = .delivers := by
  constructor
  · rintro ⟨p, hp, hpe⟩
    obtain ⟨q, hq, hg⟩ := List.mem_filterMap.mp hp
    exact ⟨q, hq, ((loopOut_spec q p hg).2.2.1).mp hpe⟩
  · rintro ⟨⟨k, e⟩, hq, hqe⟩
    have he : e = .delivers := hqe
    subst he
    exact ⟨(k, .delivers), List.mem_filterMap.mpr ⟨(k, .delivers), hq, rfl⟩, rfl⟩

theorem loop_break (d : Nat) {X : List (Nat × PathEnd)} :
    (∃ p ∈ X.filterMap loopOut, p.2 = .breakTo d) ↔ ∃ q ∈ X, q.2 = .breakTo (d + 1) := by
  constructor
  · rintro ⟨p, hp, hpe⟩
    obtain ⟨q, hq, hg⟩ := List.mem_filterMap.mp hp
    exact ⟨q, hq, ((loopOut_spec q p hg).2.2.2 d).mp hpe⟩
  · rintro ⟨⟨k, e⟩, hq, hqe⟩
    have he : e = .breakTo (d + 1) := hqe
    subst he
    exact ⟨(k, .breakTo d), List.mem_filterMap.mpr ⟨(k, .breakTo (d + 1)), hq, rfl⟩, rfl⟩

theorem loop_inv {L : List (Option String)} {lbl : Option String} {X : List (Nat × PathEnd)}
    (h : ∀ q ∈ X, PInv (lbl :: L) q) : ∀ p ∈ X.filterMap loopOut, PInv L p := by
  intro p hp
  obtain ⟨q, hq, hg⟩ := List.mem_filterMap.mp hp
  exact loopOut_inv q p (h q hq) hg

theorem let_through {X : List (Nat × PathEnd)} :
    (∃ p ∈ X.filterMap letOut, p.2 = .through) ↔ ∃ q ∈ X, q.2 = .delivers := by
  constructor
  · rintro ⟨p, hp, hpe⟩
    obtain ⟨q, hq, hg⟩ := List.mem_filterMap.mp hp
    exact ⟨q, hq, ((letOut_spec q p hg).2.1).mp hpe⟩
  · rintro ⟨⟨k, e⟩, hq, hqe⟩
    have he : e = .delivers := hqe
    subst he
    exact ⟨(0, .through), List.mem_filterMap.mpr ⟨(k, .delivers), hq, rfl⟩, rfl⟩

theorem let_nodeliver {X : List (Nat × PathEnd)} : ¬ ∃ p ∈ X.filterMap letOut, p.2 = .delivers := by
  rintro ⟨p, hp, hpe⟩
  obtain ⟨q, _, hg⟩ := List.mem_filterMap.mp hp
  exact (letOut_spec q p hg).1 hpe

theorem let_break (d : Nat) {X : List (Nat × PathEnd)} :
    (∃ p ∈ X.filterMap letOut, p.2 = .breakTo d) ↔ ∃ q ∈ X, q.2 = .breakTo d := by
  constructor
  · rintro ⟨p, hp, hpe⟩
    obtain ⟨q, hq, hg⟩ := List.mem_filterMap.mp hp
    exact ⟨q, hq, ((letOut_spec q p hg).2.2 d).mp hpe⟩
  · rintro ⟨⟨k, e⟩, hq, hqe⟩
    have he : e = .breakTo d := hqe
    subst he
    exact ⟨(0, .breakTo d), List.mem_filterMap.mpr ⟨(k, .breakTo d), hq, rfl⟩, rfl⟩

theorem let_inv {L : List (Option String)} {X : List (Nat × PathEnd)} (h : ∀ q ∈ X, PInv L q) :
    ∀ p ∈ X.filterMap letOut, PInv L p := by
  intro p hp
  obtain ⟨q, hq, hg⟩ := List.mem_filterMap.mp hp
  exact letOut_inv q p (h q hq) hg

/-! ## Fuel -/

theorem qb_del {S : List Tree} (hB : QB S) {g g' : Nat} (hg : sizeL S ≤ g) (hg' : sizeL S ≤ g') :
    (∃ x ∈ S, 0 < deliveries g x) ↔ ∃ x ∈ S, 0 < deliveries g' x :=
  (hB.1 [] (2 * sizeL S + 1) g (Nat.le_refl _) hg).2.1.symm.trans
    (hB.1 [] (2 * sizeL S + 1) g' (Nat.le_refl _) hg').2.1

theorem qb_brk {S : List Tree} (hB : QB S) (lbl : Option String) (N : List (Option String)) {g g' : Nat}
    (hg : sizeL S ≤ g) (hg' : sizeL S ≤ g') :
    (∃ x ∈ S, breaksTo lbl g N x = true) ↔ ∃ x ∈ S, breaksTo lbl g' N x = true :=
  (hB.2 N lbl [] (2 * sizeL S + 1) g (Nat.le_refl _) hg).symm.trans
    (hB.2 N lbl [] (2 * sizeL S + 1) g' (Nat.le_refl _) hg')

/-- A block of one statement that is not wrapped agrees when the statement
does: the else-position conditional's block. -/
theorem qb_one {z : Tree} (hz : QS z) : QB [z] := by
  obtain ⟨_, hE, hB⟩ := hz
  have hz1 := size_pos z
  have hsz : sizeL [z] = size z := by
    have h1 := sizeL_cons z []
    have h2 := sizeL_nil
    omega
  have hnil := qb_nil
  refine ⟨fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · rw [hsz] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hE' := hE L f' g (by omega) hg
    have hN := hnil.1 L f' 0 (by have := sizeL_nil; omega) (Nat.le_of_eq sizeL_nil)
    refine ⟨?_, ?_, ?_⟩
    · rw [bp_cons_through]
      have e : blk g [z] = completes g z := rfl
      rw [e]
      constructor
      · intro h
        exact hE'.1.mp h.1
      · intro h
        exact ⟨hE'.1.mpr h, hN.1.mpr rfl⟩
    · rw [bp_cons_end (e := .delivers) (by simp)]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact ⟨z, List.mem_singleton.mpr rfl, hE'.2.1.mp h⟩
        · obtain ⟨x, hx, _⟩ := hN.2.1.mp h
          cases hx
      · rintro ⟨x, hx, hpos⟩
        rw [List.mem_singleton.mp hx] at hpos
        exact Or.inl (hE'.2.1.mpr hpos)
    · intro p hp
      obtain ⟨q, hq, h⟩ := mem_blockPaths_cons.mp hp
      rcases h with ⟨hqt, r, hr, rfl⟩ | ⟨_, rfl⟩
      · exact pinv_shift (pinv_through (hE'.2.2 q hq) hqt) (hN.2.2 r hr)
      · exact hE'.2.2 _ hq
  · rw [hsz] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hb := hB N lbl L₀ f' g (by omega) hg
    have hN := hnil.2 N lbl L₀ f' 0 (by have := sizeL_nil; omega) (Nat.le_of_eq sizeL_nil)
    rw [bp_cons_end (e := .breakTo N.length) (by simp)]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact ⟨z, List.mem_singleton.mpr rfl, hb.mp h⟩
      · obtain ⟨x, hx, _⟩ := hN.mp h
        cases hx
    · rintro ⟨x, hx, hbx⟩
      rw [List.mem_singleton.mp hx] at hbx
      exact Or.inl (hb.mpr hbx)

/-! ## What the induction proves of arms and value forms -/

/-- The block of an arm. -/
abbrev armBlock (a : Tree) : List Tree := (bracedBlocks a.kids).headD []

/-- The two judgments agree on an arm: on its block, and on what the arm
holds through it. -/
def QA (a : Tree) : Prop :=
  QB (armBlock a) ∧ sizeL (armBlock a) + 1 ≤ size a ∧
  (∀ g, size a ≤ g → (0 < deliveries g a ↔ ∃ x ∈ armBlock a, 0 < deliveries g x)) ∧
  (∀ lbl g N, size a ≤ g → (breaksTo lbl g N a = true ↔ ∃ x ∈ armBlock a, breaksTo lbl g N x = true))

/-- The two judgments agree on a value form: its arms or branches are one
list at every fuel past its size, and they agree on each. -/
def QV (v : Tree) : Prop :=
  ∃ Bs : List (List Tree),
    (∀ f, size v ≤ f → initBranches f v = Bs) ∧
    (∀ b ∈ Bs, QB b ∧ sizeL b + 1 ≤ size v) ∧
    (∀ lbl g N, size v ≤ g → (breaksTo lbl g N v = true ↔ ∃ b ∈ Bs, ∃ x ∈ b, breaksTo lbl g N x = true))

/-- What the induction over `W` proves of each kind of tree. -/
def Mot (F : Nat) : WKind → Tree → Prop
  | .stmt, y => Hyp F y → 2 * size y ≤ F → QS y
  | .value, v => Hyp F v → 2 * size v ≤ F → QV v
  | .arm, a => Hyp F a → 2 * size a ≤ F → QA a

/-- The block of a form with one block agrees. -/
theorem qb_form1 {F : Nat} {p : String} {A S : List Tree} {o c : Tok} (hA : Plain A) (ho : o.text = "{")
    (hc : c.text = "}") (hS : Wrapped S) (ih : ∀ y, Tree.node "stmt" [y] ∈ S → Mot F .stmt y)
    (hyp : Hyp F (.node p (A ++ .leaf o :: (S ++ [.leaf c]))))
    (hF : 2 * size (.node p (A ++ .leaf o :: (S ++ [.leaf c]))) ≤ F) : QB S :=
  qb_in hyp (by rw [bb_form1 hA.2 ho hc (wrapped_nodes hS)]; exact List.mem_singleton.mpr rfl) hS
    (fun y hy h1 h2 => ih y hy h2 h1) (by have := sizeL_form1 A S o c; omega) hF

theorem qb_else {F : Nat} {p : String} {A S S2 : List Tree} {o c e o2 c2 : Tok} (hA : Plain A)
    (ho : o.text = "{") (hc : c.text = "}") (hS : Wrapped S) (he : e.text ≠ "{") (ho2 : o2.text = "{")
    (hc2 : c2.text = "}") (hS2 : Wrapped S2) (ih : ∀ y, Tree.node "stmt" [y] ∈ S → Mot F .stmt y)
    (ih2 : ∀ y, Tree.node "stmt" [y] ∈ S2 → Mot F .stmt y)
    (hyp : Hyp F (.node p (A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2])))))
    (hF : 2 * size (.node p (A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2])))) ≤ F) :
    QB S ∧ QB S2 := by
  have hbb := bb_formElse hA.2 ho hc (wrapped_nodes hS) he ho2 hc2 (wrapped_nodes hS2)
  have hsz := sizeL_formElse A S S2 o c e o2 c2
  refine ⟨qb_in hyp (by rw [hbb]; exact List.mem_cons.mpr (Or.inl rfl)) hS (fun y hy h1 h2 => ih y hy h2 h1)
    (by omega) hF, qb_in hyp (by rw [hbb]; exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl))) hS2
    (fun y hy h1 h2 => ih2 y hy h2 h1) (by omega) hF⟩

theorem qb_elif {F : Nat} {p : String} {A S : List Tree} {o c e : Tok} {z : Tree} (hA : Plain A)
    (ho : o.text = "{") (hc : c.text = "}") (hS : Wrapped S) (he : e.text ≠ "{")
    (ih : ∀ y, Tree.node "stmt" [y] ∈ S → Mot F .stmt y)
    (hyp : Hyp F (.node p (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]))))
    (hF : 2 * size (.node p (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]))) ≤ F) : QB S :=
  qb_in hyp (by rw [bb_formElif hA.2 ho hc (wrapped_nodes hS) he]; exact List.mem_singleton.mpr rfl) hS
    (fun y hy h1 h2 => ih y hy h2 h1) (by have := sizeL_formElif A S o c e z; omega) hF

/-! ## Statements with blocks -/

theorem qs_ifThen {A S : List Tree} {o c : Tok} (hA : Plain A) (ho : o.text = "{") (hc : c.text = "}")
    (hS : Wrapped S) (hB : QB S) : QS (.node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) := by
  have hbl := bland_form1 (o := o) (c := c) hA.1 hS
  have hact : Active (A ++ .leaf o :: (S ++ [.leaf c])) S := active_form1 hA.1
  have hsz := sizeL_form1 A S o c
  have hbb := bb_form1 hA.2 ho hc (wrapped_nodes hS)
  have hfb : formBlocks (.node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) = [S] := by
    rw [formBlocks_if, find?_none (fun z hz => bland_ifv (hbl z hz))]
    exact hbb
  have hfc : (A ++ Tree.leaf o :: (S ++ [Tree.leaf c])).find? (·.prod == "if_stmt") = none :=
    find?_none (fun z hz => bland_if (hbl z hz))
  have hpaths : ∀ f L, stmtPaths (f + 1) L (.node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) =
      blockPaths f L S ++ [(0, .through)] := by
    intro f L
    rw [stmtPaths_if, hfb]
    simp
  have hcomp : ∀ g, completes (g + 1) (.node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) = false := by
    intro g
    first
    | (rw [completes_if, hbb, hfc]; done)
    | (rw [completes_if, hbb, hfc]; rfl)
    | simp only [completes_if, hbb, hfc]
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hE := hB.1 L f' g' (by omega) (by omega)
    rw [hpaths, hcomp]
    refine ⟨⟨fun _ => rfl, fun _ => ⟨(0, .through), List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), rfl⟩⟩,
      ?_, ?_⟩
    · rw [deliveries_other (p := "if_stmt") (by decide) (by decide) (by decide), active_del hact]
      constructor
      · rintro ⟨p, hp, hpe⟩
        rcases List.mem_append.mp hp with h | h
        · exact hE.2.1.mp ⟨p, h, hpe⟩
        · rw [List.mem_singleton.mp h] at hpe
          cases hpe
      · intro h
        obtain ⟨p, hp, hpe⟩ := hE.2.1.mpr h
        exact ⟨p, List.mem_append.mpr (Or.inl hp), hpe⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hE.2.2 p h
      · rw [List.mem_singleton.mp h]
        exact pinv_through_end L 0 rfl
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hb := hB.2 N lbl L₀ f' g' (by omega) (by omega)
    rw [hpaths, breaksTo_other (p := "if_stmt") (by decide) (by decide) (by decide), active_brk hact]
    constructor
    · rintro ⟨p, hp, hpe⟩
      rcases List.mem_append.mp hp with h | h
      · exact hb.mp ⟨p, h, hpe⟩
      · rw [List.mem_singleton.mp h] at hpe
        cases hpe
    · intro h
      obtain ⟨p, hp, hpe⟩ := hb.mpr h
      exact ⟨p, List.mem_append.mpr (Or.inl hp), hpe⟩

/-- Two blocks agree as their concatenation of paths. -/
theorem two_through {g : Nat} {P1 P2 : List (Nat × PathEnd)} {S S2 : List Tree}
    (h1 : (∃ p ∈ P1, p.2 = .through) ↔ blk g S = false) (h2 : (∃ p ∈ P2, p.2 = .through) ↔ blk g S2 = false) :
    (∃ p ∈ P1 ++ P2, p.2 = .through) ↔ (blk g S && blk g S2) = false := by
  constructor
  · rintro ⟨p, hp, hpe⟩
    rcases List.mem_append.mp hp with h | h
    · simp [h1.mp ⟨p, h, hpe⟩]
    · simp [h2.mp ⟨p, h, hpe⟩]
  · intro h
    cases hb : blk g S
    · obtain ⟨p, hp, hpe⟩ := h1.mpr hb
      exact ⟨p, List.mem_append.mpr (Or.inl hp), hpe⟩
    · rw [hb, Bool.true_and] at h
      obtain ⟨p, hp, hpe⟩ := h2.mpr h
      exact ⟨p, List.mem_append.mpr (Or.inr hp), hpe⟩

theorem two_exists {α β : Type} {P1 P2 : List α} {S S2 : List β} {P : α → Prop} {Q : β → Prop}
    (h1 : (∃ p ∈ P1, P p) ↔ ∃ x ∈ S, Q x) (h2 : (∃ p ∈ P2, P p) ↔ ∃ x ∈ S2, Q x) :
    (∃ p ∈ P1 ++ P2, P p) ↔ ∃ x ∈ S ++ S2, Q x := by
  constructor
  · rintro ⟨p, hp, hP⟩
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨x, hx, hQ⟩ := h1.mp ⟨p, h, hP⟩
      exact ⟨x, List.mem_append.mpr (Or.inl hx), hQ⟩
    · obtain ⟨x, hx, hQ⟩ := h2.mp ⟨p, h, hP⟩
      exact ⟨x, List.mem_append.mpr (Or.inr hx), hQ⟩
  · rintro ⟨x, hx, hQ⟩
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨p, hp, hP⟩ := h1.mpr ⟨x, h, hQ⟩
      exact ⟨p, List.mem_append.mpr (Or.inl hp), hP⟩
    · obtain ⟨p, hp, hP⟩ := h2.mpr ⟨x, h, hQ⟩
      exact ⟨p, List.mem_append.mpr (Or.inr hp), hP⟩

theorem two_inv {L : List (Option String)} {P1 P2 : List (Nat × PathEnd)} (h1 : ∀ p ∈ P1, PInv L p)
    (h2 : ∀ p ∈ P2, PInv L p) : ∀ p ∈ P1 ++ P2, PInv L p := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact h1 p h
  · exact h2 p h

theorem qs_ifElse {A S S2 : List Tree} {o c e o2 c2 : Tok} (hA : Plain A) (ho : o.text = "{")
    (hc : c.text = "}") (hS : Wrapped S) (he : e.text ≠ "{") (ho2 : o2.text = "{") (hc2 : c2.text = "}")
    (hS2 : Wrapped S2) (hB : QB S) (hB2 : QB S2) :
    QS (.node "if_stmt" (A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2])))) := by
  have hbl := bland_formElse (o := o) (c := c) (e := e) (o2 := o2) (c2 := c2) hA.1 hS hS2
  have hact := active_formElse (o := o) (c := c) (e := e) (o2 := o2) (c2 := c2) (S := S) (S2 := S2) hA.1
  have hsz := sizeL_formElse A S S2 o c e o2 c2
  have hbb := bb_formElse hA.2 ho hc (wrapped_nodes hS) he ho2 hc2 (wrapped_nodes hS2)
  have hfb : formBlocks (.node "if_stmt" (A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 ::
      (S2 ++ [.leaf c2])))) = [S, S2] := by
    rw [formBlocks_if, find?_none (fun z hz => bland_ifv (hbl z hz))]
    exact hbb
  have hfc : (A ++ Tree.leaf o :: (S ++ Tree.leaf c :: Tree.leaf e :: Tree.leaf o2 :: (S2 ++ [Tree.leaf c2]))).find?
      (·.prod == "if_stmt") = none :=
    find?_none (fun z hz => bland_if (hbl z hz))
  have hpaths : ∀ f L, stmtPaths (f + 1) L (.node "if_stmt" (A ++ .leaf o :: (S ++ .leaf c :: .leaf e ::
      .leaf o2 :: (S2 ++ [.leaf c2])))) = blockPaths f L S ++ blockPaths f L S2 := by
    intro f L
    rw [stmtPaths_if, hfb]
    simp
  have hcomp : ∀ g, completes (g + 1) (.node "if_stmt" (A ++ .leaf o :: (S ++ .leaf c :: .leaf e ::
      .leaf o2 :: (S2 ++ [.leaf c2])))) = (blk g S && blk g S2) := by
    intro g
    first
    | (rw [completes_if, hbb, hfc]; done)
    | (rw [completes_if, hbb, hfc]; rfl)
    | simp only [completes_if, hbb, hfc]
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hE := hB.1 L f' g' (by omega) (by omega)
    have hE2 := hB2.1 L f' g' (by omega) (by omega)
    rw [hpaths, hcomp]
    refine ⟨two_through hE.1 hE2.1, ?_, two_inv hE.2.2 hE2.2.2⟩
    rw [deliveries_other (p := "if_stmt") (by decide) (by decide) (by decide), active_del hact]
    exact two_exists hE.2.1 hE2.2.1
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hpaths, breaksTo_other (p := "if_stmt") (by decide) (by decide) (by decide), active_brk hact]
    exact two_exists (hB.2 N lbl L₀ f' g' (by omega) (by omega)) (hB2.2 N lbl L₀ f' g' (by omega) (by omega))

theorem qs_ifElif {A S : List Tree} {o c e : Tok} {z : Tree} (hA : Plain A) (ho : o.text = "{")
    (hc : c.text = "}") (hS : Wrapped S) (he : e.text ≠ "{") (hzp : z.prod = "if_stmt") (hB : QB S)
    (hz : QS z) : QS (.node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]))) := by
  have hbl := bland_preElif (o := o) (c := c) (e := e) hA.1 hS
  have hact := active_formElif (o := o) (c := c) (e := e) (S := S) (z := z) hA.1
  have hsz := sizeL_formElif A S o c e z
  have hbb := bb_formElif hA.2 ho hc (wrapped_nodes hS) he (z := z)
  have hzb : (z.prod == "if_stmt" || z.prod == "value_if") = true := by rw [hzp] <;> rfl
  have hzc : (z.prod == "if_stmt") = true := by rw [hzp] <;> rfl
  have hf1 : (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z])).find?
      (fun k => k.prod == "if_stmt" || k.prod == "value_if") = some z := by
    rw [elif_split, find?_skip [z] (fun w hw => bland_ifv (hbl w hw))]
    exact find?_head [] hzb
  have hf2 : (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z])).find? (·.prod == "if_stmt") = some z := by
    rw [elif_split, find?_skip [z] (fun w hw => bland_if (hbl w hw))]
    exact find?_head [] hzc
  have hfb : formBlocks (.node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]))) = [S, [z]] := by
    rw [formBlocks_if, hf1]
    show bracedBlocks (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z])) ++ [[z]] = [S, [z]]
    rw [hbb] <;> rfl
  have hpaths : ∀ f L, stmtPaths (f + 1) L (.node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]))) =
      blockPaths f L S ++ blockPaths f L [z] := by
    intro f L
    rw [stmtPaths_if, hfb]
    simp
  have hcomp : ∀ g, completes (g + 1) (.node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]))) =
      (blk g S && blk g [z]) := by
    intro g
    first
    | (rw [completes_if, hbb, hf2]; done)
    | (rw [completes_if, hbb, hf2]; rfl)
    | simp only [completes_if, hbb, hf2, blk, List.getLast?_singleton]
  have hBz := qb_one hz
  have hszz : sizeL [z] = size z := by
    have h1 := sizeL_cons z []
    have h2 := sizeL_nil
    omega
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hE := hB.1 L f' g' (by omega) (by omega)
    have hE2 := hBz.1 L f' g' (by omega) (by omega)
    rw [hpaths, hcomp]
    refine ⟨two_through hE.1 hE2.1, ?_, two_inv hE.2.2 hE2.2.2⟩
    rw [deliveries_other (p := "if_stmt") (by decide) (by decide) (by decide), active_del hact]
    exact two_exists hE.2.1 hE2.2.1
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hpaths, breaksTo_other (p := "if_stmt") (by decide) (by decide) (by decide), active_brk hact]
    exact two_exists (hB.2 N lbl L₀ f' g' (by omega) (by omega)) (hBz.2 N lbl L₀ f' g' (by omega) (by omega))

/-- Whether `all` fails names a member it fails on. -/
theorem all_false {α : Type} {P : α → Bool} : ∀ {l : List α}, l.all P = false → ∃ a ∈ l, P a = false
  | [], h => by simp at h
  | x :: xs, h => by
    rw [List.all_cons] at h
    cases hx : P x
    · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hx⟩
    · rw [hx, Bool.true_and] at h
      obtain ⟨a, ha, hPa⟩ := all_false h
      exact ⟨a, List.mem_cons.mpr (Or.inr ha), hPa⟩

theorem mem_map_flatMap {α β γ : Type} {l : List α} {h : α → β} {g : β → List γ} {p : γ} :
    p ∈ (l.map h).flatMap g ↔ ∃ a ∈ l, p ∈ g (h a) := by
  constructor
  · intro hp
    obtain ⟨b, hb, hpb⟩ := List.mem_flatMap.mp hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨a, ha, hpb⟩
  · rintro ⟨a, ha, hpa⟩
    exact List.mem_flatMap.mpr ⟨h a, List.mem_map.mpr ⟨a, ha, rfl⟩, hpa⟩

theorem qs_match {A arms : List Tree} {o c : Tok} (hA : Plain A) (harm : ∀ a ∈ arms, a.prod = "arm")
    (hq : ∀ a ∈ arms, QA a) : QS (.node "match_stmt" (A ++ .leaf o :: (arms ++ [.leaf c]))) := by
  have hfil := filter_arms (o := o) (c := c) hA.1 harm
  have hfb : formBlocks (.node "match_stmt" (A ++ .leaf o :: (arms ++ [.leaf c]))) = arms.map armBlock := by
    rw [formBlocks_match, hfil] <;> rfl
  have hsz := sizeL_form1 A arms o c
  have hact : Active (A ++ .leaf o :: (arms ++ [.leaf c])) arms := active_form1 hA.1
  have hsa : ∀ a ∈ arms, size a ≤ sizeL arms := fun a ha => size_le_sizeL ha
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hE : ∀ a ∈ arms, _ := fun a ha => (hq a ha).1.1 L f' g'
      (by have := (hq a ha).2.1; have := hsa a ha; omega) (by have := (hq a ha).2.1; have := hsa a ha; omega)
    have hD : ∀ a ∈ arms, _ := fun a ha => (hq a ha).2.2.1 g' (by have := hsa a ha; omega)
    rw [stmtPaths_match, hfb]
    refine ⟨?_, ?_, ?_⟩
    · rw [completes_match, hfil]
      constructor
      · rintro ⟨p, hp, hpe⟩
        obtain ⟨a, ha, hpa⟩ := mem_map_flatMap.mp hp
        have hbk := (hE a ha).1.mp ⟨p, hpa, hpe⟩
        cases hall : arms.all (fun a => blk g' ((bracedBlocks a.kids).headD []))
        · rfl
        · exact absurd (hbk.symm.trans (List.all_eq_true.mp hall a ha)) Bool.false_ne_true
      · intro h
        obtain ⟨a, ha, hPa⟩ := all_false h
        obtain ⟨p, hp, hpe⟩ := (hE a ha).1.mpr hPa
        exact ⟨p, mem_map_flatMap.mpr ⟨a, ha, hp⟩, hpe⟩
    · rw [deliveries_other (p := "match_stmt") (by decide) (by decide) (by decide), active_del hact]
      constructor
      · rintro ⟨p, hp, hpe⟩
        obtain ⟨a, ha, hpa⟩ := mem_map_flatMap.mp hp
        exact ⟨a, ha, (hD a ha).mpr ((hE a ha).2.1.mp ⟨p, hpa, hpe⟩)⟩
      · rintro ⟨a, ha, hpos⟩
        obtain ⟨p, hp, hpe⟩ := (hE a ha).2.1.mpr ((hD a ha).mp hpos)
        exact ⟨p, mem_map_flatMap.mpr ⟨a, ha, hp⟩, hpe⟩
    · intro p hp
      obtain ⟨a, ha, hpa⟩ := mem_map_flatMap.mp hp
      exact (hE a ha).2.2 p hpa
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hE : ∀ a ∈ arms, _ := fun a ha => (hq a ha).1.2 N lbl L₀ f' g'
      (by have := (hq a ha).2.1; have := hsa a ha; omega) (by have := (hq a ha).2.1; have := hsa a ha; omega)
    have hD : ∀ a ∈ arms, _ := fun a ha => (hq a ha).2.2.2 lbl g' N (by have := hsa a ha; omega)
    rw [stmtPaths_match, hfb, breaksTo_other (p := "match_stmt") (by decide) (by decide) (by decide),
      active_brk hact]
    constructor
    · rintro ⟨p, hp, hpe⟩
      obtain ⟨a, ha, hpa⟩ := mem_map_flatMap.mp hp
      exact ⟨a, ha, (hD a ha).mpr ((hE a ha).mp ⟨p, hpa, hpe⟩)⟩
    · rintro ⟨a, ha, hba⟩
      obtain ⟨p, hp, hpe⟩ := (hE a ha).mpr ((hD a ha).mp hba)
      exact ⟨p, mem_map_flatMap.mpr ⟨a, ha, hp⟩, hpe⟩

theorem completes_loop_iff (S : List Tree) (P : Tree → Bool) :
    (!([S].any fun b => b.any P)) = false ↔ ∃ x ∈ S, P x = true := by
  simp

/-- The paths a loop makes of its one block's. -/
theorem loop_body {n : Tree} {S : List Tree} (hfb : formBlocks n = [S]) (f : Nat) (L : List (Option String))
    (lab : Option String) :
    ((formBlocks n).flatMap (blockPaths f (lab :: L))).filterMap loopOut =
      (blockPaths f (lab :: L) S).filterMap loopOut := by
  rw [hfb]
  simp

theorem qs_loop {A S : List Tree} {o c : Tok} (hA : Plain A) (ho : o.text = "{") (hc : c.text = "}")
    (hS : Wrapped S) (hB : QB S) : QS (.node "loop_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) := by
  have hact : Active (A ++ .leaf o :: (S ++ [.leaf c])) S := active_form1 hA.1
  have hsz := sizeL_form1 A S o c
  have hbb := bb_form1 hA.2 ho hc (wrapped_nodes hS)
  have hfb : formBlocks (.node "loop_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) = [S] := by
    rw [formBlocks_loop, hbb] <;> rfl
  have hpaths : ∀ f L, stmtPaths (f + 1) L (.node "loop_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) =
      (blockPaths f (labelOf (A ++ .leaf o :: (S ++ [.leaf c])) :: L) S).filterMap loopOut := by
    intro f L
    rw [stmtPaths_loop]
    exact loop_body hfb f L _
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hE := hB.1 (labelOf (A ++ .leaf o :: (S ++ [.leaf c])) :: L) f' g' (by omega) (by omega)
    have hbr := hB.2 [] (labelOf (A ++ .leaf o :: (S ++ [.leaf c]))) L f' g' (by omega) (by omega)
    rw [hpaths]
    refine ⟨?_, ?_, loop_inv hE.2.2⟩
    · rw [completes_loop, hbb, completes_loop_iff]
      constructor
      · intro h
        obtain ⟨q, hq, hqe⟩ := loop_through.mp h
        exact hbr.mp ⟨q, hq, hqe⟩
      · intro h
        obtain ⟨q, hq, hqe⟩ := hbr.mpr h
        exact loop_through.mpr ⟨q, hq, hqe⟩
    · rw [deliveries_other (p := "loop_stmt") (by decide) (by decide) (by decide), active_del hact]
      constructor
      · intro h
        exact hE.2.1.mp (loop_delivers.mp h)
      · intro h
        exact loop_delivers.mpr (hE.2.1.mpr h)
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hbr := hB.2 (labelOf (A ++ .leaf o :: (S ++ [.leaf c])) :: N) lbl L₀ f' g' (by omega) (by omega)
    rw [hpaths, breaksTo_loop, active_brk hact]
    constructor
    · intro h
      obtain ⟨q, hq, hqe⟩ := (loop_break N.length).mp h
      exact hbr.mp ⟨q, hq, hqe⟩
    · intro h
      obtain ⟨q, hq, hqe⟩ := hbr.mpr h
      exact (loop_break N.length).mpr ⟨q, hq, hqe⟩

theorem qs_for {A S : List Tree} {o c : Tok} (hA : Plain A) (ho : o.text = "{") (hc : c.text = "}")
    (hS : Wrapped S) (hB : QB S) : QS (.node "for_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) := by
  have hact : Active (A ++ .leaf o :: (S ++ [.leaf c])) S := active_form1 hA.1
  have hsz := sizeL_form1 A S o c
  have hbb := bb_form1 hA.2 ho hc (wrapped_nodes hS)
  have hfb : formBlocks (.node "for_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) = [S] := by
    rw [formBlocks_for, hbb] <;> rfl
  have hpaths : ∀ f L, stmtPaths (f + 1) L (.node "for_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) =
      (0, .through) :: (blockPaths f (labelOf (A ++ .leaf o :: (S ++ [.leaf c])) :: L) S).filterMap loopOut := by
    intro f L
    rw [stmtPaths_for, loop_body hfb]
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hE := hB.1 (labelOf (A ++ .leaf o :: (S ++ [.leaf c])) :: L) f' g' (by omega) (by omega)
    rw [hpaths, completes_for]
    refine ⟨⟨fun _ => rfl, fun _ => ⟨(0, .through), List.mem_cons.mpr (Or.inl rfl), rfl⟩⟩, ?_, ?_⟩
    · rw [deliveries_other (p := "for_stmt") (by decide) (by decide) (by decide), active_del hact]
      constructor
      · rintro ⟨p, hp, hpe⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · cases hpe
        · exact hE.2.1.mp (loop_delivers.mp ⟨p, hp, hpe⟩)
      · intro h
        obtain ⟨p, hp, hpe⟩ := loop_delivers.mpr (hE.2.1.mpr h)
        exact ⟨p, List.mem_cons.mpr (Or.inr hp), hpe⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact pinv_through_end L 0 rfl
      · exact loop_inv hE.2.2 p hp
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hbr := hB.2 (labelOf (A ++ .leaf o :: (S ++ [.leaf c])) :: N) lbl L₀ f' g' (by omega) (by omega)
    rw [hpaths, breaksTo_for, active_brk hact]
    constructor
    · rintro ⟨p, hp, hpe⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · cases hpe
      · obtain ⟨q, hq, hqe⟩ := (loop_break N.length).mp ⟨p, hp, hpe⟩
        exact hbr.mp ⟨q, hq, hqe⟩
    · intro h
      obtain ⟨q, hq, hqe⟩ := hbr.mpr h
      obtain ⟨p, hp, hpe⟩ := (loop_break N.length).mpr ⟨q, hq, hqe⟩
      exact ⟨p, List.mem_cons.mpr (Or.inr hp), hpe⟩

theorem qs_atomic {A S : List Tree} {o c : Tok} (hA : Plain A) (ho : o.text = "{") (hc : c.text = "}")
    (hS : Wrapped S) (hB : QB S) : QS (.node "atomic_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) := by
  have hact : Active (A ++ .leaf o :: (S ++ [.leaf c])) S := active_form1 hA.1
  have hsz := sizeL_form1 A S o c
  have hbb := bb_form1 hA.2 ho hc (wrapped_nodes hS)
  have hfb : formBlocks (.node "atomic_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) = [S] := by
    rw [formBlocks_atomic, hbb] <;> rfl
  have hpaths : ∀ f L, stmtPaths (f + 1) L (.node "atomic_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) =
      blockPaths f L S := by
    intro f L
    rw [stmtPaths_atomic, hfb]
    simp
  have hcomp : ∀ g, completes (g + 1) (.node "atomic_stmt" (A ++ .leaf o :: (S ++ [.leaf c]))) = blk g S := by
    intro g
    rw [completes_atomic, hbb] <;> rfl
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hE := hB.1 L f' g' (by omega) (by omega)
    rw [hpaths, hcomp, deliveries_other (p := "atomic_stmt") (by decide) (by decide) (by decide),
      active_del hact]
    exact hE
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hpaths, breaksTo_other (p := "atomic_stmt") (by decide) (by decide) (by decide), active_brk hact]
    exact hB.2 N lbl L₀ f' g' (by omega) (by omega)

/-! ## A binding of a value form -/

theorem deliveries_value {v : Tree} (hv : W .value v) (g : Nat) : deliveries g v = 0 := by
  cases g with
  | zero => first | rfl | simp [deliveries]
  | succ g =>
    obtain ⟨p, kids, rfl⟩ := hv.node
    rcases hv.value_prod with h | h
    · have hp : p = "value_if" := h
      subst hp
      exact deliveries_value_if g kids
    · have hp : p = "value_match" := h
      subst hp
      exact deliveries_value_match g kids

theorem valueForm_letVal {A B : List Tree} {v : Tree} (hA : Quiet A) (hv : W .value v) :
    valueForm? (.node "let_stmt" (A ++ v :: B)) = some v := by
  have hvp : (v.prod == "value_if" || v.prod == "value_match") = true := by
    rcases hv.value_prod with h | h <;> simp [h]
  rw [valueForm_let]
  exact (find?_skip (P := fun k => k.prod == "value_if" || k.prod == "value_match") (v :: B) (fun z hz => by
    obtain ⟨_, h1, h2, _⟩ := inert_prod (hA z hz)
    show (z.prod == "value_if" || z.prod == "value_match") = false
    rw [h1, h2]
    rfl)).trans (find?_head B hvp)

theorem qs_letVal {F : Nat} {A B : List Tree} {v : Tree} (hA : Quiet A) (hB : Quiet B) (hv : W .value v)
    (qv : QV v) (hl : Hl F (.node "let_stmt" (A ++ v :: B))) (hF : 2 * size (.node "let_stmt" (A ++ v :: B)) ≤ F) :
    QS (.node "let_stmt" (A ++ v :: B)) := by
  obtain ⟨Bs, hIB, hBs, hBr⟩ := qv
  have hvf := valueForm_letVal (B := B) hA hv
  have hsz := sizeL_formLet A B v
  have hact : Active (A ++ v :: B) [v] := active_let hA hB
  have hF2 : 2 * (sizeL A + size v + sizeL B + 1) ≤ F := by
    have := size_node "let_stmt" (A ++ v :: B)
    omega
  have hdel : ∃ b ∈ Bs, ∃ x ∈ b, 0 < deliveries (size v) x := by
    obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp (hl v hvf)
    rw [hIB F (by omega)] at hp
    obtain ⟨b, hb, hpb⟩ := List.mem_flatMap.mp hp
    have hbq := hBs b hb
    have hb2 := hbq.2
    obtain ⟨x, hx, hpos⟩ := (hbq.1.1 [] F (size v) (by omega) (by omega)).2.1.mp ⟨p, hpb, by simpa using hpe⟩
    exact ⟨b, hb, x, hx, hpos⟩
  have hpaths : ∀ f L, size v ≤ f → stmtPaths (f + 1) L (.node "let_stmt" (A ++ v :: B)) =
      (Bs.flatMap (blockPaths f L)).filterMap letOut := by
    intro f L hf
    rw [stmtPaths_let, hvf]
    exact congrArg (fun bs => (bs.flatMap (blockPaths f L)).filterMap letOut) (hIB f hf)
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hpaths f' L (by omega), completes_let]
    refine ⟨⟨fun _ => rfl, fun _ => ?_⟩, ?_, ?_⟩
    · obtain ⟨b, hb, x, hx, hpos⟩ := hdel
      have hbq := hBs b hb
      have hb2 := hbq.2
      obtain ⟨q, hq, hqe⟩ := (hbq.1.1 L f' (size v) (by omega) (by omega)).2.1.mpr ⟨x, hx, hpos⟩
      exact let_through.mpr ⟨q, List.mem_flatMap.mpr ⟨b, hb, hq⟩, hqe⟩
    · rw [deliveries_other (p := "let_stmt") (by decide) (by decide) (by decide), active_del hact]
      constructor
      · intro h
        exact absurd h let_nodeliver
      · rintro ⟨z, hz, hpos⟩
        rw [List.mem_singleton.mp hz, deliveries_value hv] at hpos
        exact absurd hpos (Nat.lt_irrefl 0)
    · refine let_inv (fun q hq => ?_)
      obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.mp hq
      have hbq := hBs b hb
      have hb2 := hbq.2
      exact (hbq.1.1 L f' g' (by omega) (by omega)).2.2 q hqb
  · rw [size_node] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hpaths f' (N ++ lbl :: L₀) (by omega), breaksTo_other (p := "let_stmt") (by decide) (by decide)
      (by decide), active_brk hact]
    constructor
    · intro h
      obtain ⟨q, hq, hqe⟩ := (let_break N.length).mp h
      obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.mp hq
      have hbq := hBs b hb
      have hb2 := hbq.2
      obtain ⟨x, hx, hbx⟩ := (hbq.1.2 N lbl L₀ f' g' (by omega) (by omega)).mp ⟨q, hqb, hqe⟩
      exact ⟨v, List.mem_singleton.mpr rfl, (hBr lbl g' N (by omega)).mpr ⟨b, hb, x, hx, hbx⟩⟩
    · rintro ⟨z, hz, hbz⟩
      rw [List.mem_singleton.mp hz] at hbz
      obtain ⟨b, hb, x, hx, hbx⟩ := (hBr lbl g' N (by omega)).mp hbz
      have hbq := hBs b hb
      have hb2 := hbq.2
      obtain ⟨q, hqb, hqe⟩ := (hbq.1.2 N lbl L₀ f' g' (by omega) (by omega)).mpr ⟨x, hx, hbx⟩
      exact (let_break N.length).mpr ⟨q, List.mem_flatMap.mpr ⟨b, hb, hqb⟩, hqe⟩

/-! ## Arms and value forms -/

theorem qa_arm {A S : List Tree} {o c : Tok} (hA : Plain A) (ho : o.text = "{") (hc : c.text = "}")
    (hS : Wrapped S) (hB : QB S) : QA (.node "arm" (A ++ .leaf o :: (S ++ [.leaf c]))) := by
  have hbb := bb_form1 hA.2 ho hc (wrapped_nodes hS)
  have hab : armBlock (.node "arm" (A ++ .leaf o :: (S ++ [.leaf c]))) = S := by
    show (bracedBlocks (A ++ .leaf o :: (S ++ [.leaf c]))).headD [] = S
    rw [hbb] <;> rfl
  have hsz := sizeL_form1 A S o c
  have hact : Active (A ++ .leaf o :: (S ++ [.leaf c])) S := active_form1 hA.1
  unfold QA
  rw [hab]
  refine ⟨hB, by rw [size_node]; omega, fun g hg => ?_, fun lbl g N hg => ?_⟩
  · rw [size_node] at hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [deliveries_other (p := "arm") (by decide) (by decide) (by decide), active_del hact]
    exact qb_del hB (by omega) (by omega)
  · rw [size_node] at hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [breaksTo_other (p := "arm") (by decide) (by decide) (by decide), active_brk hact]
    exact qb_brk hB lbl N (by omega) (by omega)

theorem qv_else {A S S2 : List Tree} {o c e o2 c2 : Tok} (hA : Plain A) (ho : o.text = "{")
    (hc : c.text = "}") (hS : Wrapped S) (he : e.text ≠ "{") (ho2 : o2.text = "{") (hc2 : c2.text = "}")
    (hS2 : Wrapped S2) (hB : QB S) (hB2 : QB S2) :
    QV (.node "value_if" (A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2])))) := by
  have hbl := bland_formElse (o := o) (c := c) (e := e) (o2 := o2) (c2 := c2) hA.1 hS hS2
  have hact := active_formElse (o := o) (c := c) (e := e) (o2 := o2) (c2 := c2) (S := S) (S2 := S2) hA.1
  have hsz := sizeL_formElse A S S2 o c e o2 c2
  have hbb := bb_formElse hA.2 ho hc (wrapped_nodes hS) he ho2 hc2 (wrapped_nodes hS2)
  have hfv : (A ++ Tree.leaf o :: (S ++ Tree.leaf c :: Tree.leaf e :: Tree.leaf o2 :: (S2 ++ [Tree.leaf c2]))).find?
      (·.prod == "value_if") = none :=
    find?_none (fun z hz => bland_vif (hbl z hz))
  refine ⟨[S, S2], fun f hf => ?_, fun b hb => ?_, fun lbl g N hg => ?_⟩
  · rw [size_node] at hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [initBranches_value_if, hfv]
    exact hbb
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hB, by rw [size_node]; omega⟩
    · rw [List.mem_singleton.mp hb]
      exact ⟨hB2, by rw [size_node]; omega⟩
  · rw [size_node] at hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [breaksTo_other (p := "value_if") (by decide) (by decide) (by decide), active_brk hact]
    constructor
    · rintro ⟨z, hz, hbz⟩
      rcases List.mem_append.mp hz with h | h
      · obtain ⟨x, hx, h'⟩ := (qb_brk hB lbl N (g := g') (g' := g' + 1) (by omega) (by omega)).mp ⟨z, h, hbz⟩
        exact ⟨S, List.mem_cons.mpr (Or.inl rfl), x, hx, h'⟩
      · obtain ⟨x, hx, h'⟩ := (qb_brk hB2 lbl N (g := g') (g' := g' + 1) (by omega) (by omega)).mp ⟨z, h, hbz⟩
        exact ⟨S2, List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl)), x, hx, h'⟩
    · rintro ⟨b, hb, x, hx, hbx⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨z, hz, h'⟩ := (qb_brk hB lbl N (g := g' + 1) (g' := g') (by omega) (by omega)).mp ⟨x, hx, hbx⟩
        exact ⟨z, List.mem_append.mpr (Or.inl hz), h'⟩
      · rw [List.mem_singleton.mp hb] at hx
        obtain ⟨z, hz, h'⟩ := (qb_brk hB2 lbl N (g := g' + 1) (g' := g') (by omega) (by omega)).mp ⟨x, hx, hbx⟩
        exact ⟨z, List.mem_append.mpr (Or.inr hz), h'⟩

theorem qv_elif {A S : List Tree} {o c e : Tok} {z : Tree} (hA : Plain A) (ho : o.text = "{")
    (hc : c.text = "}") (hS : Wrapped S) (he : e.text ≠ "{") (hzp : z.prod = "value_if") (hB : QB S)
    (hz : QV z) : QV (.node "value_if" (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]))) := by
  obtain ⟨Bz, hIBz, hBz, hBrz⟩ := hz
  have hbl := bland_preElif (o := o) (c := c) (e := e) hA.1 hS
  have hact := active_formElif (o := o) (c := c) (e := e) (S := S) (z := z) hA.1
  have hsz := sizeL_formElif A S o c e z
  have hbb := bb_formElif hA.2 ho hc (wrapped_nodes hS) he (z := z)
  have hzc : (z.prod == "value_if") = true := by rw [hzp] <;> rfl
  have hfv : (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z])).find? (·.prod == "value_if") = some z := by
    rw [elif_split, find?_skip [z] (fun w hw => bland_vif (hbl w hw))]
    exact find?_head [] hzc
  refine ⟨S :: Bz, fun f hf => ?_, fun b hb => ?_, fun lbl g N hg => ?_⟩
  · rw [size_node] at hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [initBranches_value_if, hfv]
    show bracedBlocks (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z])) ++ initBranches f' z = S :: Bz
    rw [hbb, hIBz f' (by omega)] <;> rfl
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hB, by rw [size_node]; omega⟩
    · exact ⟨(hBz b hb).1, by have := (hBz b hb).2; rw [size_node]; omega⟩
  · rw [size_node] at hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [breaksTo_other (p := "value_if") (by decide) (by decide) (by decide), active_brk hact]
    constructor
    · rintro ⟨w, hw, hbw⟩
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨x, hx, h'⟩ := (qb_brk hB lbl N (g := g') (g' := g' + 1) (by omega) (by omega)).mp ⟨w, h, hbw⟩
        exact ⟨S, List.mem_cons.mpr (Or.inl rfl), x, hx, h'⟩
      · rw [List.mem_singleton.mp h] at hbw
        obtain ⟨b, hb, x, hx, hbx⟩ := (hBrz lbl g' N (by omega)).mp hbw
        have hbq := hBz b hb
        have hb2 := hbq.2
        obtain ⟨x', hx', h'⟩ := (qb_brk hbq.1 lbl N (g := g') (g' := g' + 1) (by omega) (by omega)).mp ⟨x, hx, hbx⟩
        exact ⟨b, List.mem_cons.mpr (Or.inr hb), x', hx', h'⟩
    · rintro ⟨b, hb, x, hx, hbx⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨w, hw, h'⟩ := (qb_brk hB lbl N (g := g' + 1) (g' := g') (by omega) (by omega)).mp ⟨x, hx, hbx⟩
        exact ⟨w, List.mem_append.mpr (Or.inl hw), h'⟩
      · have hbq := hBz b hb
        have hb2 := hbq.2
        obtain ⟨x', hx', h'⟩ := (qb_brk hbq.1 lbl N (g := g' + 1) (g' := g') (by omega) (by omega)).mp ⟨x, hx, hbx⟩
        exact ⟨z, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),
          (hBrz lbl g' N (by omega)).mpr ⟨b, hb, x', hx', h'⟩⟩

theorem qv_match {A arms : List Tree} {o c : Tok} (hA : Plain A) (harm : ∀ a ∈ arms, a.prod = "arm")
    (hq : ∀ a ∈ arms, QA a) : QV (.node "value_match" (A ++ .leaf o :: (arms ++ [.leaf c]))) := by
  have hfil := filter_arms (o := o) (c := c) hA.1 harm
  have hsz := sizeL_form1 A arms o c
  have hact : Active (A ++ .leaf o :: (arms ++ [.leaf c])) arms := active_form1 hA.1
  have hsa : ∀ a ∈ arms, size a ≤ sizeL arms := fun a ha => size_le_sizeL ha
  refine ⟨arms.map armBlock, fun f hf => ?_, fun b hb => ?_, fun lbl g N hg => ?_⟩
  · rw [size_node] at hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [initBranches_value_match, hfil] <;> rfl
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    have h1 := (hq a ha).2.1
    have h2 := hsa a ha
    exact ⟨(hq a ha).1, by rw [size_node]; omega⟩
  · rw [size_node] at hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [breaksTo_other (p := "value_match") (by decide) (by decide) (by decide), active_brk hact]
    constructor
    · rintro ⟨a, ha, hba⟩
      have h1 := (hq a ha).2.1
      have h2 := hsa a ha
      obtain ⟨x, hx, h⟩ := ((hq a ha).2.2.2 lbl g' N (by omega)).mp hba
      obtain ⟨x', hx', h'⟩ := (qb_brk (hq a ha).1 lbl N (g := g') (g' := g' + 1) (by omega) (by omega)).mp
        ⟨x, hx, h⟩
      exact ⟨armBlock a, List.mem_map.mpr ⟨a, ha, rfl⟩, x', hx', h'⟩
    · rintro ⟨b, hb, x, hx, h⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      have h1 := (hq a ha).2.1
      have h2 := hsa a ha
      obtain ⟨x', hx', h'⟩ := (qb_brk (hq a ha).1 lbl N (g := g' + 1) (g' := g') (by omega) (by omega)).mp
        ⟨x, hx, h⟩
      exact ⟨a, ha, ((hq a ha).2.2.2 lbl g' N (by omega)).mpr ⟨x', hx', h'⟩⟩

/-! ## The induction -/

theorem w_mot {F : Nat} {k : WKind} {x : Tree} (h : W k x) : Mot F k x := by
  induction h with
  | simple hp hq => exact fun _ _ => qs_simple hp hq
  | give hq => exact fun _ _ => qs_give hq
  | brk hq => exact fun _ _ => qs_brk hq
  | letNone hq => exact fun _ _ => qs_letNone hq
  | @letVal A B v hA hB hv ih =>
    intro hyp hF
    have hvk : v ∈ A ++ v :: B := List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    have hsz := sizeL_formLet A B v
    have h1 := size_node "let_stmt" (A ++ v :: B)
    exact qs_letVal hA hB hv (ih (hyp_kid hyp hvk) (by omega)) (hyp _ (Desc.refl _)).2.2 hF
  | ifThen hA ho hc hS _ ih =>
    exact fun hyp hF => qs_ifThen hA ho hc hS (qb_form1 hA ho hc hS ih hyp hF)
  | ifElse hA ho hc hS _ he ho2 hc2 hS2 _ ih ih2 =>
    exact fun hyp hF => (fun hB => qs_ifElse hA ho hc hS he ho2 hc2 hS2 hB.1 hB.2)
      (qb_else hA ho hc hS he ho2 hc2 hS2 ih ih2 hyp hF)
  | @ifElif A S o c e z hA ho hc hS _ he _ hzp ih ihz =>
    intro hyp hF
    have hzk : z ∈ A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]) := by simp
    have hsz := sizeL_formElif A S o c e z
    have h1 := size_node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]))
    exact qs_ifElif hA ho hc hS he hzp (qb_elif hA ho hc hS he ih hyp hF) (ihz (hyp_kid hyp hzk) (by omega))
  | @matchS A arms o c hA ho hc harms ih =>
    intro hyp hF
    have hsz := sizeL_form1 A arms o c
    have h1 := size_node "match_stmt" (A ++ .leaf o :: (arms ++ [.leaf c]))
    refine qs_match hA (fun a ha => (harms a ha).arm_prod) (fun a ha => ih a ha (hyp_kid hyp ?_) ?_)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl ha)))))
    · have := size_le_sizeL ha
      omega
  | loopS hA ho hc hS _ ih =>
    exact fun hyp hF => qs_loop hA ho hc hS (qb_form1 hA ho hc hS ih hyp hF)
  | forS hA ho hc hS _ ih =>
    exact fun hyp hF => qs_for hA ho hc hS (qb_form1 hA ho hc hS ih hyp hF)
  | atomicS hA ho hc hS _ ih =>
    exact fun hyp hF => qs_atomic hA ho hc hS (qb_form1 hA ho hc hS ih hyp hF)
  | arm hA ho hc hS _ ih =>
    exact fun hyp hF => qa_arm hA ho hc hS (qb_form1 hA ho hc hS ih hyp hF)
  | vifElse hA ho hc hS _ he ho2 hc2 hS2 _ ih ih2 =>
    exact fun hyp hF => (fun hB => qv_else hA ho hc hS he ho2 hc2 hS2 hB.1 hB.2)
      (qb_else hA ho hc hS he ho2 hc2 hS2 ih ih2 hyp hF)
  | @vifElif A S o c e z hA ho hc hS _ he _ hzp ih ihz =>
    intro hyp hF
    have hzk : z ∈ A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]) := by simp
    have hsz := sizeL_formElif A S o c e z
    have h1 := size_node "value_if" (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z]))
    exact qv_elif hA ho hc hS he hzp (qb_elif hA ho hc hS he ih hyp hF) (ihz (hyp_kid hyp hzk) (by omega))
  | @vmatch A arms o c hA ho hc harms ih =>
    intro hyp hF
    have hsz := sizeL_form1 A arms o c
    have h1 := size_node "value_match" (A ++ .leaf o :: (arms ++ [.leaf c]))
    refine qv_match hA (fun a ha => (harms a ha).arm_prod) (fun a ha => ih a ha (hyp_kid hyp ?_) ?_)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl ha)))))
    · have := size_le_sizeL ha
      omega

/-! ## The judgments of one value form -/

theorem map_nil_iff {α β : Type} {f : α → β} : ∀ {l : List α}, l.map f = [] ↔ l = []
  | [] => by simp
  | _ :: _ => by simp

theorem filter_nil_iff {α : Type} {p : α → Bool} : ∀ {l : List α}, l.filter p = [] ↔ ∀ x ∈ l, p x = false
  | [] => by simp
  | x :: xs => by
    have ih := filter_nil_iff (p := p) (l := xs)
    cases hx : p x <;> simp [hx, ih]

theorem foldl_pos : ∀ (l : List Nat), 0 < l.foldl (· + ·) 0 ↔ ∃ n ∈ l, 0 < n
  | [] => by simp
  | x :: xs => by
    rw [List.foldl_cons, foldl_add_start]
    constructor
    · intro h
      by_cases hx : 0 < x
      · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hx⟩
      · have : 0 < xs.foldl (· + ·) 0 := by omega
        obtain ⟨n, hn, hpos⟩ := (foldl_pos xs).mp this
        exact ⟨n, List.mem_cons.mpr (Or.inr hn), hpos⟩
    · rintro ⟨n, hn, hpos⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · omega
      · have := (foldl_pos xs).mpr ⟨n, hn, hpos⟩
        omega

theorem ite_nil_iff (n : Nat) (s : String) : (if n == 0 then [s] else []) = [] ↔ 0 < n := by
  cases n <;> simp

/-- The recursion finds no failure in a value form exactly when every arm or
branch completes and some delivery lies in one. -/
theorem judge_nil_iff (g : Nat) (v : Tree) : judgeInitializer g v = [] ↔
    (∀ b ∈ initBranches g v, blk g b = true) ∧ ∃ b ∈ initBranches g v, ∃ x ∈ b, 0 < deliveries g x := by
  unfold judgeInitializer
  try dsimp only
  rw [app_nil]
  apply and_congr
  · rw [map_nil_iff, filter_nil_iff]
    constructor
    · intro h b hb
      have h1 := h b hb
      try dsimp only at h1
      unfold blk
      cases hl : b.getLast? with
      | none =>
        rw [hl] at h1
        simp at h1
      | some l =>
        rw [hl] at h1
        simpa using h1
    · intro h b hb
      have h1 := h b hb
      unfold blk at h1
      try dsimp only
      cases hl : b.getLast? with
      | none =>
        rw [hl] at h1
        simp at h1
      | some l =>
        rw [hl] at h1
        simpa using h1
  · rw [ite_nil_iff, foldl_pos]
    constructor
    · rintro ⟨n, hn, hpos⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
      obtain ⟨x, hx, hx'⟩ := (fsum_pos (deliveries g) b).mp hpos
      exact ⟨b, hb, x, hx, hx'⟩
    · rintro ⟨b, hb, x, hx, hx'⟩
      exact ⟨fsum (deliveries g) b, List.mem_map.mpr ⟨b, hb, rfl⟩, (fsum_pos (deliveries g) b).mpr ⟨x, hx, hx'⟩⟩

theorem ok_iff {k : Nat} {e : PathEnd} (hi : PInv [] (k, e)) :
    (((e == .delivers && k == 1) || e == .leaves) = true) ↔ e ≠ .through := by
  rcases hi with ⟨he, hk⟩ | ⟨he, hk, hb, hc⟩
  · have he' : e = .delivers := he
    have hk' : k = 1 := hk
    subst he'
    subst hk'
    simp
  · cases e with
    | delivers => exact absurd rfl he
    | leaves => simp
    | breakTo d => exact absurd (hb d rfl) (by simp)
    | continueTo d => exact absurd (hc d rfl) (by simp)
    | through => simp

/-- The path judgment of a value form, where every path delivers once or not
at all and ends inside no loop. -/
theorem pd_split (F : Nat) (v : Tree) (hinv : ∀ p ∈ (initBranches F v).flatMap (blockPaths F []), PInv [] p) :
    pathsDeliver F v = true ↔ (∀ p ∈ (initBranches F v).flatMap (blockPaths F []), p.2 ≠ .through) ∧
      ∃ p ∈ (initBranches F v).flatMap (blockPaths F []), p.2 = .delivers := by
  unfold pathsDeliver
  try dsimp only
  rw [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  apply and_congr
  · constructor
    · intro h p hp
      obtain ⟨k, e⟩ := p
      exact (ok_iff (hinv _ hp)).mp (h _ hp)
    · intro h p hp
      obtain ⟨k, e⟩ := p
      exact (ok_iff (hinv _ hp)).mpr (h _ hp)
  · constructor
    · rintro ⟨⟨k, e⟩, hp, he⟩
      exact ⟨(k, e), hp, by simpa using he⟩
    · rintro ⟨⟨k, e⟩, hp, he⟩
      have he' : e = .delivers := he
      subst he'
      exact ⟨(k, .delivers), hp, rfl⟩

/-- `judgeInitializer` finds no failure exactly when the path judgment
passes, on a value form whose branches agree. -/
theorem judge_iff {F : Nat} {v : Tree} (qv : QV v) (hF : 2 * size v + 1 ≤ F) {g : Nat} (hg : size v ≤ g) :
    judgeInitializer g v = [] ↔ pathsDeliver F v = true := by
  obtain ⟨Bs, hIB, hBs, _⟩ := qv
  have hFv : size v ≤ F := by omega
  have hEF := fun b (hb : b ∈ Bs) => (hBs b hb).1.1 [] F g (by have := (hBs b hb).2; omega)
    (by have := (hBs b hb).2; omega)
  have hinv : ∀ p ∈ (initBranches F v).flatMap (blockPaths F []), PInv [] p := by
    intro p hp
    rw [hIB F hFv] at hp
    obtain ⟨b, hb, hpb⟩ := List.mem_flatMap.mp hp
    exact (hEF b hb).2.2 p hpb
  rw [judge_nil_iff, pd_split F v hinv, hIB g hg, hIB F hFv]
  apply and_congr
  · constructor
    · intro h p hp hpt
      obtain ⟨b, hb, hpb⟩ := List.mem_flatMap.mp hp
      have := (hEF b hb).1.mp ⟨p, hpb, hpt⟩
      rw [h b hb] at this
      cases this
    · intro h b hb
      cases hbk : blk g b
      · obtain ⟨p, hp, hpt⟩ := (hEF b hb).1.mpr hbk
        exact absurd hpt (h p (List.mem_flatMap.mpr ⟨b, hb, hp⟩))
      · rfl
  · constructor
    · rintro ⟨b, hb, x, hx, hpos⟩
      obtain ⟨p, hp, hpe⟩ := (hEF b hb).2.1.mpr ⟨x, hx, hpos⟩
      exact ⟨p, List.mem_flatMap.mpr ⟨b, hb, hp⟩, hpe⟩
    · rintro ⟨p, hp, hpe⟩
      obtain ⟨b, hb, hpb⟩ := List.mem_flatMap.mp hp
      obtain ⟨x, hx, hpos⟩ := (hEF b hb).2.1.mp ⟨p, hpb, hpe⟩
      exact ⟨b, hb, x, hx, hpos⟩

/-- A value form the path judgment passes has a delivering path. -/
theorem hl_of_pd {F : Nat} {v : Tree} (h : pathsDeliver F v = true) :
    ((initBranches F v).flatMap (blockPaths F [])).any (·.2 == .delivers) = true := by
  unfold pathsDeliver at h
  try dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨⟨k, e⟩, hp, he⟩ := List.any_eq_true.mp h.2
  exact List.any_eq_true.mpr ⟨(k, e), hp, he⟩

end DeliveryProof

end Kernel
