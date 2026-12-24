import Whitefoot.DerivationProof.Elaborate
import Whitefoot.DerivationProof.Decide
import Whitefoot.DerivationProof.Choice
import Whitefoot.DerivationStatements

/-!
# The proofs of DER-3

The proof of `DerBasisWithinDerivation`, that what the basis decides the
derivation proves, and the step of `DerBasisSound` that reads the members of
an obligation (`refutesParts_sound`).

The basis asks the theory step about each member of a combination on its own,
and reads a fact that states a member, while the derivation splits the
obligation's negation into its ways. Suppose the derivation leaves a branch
open. Its leaf (`Order.Leaf`) holds the problem's literals and one way of each
combination it holds (`leaf_way`), and the theory step does not find it
contradictory. So it does not hold a literal and its negation (`leaf_clash`):
each way of the one holds a member whose negation a way of the other holds,
down to two literals the theory step finds contradictory. And no negation the
basis finds contradictory is among its literals (`leaf_parts`): one it finds
so by its members has a way at the leaf with such a member. But the
obligation's negation is among them.
-/

namespace Kernel.Der.Basis

open Order

/-! ## A literal with its negation -/

theorem zip_self {α : Type} : ∀ (l : List α), ∀ ab ∈ l.zip l, ab.1 = ab.2
  | [], _, h => by simp at h
  | x :: l, ab, h => by
    rw [List.zip_cons_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact zip_self l ab h

theorem apply_self (sol : Sol) (e : Affine) : (sol.apply (e - e) == 0) = true :=
  beq_iff_eq.2 ((apply_sub_zero sol e e).2 rfl)

theorem shapeEq_refl (s : Step) : Step.shapeEq s s = true := by
  cases s with
  | sel l => exact beq_iff_eq.2 rfl
  | sub e => rfl

theorem sameRead_refl (sol : Sol) (v : Nat) (p : List Step) : sameRead sol v p v p = true := by
  unfold sameRead
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 rfl, ?_⟩, ?_⟩
  · unfold stepsShape
    refine Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 rfl, List.all_eq_true.2 (fun x hx => ?_)⟩
    show Step.shapeEq x.1 x.2 = true
    rw [zip_self p x hx]
    exact shapeEq_refl x.2
  · refine List.all_eq_true.2 (fun d hd => ?_)
    unfold stepDiffs at hd
    obtain ⟨⟨a, b⟩, hx, hm⟩ := List.mem_filterMap.1 hd
    have hab : a = b := zip_self p _ hx
    subst hab
    cases a with
    | sel l => simp at hm
    | sub e =>
      have h1 : e - e = d := Option.some.inj hm
      subst h1
      exact apply_self sol e

/-- A bound's row at a point is no less than the bound: tightening and making
strict only narrow it. -/
theorem row_nonpos {sol : Sol} {ls : List Lit} {e : Affine} {x : Atom → Int} {d : Int} (hd : 0 < d)
    (h : (strictRow sol ls e).evalScaled x d ≤ 0) : (sol.apply e).evalScaled x d ≤ 0 := by
  by_cases hc : (sol.apply e).coeffs = []
  · rwa [TheoryProof.strictRow_nil hc] at h
  · obtain ⟨k, hk, _, _⟩ := TheoryProof.strictEnd_spec (apartFrom sol ls) (tighten (sol.apply e))
      (tighten_apply_normal sol e) TheoryProof.apartFrom_normal
    unfold strictRow at h
    rw [hk, TheoryProof.evalScaled_up] at h
    obtain ⟨V, hV, _, _, hval⟩ := TheoryProof.tighten_end (Sol.apply_normal sol e) hc
    have h1 := hval x d
    have hg : 0 < ((sol.apply e).gcdCoeffs : Int) :=
      TheoryProof.gcd_pos (Sol.apply_normal sol e) hc
    have h2 : 0 ≤ (k : Int) * d := Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt hd)
    have h3 : (tighten (sol.apply e)).evalScaled x d ≤ 0 := by omega
    have h4 := Int.mul_le_mul_of_nonneg_left h3 (Int.le_of_lt hg)
    have h5 := Int.mul_le_mul_of_nonneg_right hV (Int.le_of_lt hd)
    rw [Int.mul_zero] at h4
    rw [Int.zero_mul] at h5
    omega

theorem neg_scaled (sol : Sol) (e : Affine) (x : Atom → Int) (d : Int) :
    (sol.apply (1 - e)).evalScaled x d = d - (sol.apply e).evalScaled x d := by
  have h : sol.apply (1 - e) =
      Affine.scale 1 (Affine.ofConst 1) + Affine.scale (-1) (sol.apply e) := by
    refine Affine.eval_ext (Sol.apply_normal _ _)
      (Affine.add_normal _ (Affine.scale_normal 1 (Affine.ofConst_normal 1))) (fun t => ?_)
    rw [apply_eval_sub, apply_eval_one, Affine.add_def, Affine.eval_add, Affine.eval_scale,
      Affine.eval_scale, Affine.eval_ofConst]
    omega
  have h1 : (Affine.ofConst 1).evalScaled x d = d := by
    rw [Affine.evalScaled_eq]
    show 1 * d + Affine.terms x [] = d
    rw [Affine.terms_nil]
    omega
  rw [h, FM.evalScaled_combo, h1]
  omega

theorem clash_le {ch : TheoryChoice} {reads : List Read} {ls : List Lit} {sol : Sol}
    (hs : solve ch reads ls = some sol) {e : Affine} (h1 : Lit.le e ∈ ls)
    (h2 : Lit.le (1 - e) ∈ ls) : theory ch reads ls = true := by
  refine (TheoryProof.theory_eq_true derFMDecidesRational hs).2
    (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
  rintro ⟨x, d, hd, hall⟩
  have a := row_nonpos hd (hall e h1)
  have b := row_nonpos hd (hall _ h2)
  rw [neg_scaled] at b
  omega

theorem clash_eq {ch : TheoryChoice} {reads : List Read} {ls : List Lit} {sol : Sol}
    (hs : solve ch reads ls = some sol) {e : Affine} (h1 : Lit.eq e ∈ ls) (h2 : Lit.ne e ∈ ls) :
    theory ch reads ls = true :=
  theory_of_ne hs h2 (zero_of_eq hs h1)

theorem clash_dom {ch : TheoryChoice} {reads : List Read} {ls : List Lit} {sol : Sol}
    (hs : solve ch reads ls = some sol) {p : Nat} {c : List Affine} (h1 : Lit.dom p c true ∈ ls)
    (h2 : Lit.dom p c false ∈ ls) : theory ch reads ls = true := by
  refine (TheoryProof.theory_eq_true derFMDecidesRational hs).2 (Or.inl ?_)
  refine TheoryProof.domClash_iff.mpr ⟨p, c, c, h1, h2, rfl, fun ab hab => ?_⟩
  rw [zip_self c ab hab]
  exact apply_self sol ab.2

theorem clash_same {ch : TheoryChoice} {reads : List Read} {ls : List Lit} {sol : Sol}
    (hs : solve ch reads ls = some sol) {v v' : Nat} {p p' : List Step}
    (h1 : Lit.same v p v' p' true ∈ ls) (h2 : Lit.same v p v' p' false ∈ ls) :
    theory ch reads ls = true := by
  refine (TheoryProof.theory_eq_true derFMDecidesRational hs).2 (Or.inr (Or.inl ?_))
  exact TheoryProof.sameClash_iff.mpr ⟨v, p, v', p', h2, Or.inr ⟨v, p, v', p', h1,
    Or.inl ⟨sameRead_refl sol v p, sameRead_refl sol v' p'⟩⟩⟩

theorem clash_member {ch : TheoryChoice} {reads : List Read} {ls : List Lit} {sol : Sol}
    (hs : solve ch reads ls = some sol) {e : Affine} {s : List Int} {k : Int} (hk : k ∈ s)
    (h1 : Lit.eq (e - Affine.ofConst k) ∈ ls) (h2 : Lit.excl e s ∈ ls) :
    theory ch reads ls = true := by
  have h0 := zero_of_eq hs h1
  rw [apply_zero_iff] at h0
  have hv : ∀ t, (sol.apply e).eval t = k := by
    intro t
    have h3 := h0 t
    rw [apply_eval_sub, apply_eval_const] at h3
    omega
  have hc : (sol.apply e).isConst = true :=
    (Sol.apply_isConst sol e).2 (fun t t' => by rw [hv t, hv t'])
  refine theory_of_excl hs h2 hc ?_
  rw [← eval_of_const hc (fun _ => 0), hv]
  exact hk

/-! ## An open leaf -/

/-- A leaf holds the literals of one way of each combination it holds. -/
theorem leaf_way {c : Ctx} {U : List Item} {R L : Branch} {solL : Sol} (hL : Leaf c U R L solL)
    {l : Lit} (hl : l ∈ L.lits) (hcomb : l.isComb = true) :
    ∃ w ∈ Lit.ways l, ∀ m ∈ w, m ∈ L.lits := by
  have hit : itemOf l = some (.comb l) := by
    simp [itemOf, hcomb]
  rcases hL.items _ (hL.base.tracks.good l hl l (clos_self l) _ hit) with
    hcl | ⟨_, _, w, _, _, hw, hall⟩
  · have h1 : c.isOpen L solL (.comb l) = true := List.contains_iff_mem.2 hl
    rw [h1] at hcl
    cases hcl
  · exact ⟨w, hw, hall⟩

/-- No leaf holds a literal and its negation. -/
theorem leaf_clash {c : Ctx} {U : List Item} {R L : Branch} {solL : Sol} (hL : Leaf c U R L solL) :
    ∀ (n : Nat) (k : Lit), k.size < n → k ∈ L.lits → k.neg ∈ L.lits → False
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, k, hn, h1, h2 => by
    have dead : theory c.strat.theory c.reads (c.bounds ++ L.lits) = true → False := by
      intro h
      have h3 : c.contra L.lits = true := h
      rw [hL.base.live] at h3
      cases h3
    have hs := hL.base.sol
    have up : ∀ {l : Lit}, l ∈ L.lits → l ∈ c.bounds ++ L.lits :=
      fun h => List.mem_append_right _ h
    cases k with
    | le e => exact dead (clash_le hs (up h1) (up h2))
    | eq e => exact dead (clash_eq hs (up h1) (up h2))
    | ne e => exact dead (clash_eq hs (up h2) (up h1))
    | dom p a b =>
      cases b with
      | true => exact dead (clash_dom hs (up h1) (up h2))
      | false => exact dead (clash_dom hs (up h2) (up h1))
    | same v p v' p' b =>
      cases b with
      | true => exact dead (clash_same hs (up h1) (up h2))
      | false => exact dead (clash_same hs (up h2) (up h1))
    | excl e s =>
      have h2' : Lit.inSet e s ∈ L.lits := h2
      obtain ⟨w, hw, hall⟩ := leaf_way hL h2' rfl
      have hw' : w ∈ s.map (fun j => [Lit.eq (e - Affine.ofConst j)]) := hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw'
      exact dead (clash_member hs hj (up (hall _ List.mem_cons_self)) (up h1))
    | inSet e s =>
      have h2' : Lit.excl e s ∈ L.lits := h2
      obtain ⟨w, hw, hall⟩ := leaf_way hL h1 rfl
      have hw' : w ∈ s.map (fun j => [Lit.eq (e - Affine.ofConst j)]) := hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw'
      exact dead (clash_member hs hj (up (hall _ List.mem_cons_self)) (up h2'))
    | band a b =>
      simp only [Lit.size] at hn
      have h2' : Lit.bor a.neg b.neg ∈ L.lits := h2
      obtain ⟨w, hw, hall⟩ := leaf_way hL h1 rfl
      have hw' : w ∈ [[a, b]] := hw
      rw [List.mem_singleton] at hw'
      subst hw'
      obtain ⟨u, hu, huall⟩ := leaf_way hL h2' rfl
      have hu' : u ∈ [[a.neg], [b.neg]] := hu
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu'
      rcases hu' with rfl | rfl
      · exact leaf_clash hL n a (by omega) (hall a (by simp)) (huall _ (by simp))
      · exact leaf_clash hL n b (by omega) (hall b (by simp)) (huall _ (by simp))
    | bor a b =>
      simp only [Lit.size] at hn
      have h2' : Lit.band a.neg b.neg ∈ L.lits := h2
      obtain ⟨w, hw, hall⟩ := leaf_way hL h2' rfl
      have hw' : w ∈ [[a.neg, b.neg]] := hw
      rw [List.mem_singleton] at hw'
      subst hw'
      obtain ⟨u, hu, huall⟩ := leaf_way hL h1 rfl
      have hu' : u ∈ [[a], [b]] := hu
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu'
      rcases hu' with rfl | rfl
      · exact leaf_clash hL n a (by omega) (huall _ (by simp)) (hall a.neg (by simp))
      · exact leaf_clash hL n b (by omega) (huall _ (by simp)) (hall b.neg (by simp))
    | bxor a b =>
      simp only [Lit.size] at hn
      have hsize := Lit.size_neg a
      have h2' : Lit.bxor a.neg b ∈ L.lits := h2
      obtain ⟨w, hw, hall⟩ := leaf_way hL h1 rfl
      have hw' : w ∈ [[a, b.neg], [a.neg, b]] := hw
      obtain ⟨u, hu, huall⟩ := leaf_way hL h2' rfl
      have hu' : u ∈ [[a.neg, b.neg], [a.neg.neg, b]] := hu
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw' hu'
      rcases hw' with rfl | rfl <;> rcases hu' with rfl | rfl
      · exact leaf_clash hL n a (by omega) (hall a (by simp)) (huall a.neg (by simp))
      · exact leaf_clash hL n b (by omega) (huall b (by simp)) (hall b.neg (by simp))
      · exact leaf_clash hL n b (by omega) (hall b (by simp)) (huall b.neg (by simp))
      · exact leaf_clash hL n a.neg (by omega) (hall a.neg (by simp)) (huall a.neg.neg (by simp))
    | bnot a =>
      simp only [Lit.size] at hn
      have h2' : a ∈ L.lits := h2
      obtain ⟨w, hw, hall⟩ := leaf_way hL h1 rfl
      have hw' : w ∈ [[a.neg]] := hw
      rw [List.mem_singleton] at hw'
      subst hw'
      exact leaf_clash hL n a (by omega) h2' (hall a.neg (by simp))

/-- Where no literal of a leaf is contradictory by `ask`, none is by its
members. -/
theorem leaf_parts {c : Ctx} {U : List Item} {R L : Branch} {solL : Sol} (hL : Leaf c U R L solL)
    {ask : Lit → Bool} (hask : ∀ m ∈ L.lits, ask m = true → False) :
    ∀ (n : Nat) (m : Lit), m.size < n → m ∈ L.lits → refutesParts ask m = true → False
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, m, hn, hm, h => by
    cases m with
    | le e => rw [refutesParts] at h; exact hask _ hm h
    | eq e => rw [refutesParts] at h; exact hask _ hm h
    | ne e => rw [refutesParts] at h; exact hask _ hm h
    | excl e s => rw [refutesParts] at h; exact hask _ hm h
    | dom p a b => rw [refutesParts] at h; exact hask _ hm h
    | same v p v' p' b => rw [refutesParts] at h; exact hask _ hm h
    | bxor a b => rw [refutesParts] at h; exact hask _ hm h
    | inSet e s =>
      rw [refutesParts] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact hask _ hm h
      · obtain ⟨w, hw, hall⟩ := leaf_way hL hm rfl
        have hw' : w ∈ s.map (fun j => [Lit.eq (e - Affine.ofConst j)]) := hw
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw'
        exact hask _ (hall _ List.mem_cons_self) (List.all_eq_true.1 h j hj)
    | band a b =>
      simp only [Lit.size] at hn
      rw [refutesParts] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact hask _ hm h
      · obtain ⟨w, hw, hall⟩ := leaf_way hL hm rfl
        have hw' : w ∈ [[a, b]] := hw
        rw [List.mem_singleton] at hw'
        subst hw'
        rcases Bool.or_eq_true_iff.1 h with h | h
        · exact leaf_parts hL hask n a (by omega) (hall a (by simp)) h
        · exact leaf_parts hL hask n b (by omega) (hall b (by simp)) h
    | bor a b =>
      simp only [Lit.size] at hn
      rw [refutesParts] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact hask _ hm h
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
        obtain ⟨w, hw, hall⟩ := leaf_way hL hm rfl
        have hw' : w ∈ [[a], [b]] := hw
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw'
        rcases hw' with rfl | rfl
        · exact leaf_parts hL hask n a (by omega) (hall _ (by simp)) ha
        · exact leaf_parts hL hask n b (by omega) (hall _ (by simp)) hb
    | bnot a =>
      have hsize := Lit.size_neg a
      simp only [Lit.size] at hn
      rw [refutesParts] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact hask _ hm h
      · obtain ⟨w, hw, hall⟩ := leaf_way hL hm rfl
        have hw' : w ∈ [[a.neg]] := hw
        rw [List.mem_singleton] at hw'
        subst hw'
        exact leaf_parts hL hask n a.neg (by omega) (hall a.neg (by simp)) h

/-! ## The basis's problem and the derivation's -/

theorem init_absent (p : Problem) :
    (St.init p .absent).1.reads = (Elaborate.baseSt p).reads ∧
      (St.init p .absent).1.bounds = (Elaborate.baseSt p).bounds ∧
      ∀ k ∈ (St.init p .absent).1.lits, k ∈ (Elaborate.baseSt p).lits := by
  rw [Elaborate.init_eq]
  cases hg : p.goal <;>
    exact ⟨rfl, rfl, fun k hk =>
      (List.mem_append.1 hk).elim id (fun h => absurd h List.not_mem_nil)⟩

/-- The problem with a relation's negation holds that negation beside the
state's facts, reads and bounds. -/
theorem init_negated {p : Problem} {l : Lit} (hg : p.goal = .rel l) :
    (St.init p .negated).1.reads = (St.init p .absent).1.reads ∧
      (St.init p .negated).1.bounds = (St.init p .absent).1.bounds ∧
      (∀ k ∈ (St.init p .absent).1.lits, k ∈ (St.init p .negated).1.lits) ∧
      l.neg ∈ (St.init p .negated).1.lits := by
  obtain ⟨hr, hb, hl⟩ := init_absent p
  rw [hr, hb, Elaborate.init_eq p .negated, hg]
  exact ⟨rfl, rfl, fun k hk => List.mem_append_left _ (hl k hk),
    List.mem_append_right _ (List.mem_singleton_self _)⟩

/-- What the basis decides of a relation is closed in every branch of the
derivation's decision. -/
theorem allClosed_of_refutes (H : Prem) (hM : DerContradictionMonotone) (s : Strategy)
    {p : Problem} {l : Lit} (hg : p.goal = .rel l)
    (hb : refutesParts (refutes s.theory (St.init p .absent).1.reads (St.init p .absent).1.bounds
      (St.init p .absent).1.lits) l.neg = true) : (elaborate p .negated).allClosed s = true := by
  obtain ⟨hr0, hb0, hl0, hneg⟩ := init_negated hg
  obtain ⟨⟨rs, hrs⟩, hlits, hbounds⟩ := Decide.elaborate_grows p .negated
  rw [hr0] at hrs
  rw [hb0] at hbounds
  rw [← hlits] at hl0 hneg
  generalize elaborate p .negated = e at hrs hbounds hl0 hneg ⊢
  cases h : e.allClosed s
  · exfalso
    have hR : RootGood (fun l => NO (itemUniverse e.st) l) e.root := root_NO e.st
    have hT : TB (e.ctx s) (fun l => NO (itemUniverse e.st) l) e.root e.root :=
      tracks_root _ (fun l hl => src_NO e.st l (src_lits hl))
    have h' : (e.ctx s).decideBranch (itemUniverse e.st) e.root = false := h
    obtain ⟨L, solL, hbase, hsub, hitems⟩ :=
      open_leaf H hR (items_NO (c := e.ctx s) (st := e.st) rfl)
        ((itemUniverse e.st).length + 1) (itemUniverse e.st) e.root (by omega) (fun x hx => hx) hT h'
    have hL : Leaf (e.ctx s) (itemUniverse e.st) e.root L solL := ⟨hbase, hitems⟩
    refine leaf_parts hL (fun m hm hask => ?_) (l.neg.size + 1) l.neg (Nat.lt_succ_self _)
      (hsub _ hneg) hb
    unfold refutes at hask
    rcases Bool.or_eq_true_iff.1 hask with hany | hth
    · obtain ⟨k, hk, hkm⟩ := List.any_eq_true.1 hany
      have hkm' : k.neg = m := beq_iff_eq.1 hkm
      subst hkm'
      exact leaf_clash hL (k.size + 1) k (Nat.lt_succ_self _) (hsub _ (hl0 k hk)) hm
    · have h1 := hM s.theory _ rs _ [] hth
      rw [← hrs, ← hbounds] at h1
      have h2 : (e.ctx s).contra L.lits = true := by
        refine H.set s.theory s.theory e.st.reads _ _ (fun x hx => ?_) h1
        rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_append.1 hx with hx | hx
          · rcases List.mem_append.1 hx with hx | hx
            · exact List.mem_append_left _ hx
            · exact List.mem_append_right _ (hsub _ (hl0 x hx))
          · rw [List.mem_singleton] at hx
            subst hx
            exact List.mem_append_right _ hm
        · exact absurd hx List.not_mem_nil
      rw [hbase.live] at h2
      cases h2
  · rfl

/-! ## Soundness -/

/-- Where `ask` finds no literal contradictory that holds, neither do the
members. -/
theorem refutesParts_sound {I : Interp} {ask : Lit → Bool}
    (hask : ∀ m, ask m = true → ¬ m.holds I) :
    ∀ (n : Nat) (m : Lit), m.size < n → refutesParts ask m = true → ¬ m.holds I
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, m, hn, h => by
    cases m with
    | le e => rw [refutesParts] at h; exact hask _ h
    | eq e => rw [refutesParts] at h; exact hask _ h
    | ne e => rw [refutesParts] at h; exact hask _ h
    | excl e s => rw [refutesParts] at h; exact hask _ h
    | dom p a b => rw [refutesParts] at h; exact hask _ h
    | same v p v' p' b => rw [refutesParts] at h; exact hask _ h
    | bxor a b => rw [refutesParts] at h; exact hask _ h
    | inSet e s =>
      rw [refutesParts] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact hask _ h
      · intro hh
        obtain ⟨w, hw, hall⟩ := (Lit.holds_iff_ways I (Lit.inSet e s)).1 hh
        have hw' : w ∈ s.map (fun j => [Lit.eq (e - Affine.ofConst j)]) := hw
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw'
        exact hask _ (List.all_eq_true.1 h j hj) (hall _ List.mem_cons_self)
    | band a b =>
      simp only [Lit.size] at hn
      rw [refutesParts] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact hask _ h
      · rintro ⟨ha, hb⟩
        rcases Bool.or_eq_true_iff.1 h with h | h
        · exact refutesParts_sound hask n a (by omega) h ha
        · exact refutesParts_sound hask n b (by omega) h hb
    | bor a b =>
      simp only [Lit.size] at hn
      rw [refutesParts] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact hask _ h
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
        rintro (hh | hh)
        · exact refutesParts_sound hask n a (by omega) ha hh
        · exact refutesParts_sound hask n b (by omega) hb hh
    | bnot a =>
      have hsize := Lit.size_neg a
      simp only [Lit.size] at hn
      rw [refutesParts] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact hask _ h
      · intro hh
        exact refutesParts_sound hask n a.neg (by omega) h ((Lit.holds_neg I a).2 hh)

end Kernel.Der.Basis

namespace Kernel

open Der

/-- DER-3, from the theory step's statements over sets of literals: what the
basis decides, the derivation proves, unless the problem is over a ceiling. -/
theorem derBasisWithinDerivation_of (H : Der.Order.Prem) (hM : DerContradictionMonotone) :
    DerBasisWithinDerivation := by
  intro s p _ hb hceil
  have hall : (elaborate p .negated).allClosed s = true := by
    unfold basis at hb
    split at hb
    · rename_i l hg
      exact Der.Basis.allClosed_of_refutes H hM s hg hb
    · exact Der.Decide.allClosed_of_theory hM s p hb
  simp only [derive, hceil, hall, ite_true]

end Kernel
