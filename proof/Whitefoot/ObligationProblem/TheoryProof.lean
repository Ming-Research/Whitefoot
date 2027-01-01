module

public import Whitefoot.ObligationProblem.Theory
public import Whitefoot.DerivationProof.Compose
public import Whitefoot.StateProof.Bounds.Lin

/-!
# The theory step over relations is sound and its bound the least

`contra_sound`: relations all true in a frame that reads the named consts as
they fold are not contradictory to `contra`. Under the interpretation that
gives each numbered term its integer in the frame, 0 where it has none, and
each numbered atom its truth there, each member's literal holds
(`partLit_sound`), so `DerTheorySound` applies.

`sup_least` and `sup_bound`: `sup` gives the least integer above which the
step finds the form contradictory, and the form is at most it wherever the
relations hold. The first needs that a bound with a larger constant is
contradictory where the smaller is (`theory_shift`): the solutions and the
other tests do not read the constant, and a rational point of the row of the
larger is one of the smaller's (`strict_shift`).
-/

@[expose] public section


namespace Kernel.Der.TheoryProof

/-- A row that holds of an expression with a constant added holds of the
expression. -/
theorem strict_shift {E : Affine} (hE : E.Normal) {ns : List Affine} (hns : ∀ q ∈ ns, q.Normal)
    (hne : ∀ q ∈ ns, ¬ ∀ t, q.eval t = 0) {δ : Int} (hδ : 0 ≤ δ) {x : Atom → Int} {d : Int} (hd : 0 < d)
    (hrow : (strictEnd ns (tighten (E.up δ))).evalScaled x d ≤ 0) :
    (strictEnd ns (tighten E)).evalScaled x d ≤ 0 := by
  have hδd : 0 ≤ δ * d := Int.mul_nonneg hδ (Int.le_of_lt hd)
  by_cases hc : E.coeffs = []
  · rw [tighten_nil hc, strictEnd_nil hc]
    obtain ⟨V, hV0, _, hVx, _⟩ := row_end (up_normal hE δ) hns hne (g := 1) (by omega)
      (fun u _ => Int.one_dvd u.2) hd hrow
    have h1 := Int.mul_le_mul_of_nonneg_right hV0 (Int.le_of_lt hd)
    rw [Int.zero_mul] at h1
    rw [evalScaled_up] at hVx
    omega
  · have hg : 0 < (E.gcdCoeffs : Int) := gcd_pos hE hc
    obtain ⟨W, hW0, hWd, hWx, hWn⟩ := row_end (up_normal hE δ) hns hne hg
      (fun u hu => Affine.gcdCoeffs_dvd (p := E) hu) hd hrow
    obtain ⟨U, _, hUd, hUmax, hUs⟩ := tighten_end hE hc
    obtain ⟨k, hk, hlow, _⟩ := strictEnd_spec ns (tighten E) (tighten_normal hE) hns
    have hUt : ∀ t, (E.gcdCoeffs : Int) * (tighten E).eval t = E.eval t - U := by
      intro t
      have h1 := hUs t 1
      rwa [Affine.evalScaled_one, Affine.evalScaled_one, Int.mul_one] at h1
    have hUy := hUs x d
    have hVE : (E.gcdCoeffs : Int) ∣ (W - δ) - E.const := by
      have h1 : W - (E.up δ).const = (W - δ) - E.const := by
        show W - (E.const + δ) = (W - δ) - E.const
        omega
      rwa [h1] at hWd
    have hVU := hUmax (W - δ) (by omega) hVE
    generalize (E.gcdCoeffs : Int) = g at hg hWn hUd hUt hUy hVE
    have hall : ∀ j : Nat, j ≤ k → W - δ ≤ U - g * j := by
      intro j
      induction j with
      | zero =>
        intro _
        have h1 : g * ((0 : Nat) : Int) = 0 := Int.mul_zero g
        omega
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        obtain ⟨q, hq, hm⟩ := hlow j (by omega)
        obtain ⟨_, m, hm0, hev⟩ := (multipleOf_iff (up_normal (tighten_normal hE) j) (hns q hq)).mp hm
        have h2 : W - δ ≠ U - g * j := by
          intro h2
          apply hWn q hq m hm0
          intro t
          rw [hev t, Int.mul_left_comm, eval_up, eval_up, Int.mul_add, hUt t]
          congr 1
          omega
        obtain ⟨a, ha⟩ := hVE
        obtain ⟨b, hb⟩ := hUd
        have h3 : g * (b - j - a) = U - g * j - (W - δ) := by
          rw [Int.mul_sub, Int.mul_sub]
          omega
        have h4 : 0 < b - j - a := by
          apply Classical.byContradiction
          intro h5
          have h6 := Int.mul_le_mul_of_nonneg_left (show b - j - a ≤ 0 by omega) (Int.le_of_lt hg)
          rw [Int.mul_zero] at h6
          omega
        have h5 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b - j - a by omega) (Int.le_of_lt hg)
        rw [Int.mul_one, h3] at h5
        have h6 : g * ((j + 1 : Nat) : Int) = g * j + g := by
          have h7 : ((j + 1 : Nat) : Int) = j + 1 := by omega
          rw [h7, Int.mul_add, Int.mul_one]
        omega
    have hend := hall k (Nat.le_refl k)
    rw [hk, evalScaled_up]
    have h1 := Int.mul_le_mul_of_nonneg_right hend (Int.le_of_lt hd)
    rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc] at h1
    rw [evalScaled_up] at hWx
    have h2 : g * ((tighten E).evalScaled x d + k * d) ≤ 0 := by
      rw [Int.mul_add, hUy]
      omega
    apply Classical.byContradiction
    intro h3
    have h4 := Int.mul_pos hg (show 0 < (tighten E).evalScaled x d + k * d by omega)
    omega

/-- A solution writes an expression with a larger constant as the other's
with the difference added. -/
theorem apply_up (sol : Sol) {e e' : Affine} (hc : e'.coeffs = e.coeffs) :
    sol.apply e' = (sol.apply e).up (e'.const - e.const) := by
  refine Affine.eval_ext (Sol.apply_normal sol e') (up_normal (Sol.apply_normal sol e) _) fun v => ?_
  rw [eval_up, eval_apply_solVal, eval_apply_solVal, Affine.eval_eq, Affine.eval_eq, hc]
  omega

theorem solve_shift (ch : TheoryChoice) (reads : List Read) {e e' : Affine} (hc : e'.coeffs = e.coeffs)
    (L : List Lit) : solve ch reads (.le e' :: L) = solve ch reads (.le e :: L) := by
  have ha : litAtoms (.le e' :: L) = litAtoms (.le e :: L) := by
    simp only [litAtoms, List.flatMap_cons, Lit.atoms, Affine.atoms, hc]
  have hl : links (.le e' :: L) reads = links (.le e :: L) reads := rfl
  unfold solve
  rw [ha, hl]
  rfl

theorem apart_shift (sol : Sol) (e e' : Affine) (L : List Lit) :
    apartFrom sol (.le e' :: L) = apartFrom sol (.le e :: L) := rfl

/-- A set the theory step finds contradictory stays contradictory where the
constant of a bound grows. -/
theorem theory_shift (hfm : DerFMDecidesRational) (ch : TheoryChoice) (reads : List Read) {e e' : Affine}
    (hc : e'.coeffs = e.coeffs) (hk : e.const ≤ e'.const) (L : List Lit)
    (h : theory ch reads (.le e :: L) = true) : theory ch reads (.le e' :: L) = true := by
  cases hs : solve ch reads (.le e :: L) with
  | none => exact theory_none (by rw [solve_shift ch reads hc, hs])
  | some sol =>
    have hs' : solve ch reads (.le e' :: L) = some sol := by rw [solve_shift ch reads hc, hs]
    have mem : ∀ l : Lit, (∀ g, l ≠ .le g) → (l ∈ Lit.le e :: L ↔ l ∈ Lit.le e' :: L) := by
      intro l hl
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact absurd h (hl e)
        · exact Or.inr h
      · rintro (h | h)
        · exact absurd h (hl e')
        · exact Or.inr h
    refine (theory_eq_true hfm hs').mpr ?_
    rcases (theory_eq_true hfm hs).mp h with hx | h
    · obtain ⟨g, s, g', s', h1, h2, h3⟩ := exclClash_iff.mp hx
      exact Or.inl (exclClash_iff.mpr ⟨g, s, g', s', (mem _ (by intro _ h; cases h)).1 h1,
        (mem _ (by intro _ h; cases h)).1 h2, h3⟩)
    refine Or.inr ?_
    rcases h with
      hd | hd | ⟨g, hg, h0⟩ | ⟨g, s, hg, h1, h2⟩ | ⟨g, s, hg, h1, h2⟩ | hf
    · obtain ⟨p, c, c', h1, h2, h3⟩ := domClash_iff.mp hd
      exact Or.inl (domClash_iff.mpr ⟨p, c, c', (mem _ (by intro _ h; cases h)).1 h1,
        (mem _ (by intro _ h; cases h)).1 h2, h3⟩)
    · obtain ⟨v, p, v', p', h1, h2⟩ := sameClash_iff.mp hd
      refine Or.inr (Or.inl (sameClash_iff.mpr ⟨v, p, v', p', (mem _ (by intro _ h; cases h)).1 h1, ?_⟩))
      rcases h2 with h2 | ⟨w, q, w', q', h3, h4⟩
      · exact Or.inl h2
      · exact Or.inr ⟨w, q, w', q', (mem _ (by intro _ h; cases h)).1 h3, h4⟩
    · exact Or.inr (Or.inr (Or.inl ⟨g, (mem _ (by intro _ h; cases h)).1 hg, h0⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g, s, (mem _ (by intro _ h; cases h)).1 hg, h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, s, (mem _ (by intro _ h; cases h)).1 hg, h1, h2⟩))))
    · by_cases hz : ∃ q ∈ apartFrom sol (.le e' :: L), ∀ t, q.eval t = 0
      · obtain ⟨q, hq, h0⟩ := hz
        rcases apartFrom_zero hq h0 with h1 | h1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        rintro ⟨x, d, hd, hall⟩
        apply hf
        refine ⟨x, d, hd, fun g hg => ?_⟩
        rcases List.mem_cons.1 hg with hge | hgL
        · cases hge
          have h1 := hall e' List.mem_cons_self
          unfold strictRow at h1 ⊢
          rw [apply_up sol hc] at h1
          rw [← apart_shift sol e e' L]
          exact strict_shift (Sol.apply_normal sol e) apartFrom_normal (fun q hq h0 => hz ⟨q, hq, h0⟩)
            (by omega) hd h1
        · have h1 := hall g (List.mem_cons_of_mem _ hgL)
          unfold strictRow at h1 ⊢
          rw [← apart_shift sol e e' L]
          exact h1

end Kernel.Der.TheoryProof

namespace Kernel.ObligationProblem

open StateProof StateProof.Bounds

theorem findAt_spec {α : Type} {same : α → α → Bool} : ∀ {ys : List α} {x : α} {k : Nat},
    findAt same ys x = some k → ∃ y, ys[k]? = some y ∧ same y x = true
  | [], _, _, h => nomatch h
  | y :: ys, x, k, h => by
    unfold findAt at h
    split at h
    · rename_i hs
      cases h
      exact ⟨y, rfl, hs⟩
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨z, h1, h2⟩ := findAt_spec hj
      exact ⟨z, by simpa using h1, h2⟩

variable {σ : RelSetting}

/-- What a relation's truth says of the members it states, and its falsity of
those it denies. -/
theorem parts_sound (f : RelFrame σ) : ∀ (r : Rel) (holds : Bool), evalRel σ f r = some holds →
    ∀ p ∈ r.parts holds, evalRel σ f p.2 = some p.1 := by
  have own : ∀ (r : Rel) (holds : Bool), evalRel σ f r = some holds →
      ∀ p ∈ [(holds, r)], evalRel σ f p.2 = some p.1 := by
    intro r holds h p hp
    rw [List.mem_singleton.1 hp]
    exact h
  intro r
  induction r with
  | truth1 k a ih =>
    intro holds h
    cases k with
    | bnot =>
      have hp : (Rel.truth1 .bnot a).parts holds = a.parts (!holds) := by cases holds <;> rfl
      rw [hp]
      refine ih (!holds) ?_
      simp only [evalRel] at h
      cases ha : evalRel σ f a with
      | none => rw [ha] at h; cases h
      | some b =>
        rw [ha] at h
        have hb : (!b) = holds := Option.some.inj h
        rw [← hb, Bool.not_not]
    | _ => simp only [evalRel] at h; cases h
  | truth2 k a b iha ihb =>
    intro holds h
    cases k with
    | band =>
      cases holds with
      | false => exact own _ _ h
      | true =>
        simp only [evalRel] at h
        cases ha : evalRel σ f a with
        | none => rw [ha] at h; cases h
        | some x =>
          cases hb : evalRel σ f b with
          | none => rw [ha, hb] at h; cases h
          | some y =>
            rw [ha, hb] at h
            obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.1 (Option.some.inj h)
            intro p hp
            rcases List.mem_append.1 hp with hp | hp
            · exact iha true ha p hp
            · exact ihb true hb p hp
    | bor =>
      cases holds with
      | true => exact own _ _ h
      | false =>
        simp only [evalRel] at h
        cases ha : evalRel σ f a with
        | none => rw [ha] at h; cases h
        | some x =>
          cases hb : evalRel σ f b with
          | none => rw [ha, hb] at h; cases h
          | some y =>
            rw [ha, hb] at h
            obtain ⟨rfl, rfl⟩ := Bool.or_eq_false_iff.1 (Option.some.inj h)
            intro p hp
            rcases List.mem_append.1 hp with hp | hp
            · exact iha false ha p hp
            · exact ihb false hb p hp
    | bxor => intro p hp; exact own _ _ h p (by cases holds <;> exact hp)
    | bnot => simp only [evalRel] at h; cases h
  | _ => intro holds h p hp; exact own _ _ h p (by cases holds <;> exact hp)

theorem comparison_sound {f : RelFrame σ} {p : Bool × Rel} {c : Cmp × Term × Term}
    (h : comparison p = some c) (ht : evalRel σ f p.2 = some p.1) :
    evalRel σ f (.cmp c.1 c.2.1 c.2.2) = some true := by
  obtain ⟨b, r⟩ := p
  cases r <;> cases b <;> simp only [comparison, Option.some.injEq, reduceCtorEq] at h
  · subst h
    exact opposite_true ht
  · subst h
    exact ht

theorem sameAtom_eq {r r' : Rel} (h : sameAtom r r' = true) : r = r' := by
  unfold sameAtom at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    rw [term_beq_iff.1 h1, term_beq_iff.1 h2]
  · rw [term_beq_iff.1 h]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, rfl⟩ := h
    rw [term_beq_iff.1 h1]
  · cases h

theorem atomPart_sound {f : RelFrame σ} {p : Bool × Rel} {r : Rel} {b : Bool} (h : atomPart p = some (r, b))
    (ht : evalRel σ f p.2 = some p.1) : evalRel σ f r = some b := by
  obtain ⟨holds, q⟩ := p
  cases q <;> simp only [atomPart, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ht
  · rename_i t neg v
    obtain ⟨rfl, rfl⟩ := h
    simp only [evalRel] at ht ⊢
    cases ho : variantOperand σ f t with
    | none => rw [ho] at ht; cases ht
    | some r =>
      rw [ho] at ht
      have ht' : holdsVariant σ neg v r = some holds := ht
      show holdsVariant σ false v r = some (holds != neg)
      unfold holdsVariant at ht' ⊢
      cases hv : σ.variants r.1 with
      | none => rw [hv] at ht'; cases ht'
      | some vs =>
        rw [hv] at ht'
        dsimp only at ht' ⊢
        cases hn : indexIn v vs with
        | none => rw [hn] at ht'; cases ht'
        | some n =>
          cases hg : r.2.tag? with
          | none => rw [hn, hg] at ht'; cases ht'
          | some g =>
            rw [hn, hg] at ht'
            have h1 := Option.some.inj ht'
            refine congrArg some ?_
            cases neg
            · rw [← h1]
              simp
            · rw [← h1]
              cases hgn : g == n <;> simp [bne, hgn]
  · obtain ⟨rfl, rfl⟩ := h
    exact ht

/-! ## The interpretation a frame gives the numbers -/

/-- Each numbered term its integer, each numbered atom its truth. -/
def interpOf (f : RelFrame σ) (T : Table) : Der.Interp where
  val k := (T.terms[k]?.map (intOf σ f)).getD 0
  dom k _ := (T.atoms[k]?.map fun r => evalRel σ f r == some true).getD false
  mem _ _ := 0

theorem affineOf_eval (f : RelFrame σ) (T : Table) : ∀ (ps : List (Term × Int)) (acc e : Der.Affine),
    affineOf T.terms ps acc = some e →
    e.eval (interpOf f T).val = acc.eval (interpOf f T).val + sumL (intOf σ f) ps
  | [], acc, e, h => by
    cases h
    simp [sumL]
  | p :: ps, acc, e, h => by
    unfold affineOf at h
    cases hk : findAt Term.beq T.terms p.1 with
    | none => rw [hk] at h; cases h
    | some k =>
      rw [hk] at h
      rw [affineOf_eval f T ps _ e h, Der.Affine.add_def, Der.Affine.eval_add, Der.Affine.eval_term]
      obtain ⟨t, ht, hb⟩ := findAt_spec hk
      have hv : (interpOf f T).val k = intOf σ f p.1 := by
        show (T.terms[k]?.map (intOf σ f)).getD 0 = _
        rw [ht, term_beq_iff.1 hb]
        rfl
      rw [hv]
      simp only [sumL]
      omega

theorem affine_lin {f : RelFrame σ} {T : Table} {l : Lin} {e : Der.Affine}
    (h : affineOf T.terms l.terms (Der.Affine.ofConst l.k) = some e) :
    e.eval (interpOf f T).val = linVal (intOf σ f) l := by
  rw [affineOf_eval f T _ _ _ h, Der.Affine.eval_ofConst]
  rfl

/-- The two sides of a true comparison are two integers, or two values that
are none. -/
theorem compared {f : RelFrame σ} {op : Cmp} {a b : Term} (h : evalRel σ f (.cmp op a b) = some true) :
    (∃ x y, evalInt σ f a = some x ∧ evalInt σ f b = some y ∧ op.eval x y = true) ∨
      ∃ x y, evalVal σ f a = some (.other x) ∧ evalVal σ f b = some (.other y) ∧ ordered op = false := by
  simp only [evalRel] at h
  cases ha : evalVal σ f a with
  | none => rw [ha] at h; cases h
  | some u =>
    cases hb : evalVal σ f b with
    | none => rw [ha, hb] at h; cases u <;> cases h
    | some w =>
      rw [ha, hb] at h
      cases u with
      | int x =>
        cases w with
        | other y => cases h
        | int y =>
          exact Or.inl ⟨x, y, by unfold evalInt; rw [ha]; rfl, by unfold evalInt; rw [hb]; rfl,
            Option.some.inj h⟩
      | other x =>
        cases w with
        | int y => cases h
        | other y =>
          refine Or.inr ⟨x, y, rfl, rfl, ?_⟩
          cases op <;> first | rfl | cases h

/-- A term whose value is no integer has an atom in its form. -/
theorem other_terms {f : RelFrame σ} {t : Term} {l : Lin} {w : Owned} (h : Term.lin σ t = some l)
    (hw : evalVal σ f t = some (.other w)) : l.terms.isEmpty = false := by
  cases t with
  | lit b s z => cases hw
  | add a b => simp only [evalVal] at hw; split at hw <;> cases hw
  | sub a b => simp only [evalVal] at hw; split at hw <;> cases hw
  | mul a b => simp only [evalVal] at hw; split at hw <;> cases hw
  | _ => simp only [Term.lin, Option.some.injEq] at h; subst h; rfl

theorem integerTerms_sound {f : RelFrame σ} (hr : ConstantsRead σ f) {c : Cmp × Term × Term}
    (h : evalRel σ f (.cmp c.1 c.2.1 c.2.2) = some true) :
    ∀ t ∈ integerTerms σ c, (evalInt σ f t).isSome = true := by
  intro t ht
  unfold integerTerms at ht
  cases hx : Term.lin σ c.2.1 with
  | none => rw [hx] at ht; cases ht
  | some x =>
    cases hy : Term.lin σ c.2.2 with
    | none => rw [hx, hy] at ht; cases ht
    | some y =>
      rw [hx, hy] at ht
      dsimp only at ht
      split at ht
      · rename_i hc
        rcases compared h with ⟨u, w, hu, hw, _⟩ | ⟨u, w, hu, hw, ho⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
          rcases List.mem_append.1 hp with hp | hp
          · exact (lin_sound hr _ _ _ hx hu).1 p hp
          · exact (lin_sound hr _ _ _ hy hw).1 p hp
        · rw [ho, other_terms hx hu, other_terms hy hw] at hc
          cases hc
      · cases ht

/-- The table's integers are integers of the frame. -/
def IntsHold (f : RelFrame σ) (T : Table) : Prop := ∀ t ∈ T.ints, (evalInt σ f t).isSome = true

theorem knownInt_sound {f : RelFrame σ} {T : Table} (hT : IntsHold f T) {t : Term} {l : Lin} {w : Owned}
    (h : Term.lin σ t = some l) (hk : knownInt T.ints l = true) (hw : evalVal σ f t = some (.other w)) : False := by
  unfold knownInt at hk
  rw [other_terms h hw, Bool.false_or, List.any_eq_true] at hk
  obtain ⟨p, hp, hk⟩ := hk
  obtain ⟨u, hu, hb⟩ := List.any_eq_true.1 hk
  have h1 := hT u hu
  rw [term_beq_iff.1 hb, lin_other h hw p hp] at h1
  cases h1

theorem linVal_noInt {f : RelFrame σ} {l : Lin} (h : NoInt σ f l.terms) : linVal (intOf σ f) l = l.k := by
  unfold linVal
  have : ∀ ps : List (Term × Int), NoInt σ f ps → sumL (intOf σ f) ps = 0 := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hn
      have h0 : intOf σ f p.1 = 0 := by
        unfold intOf
        rw [hn p List.mem_cons_self]
        rfl
      simp only [sumL, h0, ih fun q hq => hn q (List.mem_cons_of_mem _ hq)]
      omega
  rw [this _ h]
  omega

theorem other_const {f : RelFrame σ} {t : Term} {l : Lin} {w : Owned} (h : Term.lin σ t = some l)
    (hw : evalVal σ f t = some (.other w)) : l.k = 0 := by
  cases t with
  | lit b s z => cases hw
  | add a b => simp only [evalVal] at hw; split at hw <;> cases hw
  | sub a b => simp only [evalVal] at hw; split at hw <;> cases hw
  | mul a b => simp only [evalVal] at hw; split at hw <;> cases hw
  | _ => simp only [Term.lin, Option.some.injEq] at h; subst h; rfl

theorem cmpLit_holds {I : Der.Interp} {op : Cmp} {a b : Der.Affine}
    (h : op.eval (a.eval I.val) (b.eval I.val) = true) : (cmpLit op a b).holds I := by
  cases op <;> simp only [Cmp.eval, decide_eq_true_eq] at h <;>
    simp only [cmpLit, Der.Lit.holds, Der.Affine.sub_def, Der.Affine.add_def, Der.Affine.one_def,
      Der.Affine.eval_add, Der.Affine.eval_sub, Der.Affine.eval_ofConst] <;> omega

theorem comparisonLit_sound {f : RelFrame σ} (hr : ConstantsRead σ f) {T : Table} (hT : IntsHold f T)
    {c : Cmp × Term × Term} {l : Der.Lit} (h : comparisonLit σ T c = some l)
    (ht : evalRel σ f (.cmp c.1 c.2.1 c.2.2) = some true) : l.holds (interpOf f T) := by
  unfold comparisonLit at h
  cases hx : Term.lin σ c.2.1 with
  | none => rw [hx] at h; cases h
  | some x =>
    cases hy : Term.lin σ c.2.2 with
    | none => rw [hx, hy] at h; cases h
    | some y =>
      rw [hx, hy] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hne
        cases ha : affineOf T.terms x.terms (Der.Affine.ofConst x.k) with
        | none => rw [ha] at h; cases h
        | some a =>
          cases hb : affineOf T.terms y.terms (Der.Affine.ofConst y.k) with
          | none => rw [ha, hb] at h; cases h
          | some b =>
            rw [ha, hb] at h
            cases h
            refine cmpLit_holds ?_
            rw [affine_lin ha, affine_lin hb]
            rcases compared ht with ⟨u, w, hu, hw, ho⟩ | ⟨u, w, hu, hw, ho⟩
            · rw [(lin_sound hr _ _ _ hx hu).2, (lin_sound hr _ _ _ hy hw).2]
              exact ho
            · rw [linVal_noInt (lin_other hx hu), linVal_noInt (lin_other hy hw), other_const hx hu,
                other_const hy hw]
              obtain ⟨op, s, t⟩ := c
              cases op with
              | eq => rfl
              | ne =>
                exfalso
                apply hne
                have h1 : knownInt T.ints x = false := by
                  cases hk : knownInt T.ints x
                  · rfl
                  · exact (knownInt_sound hT hx hk hu).elim
                have h2 : knownInt T.ints y = false := by
                  cases hk : knownInt T.ints y
                  · rfl
                  · exact (knownInt_sound hT hy hk hw).elim
                rw [h1, h2]
                rfl
              | _ => cases ho

theorem partLit_sound {f : RelFrame σ} (hr : ConstantsRead σ f) {T : Table} (hT : IntsHold f T)
    {p : Bool × Rel} {l : Der.Lit} (h : partLit σ T p = some l) (ht : evalRel σ f p.2 = some p.1) :
    l.holds (interpOf f T) := by
  unfold partLit at h
  cases hc : comparison p with
  | some c =>
    rw [hc] at h
    exact comparisonLit_sound hr hT h (comparison_sound hc ht)
  | none =>
    rw [hc] at h
    cases ha : atomPart p with
    | none => rw [ha] at h; cases h
    | some q =>
      obtain ⟨r, b⟩ := q
      rw [ha] at h
      dsimp only at h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨r', h1, h2⟩ := findAt_spec hk
      show (T.atoms[k]?.map fun r => evalRel σ f r == some true).getD false = b
      rw [h1, sameAtom_eq h2]
      show (evalRel σ f r == some true) = b
      rw [atomPart_sound ha ht]
      cases b <;> rfl

theorem members_sound {f : RelFrame σ} {fs : List Rel} (h : ∀ r ∈ fs, evalRel σ f r = some true) :
    ∀ p ∈ membersOf fs, evalRel σ f p.2 = some p.1 := by
  intro p hp
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
  exact parts_sound f r true (h r hr) p hp

theorem ints_hold {f : RelFrame σ} (hr : ConstantsRead σ f) {ps : List (Bool × Rel)}
    (h : ∀ p ∈ ps, evalRel σ f p.2 = some p.1) : IntsHold f (tableOf σ ps) := by
  intro t ht
  obtain ⟨c, hc, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨p, hp, hpc⟩ := List.mem_filterMap.1 hc
  exact integerTerms_sound hr (comparison_sound hpc (h p hp)) t ht

/-- Relations the theory step finds contradictory are not all true in a frame
that reads the named consts as they fold. -/
theorem contra_sound {fs : List Rel} {f : RelFrame σ} (hr : ConstantsRead σ f) (h : contra σ fs = true) :
    ¬ ∀ r ∈ fs, evalRel σ f r = some true := by
  intro hall
  have hm := members_sound hall
  refine derTheorySound Der.TheoryChoice.first [] (relLits σ fs) (interpOf f (tableOf σ (membersOf fs))) h
    (fun r hr => nomatch hr) fun l hl => ?_
  obtain ⟨p, hp, hl⟩ := List.mem_filterMap.1 hl
  exact partLit_sound hr (ints_hold hr hm) hl (hm p hp)

/-! ## The least bound -/

/-- A form contradictory above `c` is contradictory above each larger
integer. -/
theorem contra_grows (fs : List Rel) (F : Term) {c d : Int} (hcd : c ≤ d)
    (h : contra σ (atLeastNext F c :: fs) = true) : contra σ (atLeastNext F d :: fs) = true := by
  have hlit : ∀ k, Term.lin σ (.lit 128 true k) = some { k := k } := fun k => by simp only [Term.lin]
  have hterms : ∀ k, comparedTerms σ (.ge, F, .lit 128 true k) = comparedTerms σ (.ge, F, .lit 128 true 0) := by
    intro k
    unfold comparedTerms
    dsimp only
    rw [hlit k, hlit 0]
    cases Term.lin σ F <;> rfl
  have hints : ∀ k, integerTerms σ (.ge, F, .lit 128 true k) = integerTerms σ (.ge, F, .lit 128 true 0) := by
    intro k
    unfold integerTerms
    dsimp only
    rw [hlit k, hlit 0]
    cases Term.lin σ F <;> rfl
  have ht : ∀ c, tableOf σ (membersOf (atLeastNext F c :: fs)) = tableOf σ (membersOf (atLeastNext F 0 :: fs)) := by
    intro c
    have hm : ∀ c, membersOf (atLeastNext F c :: fs) = (true, atLeastNext F c) :: membersOf fs := fun _ => rfl
    have hf : ∀ c, ((true, atLeastNext F c) :: membersOf fs).filterMap comparison =
        (.ge, F, .lit 128 true (c + 1)) :: (membersOf fs).filterMap comparison := fun _ => rfl
    have ha : ∀ c, (((true, atLeastNext F c) :: membersOf fs).filterMap fun p => (atomPart p).map (·.1)) =
        (membersOf fs).filterMap fun p => (atomPart p).map (·.1) := fun _ => rfl
    unfold tableOf
    rw [hm c, hm 0, hf c, hf 0, ha c, ha 0, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, hterms (c + 1), hterms (0 + 1), hints (c + 1), hints (0 + 1)]
  have hs : ∀ c, relLits σ (atLeastNext F c :: fs) =
      (partLit σ (tableOf σ (membersOf (atLeastNext F 0 :: fs))) (true, atLeastNext F c)).toList ++
        (membersOf fs).filterMap (partLit σ (tableOf σ (membersOf (atLeastNext F 0 :: fs)))) := by
    intro c
    have hm : membersOf (atLeastNext F c :: fs) = (true, atLeastNext F c) :: membersOf fs := rfl
    unfold relLits
    rw [ht c, hm, List.filterMap_cons]
    cases partLit σ (tableOf σ (membersOf (atLeastNext F 0 :: fs))) (true, atLeastNext F c) <;> rfl
  unfold contra at h ⊢
  rw [hs] at h ⊢
  generalize tableOf σ (membersOf (atLeastNext F 0 :: fs)) = T at h ⊢
  generalize (membersOf fs).filterMap (partLit σ T) = L at h ⊢
  have hp : ∀ c, partLit σ T (true, atLeastNext F c) =
      match Term.lin σ F with
      | some x => (affineOf T.terms x.terms (Der.Affine.ofConst x.k)).map fun a =>
          Der.Lit.le (Der.Affine.ofConst (c + 1) - a)
      | none => none := by
    intro c
    show comparisonLit σ T (.ge, F, .lit 128 true (c + 1)) = _
    unfold comparisonLit
    have hl : Term.lin σ (.lit 128 true (c + 1)) = some { k := c + 1 } := by simp only [Term.lin]
    dsimp only
    rw [hl]
    cases Term.lin σ F with
    | none => rfl
    | some x =>
      dsimp only
      have hb : ((Cmp.ge == Cmp.ne) && !(knownInt T.ints x || knownInt T.ints { k := c + 1 })) = false := rfl
      rw [hb]
      dsimp only [affineOf]
      cases affineOf T.terms x.terms (Der.Affine.ofConst x.k) <;> rfl
  rw [hp] at h ⊢
  cases hF : Term.lin σ F with
  | none => rw [hF] at h; exact h
  | some x =>
    rw [hF] at h
    dsimp only at h ⊢
    cases ha : affineOf T.terms x.terms (Der.Affine.ofConst x.k) with
    | none => rw [ha] at h; exact h
    | some a =>
      rw [ha] at h
      refine Der.TheoryProof.theory_shift derFMDecidesRational Der.TheoryChoice.first []
        (e := Der.Affine.ofConst (c + 1) - a) (e' := Der.Affine.ofConst (d + 1) - a) rfl ?_ L h
      show (c + 1) + (Der.Affine.scale (-1) a).const ≤ (d + 1) + (Der.Affine.scale (-1) a).const
      omega

/-- Two adjacent answers specify a monotone test everywhere. In particular
the same halving search, even with too little fuel, can use a comparison. -/
theorem threshold_test {test : Int → Bool} (hm : ∀ c d, c ≤ d → test c = true → test d = true)
    (k : Int) (before : test (k - 1) = false) (atK : test k = true) :
    test = fun x => decide (k ≤ x) := by
  funext x
  by_cases le : k ≤ x
  · rw [hm k x le atK, decide_eq_true le]
  · rw [decide_eq_false le]
    cases hx : test x with
    | false => rfl
    | true => rw [hm x (k - 1) (by omega) hx] at before; cases before

/-- The type bound itself and zero often give the exact upper bound at a
join. Test the neighbouring integer too. If neither pair decides the
threshold, keep the original search. -/
def searchNear (test : Int → Bool) (a b : Int) : Option Int :=
  if b - a ≤ 4 then search test 1024 a b
  else if !test (b - 1) && test b then search (fun x => decide (b ≤ x)) 1024 a b
  else if a < 0 ∧ 0 < b ∧ test 0 = true ∧ test (-1) = false then
    search (fun x => decide (0 ≤ x)) 1024 a b
  else search test 1024 a b

theorem searchNear_eq {test : Int → Bool} (hm : ∀ c d, c ≤ d → test c = true → test d = true)
    (a b : Int) : search test 1024 a b = searchNear test a b := by
  unfold searchNear
  split
  · rfl
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [threshold_test hm b h.1 h.2]
  split
  · rename_i h
    rw [threshold_test hm 0 h.2.2.2 h.2.2.1]
  · rfl

def supNear (rs : RelSetting) : List Rel → Term → Option Int :=
  supWith rs fun fs F => searchNear (fun c => contra rs (atLeastNext F c :: fs))

@[csimp] theorem sup_eq_near : @sup = @supNear := by
  funext rs
  unfold sup supNear
  apply congrArg (supWith rs)
  funext fs F a b
  exact searchNear_eq (fun _ _ h => contra_grows fs F h) a b

theorem search_spec {test : Int → Bool} (hm : ∀ c d, c ≤ d → test c = true → test d = true) :
    ∀ (n : Nat) (a b c : Int), test a = false → test b = true → a < b → search test n a b = some c →
      test c = true ∧ ∀ d, d < c → test d = false
  | 0, _, _, _, _, _, _, h => nomatch h
  | n + 1, a, b, c, ha, hb, hab, h => by
    unfold search at h
    split at h
    · rename_i h1
      cases h
      refine ⟨hb, fun d hd => ?_⟩
      cases ht : test d with
      | false => rfl
      | true => rw [hm d a (by omega) ht] at ha; cases ha
    · rename_i h1
      dsimp only at h
      split at h
      · rename_i ht
        exact search_spec hm n a _ c ha ht (by omega) h
      · rename_i ht
        exact search_spec hm n _ b c (by simpa using ht) hb (by omega) h

theorem sup_parts {fs : List Rel} {F : Term} {c : Int} (h : sup σ fs F = some c) :
    ((leaves F).all fun t => (tableOf σ (membersOf fs)).ints.any (·.beq t)) = true ∧
      contra σ (atLeastNext F c :: fs) = true ∧ ∀ d, d < c → contra σ (atLeastNext F d :: fs) = false := by
  unfold sup supWith at h
  cases hF : Term.lin σ F with
  | none => rw [hF] at h; cases h
  | some l =>
    rw [hF] at h
    dsimp only at h
    split at h
    · rename_i hl
      split at h
      · rename_i ht
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ht
        exact ⟨hl, search_spec (fun c d hcd h => contra_grows fs F hcd h) _ _ _ _ ht.1.1 ht.1.2 ht.2 h⟩
      · cases h
    · cases h

theorem leaves_int {f : RelFrame σ} : ∀ (t : Term), (∀ u ∈ leaves t, (evalInt σ f u).isSome = true) →
    (evalInt σ f t).isSome = true
  | .lit _ _ _, _ => rfl
  | .add a b, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (leaves_int a fun u hu => h u (List.mem_append_left _ hu))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (leaves_int b fun u hu => h u (List.mem_append_right _ hu))
    rw [evalInt_add.2 ⟨x, y, hx, hy, rfl⟩]
    rfl
  | .sub a b, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (leaves_int a fun u hu => h u (List.mem_append_left _ hu))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (leaves_int b fun u hu => h u (List.mem_append_right _ hu))
    rw [evalInt_sub.2 ⟨x, y, hx, hy, rfl⟩]
    rfl
  | .mul a b, h => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (leaves_int a fun u hu => h u (List.mem_append_left _ hu))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (leaves_int b fun u hu => h u (List.mem_append_right _ hu))
    rw [evalInt_mul.2 ⟨x, y, hx, hy, rfl⟩]
    rfl
  | .flt .., h => h _ List.mem_cons_self
  | .name _, h => h _ List.mem_cons_self
  | .entry _, h => h _ List.mem_cons_self
  | .field .., h => h _ List.mem_cons_self
  | .payload .., h => h _ List.mem_cons_self
  | .deref _, h => h _ List.mem_cons_self
  | .index .., h => h _ List.mem_cons_self
  | .measure .., h => h _ List.mem_cons_self
  | .row .., h => h _ List.mem_cons_self

/-- The bound `sup` gives a form holds wherever the relations do. -/
theorem sup_bound {fs : List Rel} {F : Term} {c : Int} {f : RelFrame σ} (hr : ConstantsRead σ f)
    (h : sup σ fs F = some c) (hall : ∀ r ∈ fs, evalRel σ f r = some true) :
    evalRel σ f (.cmp .le F (.lit 128 true c)) = some true := by
  obtain ⟨hl, hc, _⟩ := sup_parts h
  have hi := ints_hold hr (members_sound hall)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (leaves_int (f := f) F fun u hu => by
    obtain ⟨t, ht, hb⟩ := List.any_eq_true.1 (List.all_eq_true.1 hl u hu)
    rw [← term_beq_iff.1 hb]
    exact hi t ht)
  refine evalRel_le.2 ⟨z, hz, ?_⟩
  apply Classical.byContradiction
  intro hlt
  refine contra_sound hr hc fun r hr' => ?_
  rcases List.mem_cons.1 hr' with rfl | hr'
  · have hv : evalVal σ f F = some (.int z) := by
      unfold evalInt at hz
      cases hv : evalVal σ f F with
      | none => rw [hv] at hz; cases hz
      | some w =>
        rw [hv] at hz
        cases w with
        | int x => cases hz; rfl
        | other x => cases hz
    show evalRel σ f (.cmp .ge F (.lit 128 true (c + 1))) = some true
    simp only [evalRel, evalVal, hv, Cmp.eval, Option.some.injEq, decide_eq_true_eq]
    omega
  · exact hall r hr'

/-- `sup` gives the least integer above which the theory step finds the form
contradictory. -/
theorem sup_least {fs : List Rel} {F : Term} {c : Int} (h : sup σ fs F = some c) :
    contra σ (atLeastNext F c :: fs) = true ∧ ∀ d, d < c → contra σ (atLeastNext F d :: fs) = false :=
  (sup_parts h).2

end Kernel.ObligationProblem

namespace Kernel

/-- What `StateLaws` asks of the theory step, for a setting whose step and
bound are part L9's over relations. -/
def TheoryFieldsSound : Prop :=
  ∀ σ : StateSetting, σ.theoryContra = ObligationProblem.contra σ.toRelSetting →
    σ.theorySup = ObligationProblem.sup σ.toRelSetting →
    (∀ (fs : List Rel) (f : RelFrame σ.toRelSetting), ConstantsRead σ.toRelSetting f →
      σ.theoryContra fs = true → ¬ ∀ r ∈ fs, evalRel σ.toRelSetting f r = some true) ∧
    TheorySup σ ∧
    ∀ (fs : List Rel) (F : Term) (c : Int) (f : RelFrame σ.toRelSetting), ConstantsRead σ.toRelSetting f →
      σ.theorySup fs F = some c → (∀ r ∈ fs, evalRel σ.toRelSetting f r = some true) →
      evalRel σ.toRelSetting f (.cmp .le F (.lit 128 true c)) = some true

theorem theoryFieldsSound : TheoryFieldsSound := by
  intro σ h1 h2
  refine ⟨fun fs f hr h => ?_, fun fs F c h => ?_, fun fs F c f hr h => ?_⟩
  · rw [h1] at h
    exact ObligationProblem.contra_sound hr h
  · rw [h2] at h
    rw [h1]
    exact ObligationProblem.sup_least h
  · rw [h2] at h
    exact ObligationProblem.sup_bound hr h

end Kernel
