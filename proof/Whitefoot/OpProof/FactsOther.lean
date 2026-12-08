import Whitefoot.OpProof.Groups

/-!
# The proofs of part L5: the Result facts of the other rows

The file of item 858. It proves `ResultFactsSoundRest`, the rows of
`OpRowsFloat.lean`, outright (`resultFactsSoundRest`), and
`ResultFactsSoundIntOther`, the wrapping, saturating, bitwise, rotating,
counting and ordering rows, as an implication from `CornerHullExact`
(`resultFactsSoundIntOther_of_cornerHullExact`), the one statement of
another piece it may take as a premise
(`research/investigations/spec-redesign/LEAN-L5.md`, "The pieces of the
proofs").

Its helpers are in the namespace `Kernel.FactsOther`: the rows that publish
no fact, the operands each shape of total row decodes, the facts' relations
read at an application's values, monotonicity on parts and the hulls
`CornerHullExact` gives, and the integer arithmetic and the bit counts the
rows' facts rest on.
-/

namespace Kernel

namespace FactsOther

/-! ## Rows that publish no fact -/

/-- A row that publishes no fact meets `ResultFactsSound`. -/
theorem noFacts_sound {row : ScalarRow} (h : ∀ o c, row.facts o c = []) : RowFactsSound row := by
  intro inv o targs tys rt n lay c vs v _ _ _ _ _ _ f hf
  rw [h] at hf
  simp at hf

/-! ## The values a fact reads -/

section Env

variable {inv : Inventory} {n : NanRule} {lay : Layouts}

/-- A plain `x <= y` holds where its sides have values in that order. -/
theorem holdsLe {env : FactEnv} {a b : Term} {p q : Int} (ha : a.arith (envInt env) = some p)
    (hb : b.arith (envInt env) = some q) (h : p ≤ q) :
    (ResultFact.plain (rLe a b)).Holds inv [] n lay env :=
  ResultFact.holds_plain.mpr ((relHolds_le ha hb).mpr h)

/-- A plain `x == y` holds where its sides have one value. -/
theorem holdsEq {env : FactEnv} {a b : Term} {p q : Int} (ha : a.arith (envInt env) = some p)
    (hb : b.arith (envInt env) = some q) (h : p = q) :
    (ResultFact.plain (rEq a b)).Holds inv [] n lay env :=
  ResultFact.holds_plain.mpr ((relHolds_eq ha hb).mpr h)

/-- A relation `x <= y` that holds orders the values of its sides. -/
theorem le_of_holds {env : FactEnv} {a b : Term} {p q : Int} (ha : a.arith (envInt env) = some p)
    (hb : b.arith (envInt env) = some q) (h : relHolds inv [] n lay env (rLe a b)) : p ≤ q :=
  (relHolds_le ha hb).mp h

/-- `x >= 0` that holds makes the value of x nonnegative. -/
theorem nonneg_of_holds {env : FactEnv} {a : Term} {p : Int} (ha : a.arith (envInt env) = some p)
    (h : relHolds inv [] n lay env (rNonneg a)) : 0 ≤ p :=
  (relHolds_le (Term.arith_tK _ 0) ha).mp h

/-- Facts published under a condition hold where they hold once it held. -/
theorem mapWhenC_holds {env : FactEnv} {c : Bool} {fs : List ResultFact}
    (h : c = true → ∀ f ∈ fs, f.Holds inv [] n lay env) :
    ∀ f ∈ fs.map (ResultFact.whenC c ·), f.Holds inv [] n lay env := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  exact ResultFact.holds_whenC.mpr fun hc => h hc g hg

end Env

/-- The result of an application, when it is an integer value. -/
theorem envInt_r_int (tys : List Ty) (vs : List Owned) (rt : Ty) (b : Nat) (s : Bool) (z : Int) :
    envInt (appEnv tys vs rt (.int b s z)) "r" = some z := by
  unfold appEnv
  rw [envInt_cons_self]
  rfl

/-- The one operand of an application, when it is an integer value. -/
theorem envInt_a_int (u rt : Ty) (b : Nat) (s : Bool) (x : Int) (r : Owned) :
    envInt (appEnv [u] [.int b s x] rt r) "a" = some x := by
  rw [appEnv_one, envInt_cons_ne (x := "a") (y := "r") (by first | decide | simp), envInt_cons_self]
  rfl

/-- The operand types of one operand are one type. -/
theorem OperandsTyped.one {inv : Inventory} {tys : List Ty} {a : Owned} (h : OperandsTyped inv tys [a]) :
    ∃ u, tys = [u] := by
  obtain ⟨hl, _⟩ := h
  rcases tys with _ | ⟨u, _ | ⟨_, _⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · exact ⟨u, rfl⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

/-- The environment of the `Ok` payload drops the result and keeps the
operands. -/
theorem lookup_filter_r {x : String} (h : x ≠ "r") :
    ∀ env : FactEnv, List.lookup x (env.filter (·.1 != "r")) = List.lookup x env
  | [] => rfl
  | (y, p) :: rest => by
    have ih := lookup_filter_r h rest
    by_cases hy : y = "r"
    · subst hy
      have h1 : (x == "r") = false := by simp [h]
      simp [List.filter, List.lookup, h1, ih]
    · have h1 : (y != "r") = true := by simp [hy]
      simp [List.filter, h1, List.lookup, ih]

theorem envInt_okEnv_r (env : FactEnv) (z : Owned) : envInt (okEnv env z) "r" = (Val.ofOwned z).asInt := by
  simp [okEnv, envInt, List.lookup]

theorem envInt_okEnv_ne {x : String} (h : x ≠ "r") (env : FactEnv) (z : Owned) :
    envInt (okEnv env z) x = envInt env x := by
  have h2 : (x == "r") = false := by simp [h]
  simp only [okEnv, envInt, List.lookup, h2]
  rw [lookup_filter_r h]

/-! ## The operand a conversion decodes -/

theorem decodeConv_some {targs : List Ty} {vs : List Owned} {s d : NumTy} {a : Owned}
    (h : decodeConv targs vs = some (s, d, a)) :
    numPair? targs = some (s, d) ∧ vs = [a] ∧ isValueOf s a = true := by
  unfold decodeConv at h
  cases hp : numPair? targs with
  | none => simp [hp] at h
  | some pr =>
    obtain ⟨s', d'⟩ := pr
    rcases vs with _ | ⟨a', _ | ⟨a'', rest⟩⟩
    · simp [hp] at h
    · simp only [hp] at h
      split at h
      next hv =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl, hv⟩
      next => simp at h
    · simp [hp] at h

theorem cvtRow_decode {k : ConvClass} {fs : FactCtx → List ResultFact} {rte : FactCtx → DomRoute}
    {o : Op} {targs : List Ty} {vs : List Owned} {s d : NumTy} {a : Owned}
    (h : (cvtRow k fs rte).decode o targs vs = some (s, d, a)) :
    decodeConv targs vs = some (s, d, a) ∧ convClass s d = k := by
  first | dsimp only [cvtRow] at h | delta cvtRow at h
  cases hc : decodeConv targs vs with
  | none => simp [hc] at h
  | some e =>
    simp only [hc] at h
    split at h
    next hk =>
      obtain rfl := Option.some.inj h
      exact ⟨rfl, by simpa using hk⟩
    next => simp at h

/-- In the environment of the `Ok` payload of a one-operand application, r
is the payload and a the operand. -/
theorem okEnv_appEnv1 (u rt : Ty) (b : Nat) (sg : Bool) (x : Int) (w : Owned) (b' : Nat) (sg' : Bool) :
    tR.arith (envInt (okEnv (appEnv [u] [.int b sg x] rt w) (.int b' sg' x))) = some x ∧
      (tOpd 0).arith (envInt (okEnv (appEnv [u] [.int b sg x] rt w) (.int b' sg' x))) = some x :=
  ⟨(Term.arith_tR _).trans ((envInt_okEnv_r _ _).trans rfl),
   (Term.arith_tOpd _ 0).trans ((envInt_okEnv_ne (x := "a") (by first | decide | simp) _ _).trans
     (envInt_a_int _ _ _ _ _ _))⟩

/-- A value of an integer type is an integer of its width and signedness. -/
theorem isValueOf_int {t : IntTy} {a : Owned} (h : isValueOf (.int t) a = true) :
    ∃ x, a = t.val x ∧ t.mem x = true := by
  cases a with
  | int b sg x =>
    simp only [isValueOf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hm⟩ := h
    exact ⟨x, rfl, hm⟩
  | _ => simp [isValueOf] at h

/-- A pair of class `same` whose Dst is an integer type has that Src. -/
theorem convClass_same_int {s : NumTy} {dt : IntTy} (h : convClass s (.int dt) = .same) : s = .int dt := by
  rcases s with st | sf
  · by_cases e : st = dt
    · rw [e]
    · simp [convClass, e] at h
  · simp [convClass] at h

/-- A pair of class `intInt` is two integer types. -/
theorem convClass_intInt {s d : NumTy} (h : convClass s d = .intInt) :
    ∃ st dt, s = .int st ∧ d = .int dt := by
  rcases s with st | sf <;> rcases d with dt | df
  · exact ⟨st, dt, rfl, rfl⟩
  · simp [convClass] at h
  · simp [convClass] at h
  · cases sf <;> cases df <;> simp [convClass] at h

/-- `cvt` between two integer types gives the operand's integer. -/
theorem cvtValue_int_int {st dt : IntTy} {x : Int} (b : Nat) (sg : Bool) :
    ∃ b' sg', cvtValue (.int st) (.int dt) (.int b sg x) = .int b' sg' x := by
  by_cases e : st = dt
  · subst e
    exact ⟨b, sg, by simp [cvtValue, convClass]⟩
  · exact ⟨dt.bits, dt.signed, by simp [cvtValue, convClass, e, IntTy.val]⟩

/-! ## The ranges of the integer types -/

theorem lo_of_signed {t : IntTy} (h : t.signed = true) : t.lo = -((2 ^ (t.bits - 1) : Nat) : Int) := by
  simp [IntTy.lo, h]

theorem hi_of_signed {t : IntTy} (h : t.signed = true) : t.hi = ((2 ^ (t.bits - 1) : Nat) : Int) - 1 := by
  simp [IntTy.hi, h]

theorem lo_of_unsigned {t : IntTy} (h : t.signed = false) : t.lo = 0 := by
  simp [IntTy.lo, h]

theorem hi_of_unsigned {t : IntTy} (h : t.signed = false) : t.hi = ((2 ^ t.bits : Nat) : Int) - 1 := by
  simp [IntTy.hi, h]

/-- 2^K is twice 2^(K - 1). -/
theorem two_pow_bits (t : IntTy) : ((2 ^ t.bits : Nat) : Int) = 2 * ((2 ^ (t.bits - 1) : Nat) : Int) := by
  cases t <;> first | decide | rfl

/-- wrap_T(z) is the value of T congruent to z. -/
theorem wrap_eq_of_congr {t : IntTy} {z w : Int}
    (hw : w % ((2 ^ t.bits : Nat) : Int) = z % ((2 ^ t.bits : Nat) : Int)) (hm : t.mem w = true) :
    wrap t z = w :=
  (wrap_congr hw).symm.trans (wrap_of_mem hm)

/-! ## The operand `reinterpret` decodes -/

theorem rowReinterpretInt_decode {o : Op} {targs : List Ty} {vs : List Owned} {s d : IntTy} {x : Int}
    (h : rowReinterpretInt.decode o targs vs = some (s, d, x)) :
    intPair? targs = some (s, d) ∧ vs = [s.val x] ∧ s.mem x = true ∧ reinterpretIntPair s d = true := by
  first | dsimp only [rowReinterpretInt] at h | delta rowReinterpretInt at h
  cases hp : intPair? targs with
  | none => simp [hp] at h
  | some pr =>
    obtain ⟨s', d'⟩ := pr
    rcases vs with _ | ⟨a, _ | ⟨a', rest⟩⟩
    · simp [hp] at h
    · cases a with
      | int b sg z =>
        cases hr : reinterpretIntPair s' d'
        · simp [hp, hr] at h
        · cases hv : intValueOf s' (.int b sg z) with
          | none => simp [hp, hr, hv] at h
          | some z' =>
            simp [hp, hr, hv] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [intValueOf] at hv
            split at hv
            next hc =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨⟨rfl, rfl⟩, hm⟩ := hc
              obtain rfl := Option.some.inj hv
              exact ⟨rfl, rfl, hm, rfl⟩
            next => simp at hv
      | _ => simp [hp, intValueOf] at h
    · simp [hp] at h

end FactsOther

open FactsOther

/-! ## The rows of `OpRowsFloat.lean` -/

/-- `reinterpret` between the two integer types of one width publishes, by
the operand's interval and value, a's interval or that interval moved by
2^K, and r == a, r == a - 2^K or r == a + 2^K; each holds of wrap_Dst(a). -/
theorem rowReinterpretInt_facts_sound : RowFactsSound rowReinterpretInt := by
  intro inv o targs tys rt n lay c vs v _ _ hct hadm hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dt, z⟩ := d
  obtain ⟨hp, rfl, hsm, hpair⟩ := rowReinterpretInt_decode hd
  have hv' : v = dt.val (wrap dt z) := hv.symm
  subst hv'
  obtain ⟨u, rfl⟩ := OperandsTyped.one hty
  have hx0 : (iv c 0).mem z = true := hadm 0 s.bits s.signed z rfl
  have hr := envInt_r_int [u] [s.val z] rt dt.bits dt.signed (wrap dt z)
  have ha := envInt_a_int u rt s.bits s.signed z (dt.val (wrap dt z))
  have hf' : f ∈ reinterpretFacts c := hf
  simp only [reinterpretFacts, hct, hp] at hf'
  simp only [reinterpretIntPair, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hpair
  obtain ⟨hbits, hsg⟩ := hpair
  obtain ⟨hs1, hs2⟩ := IntTy.mem_iff.mp hsm
  obtain ⟨hi1, hi2⟩ := Itv.mem_iff.mp hx0
  have hK := two_pow_bits dt
  have hmem := wrap_mem dt z
  have hR : tR.arith (envInt (appEnv [u] [s.val z] rt (dt.val (wrap dt z)))) = some (wrap dt z) :=
    (Term.arith_tR _).trans hr
  have hA : (tOpd 0).arith (envInt (appEnv [u] [s.val z] rt (dt.val (wrap dt z)))) = some z :=
    (Term.arith_tOpd _ 0).trans ha
  -- wrap_Dst(a) is a, a + 2^K or a - 2^K by a's place.
  have hval1 : dt.lo ≤ z → z ≤ dt.hi → wrap dt z = z := fun h1 h2 =>
    wrap_of_mem (IntTy.mem_iff.mpr ⟨h1, h2⟩)
  have hval2 : dt.signed = false → z ≤ -1 → wrap dt z = z + ((2 ^ dt.bits : Nat) : Int) := by
    intro hds hz
    have hss : s.signed = true := by
      cases hs : s.signed
      · exact absurd (hs.trans hds.symm) hsg
      · rfl
    have e1 := lo_of_signed hss
    rw [hbits] at e1
    apply wrap_eq_of_congr
    · rw [show z + ((2 ^ dt.bits : Nat) : Int) = z + 1 * ((2 ^ dt.bits : Nat) : Int) by omega]
      exact Int.add_mul_emod_self_right z 1 _
    · rw [IntTy.mem_iff, lo_of_unsigned hds, hi_of_unsigned hds]
      omega
  have hval3 : dt.signed = true → ((2 ^ (dt.bits - 1) : Nat) : Int) ≤ z →
      wrap dt z = z - ((2 ^ dt.bits : Nat) : Int) := by
    intro hds hz
    have hss : s.signed = false := by
      cases hs : s.signed
      · rfl
      · exact absurd (hs.trans hds.symm) hsg
    have e1 := hi_of_unsigned hss
    rw [hbits] at e1
    apply wrap_eq_of_congr
    · rw [show z - ((2 ^ dt.bits : Nat) : Int) = z + (-1) * ((2 ^ dt.bits : Nat) : Int) by omega]
      exact Int.add_mul_emod_self_right z (-1) _
    · rw [IntTy.mem_iff, lo_of_signed hds, hi_of_signed hds]
      omega
  rcases List.mem_append.mp hf' with hf' | hf'
  · rcases List.mem_append.mp hf' with hf' | hf'
    · rcases List.mem_append.mp hf' with hf' | hf'
      · rcases List.mem_append.mp hf' with hf' | hf'
        · refine mapWhenC_holds (fun hw => ?_) f hf'
          obtain ⟨hw1, hw2⟩ := Itv.within_iff.mp hw
          have e := hval1 (by omega) (by omega)
          exact itvFacts_holds hr hmem (by omega) (by omega)
        · cases hds : dt.signed
          · rw [hds] at hf'
            refine mapWhenC_holds (fun hw => ?_) f hf'
            have hz : z ≤ -1 := by
              have := of_decide_eq_true hw
              omega
            have e := hval2 hds hz
            exact itvFacts_holds hr hmem (by omega) (by omega)
          · rw [hds] at hf'
            simp at hf'
      · cases hds : dt.signed
        · rw [hds] at hf'
          simp at hf'
        · rw [hds] at hf'
          refine mapWhenC_holds (fun hw => ?_) f hf'
          have hz : ((2 ^ (dt.bits - 1) : Nat) : Int) ≤ z := by
            have := of_decide_eq_true hw
            omega
          have e := hval3 hds hz
          exact itvFacts_holds hr hmem (by omega) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      subst hf'
      apply ResultFact.holds_whenG.mpr
      intro hg
      obtain ⟨g1, g2⟩ := relHolds_and.mp hg
      have h1 := le_of_holds (Term.arith_tK _ _) hA g1
      have h2 := le_of_holds hA (Term.arith_tK _ _) g2
      exact holdsEq hR hA (hval1 h1 h2)
  · cases hds : dt.signed
    · simp [hds] at hf'
      subst hf'
      apply ResultFact.holds_whenG.mpr
      intro hg
      have h1 := le_of_holds hA (Term.arith_tK _ _) hg
      exact holdsEq (q := z + ((2 ^ dt.bits : Nat) : Int)) hR (by simp [hA]) (hval2 hds h1)
    · simp [hds] at hf'
      subst hf'
      apply ResultFact.holds_whenG.mpr
      intro hg
      have h1 := le_of_holds (Term.arith_tK _ _) hA hg
      exact holdsEq (q := z - ((2 ^ dt.bits : Nat) : Int)) hR (by simp [hA]) (hval3 hds h1)

/-- `cvt` of one type twice publishes r == a for an integer Dst; r is a. -/
theorem rowCvtSame_facts_sound : RowFactsSound rowCvtSame := by
  intro inv o targs tys rt n lay c vs v _ _ hct _ hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dt, a⟩ := d
  obtain ⟨hdc, hcl⟩ := cvtRow_decode hd
  obtain ⟨hp, rfl, hval⟩ := decodeConv_some hdc
  have hv' : v = cvtValue s dt a := hv.symm
  subst hv'
  rcases dt with dt | df
  · obtain rfl := convClass_same_int hcl
    obtain ⟨x, rfl, _⟩ := isValueOf_int hval
    have e : cvtValue (.int dt) (.int dt) (dt.val x) = dt.val x := by simp [cvtValue, hcl]
    rw [e]
    obtain ⟨u, rfl⟩ := OperandsTyped.one hty
    have hf' : f = .plain (rEq tR (tOpd 0)) := by
      simpa [rowCvtSame, cvtRow, hct, hp, factEqOperand] using hf
    subst hf'
    exact holdsEq (p := x) (q := x) ((Term.arith_tR _).trans (envInt_r_int _ _ _ _ _ _))
      ((Term.arith_tOpd _ 0).trans (envInt_a_int _ _ _ _ _ _)) rfl
  · simp [rowCvtSame, cvtRow, hct, hp] at hf

/-- `cvt` between two integer types publishes r == a; r is a's integer. -/
theorem rowCvtIntInt_facts_sound : RowFactsSound rowCvtIntInt := by
  intro inv o targs tys rt n lay c vs v _ _ _ _ hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dt, a⟩ := d
  obtain ⟨hdc, hcl⟩ := cvtRow_decode hd
  obtain ⟨_, rfl, hval⟩ := decodeConv_some hdc
  obtain ⟨st, dt', rfl, rfl⟩ := convClass_intInt hcl
  obtain ⟨x, rfl, _⟩ := isValueOf_int hval
  have hv' : v = cvtValue (.int st) (.int dt') (st.val x) := hv.symm
  subst hv'
  obtain ⟨b', sg', e⟩ := cvtValue_int_int (st := st) (dt := dt') (x := x) st.bits st.signed
  obtain ⟨u, rfl⟩ := OperandsTyped.one hty
  have hf' : f = .plain (rEq tR (tOpd 0)) := by simpa [rowCvtIntInt, cvtRow, factEqOperand] using hf
  subst hf'
  have e' : cvtValue (.int st) (.int dt') (st.val x) = .int b' sg' x := e
  rw [e']
  exact holdsEq (p := x) (q := x) ((Term.arith_tR _).trans (envInt_r_int _ _ _ _ _ _))
    ((Term.arith_tOpd _ 0).trans (envInt_a_int _ _ _ _ _ _)) rfl

/-- `cvt.checked` between two integer types publishes, on the edge that
selects `Ok`, r == a; the payload of `Ok` is a's integer. -/
theorem rowCvtChecked_facts_sound : RowFactsSound rowCvtChecked := by
  intro inv o targs tys rt n lay c vs v _ _ hct _ hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dt, a⟩ := d
  obtain ⟨hp, rfl, hval⟩ := decodeConv_some (show decodeConv targs vs = some (s, dt, a) from hd)
  have hv' : v = if cvtDomain s dt a then okValue (cvtValue s dt a) else errValue (tagValue 0) := hv.symm
  subst hv'
  obtain ⟨u, rfl⟩ := OperandsTyped.one hty
  rcases s with st | sf <;> rcases dt with dt | df <;> try (simp [rowCvtChecked, hct, hp] at hf; done)
  obtain ⟨x, rfl, _⟩ := isValueOf_int hval
  have hf' : f = .onOk (.plain (rEq tR (tOpd 0))) := by simpa [rowCvtChecked, hct, hp] using hf
  subst hf'
  intro z hz
  have hl : ∀ w : Owned, (List.lookup "r" (appEnv [u] [st.val x] rt w)).map (·.1) = some w := by
    intro w
    rw [appEnv_one]
    simp [List.lookup]
  have hz2 := (hl _).symm.trans hz
  simp only [Option.some.injEq] at hz2
  obtain ⟨b', sg', e⟩ := cvtValue_int_int (st := st) (dt := dt) (x := x) st.bits st.signed
  have hz' : z = .int b' sg' x := by
    split at hz2
    · simp [okValue] at hz2
      rw [← hz2]
      exact e
    · simp [okValue, errValue, tagValue] at hz2
  subst hz'
  exact holdsEq (okEnv_appEnv1 u rt st.bits st.signed x _ b' sg').1
    (okEnv_appEnv1 u rt st.bits st.signed x _ b' sg').2 rfl

/-- `ResultFactsSound` at the rows of `OpRowsFloat.lean`. Only four of them
publish facts: the integer `reinterpret`, `cvt` of one type twice and between
integer types, and `cvt.checked` between integer types. -/
theorem resultFactsSoundRest : ResultFactsSoundRest := by
  intro row h
  simp only [restRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact noFacts_sound fun _ _ => rfl
    | exact rowReinterpretInt_facts_sound
    | exact rowCvtSame_facts_sound
    | exact rowCvtIntInt_facts_sound
    | exact rowCvtChecked_facts_sound

namespace FactsOther

/-! ## The integer types' ranges and widths -/

theorem lo_le_zero (t : IntTy) : t.lo ≤ 0 := by cases t <;> decide

theorem zero_le_hi (t : IntTy) : 0 ≤ t.hi := by cases t <;> decide

theorem hi_lt_two_pow (t : IntTy) : t.hi < ((2 ^ t.bits : Nat) : Int) := by cases t <;> decide

theorem bits_le (t : IntTy) : t.bits ≤ 64 := by cases t <;> decide

theorem bits_pos (t : IntTy) : 0 < t.bits := by cases t <;> decide

/-- M + 1 is a power of two. -/
theorem hi_add_one (t : IntTy) : ∃ m : Nat, t.hi + 1 = ((2 ^ m : Nat) : Int) :=
  ⟨if t.signed then t.bits - 1 else t.bits, by cases t <;> decide⟩

theorem u32_range : IntTy.u32.lo = 0 ∧ IntTy.u32.hi = 4294967295 := by decide

/-! ## The operands each shape of total row decodes -/

/-- `ResultFactsSound` at a total row of two operands of one integer type,
from its facts at any two values of the type in the step's intervals. -/
theorem int2Total_sound {o : Op} {v : IntTy → Int → Int → Int} {fs : FactCtx → List ResultFact}
    {ident : IntTy → Option Int}
    (h : ∀ (inv : Inventory) (n : NanRule) (lay : Layouts) (c : FactCtx) (t : IntTy) (x y : Int) (rt : Ty),
      c.intTy? = some t → t.mem x = true → t.mem y = true → (iv c 0).mem x = true → (iv c 1).mem y = true →
        ∀ f ∈ fs c, f.Holds inv [] n lay (appEnv [t.ty, t.ty] [t.val x, t.val y] rt (t.val (v t x y)))) :
    RowFactsSound (int2Total o v fs ident) := by
  intro inv o' targs tys rt n lay c vs w _ hct _ hadm hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, hx, hy⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  have hv' : w = t.val (v t x y) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int2 hty
  exact h inv n lay c t x y rt (FactCtx.intTy?_of_tys hct) hx hy (hadm 0 t.bits t.signed x rfl)
    (hadm 1 t.bits t.signed y rfl) f hf

/-- `ResultFactsSound` at a total row of one signed integer operand. -/
theorem signed1Total_sound {o : Op} {v : IntTy → Int → Int} {fs : FactCtx → List ResultFact}
    (h : ∀ (inv : Inventory) (n : NanRule) (lay : Layouts) (c : FactCtx) (t : IntTy) (x : Int) (rt : Ty),
      c.intTy? = some t → t.signed = true → t.mem x = true → (iv c 0).mem x = true →
        ∀ f ∈ fs c, f.Holds inv [] n lay (appEnv [t.ty] [t.val x] rt (t.val (v t x)))) :
    RowFactsSound (signed1Total o v fs) := by
  intro inv o' targs tys rt n lay c vs w _ hct _ hadm hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, hx, hs⟩ := sint1?_some (show sint1? vs = some (t, x) from hd)
  have hv' : w = t.val (v t x) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int1 hty
  exact h inv n lay c t x rt (FactCtx.intTy?_of_tys hct) hs hx (hadm 0 t.bits t.signed x rfl) f hf

/-- `ResultFactsSound` at a total shift row: an integer operand and a `u32`
amount. -/
theorem shiftTotal_sound {o : Op} {v : IntTy → Int → Nat → Int} {fs : FactCtx → List ResultFact}
    (h : ∀ (inv : Inventory) (n : NanRule) (lay : Layouts) (c : FactCtx) (t : IntTy) (x : Int) (k : Nat)
      (rt : Ty), c.intTy? = some t → t.mem x = true → (iv c 0).mem x = true → (iv c 1).mem (k : Int) = true →
        ∀ f ∈ fs c, f.Holds inv [] n lay
          (appEnv [t.ty, Ty.u32] [t.val x, IntTy.u32.val (k : Int)] rt (t.val (v t x k)))) :
    RowFactsSound (shiftTotal o v fs) := by
  intro inv o' targs tys rt n lay c vs w _ hct _ hadm hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, k⟩ := d
  obtain ⟨rfl, hx, _⟩ := intShift?_some (show intShift? vs = some (t, x, k) from hd)
  have hv' : w = t.val (v t x k) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.shift hty
  exact h inv n lay c t x k rt (FactCtx.intTy?_of_tys hct) hx (hadm 0 t.bits t.signed x rfl)
    (hadm 1 IntTy.u32.bits IntTy.u32.signed (k : Int) rfl) f hf

/-- `ResultFactsSound` at a total row of one integer operand. -/
theorem int1Total_sound {o : Op} {res : Ty → Ty} {v : IntTy → Int → Owned} {fs : FactCtx → List ResultFact}
    (h : ∀ (inv : Inventory) (n : NanRule) (lay : Layouts) (c : FactCtx) (t : IntTy) (x : Int) (rt : Ty),
      c.intTy? = some t → t.mem x = true → (iv c 0).mem x = true →
        ∀ f ∈ fs c, f.Holds inv [] n lay (appEnv [t.ty] [t.val x] rt (v t x))) :
    RowFactsSound (int1Total o res v fs) := by
  intro inv o' targs tys rt n lay c vs w _ hct _ hadm hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, hx⟩ := int1?_some (show int1? vs = some (t, x) from hd)
  have hv' : w = v t x := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int1 hty
  exact h inv n lay c t x rt (FactCtx.intTy?_of_tys hct) hx (hadm 0 t.bits t.signed x rfl) f hf

/-- A fact a step publishes at the integer type of its operands. -/
theorem mem_atIntTy {c : FactCtx} {t : IntTy} {k : IntTy → List ResultFact} {f : ResultFact}
    (h : c.intTy? = some t) (hf : f ∈ atIntTy c k) : f ∈ k t := by
  rwa [atIntTy_of h] at hf

/-! ## The values of the terms the integer rows' facts write -/

section Ar

variable {ρ : String → Option Int}

theorem arSub {a b : Term} {p q : Int} (ha : a.arith ρ = some p) (hb : b.arith ρ = some q) :
    (Term.sub a b).arith ρ = some (p - q) := by
  simp [ha, hb]

end Ar

theorem arR {tys : List Ty} {vs : List Owned} {rt : Ty} {t : IntTy} {z : Int} :
    tR.arith (envInt (appEnv tys vs rt (t.val z))) = some z :=
  (Term.arith_tR _).trans (envInt_appEnv_r tys vs rt t z)

theorem arA2 {u w rt : Ty} {s : IntTy} {x : Int} {y r : Owned} :
    (tOpd 0).arith (envInt (appEnv [u, w] [s.val x, y] rt r)) = some x :=
  (Term.arith_tOpd _ 0).trans (envInt_appEnv2_a u w rt s x y r)

theorem arB2 {u w rt : Ty} {s : IntTy} {x : Owned} {y : Int} {r : Owned} :
    (tOpd 1).arith (envInt (appEnv [u, w] [x, s.val y] rt r)) = some y :=
  (Term.arith_tOpd _ 1).trans (envInt_appEnv2_b u w rt s x y r)

theorem arA1 {u rt : Ty} {s : IntTy} {x : Int} {r : Owned} :
    (tOpd 0).arith (envInt (appEnv [u] [s.val x] rt r)) = some x :=
  (Term.arith_tOpd _ 0).trans (envInt_appEnv1_a u rt s x r)

/-! ## Monotonicity on parts and the hulls `CornerHullExact` gives -/

/-- f is nondecreasing over all of P or nonincreasing over all of P. -/
def MonoOn (P : Itv) (f : Int → Int) : Prop :=
  (∀ x y, P.mem x = true → P.mem y = true → x ≤ y → f x ≤ f y) ∨
    (∀ x y, P.mem x = true → P.mem y = true → x ≤ y → f y ≤ f x)

/-- A two-operand expression is monotone on parts where, at any value of the
other operand drawn from its parts, it is monotone over each part of each
operand. -/
theorem monotoneOnParts_two {g : Int → Int → Int} {ps qs : List Itv}
    (h0 : ∀ P ∈ ps, ∀ y, (∃ j ∈ qs, j.mem y = true) → MonoOn P (fun x => g x y))
    (h1 : ∀ Q ∈ qs, ∀ x, (∃ i ∈ ps, i.mem x = true) → MonoOn Q (fun y => g x y)) :
    MonotoneOnParts (fun xs => g (arg xs 0) (arg xs 1)) [ps, qs] := by
  intro k p P base hk hP hin
  obtain ⟨hl, hall⟩ := hin
  rcases base with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · have e0 := hall (b0, ps) (by simp)
    have e1 := hall (b1, qs) (by simp)
    rcases k with _ | _ | k
    · have hp : p = ps := by simpa using hk.symm
      subst hp
      exact h0 P hP b1 e1
    · have hp : p = qs := by simpa using hk.symm
      subst hp
      exact h1 P hP b0 e0
    · simp at hk
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

/-- A one-operand expression is monotone on parts where it is monotone over
each part. -/
theorem monotoneOnParts_one {g : Int → Int} {ps : List Itv} (h : ∀ P ∈ ps, MonoOn P g) :
    MonotoneOnParts (fun xs => g (arg xs 0)) [ps] := by
  intro k p P base hk hP hin
  obtain ⟨hl, _⟩ := hin
  rcases base with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · rcases k with _ | k
    · have hp : p = ps := by simpa using hk.symm
      subst hp
      exact h P hP
    · simp at hk
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

/-- The hull of a two-operand expression monotone on nonempty parts holds its
value at operands drawn from the parts. -/
theorem hull2_mem (hc : CornerHullExact) {g : Int → Int → Int} {ps qs : List Itv} {i : Itv} {x y : Int}
    (hm : MonotoneOnParts (fun xs => g (arg xs 0) (arg xs 1)) [ps, qs])
    (hne : ∀ p ∈ [ps, qs], ∀ j ∈ p, j.lo ≤ j.hi)
    (hx : ∃ P ∈ ps, P.mem x = true) (hy : ∃ Q ∈ qs, Q.mem y = true)
    (hh : hull2 g ps qs = some i) : i.mem (g x y) = true := by
  obtain ⟨P, hP, hxP⟩ := hx
  obtain ⟨Q, hQ, hyQ⟩ := hy
  exact (hc _ _ i hm hne hh).1 [x, y] (inParts2 hP hQ hxP hyQ)

/-- The hull of a one-operand expression monotone on nonempty parts holds its
value at an operand drawn from the parts. -/
theorem hull1_mem (hc : CornerHullExact) {g : Int → Int} {ps : List Itv} {i : Itv} {x : Int}
    (hm : MonotoneOnParts (fun xs => g (arg xs 0)) [ps])
    (hne : ∀ p ∈ [ps], ∀ j ∈ p, j.lo ≤ j.hi)
    (hx : ∃ P ∈ ps, P.mem x = true) (hh : hull1 g ps = some i) : i.mem (g x) = true := by
  obtain ⟨P, hP, hxP⟩ := hx
  exact (hc _ _ i hm hne hh).1 [x] (inParts1 hP hxP)

theorem single_ne {I : Itv} {x : Int} (h : I.mem x = true) : ∀ j ∈ [I], j.lo ≤ j.hi := by
  intro j hj
  rw [List.mem_singleton] at hj
  subst hj
  exact Itv.lo_le_hi h

theorem parts_ne1 {ps : List Itv} (h : ∀ j ∈ ps, j.lo ≤ j.hi) : ∀ p ∈ [ps], ∀ j ∈ p, j.lo ≤ j.hi := by
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact h

theorem parts_ne2 {ps qs : List Itv} (h1 : ∀ j ∈ ps, j.lo ≤ j.hi) (h2 : ∀ j ∈ qs, j.lo ≤ j.hi) :
    ∀ p ∈ [ps, qs], ∀ j ∈ p, j.lo ≤ j.hi := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h1
  · exact h2

/-- A shift amount's interval, as the hulls read it, is nonempty. -/
theorem shiftItv_ne (t : IntTy) {J : Itv} {k : Int} (hk : J.mem k = true) :
    ∀ j ∈ [shiftItv t J], j.lo ≤ j.hi := by
  intro j hj
  rw [List.mem_singleton] at hj
  subst hj
  have h0 := Itv.lo_le_hi hk
  have hb := bits_pos t
  unfold shiftItv
  split
  · exact h0
  · show (0 : Int) ≤ (t.bits : Int) - 1
    omega

/-- The amount b mod K a wrapping shift applies lies in the interval the
hulls read for b. -/
theorem shiftItv_mem_mod (t : IntTy) {J : Itv} {k : Nat} (hk : J.mem (k : Int) = true) :
    (shiftItv t J).mem ((k % t.bits : Nat) : Int) = true := by
  obtain ⟨h1, h2⟩ := Itv.mem_iff.mp hk
  have hb := bits_pos t
  have hlt := Nat.mod_lt k hb
  unfold shiftItv
  split
  · next h =>
    have hk' : k < t.bits := by omega
    rw [Nat.mod_eq_of_lt hk']
    exact hk
  · exact Itv.mem_iff.mpr ⟨by show (0 : Int) ≤ ((k % t.bits : Nat) : Int); omega,
      by show ((k % t.bits : Nat) : Int) ≤ (t.bits : Int) - 1; omega⟩

/-- Each part of a sign split is nonempty. -/
theorem splitSigned_ne {I : Itv} (h : I.lo ≤ I.hi) : ∀ j ∈ splitSigned I, j.lo ≤ j.hi := by
  intro j hj
  unfold splitSigned at hj
  rcases List.mem_append.mp hj with hj | hj
  · by_cases h1 : I.lo ≤ -1
    · rw [ite_eq_left h1, List.mem_singleton] at hj
      subst hj
      show I.lo ≤ min I.hi (-1)
      omega
    · rw [ite_eq_right h1] at hj
      simp at hj
  · by_cases h1 : 0 ≤ I.hi
    · rw [ite_eq_left h1, List.mem_singleton] at hj
      subst hj
      show max I.lo 0 ≤ I.hi
      omega
    · rw [ite_eq_right h1] at hj
      simp at hj

/-- Each part of a sign split is negative or nonnegative. -/
theorem splitSigned_sign {I : Itv} : ∀ j ∈ splitSigned I, j.hi ≤ -1 ∨ 0 ≤ j.lo := by
  intro j hj
  unfold splitSigned at hj
  rcases List.mem_append.mp hj with hj | hj
  · by_cases h1 : I.lo ≤ -1
    · rw [ite_eq_left h1, List.mem_singleton] at hj
      subst hj
      left
      show min I.hi (-1) ≤ -1
      omega
    · rw [ite_eq_right h1] at hj
      simp at hj
  · by_cases h1 : 0 ≤ I.hi
    · rw [ite_eq_left h1, List.mem_singleton] at hj
      subst hj
      right
      show 0 ≤ max I.lo 0
      omega
    · rw [ite_eq_right h1] at hj
      simp at hj

/-- A value of an interval lies in a part of its sign split. -/
theorem splitSigned_mem {I : Itv} {x : Int} (h : I.mem x = true) : ∃ P ∈ splitSigned I, P.mem x = true := by
  obtain ⟨h1, h2⟩ := Itv.mem_iff.mp h
  unfold splitSigned
  by_cases hx : x ≤ -1
  · have hc : I.lo ≤ -1 := by omega
    refine ⟨⟨I.lo, min I.hi (-1)⟩, ?_, Itv.mem_iff.mpr ⟨h1, by show x ≤ min I.hi (-1); omega⟩⟩
    rw [ite_eq_left hc]
    exact List.mem_append.mpr (Or.inl (List.mem_singleton_self _))
  · have hc : 0 ≤ I.hi := by omega
    refine ⟨⟨max I.lo 0, I.hi⟩, ?_, Itv.mem_iff.mpr ⟨by show max I.lo 0 ≤ x; omega, h2⟩⟩
    rw [ite_eq_left hc]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))

/-- A hull lying in T's range holds only values of T. -/
theorem mem_of_within {t : IntTy} {H : Option Itv} {i : Itv} {z : Int} (hw : hullWithin t H = true)
    (hi : H = some i) (hz : i.mem z = true) : t.mem z = true := by
  subst hi
  obtain ⟨hw1, hw2⟩ := Itv.within_iff.mp (show i.within t.lo t.hi = true from hw)
  obtain ⟨h1, h2⟩ := Itv.mem_iff.mp hz
  exact IntTy.mem_iff.mpr ⟨by omega, by omega⟩

/-- Where a hull holding z lies in T's range, wrap_T(z) is z. -/
theorem wrap_of_within {t : IntTy} {H : Option Itv} {z : Int} (hw : hullWithin t H = true)
    (hm : ∀ i, H = some i → i.mem z = true) : wrap t z = z := by
  cases H with
  | none => simp [hullWithin] at hw
  | some i => exact wrap_of_mem (mem_of_within hw rfl (hm i rfl))

section Holds

variable {inv : Inventory} {n : NanRule} {lay : Layouts}

/-- The hull facts of a wrapping row, published only where the hull lies in
T's range, hold of wrap_T(z) for z in the hull. -/
theorem wrapHull_holds {env : FactEnv} {t : IntTy} {c : Bool} {H : Option Itv} {z : Int}
    (hr : envInt env "r" = some (wrap t z)) (hc : c = true → hullWithin t H = true)
    (hm : ∀ i, H = some i → i.mem z = true) : ∀ f ∈ hullWhen t c H, f.Holds inv [] n lay env :=
  hullWhen_holds hr (wrap_mem t z) fun hcc i hi => by
    rw [wrap_of_mem (mem_of_within (hc hcc) hi (hm i hi))]
    exact hm i hi

/-- clamp_T is monotone. -/
theorem clampTo_mono {t : IntTy} {a b : Int} (h : a ≤ b) : clampTo t a ≤ clampTo t b := by
  unfold clampTo
  omega

theorem clampTo_mem (t : IntTy) (z : Int) : t.mem (clampTo t z) = true := by
  have h1 := lo_le_zero t
  have h2 := zero_le_hi t
  exact IntTy.mem_iff.mpr ⟨by unfold clampTo; omega, by unfold clampTo; omega⟩

/-- The clamped hull facts of a saturating row hold of clamp_T(z) for z in
the hull. -/
theorem clampFacts_holds {env : FactEnv} {t : IntTy} {H : Option Itv} {z : Int}
    (hr : envInt env "r" = some (clampTo t z)) (hm : ∀ i, H = some i → i.mem z = true) :
    ∀ f ∈ clampFacts t H, f.Holds inv [] n lay env := by
  cases H with
  | none =>
    intro f hf
    simp [clampFacts] at hf
  | some i =>
    obtain ⟨h1, h2⟩ := Itv.mem_iff.mp (hm i rfl)
    exact itvFacts_holds hr (clampTo_mem t z) (clampTo_mono h1) (clampTo_mono h2)

end Holds

/-! ## Monotone expressions -/

theorem monoOn_add_left (P : Itv) (y : Int) : MonoOn P (fun a => a + y) :=
  Or.inl fun a b _ _ h => by show a + y ≤ b + y; omega

theorem monoOn_add_right (P : Itv) (x : Int) : MonoOn P (fun b => x + b) :=
  Or.inl fun a b _ _ h => by show x + a ≤ x + b; omega

theorem monoOn_sub_left (P : Itv) (y : Int) : MonoOn P (fun a => a - y) :=
  Or.inl fun a b _ _ h => by show a - y ≤ b - y; omega

theorem monoOn_sub_right (P : Itv) (x : Int) : MonoOn P (fun b => x - b) :=
  Or.inr fun a b _ _ h => by show x - b ≤ x - a; omega

theorem monoOn_neg (P : Itv) : MonoOn P (fun a => -a) :=
  Or.inr fun a b _ _ h => by show -b ≤ -a; omega

theorem monoOn_mul_right (P : Itv) (y : Int) : MonoOn P (fun a => a * y) := by
  rcases Int.le_total 0 y with h | h
  · exact Or.inl fun a b _ _ hab => Int.mul_le_mul_of_nonneg_right hab h
  · exact Or.inr fun a b _ _ hab => Int.mul_le_mul_of_nonpos_right hab h

theorem monoOn_mul_left (P : Itv) (x : Int) : MonoOn P (fun b => x * b) := by
  rcases Int.le_total 0 x with h | h
  · exact Or.inl fun a b _ _ hab => Int.mul_le_mul_of_nonneg_left hab h
  · exact Or.inr fun a b _ _ hab => Int.mul_le_mul_of_nonpos_left h hab

/-- abs is monotone on a part of one sign. -/
theorem monoOn_natAbs {P : Itv} (h : P.hi ≤ -1 ∨ 0 ≤ P.lo) : MonoOn P (fun x => (x.natAbs : Int)) := by
  rcases h with h | h
  · refine Or.inr fun a b _ hb hab => ?_
    have := (Itv.mem_iff.mp hb).2
    show ((b.natAbs : Nat) : Int) ≤ ((a.natAbs : Nat) : Int)
    omega
  · refine Or.inl fun a b ha _ hab => ?_
    have := (Itv.mem_iff.mp ha).1
    show ((a.natAbs : Nat) : Int) ≤ ((b.natAbs : Nat) : Int)
    omega

/-! ## Floor division by a power of two -/

/-- `fdivNat` is the floor division `/` gives for a positive divisor. -/
theorem fdivNat_eq (a : Int) {d : Nat} (hd : 0 < d) : fdivNat a d = a / (d : Int) := by
  unfold fdivNat
  split
  · next h =>
    rw [Int.natCast_ediv, Int.toNat_of_nonneg h]
  · next h =>
    have hdm := Nat.div_add_mod ((-a).toNat + d - 1) d
    have hlt := Nat.mod_lt ((-a).toNat + d - 1) hd
    generalize ((-a).toNat + d - 1) / d = q at hdm ⊢
    generalize ((-a).toNat + d - 1) % d = m at hdm hlt
    have hd' : (0 : Int) < (d : Int) := by omega
    have hq := (Int.ediv_emod_unique (a := a) (b := (d : Int)) (r := a + (d : Int) * (q : Int))
      (q := -(q : Int)) hd').mpr ⟨by rw [Int.mul_neg]; omega, by omega, by omega⟩
    rw [hq.1]

theorem two_pow_pos_int (m : Nat) : (0 : Int) < ((2 ^ m : Nat) : Int) := by
  have := Nat.two_pow_pos m
  omega

/-- Floor division of a value of T by a positive divisor is a value of T. -/
theorem fdivNat_mem {t : IntTy} {x : Int} {d : Nat} (hx : t.mem x = true) (hd : 0 < d) :
    t.mem (fdivNat x d) = true := by
  rw [fdivNat_eq x hd]
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp hx
  have hl := lo_le_zero t
  have hh := zero_le_hi t
  have hd' : (0 : Int) < (d : Int) := by omega
  by_cases h0 : 0 ≤ x
  · have e1 := Int.ediv_nonneg h0 (Int.le_of_lt hd')
    have e2 := Int.ediv_le_self (d : Int) h0
    exact IntTy.mem_iff.mpr ⟨by omega, by omega⟩
  · have e1 : x ≤ x / (d : Int) := Int.le_ediv_of_mul_le hd'
      (by
        have := Int.mul_le_mul_of_nonpos_left (show x ≤ 0 by omega) (show (1 : Int) ≤ (d : Int) by omega)
        omega)
    have e2 := Int.ediv_neg_of_neg_of_pos (show x < 0 by omega) hd'
    exact IntTy.mem_iff.mpr ⟨by omega, by omega⟩

/-- For x >= 0, x / d is nonincreasing in d. -/
theorem ediv_antitone_of_nonneg {x d d' : Int} (hx : 0 ≤ x) (hd : 0 < d) (hdd : d ≤ d') : x / d' ≤ x / d := by
  apply Int.le_ediv_of_mul_le hd
  have h1 : 0 ≤ x / d' := Int.ediv_nonneg hx (by omega)
  have h2 : x / d' * d ≤ x / d' * d' := Int.mul_le_mul_of_nonneg_left hdd h1
  have h3 : x / d' * d' ≤ x := Int.ediv_mul_le x (by omega)
  omega

/-- For x < 0, x / d is nondecreasing in d. -/
theorem ediv_monotone_of_neg {x d d' : Int} (hx : x < 0) (hd : 0 < d) (hdd : d ≤ d') : x / d ≤ x / d' := by
  apply Int.le_ediv_of_mul_le (by omega)
  have h1 : x / d < 0 := Int.ediv_neg_of_neg_of_pos hx hd
  have h2 : x / d * d' ≤ x / d * d := Int.mul_le_mul_of_nonpos_left (by omega) hdd
  have h3 : x / d * d ≤ x := Int.ediv_mul_le x (by omega)
  omega

/-- 2^s for an amount s read as a natural number is monotone in s. -/
theorem two_pow_toNat_mono {a b : Int} (h : a ≤ b) : ((2 ^ a.toNat : Nat) : Int) ≤ ((2 ^ b.toNat : Nat) : Int) :=
  Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))

theorem monoOn_shr_left (P : Itv) (s : Int) : MonoOn P (fun x => fdivNat x (2 ^ s.toNat)) :=
  Or.inl fun a b _ _ hab => by
    show fdivNat a (2 ^ s.toNat) ≤ fdivNat b (2 ^ s.toNat)
    rw [fdivNat_eq a (Nat.two_pow_pos _), fdivNat_eq b (Nat.two_pow_pos _)]
    exact Int.ediv_le_ediv (two_pow_pos_int _) hab

theorem monoOn_shr_right (P : Itv) (x : Int) : MonoOn P (fun s => fdivNat x (2 ^ s.toNat)) := by
  by_cases hx : 0 ≤ x
  · refine Or.inr fun a b _ _ hab => ?_
    show fdivNat x (2 ^ b.toNat) ≤ fdivNat x (2 ^ a.toNat)
    rw [fdivNat_eq x (Nat.two_pow_pos b.toNat), fdivNat_eq x (Nat.two_pow_pos a.toNat)]
    exact ediv_antitone_of_nonneg hx (two_pow_pos_int _) (two_pow_toNat_mono hab)
  · refine Or.inl fun a b _ _ hab => ?_
    show fdivNat x (2 ^ a.toNat) ≤ fdivNat x (2 ^ b.toNat)
    rw [fdivNat_eq x (Nat.two_pow_pos a.toNat), fdivNat_eq x (Nat.two_pow_pos b.toNat)]
    exact ediv_monotone_of_neg (by omega) (two_pow_pos_int _) (two_pow_toNat_mono hab)

theorem monoOn_shl_left (P : Itv) (s : Int) : MonoOn P (fun x => x * 2 ^ s.toNat) :=
  Or.inl fun a b _ _ hab => Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.pow_pos (by decide)))

theorem monoOn_shl_right (P : Itv) (x : Int) : MonoOn P (fun s => x * 2 ^ s.toNat) := by
  have key : ∀ a b : Int, a ≤ b → (2 : Int) ^ a.toNat ≤ 2 ^ b.toNat := fun a b hab => by
    have h := two_pow_toNat_mono hab
    first | exact h | simpa using h | exact_mod_cast h
  rcases Int.le_total 0 x with hx | hx
  · exact Or.inl fun a b _ _ hab => Int.mul_le_mul_of_nonneg_left (key a b hab) hx
  · exact Or.inr fun a b _ _ hab => Int.mul_le_mul_of_nonpos_left hx (key a b hab)

/-! ## The high half of a product -/

theorem mulhiValue_eq (t : IntTy) (a b : Int) : mulhiValue t a b = a * b / ((2 ^ t.bits : Nat) : Int) :=
  fdivNat_eq _ (Nat.two_pow_pos _)

theorem monoOn_mulhi_left (t : IntTy) (P : Itv) (y : Int) : MonoOn P (fun a => mulhiValue t a y) := by
  rcases monoOn_mul_right P y with h | h
  · refine Or.inl fun a b ha hb hab => ?_
    show mulhiValue t a y ≤ mulhiValue t b y
    rw [mulhiValue_eq, mulhiValue_eq]
    exact Int.ediv_le_ediv (two_pow_pos_int _) (h a b ha hb hab)
  · refine Or.inr fun a b ha hb hab => ?_
    show mulhiValue t b y ≤ mulhiValue t a y
    rw [mulhiValue_eq, mulhiValue_eq]
    exact Int.ediv_le_ediv (two_pow_pos_int _) (h a b ha hb hab)

theorem monoOn_mulhi_right (t : IntTy) (P : Itv) (x : Int) : MonoOn P (fun b => mulhiValue t x b) := by
  rcases monoOn_mul_left P x with h | h
  · refine Or.inl fun a b ha hb hab => ?_
    show mulhiValue t x a ≤ mulhiValue t x b
    rw [mulhiValue_eq, mulhiValue_eq]
    exact Int.ediv_le_ediv (two_pow_pos_int _) (h a b ha hb hab)
  · refine Or.inr fun a b ha hb hab => ?_
    show mulhiValue t x b ≤ mulhiValue t x a
    rw [mulhiValue_eq, mulhiValue_eq]
    exact Int.ediv_le_ediv (two_pow_pos_int _) (h a b ha hb hab)

/-- For a, b >= 0 with b in T, floor(a * b / 2^K) <= a. -/
theorem mulhi_le_left {t : IntTy} {x y : Int} (hx : 0 ≤ x) (hy : t.mem y = true) :
    mulhiValue t x y ≤ x := by
  rw [mulhiValue_eq]
  have hD := hi_lt_two_pow t
  obtain ⟨_, h2⟩ := IntTy.mem_iff.mp hy
  exact Int.ediv_le_of_le_mul (two_pow_pos_int _) (Int.mul_le_mul_of_nonneg_left (by omega) hx)

/-- For a, b >= 0 with a in T, floor(a * b / 2^K) <= b. -/
theorem mulhi_le_right {t : IntTy} {x y : Int} (hy : 0 ≤ y) (hx : t.mem x = true) :
    mulhiValue t x y ≤ y := by
  rw [mulhiValue_eq]
  have hD := hi_lt_two_pow t
  obtain ⟨_, h2⟩ := IntTy.mem_iff.mp hx
  apply Int.ediv_le_of_le_mul (two_pow_pos_int _)
  rw [Int.mul_comm x y]
  exact Int.mul_le_mul_of_nonneg_left (by omega) hy

/-- floor(a * b / 2^K) is a value of T. -/
theorem mulhi_mem {t : IntTy} {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) :
    t.mem (mulhiValue t x y) = true := by
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hy1, hy2⟩ := IntTy.mem_iff.mp hy
  cases hs : t.signed
  · have hl := lo_of_unsigned hs
    have h0x : 0 ≤ x := by omega
    have h0y : 0 ≤ y := by omega
    have e1 := mulhi_le_left h0x hy
    have e2 : 0 ≤ mulhiValue t x y := by
      rw [mulhiValue_eq]
      exact Int.ediv_nonneg (Int.mul_nonneg h0x h0y) (Int.le_of_lt (two_pow_pos_int _))
    exact IntTy.mem_iff.mpr ⟨by omega, by omega⟩
  · have hl := lo_of_signed hs
    have hh := hi_of_signed hs
    have hD := two_pow_bits t
    have hH1 : (1 : Int) ≤ ((2 ^ (t.bits - 1) : Nat) : Int) := by
      have := Nat.two_pow_pos (t.bits - 1)
      omega
    rw [mulhiValue_eq, hD]
    generalize ((2 ^ (t.bits - 1) : Nat) : Int) = H at hl hh hH1 ⊢
    have hax : (x.natAbs : Int) ≤ H := by omega
    have hay : (y.natAbs : Int) ≤ H := by omega
    have hP : ((x * y).natAbs : Int) ≤ H * H := by
      rw [Int.natAbs_mul, Int.natCast_mul]
      exact Int.mul_le_mul hax hay (by omega) (by omega)
    have hHH : H * 1 ≤ H * H := Int.mul_le_mul_of_nonneg_left hH1 (by omega)
    have e1 : -H * (2 * H) = -(2 * (H * H)) := by rw [Int.neg_mul, Int.mul_left_comm]
    have e2 : H * (2 * H) = 2 * (H * H) := Int.mul_left_comm H 2 H
    have lower : -H ≤ x * y / (2 * H) := Int.le_ediv_of_mul_le (by omega) (by rw [e1]; omega)
    have upper : x * y / (2 * H) < H := Int.ediv_lt_of_lt_mul (by omega) (by rw [e2]; omega)
    exact IntTy.mem_iff.mpr ⟨by omega, by omega⟩

/-! ## Two's complements and bits -/

/-- The K-bit two's complement of a nonnegative value of T is the value. -/
theorem twos_of_nonneg {t : IntTy} {x : Int} (hx : t.mem x = true) (h0 : 0 ≤ x) : (twos t x : Int) = x := by
  have e := emodNat_cast t x
  have hlt := hi_lt_two_pow t
  obtain ⟨_, h2⟩ := IntTy.mem_iff.mp hx
  unfold twos
  rw [e]
  exact Int.emod_eq_of_lt h0 (by omega)

/-- A bitwise value at most M is the value of T those bits give. -/
theorem bitValue_eq {op : Bool → Bool → Bool} {t : IntTy} {x y : Int}
    (h : (bitwiseK op t.bits (twos t x) (twos t y) : Int) ≤ t.hi) :
    bitValue op t x y = (bitwiseK op t.bits (twos t x) (twos t y) : Int) :=
  wrap_of_mem (IntTy.mem_iff.mpr ⟨Int.le_trans (lo_le_zero t) (Int.natCast_nonneg _), h⟩)

theorem bitwiseK_le_left {op : Bool → Bool → Bool} (hop : ∀ b, op false b = false) :
    ∀ (k x y : Nat), bitwiseK op k x y ≤ x
  | 0, x, _ => Nat.zero_le x
  | k + 1, x, y => by
    have ih := bitwiseK_le_left hop k (x / 2) (y / 2)
    have hb : (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) ≤ x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [h]
        simp [hop]
      · rw [h]
        split <;> omega
    show (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) + 2 * bitwiseK op k (x / 2) (y / 2) ≤ x
    omega

theorem bitwiseK_le_right {op : Bool → Bool → Bool} (hop : ∀ a, op a false = false) :
    ∀ (k x y : Nat), bitwiseK op k x y ≤ y
  | 0, _, y => Nat.zero_le y
  | k + 1, x, y => by
    have ih := bitwiseK_le_right hop k (x / 2) (y / 2)
    have hb : (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) ≤ y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · rw [h]
        simp [hop]
      · rw [h]
        split <;> omega
    show (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) + 2 * bitwiseK op k (x / 2) (y / 2) ≤ y
    omega

theorem bitwiseK_ge_left {op : Bool → Bool → Bool} (hop : ∀ b, op true b = true) :
    ∀ (k x y : Nat), x < 2 ^ k → x ≤ bitwiseK op k x y
  | 0, x, _, hx => by
    rw [Nat.pow_zero] at hx
    show x ≤ 0
    omega
  | k + 1, x, y, hx => by
    have ih := bitwiseK_ge_left hop k (x / 2) (y / 2) (by rw [Nat.pow_succ] at hx; omega)
    have hb : x % 2 ≤ (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [h]
        exact Nat.zero_le _
      · rw [h]
        simp [hop]
    show x ≤ (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) + 2 * bitwiseK op k (x / 2) (y / 2)
    omega

theorem bitwiseK_ge_right {op : Bool → Bool → Bool} (hop : ∀ a, op a true = true) :
    ∀ (k x y : Nat), y < 2 ^ k → y ≤ bitwiseK op k x y
  | 0, _, y, hy => by
    rw [Nat.pow_zero] at hy
    show y ≤ 0
    omega
  | k + 1, x, y, hy => by
    have ih := bitwiseK_ge_right hop k (x / 2) (y / 2) (by rw [Nat.pow_succ] at hy; omega)
    have hb : y % 2 ≤ (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) := by
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · rw [h]
        exact Nat.zero_le _
      · rw [h]
        simp [hop]
    show y ≤ (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) + 2 * bitwiseK op k (x / 2) (y / 2)
    omega

theorem bitwiseK_le_add {op : Bool → Bool → Bool} (hop : op false false = false) :
    ∀ (k x y : Nat), bitwiseK op k x y ≤ x + y
  | 0, _, _ => Nat.zero_le _
  | k + 1, x, y => by
    have ih := bitwiseK_le_add hop k (x / 2) (y / 2)
    have hb : (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) ≤ x % 2 + y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one y with h' | h'
      · rw [h, h']
        simp [hop]
      all_goals (split <;> omega)
    show (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) + 2 * bitwiseK op k (x / 2) (y / 2) ≤ x + y
    omega

theorem bitwiseK_lt {op : Bool → Bool → Bool} (hop : op false false = false) :
    ∀ (k n x y : Nat), x < 2 ^ n → y < 2 ^ n → bitwiseK op k x y < 2 ^ n
  | 0, n, _, _, _, _ => Nat.two_pow_pos n
  | k + 1, 0, x, y, hx, hy => by
    have := bitwiseK_le_add hop (k + 1) x y
    rw [Nat.pow_zero] at hx hy ⊢
    omega
  | k + 1, n + 1, x, y, hx, hy => by
    have ih := bitwiseK_lt hop k n (x / 2) (y / 2) (by rw [Nat.pow_succ] at hx; omega)
      (by rw [Nat.pow_succ] at hy; omega)
    have hb : (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) ≤ 1 := by split <;> omega
    show (if op (x % 2 == 1) (y % 2 == 1) = true then 1 else 0) + 2 * bitwiseK op k (x / 2) (y / 2) < 2 ^ (n + 1)
    rw [Nat.pow_succ]
    omega

theorem popcountK_le_bits : ∀ (k n : Nat), popcountK k n ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, n => by
    have ih := popcountK_le_bits k (n / 2)
    show n % 2 + popcountK k (n / 2) ≤ k + 1
    omega

theorem bitlenNat_zero : bitlenNat 0 = 0 := rfl

theorem bitlenNat_of_ne {n : Nat} (h : n ≠ 0) : bitlenNat n = Nat.log2 n + 1 := by
  simp [bitlenNat, h]

theorem bitlenNat_half {n : Nat} (h : n ≠ 0) : bitlenNat n = bitlenNat (n / 2) + 1 := by
  rw [bitlenNat_of_ne h, Nat.log2_def n]
  by_cases h2 : 2 ≤ n
  · rw [ite_eq_left h2, bitlenNat_of_ne (show n / 2 ≠ 0 by omega)]
  · rw [ite_eq_right h2, show n / 2 = 0 by omega, bitlenNat_zero]

theorem bitlenNat_le {n k : Nat} (h : n < 2 ^ k) : bitlenNat n ≤ k := by
  by_cases hn : n = 0
  · subst hn
    rw [bitlenNat_zero]
    exact Nat.zero_le _
  · rw [bitlenNat_of_ne hn]
    have := (Nat.log2_lt hn).mpr h
    omega

theorem lt_two_pow_bitlenNat (n : Nat) : n < 2 ^ bitlenNat n := by
  by_cases hn : n = 0
  · subst hn
    rw [bitlenNat_zero]
    decide
  · rw [bitlenNat_of_ne hn]
    exact Nat.lt_log2_self

theorem bitlenNat_mono {m n : Nat} (h : m ≤ n) : bitlenNat m ≤ bitlenNat n := by
  by_cases hm : m = 0
  · subst hm
    rw [bitlenNat_zero]
    exact Nat.zero_le _
  · have hn : n ≠ 0 := by omega
    rw [bitlenNat_of_ne hm, bitlenNat_of_ne hn]
    have := (Nat.le_log2 hn).mpr (Nat.le_trans (Nat.log2_self_le hm) h)
    omega

theorem popcountK_le_bitlen : ∀ (k n : Nat), popcountK k n ≤ bitlenNat n
  | 0, _ => Nat.zero_le _
  | k + 1, n => by
    have ih := popcountK_le_bitlen k (n / 2)
    show n % 2 + popcountK k (n / 2) ≤ bitlenNat n
    by_cases h : n = 0
    · subst h
      have e : (0 : Nat) / 2 = 0 := rfl
      rw [e, bitlenNat_zero] at ih ⊢
      omega
    · rw [bitlenNat_half h]
      omega

theorem popcountK_pos : ∀ (k n : Nat), 0 < n → n < 2 ^ k → 1 ≤ popcountK k n
  | 0, n, h0, hn => by
    rw [Nat.pow_zero] at hn
    omega
  | k + 1, n, h0, hn => by
    show 1 ≤ n % 2 + popcountK k (n / 2)
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := popcountK_pos k (n / 2) (by omega) (by rw [Nat.pow_succ] at hn; omega)
      omega
    · omega

theorem ctzK_le_bits : ∀ (k n : Nat), ctzK k n ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, n => by
    have ih := ctzK_le_bits k (n / 2)
    show (if (n % 2 == 1) = true then 0 else 1 + ctzK k (n / 2)) ≤ k + 1
    split <;> omega

theorem ctzK_le_log2 : ∀ (k n : Nat), n ≠ 0 → ctzK k n ≤ Nat.log2 n
  | 0, _, _ => Nat.zero_le _
  | k + 1, n, hn => by
    show (if (n % 2 == 1) = true then 0 else 1 + ctzK k (n / 2)) ≤ Nat.log2 n
    split
    · exact Nat.zero_le _
    · next h =>
      have h2 : n % 2 ≠ 1 := by simpa using h
      have ih := ctzK_le_log2 k (n / 2) (by omega)
      rw [Nat.log2_def n, ite_eq_left (show 2 ≤ n by omega)]
      omega

/-- `iand` with a nonnegative first operand is in [0, a]. -/
theorem iand_left {t : IntTy} {x y : Int} (hx : t.mem x = true) (h0 : 0 ≤ x) :
    0 ≤ bitValue (· && ·) t x y ∧ bitValue (· && ·) t x y ≤ x := by
  have htw := twos_of_nonneg hx h0
  have hle := bitwiseK_le_left (op := fun a b => a && b) (fun _ => rfl) t.bits (twos t x) (twos t y)
  obtain ⟨_, hx2⟩ := IntTy.mem_iff.mp hx
  have e := bitValue_eq (op := fun a b => a && b) (t := t) (x := x) (y := y) (by omega)
  rw [e]
  omega

/-- `iand` with a nonnegative second operand is in [0, b]. -/
theorem iand_right {t : IntTy} {x y : Int} (hy : t.mem y = true) (h0 : 0 ≤ y) :
    0 ≤ bitValue (· && ·) t x y ∧ bitValue (· && ·) t x y ≤ y := by
  have htw := twos_of_nonneg hy h0
  have hle := bitwiseK_le_right (op := fun a b => a && b) (fun a => by cases a <;> rfl) t.bits (twos t x)
    (twos t y)
  obtain ⟨_, hy2⟩ := IntTy.mem_iff.mp hy
  have e := bitValue_eq (op := fun a b => a && b) (t := t) (x := x) (y := y) (by omega)
  rw [e]
  omega

/-- `ior` of nonnegative operands below 2^m lies between each operand and
their sum, below 2^m. -/
theorem ior_bounds {t : IntTy} {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) (h0x : 0 ≤ x)
    (h0y : 0 ≤ y) {m : Nat} (hmx : x < ((2 ^ m : Nat) : Int)) (hmy : y < ((2 ^ m : Nat) : Int)) :
    x ≤ bitValue (· || ·) t x y ∧ y ≤ bitValue (· || ·) t x y ∧ bitValue (· || ·) t x y ≤ x + y ∧
      bitValue (· || ·) t x y < ((2 ^ m : Nat) : Int) := by
  have htx := twos_of_nonneg hx h0x
  have hty := twos_of_nonneg hy h0y
  have hD := hi_lt_two_pow t
  obtain ⟨_, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨_, hy2⟩ := IntTy.mem_iff.mp hy
  have hg1 := bitwiseK_ge_left (op := fun a b => a || b) (fun _ => rfl) t.bits (twos t x) (twos t y)
    (by omega)
  have hg2 := bitwiseK_ge_right (op := fun a b => a || b) (fun a => by cases a <;> rfl) t.bits (twos t x)
    (twos t y) (by omega)
  have hl := bitwiseK_le_add (op := fun a b => a || b) rfl t.bits (twos t x) (twos t y)
  have hlt := bitwiseK_lt (op := fun a b => a || b) rfl t.bits m (twos t x) (twos t y) (by omega) (by omega)
  obtain ⟨mh, hmh⟩ := hi_add_one t
  have hlt2 := bitwiseK_lt (op := fun a b => a || b) rfl t.bits mh (twos t x) (twos t y) (by omega)
    (by omega)
  have e := bitValue_eq (op := fun a b => a || b) (t := t) (x := x) (y := y) (by omega)
  rw [e]
  omega

/-- `ixor` of nonnegative operands below 2^m lies in [0, a + b], below 2^m. -/
theorem ixor_bounds {t : IntTy} {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) (h0x : 0 ≤ x)
    (h0y : 0 ≤ y) {m : Nat} (hmx : x < ((2 ^ m : Nat) : Int)) (hmy : y < ((2 ^ m : Nat) : Int)) :
    0 ≤ bitValue (· != ·) t x y ∧ bitValue (· != ·) t x y ≤ x + y ∧
      bitValue (· != ·) t x y < ((2 ^ m : Nat) : Int) := by
  have htx := twos_of_nonneg hx h0x
  have hty := twos_of_nonneg hy h0y
  obtain ⟨_, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨_, hy2⟩ := IntTy.mem_iff.mp hy
  have hl := bitwiseK_le_add (op := fun a b => a != b) (by decide) t.bits (twos t x) (twos t y)
  have hlt := bitwiseK_lt (op := fun a b => a != b) (by decide) t.bits m (twos t x) (twos t y) (by omega)
    (by omega)
  obtain ⟨mh, hmh⟩ := hi_add_one t
  have hlt2 := bitwiseK_lt (op := fun a b => a != b) (by decide) t.bits mh (twos t x) (twos t y) (by omega)
    (by omega)
  have e := bitValue_eq (op := fun a b => a != b) (t := t) (x := x) (y := y) (by omega)
  rw [e]
  omega

/-- Values up to an interval's upper end lie below 2^bitlen of that end. -/
theorem lt_orCap {x y a b : Int} (h0x : 0 ≤ x) (h0y : 0 ≤ y) (hx : x ≤ a) (hy : y ≤ b) :
    x < ((2 ^ bitlenNat (max a b).toNat : Nat) : Int) ∧ y < ((2 ^ bitlenNat (max a b).toNat : Nat) : Int) := by
  have h := lt_two_pow_bitlenNat (max a b).toNat
  constructor <;> omega

theorem orCap_eq (a b : Itv) : orCap a b = ((2 ^ bitlenNat (max a.hi b.hi).toNat : Nat) : Int) - 1 := by
  first | rfl | simp [orCap, bitlen]

end FactsOther

/-! ## The wrapping, saturating, bitwise, rotating, counting and ordering rows -/

/-- `-wrap` publishes, where the hull of a - b lies in T's range, that hull and
-b1 <= r - a <= -b0. -/
theorem rowSubWrap_facts_sound (hc : CornerHullExact) : RowFactsSound rowSubWrap := by
  apply int2Total_sound
  intro inv n lay c t x y rt hti _ _ hx0 hy1 f hf
  have hm : ∀ i, hull2 (· - ·) [iv c 0] [iv c 1] = some i → i.mem (x - y) = true := fun i hh =>
    hull2_mem hc (g := fun a b => a - b)
      (monotoneOnParts_two (fun P _ y _ => monoOn_sub_left P y) (fun Q _ x _ => monoOn_sub_right Q x))
      (parts2_nonempty hx0 hy1) ⟨_, List.mem_singleton_self _, hx0⟩ ⟨_, List.mem_singleton_self _, hy1⟩ hh
  have hr := envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (wrap t (x - y))
  obtain ⟨hy1', hy2⟩ := Itv.mem_iff.mp hy1
  have hf := mem_atIntTy hti hf
  rcases List.mem_append.mp hf with hf | hf
  · exact wrapHull_holds hr (fun h => h) hm f hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ResultFact.holds_whenC.mpr fun hw => holdsLe (p := -(iv c 1).hi) (q := wrap t (x - y) - x)
        (Term.arith_tK _ _) (arSub arR arA2) (by rw [wrap_of_within hw hm]; omega)
    · exact ResultFact.holds_whenC.mpr fun hw => holdsLe (p := wrap t (x - y) - x) (q := -(iv c 1).lo)
        (arSub arR arA2) (Term.arith_tK _ _) (by rw [wrap_of_within hw hm]; omega)

/-- `*wrap` publishes, where the hull of a * b lies in T's range, that hull. -/
theorem rowMulWrap_facts_sound (hc : CornerHullExact) : RowFactsSound rowMulWrap := by
  apply int2Total_sound
  intro inv n lay c t x y rt hti _ _ hx0 hy1 f hf
  have hm : ∀ i, mulHull c = some i → i.mem (x * y) = true := fun i hh =>
    hull2_mem hc (g := fun a b => a * b)
      (monotoneOnParts_two (fun P _ y _ => monoOn_mul_right P y) (fun Q _ x _ => monoOn_mul_left Q x))
      (parts2_nonempty hx0 hy1) ⟨_, List.mem_singleton_self _, hx0⟩ ⟨_, List.mem_singleton_self _, hy1⟩ hh
  exact wrapHull_holds (envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (wrap t (x * y))) (fun h => h)
    hm f (mem_atIntTy hti hf)

/-- `ineg.wrap` publishes, where a0 >= m + 1, the hull of -a; there -a is in
T's range. -/
theorem rowInegWrap_facts_sound (hc : CornerHullExact) : RowFactsSound rowInegWrap := by
  apply signed1Total_sound
  intro inv n lay c t x rt hti hs hx hx0 f hf
  have hm : ∀ i, hull1 (fun x => -x) [iv c 0] = some i → i.mem (-x) = true := fun i hh =>
    hull1_mem hc (g := fun a => -a) (monotoneOnParts_one fun P _ => monoOn_neg P)
      (parts_ne1 (single_ne hx0)) ⟨_, List.mem_singleton_self _, hx0⟩ hh
  have hl := lo_of_signed hs
  have hh := hi_of_signed hs
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hi1, _⟩ := Itv.mem_iff.mp hx0
  exact hullWhen_holds (envInt_appEnv_r [t.ty] [t.val x] rt t (wrap t (-x))) (wrap_mem t _)
    (fun hw i hi => by
      have h1 := of_decide_eq_true hw
      rw [wrap_of_mem (t := t) (z := -x) (IntTy.mem_iff.mpr ⟨by omega, by omega⟩)]
      exact hm i hi) f (mem_atIntTy hti hf)

/-- `iabs.wrap` publishes, where a0 >= m + 1, the hull of abs(a) with a split,
and a <= r; there abs(a) is in T's range. -/
theorem rowIabsWrap_facts_sound (hc : CornerHullExact) : RowFactsSound rowIabsWrap := by
  apply signed1Total_sound
  intro inv n lay c t x rt hti hs hx hx0 f hf
  have hm : ∀ i, absHull c = some i → i.mem (x.natAbs : Int) = true := fun i hh =>
    hull1_mem hc (g := fun a => (a.natAbs : Int))
      (monotoneOnParts_one fun P hP => monoOn_natAbs (splitSigned_sign P hP))
      (parts_ne1 (splitSigned_ne (Itv.lo_le_hi hx0))) (splitSigned_mem hx0) hh
  have hl := lo_of_signed hs
  have hh := hi_of_signed hs
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hi1, _⟩ := Itv.mem_iff.mp hx0
  have hid : t.lo + 1 ≤ (iv c 0).lo → wrap t (x.natAbs : Int) = (x.natAbs : Int) := fun h1 =>
    wrap_of_mem (t := t) (z := (x.natAbs : Int)) (IntTy.mem_iff.mpr ⟨by omega, by omega⟩)
  have hr := envInt_appEnv_r [t.ty] [t.val x] rt t (wrap t (x.natAbs : Int))
  have hf := mem_atIntTy hti hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hullWhen_holds hr (wrap_mem t _)
      (fun hw i hi => by rw [hid (of_decide_eq_true hw)]; exact hm i hi) f hf
  · obtain rfl := List.mem_singleton.mp hf
    exact ResultFact.holds_whenC.mpr fun hw => holdsLe (p := x) (q := wrap t (x.natAbs : Int)) arA1 arR
      (by rw [hid (of_decide_eq_true hw)]; omega)

/-- `ishl.wrap` publishes, where a0 >= 0 and the hull of a * 2^s lies in T's
range, that hull; the amount b mod K lies in s's interval. -/
theorem rowIshlWrap_facts_sound (hc : CornerHullExact) : RowFactsSound rowIshlWrap := by
  apply shiftTotal_sound
  intro inv n lay c t x k rt hti _ hx0 hk1 f hf
  have hs := shiftItv_mem_mod t hk1
  have hm0 : ∀ i, shlHull t c = some i → i.mem (x * 2 ^ (((k % t.bits : Nat) : Int)).toNat) = true :=
    fun i hh => hull2_mem hc (g := fun a s => a * 2 ^ s.toNat)
      (monotoneOnParts_two (fun P _ s _ => monoOn_shl_left P s) (fun Q _ x _ => monoOn_shl_right Q x))
      (parts_ne2 (single_ne hx0) (shiftItv_ne t hk1)) ⟨_, List.mem_singleton_self _, hx0⟩
      ⟨_, List.mem_singleton_self _, hs⟩ hh
  have hpow : x * 2 ^ (((k % t.bits : Nat) : Int)).toNat = x * ((2 ^ (k % t.bits) : Nat) : Int) := by
    first | rfl | (rw [Int.toNat_natCast]; exact congrArg (x * ·) (Int.natCast_pow 2 _).symm) | simp
  have hm : ∀ i, shlHull t c = some i → i.mem (x * ((2 ^ (k % t.bits) : Nat) : Int)) = true := fun i hh => by
    rw [← hpow]
    exact hm0 i hh
  exact wrapHull_holds (envInt_appEnv_r _ _ _ t (wrap t (x * ((2 ^ (k % t.bits) : Nat) : Int))))
    (fun hw => by simp only [Bool.and_eq_true] at hw; exact hw.2) hm f (mem_atIntTy hti hf)

/-- `ishr.wrap` publishes the hull of floor(a / 2^s) and, where a >= 0,
r <= a. -/
theorem rowIshrWrap_facts_sound (hc : CornerHullExact) : RowFactsSound rowIshrWrap := by
  apply shiftTotal_sound
  intro inv n lay c t x k rt hti hx hx0 hk1 f hf
  have hs := shiftItv_mem_mod t hk1
  have hm0 : ∀ i, shrHull t c = some i →
      i.mem (fdivNat x (2 ^ (((k % t.bits : Nat) : Int)).toNat)) = true :=
    fun i hh => hull2_mem hc (g := fun a s => fdivNat a (2 ^ s.toNat))
      (monotoneOnParts_two (fun P _ s _ => monoOn_shr_left P s) (fun Q _ x _ => monoOn_shr_right Q x))
      (parts_ne2 (single_ne hx0) (shiftItv_ne t hk1)) ⟨_, List.mem_singleton_self _, hx0⟩
      ⟨_, List.mem_singleton_self _, hs⟩ hh
  have hm : ∀ i, shrHull t c = some i → i.mem (ishrValue x (k % t.bits)) = true := fun i hh => by
    have := hm0 i hh
    rw [Int.toNat_natCast] at this
    exact this
  have hd : 0 < 2 ^ (k % t.bits) := Nat.two_pow_pos _
  have hr := envInt_appEnv_r [t.ty, Ty.u32] [t.val x, IntTy.u32.val (k : Int)] rt t (ishrValue x (k % t.bits))
  rcases List.mem_append.mp hf with hf | hf
  · exact hullFacts_holds hr (fdivNat_mem hx hd) hm f (mem_atIntTy hti hf)
  · obtain rfl := List.mem_singleton.mp hf
    refine ResultFact.holds_whenG.mpr fun hg => ?_
    have h0 := nonneg_of_holds arA2 hg
    refine holdsLe (p := ishrValue x (k % t.bits)) (q := x) arR arA2 ?_
    show fdivNat x (2 ^ (k % t.bits)) ≤ x
    rw [fdivNat_eq x hd]
    exact Int.ediv_le_self _ h0

/-- `+sat` publishes the hull of a + b clamped to T's range and, for
nonnegative operands, a <= r and b <= r. -/
theorem rowAddSat_facts_sound (hc : CornerHullExact) : RowFactsSound rowAddSat := by
  apply int2Total_sound
  intro inv n lay c t x y rt hti hx hy hx0 hy1 f hf
  have hm : ∀ i, hull2 (· + ·) [iv c 0] [iv c 1] = some i → i.mem (x + y) = true := fun i hh =>
    hull2_mem hc (g := fun a b => a + b)
      (monotoneOnParts_two (fun P _ y _ => monoOn_add_left P y) (fun Q _ x _ => monoOn_add_right Q x))
      (parts2_nonempty hx0 hy1) ⟨_, List.mem_singleton_self _, hx0⟩ ⟨_, List.mem_singleton_self _, hy1⟩ hh
  have hr := envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (clampTo t (x + y))
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hy1', hy2⟩ := IntTy.mem_iff.mp hy
  rcases List.mem_append.mp hf with hf | hf
  · exact clampFacts_holds hr hm f (mem_atIntTy hti hf)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ResultFact.holds_whenG.mpr fun hg => ?_
      obtain ⟨g1, g2⟩ := relHolds_and.mp hg
      have h1 := nonneg_of_holds arA2 g1
      have h2 := nonneg_of_holds arB2 g2
      exact holdsLe (p := x) (q := clampTo t (x + y)) arA2 arR (by unfold clampTo; omega)
    · refine ResultFact.holds_whenG.mpr fun hg => ?_
      obtain ⟨g1, g2⟩ := relHolds_and.mp hg
      have h1 := nonneg_of_holds arA2 g1
      have h2 := nonneg_of_holds arB2 g2
      exact holdsLe (p := y) (q := clampTo t (x + y)) arB2 arR (by unfold clampTo; omega)

/-- `-sat` publishes the hull of a - b clamped to T's range and, for
nonnegative operands, r <= a. -/
theorem rowSubSat_facts_sound (hc : CornerHullExact) : RowFactsSound rowSubSat := by
  apply int2Total_sound
  intro inv n lay c t x y rt hti hx hy hx0 hy1 f hf
  have hm : ∀ i, hull2 (· - ·) [iv c 0] [iv c 1] = some i → i.mem (x - y) = true := fun i hh =>
    hull2_mem hc (g := fun a b => a - b)
      (monotoneOnParts_two (fun P _ y _ => monoOn_sub_left P y) (fun Q _ x _ => monoOn_sub_right Q x))
      (parts2_nonempty hx0 hy1) ⟨_, List.mem_singleton_self _, hx0⟩ ⟨_, List.mem_singleton_self _, hy1⟩ hh
  have hr := envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (clampTo t (x - y))
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  rcases List.mem_append.mp hf with hf | hf
  · exact clampFacts_holds hr hm f (mem_atIntTy hti hf)
  · obtain rfl := List.mem_singleton.mp hf
    refine ResultFact.holds_whenG.mpr fun hg => ?_
    obtain ⟨g1, g2⟩ := relHolds_and.mp hg
    have h1 := nonneg_of_holds arA2 g1
    have h2 := nonneg_of_holds arB2 g2
    exact holdsLe (p := clampTo t (x - y)) (q := x) arR arA2 (by unfold clampTo; omega)

/-- `*sat` publishes the hull of a * b clamped to T's range, a <= r where
a >= 0 and b >= 1, and b <= r where b >= 0 and a >= 1. -/
theorem rowMulSat_facts_sound (hc : CornerHullExact) : RowFactsSound rowMulSat := by
  apply int2Total_sound
  intro inv n lay c t x y rt hti hx hy hx0 hy1 f hf
  have hm : ∀ i, mulHull c = some i → i.mem (x * y) = true := fun i hh =>
    hull2_mem hc (g := fun a b => a * b)
      (monotoneOnParts_two (fun P _ y _ => monoOn_mul_right P y) (fun Q _ x _ => monoOn_mul_left Q x))
      (parts2_nonempty hx0 hy1) ⟨_, List.mem_singleton_self _, hx0⟩ ⟨_, List.mem_singleton_self _, hy1⟩ hh
  have hr := envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (clampTo t (x * y))
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hy1', hy2⟩ := IntTy.mem_iff.mp hy
  rcases List.mem_append.mp hf with hf | hf
  · exact clampFacts_holds hr hm f (mem_atIntTy hti hf)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ResultFact.holds_whenG.mpr fun hg => ?_
      obtain ⟨g1, g2⟩ := relHolds_and.mp hg
      have h1 := nonneg_of_holds arA2 g1
      have h2 := le_of_holds (Term.arith_tK _ 1) arB2 g2
      have e : x * 1 ≤ x * y := Int.mul_le_mul_of_nonneg_left h2 h1
      exact holdsLe (p := x) (q := clampTo t (x * y)) arA2 arR (by unfold clampTo; omega)
    · refine ResultFact.holds_whenG.mpr fun hg => ?_
      obtain ⟨g1, g2⟩ := relHolds_and.mp hg
      have h1 := nonneg_of_holds arB2 g1
      have h2 := le_of_holds (Term.arith_tK _ 1) arA2 g2
      have e : 1 * y ≤ x * y := Int.mul_le_mul_of_nonneg_right h2 h1
      exact holdsLe (p := y) (q := clampTo t (x * y)) arB2 arR (by unfold clampTo; omega)

/-- `imin` publishes [min(a0, b0), min(a1, b1)], r <= a and r <= b. -/
theorem rowImin_facts_sound : RowFactsSound rowImin := by
  apply int2Total_sound
  intro inv n lay c t x y rt hti hx hy hx0 hy1 f hf
  have hr := envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (min x y)
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hy1', hy2⟩ := IntTy.mem_iff.mp hy
  obtain ⟨hi1, hi2⟩ := Itv.mem_iff.mp hx0
  obtain ⟨hj1, hj2⟩ := Itv.mem_iff.mp hy1
  rcases List.mem_append.mp hf with hf | hf
  · exact itvFacts_holds hr (IntTy.mem_iff.mpr ⟨by omega, by omega⟩) (by omega) (by omega) f
      (mem_atIntTy hti hf)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact holdsLe (p := min x y) (q := x) arR arA2 (by omega)
    · exact holdsLe (p := min x y) (q := y) arR arB2 (by omega)

/-- `imax` publishes [max(a0, b0), max(a1, b1)], a <= r and b <= r. -/
theorem rowImax_facts_sound : RowFactsSound rowImax := by
  apply int2Total_sound
  intro inv n lay c t x y rt hti hx hy hx0 hy1 f hf
  have hr := envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (max x y)
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hy1', hy2⟩ := IntTy.mem_iff.mp hy
  obtain ⟨hi1, hi2⟩ := Itv.mem_iff.mp hx0
  obtain ⟨hj1, hj2⟩ := Itv.mem_iff.mp hy1
  rcases List.mem_append.mp hf with hf | hf
  · exact itvFacts_holds hr (IntTy.mem_iff.mpr ⟨by omega, by omega⟩) (by omega) (by omega) f
      (mem_atIntTy hti hf)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact holdsLe (p := x) (q := max x y) arA2 arR (by omega)
    · exact holdsLe (p := y) (q := max x y) arB2 arR (by omega)

/-- `imulhi` publishes the hull of floor(a * b / 2^K) and, for nonnegative
operands, r <= a and r <= b. -/
theorem rowImulhi_facts_sound (hc : CornerHullExact) : RowFactsSound rowImulhi := by
  apply int2Total_sound
  intro inv n lay c t x y rt hti hx hy hx0 hy1 f hf
  have hm : ∀ i, hull2 (mulhiValue t) [iv c 0] [iv c 1] = some i → i.mem (mulhiValue t x y) = true :=
    fun i hh => hull2_mem hc (g := mulhiValue t)
      (monotoneOnParts_two (fun P _ y _ => monoOn_mulhi_left t P y) (fun Q _ x _ => monoOn_mulhi_right t Q x))
      (parts2_nonempty hx0 hy1) ⟨_, List.mem_singleton_self _, hx0⟩ ⟨_, List.mem_singleton_self _, hy1⟩ hh
  have hr := envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (mulhiValue t x y)
  rcases List.mem_append.mp hf with hf | hf
  · exact hullFacts_holds hr (mulhi_mem hx hy) hm f (mem_atIntTy hti hf)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ResultFact.holds_whenG.mpr fun hg => ?_
      have h1 := nonneg_of_holds arA2 (relHolds_and.mp hg).1
      exact holdsLe (p := mulhiValue t x y) (q := x) arR arA2 (mulhi_le_left h1 hy)
    · refine ResultFact.holds_whenG.mpr fun hg => ?_
      have h2 := nonneg_of_holds arB2 (relHolds_and.mp hg).2
      exact holdsLe (p := mulhiValue t x y) (q := y) arR arB2 (mulhi_le_right h2 hx)

/-- `iand` publishes, for nonnegative operands, r >= 0 and r at most each
nonnegative operand and its interval's upper end. -/
theorem rowIand_facts_sound : RowFactsSound rowIand := by
  apply int2Total_sound
  intro inv n lay c t x y rt _ hx hy hx0 hy1 f hf
  obtain ⟨hi1, hi2⟩ := Itv.mem_iff.mp hx0
  obtain ⟨hj1, hj2⟩ := Itv.mem_iff.mp hy1
  have hL : 0 ≤ x → 0 ≤ bitValue (· && ·) t x y ∧ bitValue (· && ·) t x y ≤ x := fun h0 => iand_left hx h0
  have hR : 0 ≤ y → 0 ≤ bitValue (· && ·) t x y ∧ bitValue (· && ·) t x y ≤ y := fun h0 => iand_right hy h0
  rcases List.mem_append.mp hf with hf | hf
  · rcases List.mem_append.mp hf with hf | hf
    · rcases List.mem_append.mp hf with hf | hf
      · obtain rfl := List.mem_singleton.mp hf
        refine ResultFact.holds_whenC.mpr fun hw => ?_
        have hw' : 0 ≤ (iv c 0).lo ∨ 0 ≤ (iv c 1).lo := by simpa using hw
        refine holdsLe (p := 0) (q := bitValue (· && ·) t x y) (Term.arith_tK _ _) arR ?_
        rcases hw' with h | h
        · exact (hL (by omega)).1
        · exact (hR (by omega)).1
      · split at hf
        · next h =>
          obtain rfl := List.mem_singleton.mp hf
          exact ResultFact.holds_whenC.mpr fun _ =>
            holdsLe (p := bitValue (· && ·) t x y) (q := (iv c 0).hi) arR (Term.arith_tK _ _)
              (by have := (hL (by omega)).2; omega)
        · simp at hf
    · split at hf
      · next h =>
        obtain rfl := List.mem_singleton.mp hf
        exact ResultFact.holds_whenC.mpr fun _ =>
          holdsLe (p := bitValue (· && ·) t x y) (q := (iv c 1).hi) arR (Term.arith_tK _ _)
            (by have := (hR (by omega)).2; omega)
      · simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ResultFact.holds_whenG.mpr fun hg => ?_
      have h0 := nonneg_of_holds arA2 hg
      exact ResultFact.holds_plain.mpr (relHolds_and.mpr
        ⟨(relHolds_le (Term.arith_tK _ 0) arR).mpr (hL h0).1, (relHolds_le arR arA2).mpr (hL h0).2⟩)
    · refine ResultFact.holds_whenG.mpr fun hg => ?_
      have h0 := nonneg_of_holds arB2 hg
      exact ResultFact.holds_plain.mpr (relHolds_and.mpr
        ⟨(relHolds_le (Term.arith_tK _ 0) arR).mpr (hR h0).1, (relHolds_le arR arB2).mpr (hR h0).2⟩)

/-- `ior` publishes, for nonnegative operands, [max(a0, b0),
min(a1 + b1, 2^bitlen(max(a1, b1)) - 1)], a <= r and b <= r. -/
theorem rowIor_facts_sound : RowFactsSound rowIor := by
  apply int2Total_sound
  intro inv n lay c t x y rt hti hx hy hx0 hy1 f hf
  obtain ⟨hi1, hi2⟩ := Itv.mem_iff.mp hx0
  obtain ⟨hj1, hj2⟩ := Itv.mem_iff.mp hy1
  have hr := envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (bitValue (· || ·) t x y)
  have hB : 0 ≤ x → 0 ≤ y → x ≤ bitValue (· || ·) t x y ∧ y ≤ bitValue (· || ·) t x y ∧
      bitValue (· || ·) t x y ≤ x + y ∧
      bitValue (· || ·) t x y < ((2 ^ bitlenNat (max (iv c 0).hi (iv c 1).hi).toNat : Nat) : Int) :=
    fun h0x h0y => ior_bounds hx hy h0x h0y (lt_orCap h0x h0y hi2 hj2).1 (lt_orCap h0x h0y hi2 hj2).2
  rcases List.mem_append.mp hf with hf | hf
  · refine mapWhenC_holds (fun hw => ?_) f (mem_atIntTy hti hf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨b1, b2, b3, b4⟩ := hB (by omega) (by omega)
    have hcap := orCap_eq (iv c 0) (iv c 1)
    exact itvFacts_holds hr (wrap_mem t _) (by omega) (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ResultFact.holds_whenG.mpr fun hg => ?_
      obtain ⟨g1, g2⟩ := relHolds_and.mp hg
      have h1 := nonneg_of_holds arA2 g1
      have h2 := nonneg_of_holds arB2 g2
      exact holdsLe (p := x) (q := bitValue (· || ·) t x y) arA2 arR (hB h1 h2).1
    · refine ResultFact.holds_whenG.mpr fun hg => ?_
      obtain ⟨g1, g2⟩ := relHolds_and.mp hg
      have h1 := nonneg_of_holds arA2 g1
      have h2 := nonneg_of_holds arB2 g2
      exact holdsLe (p := y) (q := bitValue (· || ·) t x y) arB2 arR (hB h1 h2).2.1

/-- `ixor` publishes, for nonnegative operands, [0, min(a1 + b1,
2^bitlen(max(a1, b1)) - 1)]. -/
theorem rowIxor_facts_sound : RowFactsSound rowIxor := by
  apply int2Total_sound
  intro inv n lay c t x y rt hti hx hy hx0 hy1 f hf
  obtain ⟨hi1, hi2⟩ := Itv.mem_iff.mp hx0
  obtain ⟨hj1, hj2⟩ := Itv.mem_iff.mp hy1
  have hr := envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (bitValue (· != ·) t x y)
  refine mapWhenC_holds (fun hw => ?_) f (mem_atIntTy hti hf)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hw1, hw2⟩ := hw
  have h0x : 0 ≤ x := by omega
  have h0y : 0 ≤ y := by omega
  obtain ⟨b1, b2, b3⟩ := ixor_bounds hx hy h0x h0y (lt_orCap h0x h0y hi2 hj2).1 (lt_orCap h0x h0y hi2 hj2).2
  have hcap := orCap_eq (iv c 0) (iv c 1)
  exact itvFacts_holds hr (wrap_mem t _) (by omega) (by omega)

/-- `inot` publishes r == (M + m) - a, its value. -/
theorem rowInot_facts_sound : RowFactsSound rowInot := by
  apply int1Total_sound
  intro inv n lay c t x rt hti _ _ f hf
  obtain rfl := List.mem_singleton.mp (mem_atIntTy hti hf)
  exact holdsEq (p := t.hi + t.lo - x) (q := t.hi + t.lo - x) arR (arSub (Term.arith_tK _ _) arA1) rfl

/-- `ipopcount` publishes, for a >= 0, [1 if a0 >= 1 else 0, bitlen(a1)], and
otherwise [0, K]. -/
theorem rowIpopcount_facts_sound : RowFactsSound rowIpopcount := by
  apply int1Total_sound
  intro inv n lay c t x rt hti hx hx0 f hf
  have hr := envInt_appEnv_r [t.ty] [t.val x] rt IntTy.u32 (popcountK t.bits (twos t x) : Int)
  have hK := bits_le t
  have hu := u32_range
  have hpk := popcountK_le_bits t.bits (twos t x)
  have hT : IntTy.u32.mem (popcountK t.bits (twos t x) : Int) = true :=
    IntTy.mem_iff.mpr ⟨by omega, by omega⟩
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hi1, hi2⟩ := Itv.mem_iff.mp hx0
  have hD := hi_lt_two_pow t
  rcases List.mem_append.mp hf with hf | hf
  · refine mapWhenC_holds (fun hw => ?_) f hf
    have h0 : 0 ≤ (iv c 0).lo := of_decide_eq_true hw
    have htw : (twos t x : Int) = x := twos_of_nonneg hx (by omega)
    have hlt : twos t x < 2 ^ t.bits := by omega
    have hb1 := popcountK_le_bitlen t.bits (twos t x)
    have hb2 := bitlenNat_mono (show twos t x ≤ (iv c 0).hi.toNat by omega)
    refine itvFacts_holds hr hT ?_ ?_
    · split
      · have := popcountK_pos t.bits (twos t x) (by omega) hlt
        omega
      · omega
    · show ((popcountK t.bits (twos t x) : Nat) : Int) ≤ ((bitlenNat (iv c 0).hi.toNat : Nat) : Int)
      omega
  · exact mapWhenC_holds (fun _ => itvFacts_holds hr hT (by omega) (by omega)) f (mem_atIntTy hti hf)

/-- `iclz` publishes, for a >= 0, [K - bitlen(a1), K - bitlen(a0)], and
otherwise [0, K]. -/
theorem rowIclz_facts_sound : RowFactsSound rowIclz := by
  apply int1Total_sound
  intro inv n lay c t x rt hti hx hx0 f hf
  have hr := envInt_appEnv_r [t.ty] [t.val x] rt IntTy.u32 (clzK t.bits (twos t x) : Int)
  have hK := bits_le t
  have hu := u32_range
  have hck : clzK t.bits (twos t x) ≤ t.bits := by
    unfold clzK
    omega
  have hT : IntTy.u32.mem (clzK t.bits (twos t x) : Int) = true := IntTy.mem_iff.mpr ⟨by omega, by omega⟩
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hi1, hi2⟩ := Itv.mem_iff.mp hx0
  have hD := hi_lt_two_pow t
  have hf := mem_atIntTy hti hf
  rcases List.mem_append.mp hf with hf | hf
  · refine mapWhenC_holds (fun hw => ?_) f hf
    have h0 : 0 ≤ (iv c 0).lo := of_decide_eq_true hw
    have htw : (twos t x : Int) = x := twos_of_nonneg hx (by omega)
    have hlt : twos t x < 2 ^ t.bits := by omega
    have hbl := bitlenNat_le hlt
    have hb1 := bitlenNat_mono (show (iv c 0).lo.toNat ≤ twos t x by omega)
    have hb2 := bitlenNat_mono (show twos t x ≤ (iv c 0).hi.toNat by omega)
    have hclz : clzK t.bits (twos t x) = t.bits - bitlenNat (twos t x) := by
      unfold clzK
      rw [Nat.mod_eq_of_lt hlt]
    refine itvFacts_holds hr hT ?_ ?_
    · show (t.bits : Int) - ((bitlenNat (iv c 0).hi.toNat : Nat) : Int) ≤ ((clzK t.bits (twos t x) : Nat) : Int)
      omega
    · show ((clzK t.bits (twos t x) : Nat) : Int) ≤ (t.bits : Int) - ((bitlenNat (iv c 0).lo.toNat : Nat) : Int)
      omega
  · exact mapWhenC_holds (fun _ => itvFacts_holds hr hT (by omega) (by omega)) f hf

/-- `ictz` publishes, for a >= 1, [0, bitlen(a1) - 1], and otherwise [0, K]. -/
theorem rowIctz_facts_sound : RowFactsSound rowIctz := by
  apply int1Total_sound
  intro inv n lay c t x rt hti hx hx0 f hf
  have hr := envInt_appEnv_r [t.ty] [t.val x] rt IntTy.u32 (ctzK t.bits (twos t x) : Int)
  have hK := bits_le t
  have hu := u32_range
  have hck := ctzK_le_bits t.bits (twos t x)
  have hT : IntTy.u32.mem (ctzK t.bits (twos t x) : Int) = true := IntTy.mem_iff.mpr ⟨by omega, by omega⟩
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hi1, hi2⟩ := Itv.mem_iff.mp hx0
  rcases List.mem_append.mp hf with hf | hf
  · refine mapWhenC_holds (fun hw => ?_) f hf
    have h1 : 1 ≤ (iv c 0).lo := of_decide_eq_true hw
    have htw : (twos t x : Int) = x := twos_of_nonneg hx (by omega)
    have hne : twos t x ≠ 0 := by omega
    have hct := ctzK_le_log2 t.bits (twos t x) hne
    have hbn := bitlenNat_of_ne hne
    have hb2 := bitlenNat_mono (show twos t x ≤ (iv c 0).hi.toNat by omega)
    refine itvFacts_holds hr hT (by omega) ?_
    show ((ctzK t.bits (twos t x) : Nat) : Int) ≤ ((bitlenNat (iv c 0).hi.toNat : Nat) : Int) - 1
    omega
  · exact mapWhenC_holds (fun _ => itvFacts_holds hr hT (by omega) (by omega)) f (mem_atIntTy hti hf)

/-- `ResultFactsSound` at the other integer rows, given `CornerHullExact`,
which places each value in the corner hull its row publishes. -/
theorem resultFactsSoundIntOther_of_cornerHullExact (hc : CornerHullExact) : ResultFactsSoundIntOther := by
  intro row h
  simp only [intOtherRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAddWrap_facts_sound hc
  · exact rowSubWrap_facts_sound hc
  · exact rowMulWrap_facts_sound hc
  · exact rowInegWrap_facts_sound hc
  · exact rowIabsWrap_facts_sound hc
  · exact rowIshlWrap_facts_sound hc
  · exact rowIshrWrap_facts_sound hc
  · exact rowAddSat_facts_sound hc
  · exact rowSubSat_facts_sound hc
  · exact rowMulSat_facts_sound hc
  · exact rowImin_facts_sound
  · exact rowImax_facts_sound
  · exact rowImulhi_facts_sound hc
  · exact rowIand_facts_sound
  · exact rowIor_facts_sound
  · exact rowIxor_facts_sound
  · exact rowInot_facts_sound
  · exact noFacts_sound fun _ _ => rfl
  · exact rowIpopcount_facts_sound
  · exact rowIclz_facts_sound
  · exact rowIctz_facts_sound
  · exact noFacts_sound fun _ _ => rfl
  · exact noFacts_sound fun _ _ => rfl

end Kernel
