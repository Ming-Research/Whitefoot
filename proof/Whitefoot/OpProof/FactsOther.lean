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
        exact ⟨hp, rfl, hv⟩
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
      exact ⟨hc, by simpa using hk⟩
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
              exact ⟨hp, rfl, hm, hr⟩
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
      have e := hval2 hds h1
      exact holdsEq hR (by simp [hA]) (by rw [e])
    · simp [hds] at hf'
      subst hf'
      apply ResultFact.holds_whenG.mpr
      intro hg
      have h1 := le_of_holds (Term.arith_tK _ _) hA hg
      have e := hval3 hds h1
      exact holdsEq hR (by simp [hA]) (by rw [e])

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

end Kernel
