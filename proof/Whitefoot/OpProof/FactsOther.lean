module

public import Whitefoot.OpProof.Groups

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
read at an application's values, the rows' expressions monotone over a part,
and the bit counts the rows' facts rest on.
-/

@[expose] public section


namespace Kernel

namespace FactsOther

/-! ## Rows that publish no fact -/

/-- A row that publishes no fact meets `ResultFactsSound`. -/
theorem noFacts_sound {row : ScalarRow} (h : ∀ o c, row.facts o c = []) : RowFactsSound row := by
  intro inv o targs tys rt lay c vs v _ _ _ _ _ _ f hf
  rw [h] at hf
  simp at hf

/-! ## The values a fact reads -/

section Env

variable {inv : Inventory} {lay : Layouts}

/-- A plain `x <= y` holds where its sides have values in that order. -/
theorem holdsLe {env : FactEnv} {a b : Term} {p q : Int} (ha : a.arith (envInt env) = some p)
    (hb : b.arith (envInt env) = some q) (h : p ≤ q) :
    (ResultFact.plain (rLe a b)).Holds inv [] lay env :=
  ResultFact.holds_plain.mpr ((relHolds_le ha hb).mpr h)

/-- A plain `x == y` holds where its sides have one value. -/
theorem holdsEq {env : FactEnv} {a b : Term} {p q : Int} (ha : a.arith (envInt env) = some p)
    (hb : b.arith (envInt env) = some q) (h : p = q) :
    (ResultFact.plain (rEq a b)).Holds inv [] lay env :=
  ResultFact.holds_plain.mpr ((relHolds_eq ha hb).mpr h)

/-- A relation `x <= y` that holds orders the values of its sides. -/
theorem le_of_holds {env : FactEnv} {a b : Term} {p q : Int} (ha : a.arith (envInt env) = some p)
    (hb : b.arith (envInt env) = some q) (h : relHolds inv [] lay env (rLe a b)) : p ≤ q :=
  (relHolds_le ha hb).mp h

/-- `x >= 0` that holds makes the value of x nonnegative. -/
theorem nonneg_of_holds {env : FactEnv} {a : Term} {p : Int} (ha : a.arith (envInt env) = some p)
    (h : relHolds inv [] lay env (rNonneg a)) : 0 ≤ p :=
  (relHolds_le (Term.arith_tK _ 0) ha).mp h

/-- Facts published under a condition hold where they hold once it held. -/
theorem mapWhenC_holds {env : FactEnv} {c : Bool} {fs : List ResultFact}
    (h : c = true → ∀ f ∈ fs, f.Holds inv [] lay env) :
    ∀ f ∈ fs.map (ResultFact.whenC c ·), f.Holds inv [] lay env := by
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
  simp [okEnv, envInt]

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

/-! ## wrap_T at a congruent value -/

/-- wrap_T(z) is the value of T congruent to z. -/
theorem wrap_eq_of_congr {t : IntTy} {z w : Int}
    (hw : w % ((2 ^ t.bits : Nat) : Int) = z % ((2 ^ t.bits : Nat) : Int)) (hm : t.mem w = true) :
    wrap t z = w :=
  (wrap_congr hw).symm.trans (wrap_of_mem hm)

end FactsOther

open FactsOther

/-! ## The rows of `OpRowsFloat.lean` -/

/-- `reinterpret` between the two integer types of one width publishes, by
the operand's interval and value, a's interval or that interval moved by
2^K, and r == a, r == a - 2^K or r == a + 2^K; each holds of wrap_Dst(a). -/
theorem rowReinterpretInt_facts_sound : RowFactsSound rowReinterpretInt := by
  intro inv o targs tys rt lay c vs v _ _ hct hadm hty hev f hf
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
    have e1 := IntTy.lo_of_signed hss
    rw [hbits] at e1
    apply wrap_eq_of_congr
    · rw [show z + ((2 ^ dt.bits : Nat) : Int) = z + 1 * ((2 ^ dt.bits : Nat) : Int) by omega]
      exact Int.add_mul_emod_self_right z 1 _
    · rw [IntTy.mem_iff, IntTy.lo_of_unsigned hds, IntTy.hi_of_unsigned hds]
      omega
  have hval3 : dt.signed = true → ((2 ^ (dt.bits - 1) : Nat) : Int) ≤ z →
      wrap dt z = z - ((2 ^ dt.bits : Nat) : Int) := by
    intro hds hz
    have hss : s.signed = false := by
      cases hs : s.signed
      · rfl
      · exact absurd (hs.trans hds.symm) hsg
    have e1 := IntTy.hi_of_unsigned hss
    rw [hbits] at e1
    apply wrap_eq_of_congr
    · rw [show z - ((2 ^ dt.bits : Nat) : Int) = z + (-1) * ((2 ^ dt.bits : Nat) : Int) by omega]
      exact Int.add_mul_emod_self_right z (-1) _
    · rw [IntTy.mem_iff, IntTy.lo_of_signed hds, IntTy.hi_of_signed hds]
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
  intro inv o targs tys rt lay c vs v _ _ hct _ hty hev f hf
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
  intro inv o targs tys rt lay c vs v _ _ _ _ hty hev f hf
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
  intro inv o targs tys rt lay c vs v _ _ hct _ hty hev f hf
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

/-! ## An integer type's M -/

/-- M + 1 is a power of two. -/
theorem hi_add_one (t : IntTy) : ∃ m : Nat, t.hi + 1 = ((2 ^ m : Nat) : Int) :=
  ⟨if t.signed then t.bits - 1 else t.bits, by cases t <;> decide⟩

theorem u32_range : IntTy.u32.lo = 0 ∧ IntTy.u32.hi = 4294967295 := by decide

/-! ## The operands each shape of total row decodes -/

/-- `ResultFactsSound` at a total row of two operands of one integer type,
from its facts at any two values of the type in the step's intervals. -/
theorem int2Total_sound {o : Op} {v : IntTy → Int → Int → Int} {fs : FactCtx → List ResultFact}
    {ident : IntTy → Option Int}
    (h : ∀ (inv : Inventory) (lay : Layouts) (c : FactCtx) (t : IntTy) (x y : Int) (rt : Ty),
      c.intTy? = some t → t.mem x = true → t.mem y = true → (iv c 0).mem x = true → (iv c 1).mem y = true →
        ∀ f ∈ fs c, f.Holds inv [] lay (appEnv [t.ty, t.ty] [t.val x, t.val y] rt (t.val (v t x y)))) :
    RowFactsSound (int2Total o v fs ident) := by
  intro inv o' targs tys rt lay c vs w _ hct _ hadm hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, hx, hy⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  have hv' : w = t.val (v t x y) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int2 hty
  exact h inv lay c t x y rt (FactCtx.intTy?_of_tys hct) hx hy (hadm 0 t.bits t.signed x rfl)
    (hadm 1 t.bits t.signed y rfl) f hf

/-- `ResultFactsSound` at a total row of one signed integer operand. -/
theorem signed1Total_sound {o : Op} {v : IntTy → Int → Int} {fs : FactCtx → List ResultFact}
    (h : ∀ (inv : Inventory) (lay : Layouts) (c : FactCtx) (t : IntTy) (x : Int) (rt : Ty),
      c.intTy? = some t → t.signed = true → t.mem x = true → (iv c 0).mem x = true →
        ∀ f ∈ fs c, f.Holds inv [] lay (appEnv [t.ty] [t.val x] rt (t.val (v t x)))) :
    RowFactsSound (signed1Total o v fs) := by
  intro inv o' targs tys rt lay c vs w _ hct _ hadm hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, hx, hs⟩ := sint1?_some (show sint1? vs = some (t, x) from hd)
  have hv' : w = t.val (v t x) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int1 hty
  exact h inv lay c t x rt (FactCtx.intTy?_of_tys hct) hs hx (hadm 0 t.bits t.signed x rfl) f hf

/-- `ResultFactsSound` at a total shift row: an integer operand and a `u32`
amount. -/
theorem shiftTotal_sound {o : Op} {v : IntTy → Int → Nat → Int} {fs : FactCtx → List ResultFact}
    (h : ∀ (inv : Inventory) (lay : Layouts) (c : FactCtx) (t : IntTy) (x : Int) (k : Nat)
      (rt : Ty), c.intTy? = some t → t.mem x = true → (iv c 0).mem x = true → (iv c 1).mem (k : Int) = true →
        ∀ f ∈ fs c, f.Holds inv [] lay
          (appEnv [t.ty, Ty.u32] [t.val x, IntTy.u32.val (k : Int)] rt (t.val (v t x k)))) :
    RowFactsSound (shiftTotal o v fs) := by
  intro inv o' targs tys rt lay c vs w _ hct _ hadm hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, k⟩ := d
  obtain ⟨rfl, hx, _⟩ := intShift?_some (show intShift? vs = some (t, x, k) from hd)
  have hv' : w = t.val (v t x k) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.shift hty
  exact h inv lay c t x k rt (FactCtx.intTy?_of_tys hct) hx (hadm 0 t.bits t.signed x rfl)
    (hadm 1 IntTy.u32.bits IntTy.u32.signed (k : Int) rfl) f hf

/-- `ResultFactsSound` at a total row of one integer operand. -/
theorem int1Total_sound {o : Op} {res : Ty → Ty} {v : IntTy → Int → Owned} {fs : FactCtx → List ResultFact}
    (h : ∀ (inv : Inventory) (lay : Layouts) (c : FactCtx) (t : IntTy) (x : Int) (rt : Ty),
      c.intTy? = some t → t.mem x = true → (iv c 0).mem x = true →
        ∀ f ∈ fs c, f.Holds inv [] lay (appEnv [t.ty] [t.val x] rt (v t x))) :
    RowFactsSound (int1Total o res v fs) := by
  intro inv o' targs tys rt lay c vs w _ hct _ hadm hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, hx⟩ := int1?_some (show int1? vs = some (t, x) from hd)
  have hv' : w = v t x := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int1 hty
  exact h inv lay c t x rt (FactCtx.intTy?_of_tys hct) hx (hadm 0 t.bits t.signed x rfl) f hf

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

/-! ## A shift amount's interval and a hull in range -/

/-- The amount b mod K a wrapping shift applies lies in the interval the
hulls read for b. -/
theorem shiftItv_mem_mod (t : IntTy) {J : Itv} {k : Nat} (hk : J.mem (k : Int) = true) :
    (shiftItv t J).mem ((k % t.bits : Nat) : Int) = true := by
  obtain ⟨h1, h2⟩ := Itv.mem_iff.mp hk
  have hb := IntTy.bits_pos t
  have hlt := Nat.mod_lt k hb
  unfold shiftItv
  split
  · next h =>
    have hk' : k < t.bits := by omega
    rw [Nat.mod_eq_of_lt hk']
    exact hk
  · exact Itv.mem_iff.mpr ⟨by show (0 : Int) ≤ ((k % t.bits : Nat) : Int); omega,
      by show ((k % t.bits : Nat) : Int) ≤ (t.bits : Int) - 1; omega⟩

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

variable {inv : Inventory} {lay : Layouts}

/-- The hull facts of a wrapping row, published only where the hull lies in
T's range, hold of wrap_T(z) for z in the hull. -/
theorem wrapHull_holds {env : FactEnv} {t : IntTy} {c : Bool} {H : Option Itv} {z : Int}
    (hr : envInt env "r" = some (wrap t z)) (hc : c = true → hullWithin t H = true)
    (hm : ∀ i, H = some i → i.mem z = true) : ∀ f ∈ hullWhen t c H, f.Holds inv [] lay env :=
  hullWhen_holds hr (wrap_mem t z) fun hcc i hi => by
    rw [wrap_of_mem (mem_of_within (hc hcc) hi (hm i hi))]
    exact hm i hi

/-- clamp_T is monotone. -/
theorem clampTo_mono {t : IntTy} {a b : Int} (h : a ≤ b) : clampTo t a ≤ clampTo t b := by
  unfold clampTo
  omega

/-- The clamped hull facts of a saturating row hold of clamp_T(z) for z in
the hull. -/
theorem clampFacts_holds {env : FactEnv} {t : IntTy} {H : Option Itv} {z : Int}
    (hr : envInt env "r" = some (clampTo t z)) (hm : ∀ i, H = some i → i.mem z = true) :
    ∀ f ∈ clampFacts t H, f.Holds inv [] lay env := by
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

/-! ## The high half of a product -/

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

/-- For a, b >= 0 with a in T, floor(a * b / 2^K) <= b. -/
theorem mulhi_le_right {t : IntTy} {x y : Int} (hy : 0 ≤ y) (hx : t.mem x = true) :
    mulhiValue t x y ≤ y := by
  rw [mulhiValue_eq]
  have hD := hi_lt_two_pow t
  obtain ⟨_, h2⟩ := IntTy.mem_iff.mp hx
  apply Int.ediv_le_of_le_mul (two_pow_pos_int _)
  rw [Int.mul_comm x y]
  exact Int.mul_le_mul_of_nonneg_left (by omega) hy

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
  wrap_of_mem (IntTy.mem_iff.mpr ⟨Int.le_trans (IntTy.lo_le_zero t) (Int.natCast_nonneg _), h⟩)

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
  intro inv lay c t x y rt hti _ _ hx0 hy1 f hf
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
  intro inv lay c t x y rt hti _ _ hx0 hy1 f hf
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
  intro inv lay c t x rt hti hs hx hx0 f hf
  have hm : ∀ i, hull1 (fun x => -x) [iv c 0] = some i → i.mem (-x) = true := fun i hh =>
    hull1_mem hc (g := fun a => -a) (monotoneOnParts_one fun P _ => monoOn_neg P)
      (parts_one_nonempty (singleton_nonempty hx0)) ⟨_, List.mem_singleton_self _, hx0⟩ hh
  have hl := IntTy.lo_of_signed hs
  have hh := IntTy.hi_of_signed hs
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
  intro inv lay c t x rt hti hs hx hx0 f hf
  have hm : ∀ i, absHull c = some i → i.mem (x.natAbs : Int) = true := fun i hh =>
    hull1_mem hc (g := fun a => (a.natAbs : Int))
      (monotoneOnParts_one fun P hP => monoOn_natAbs (splitSigned_sign P hP))
      (parts_one_nonempty (splitSigned_nonempty (Itv.lo_le_hi hx0))) (splitSigned_mem hx0) hh
  have hl := IntTy.lo_of_signed hs
  have hh := IntTy.hi_of_signed hs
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
  intro inv lay c t x k rt hti _ hx0 hk1 f hf
  have hs := shiftItv_mem_mod t hk1
  have hm0 : ∀ i, shlHull t c = some i → i.mem (x * 2 ^ (((k % t.bits : Nat) : Int)).toNat) = true :=
    fun i hh => hull2_mem hc (g := fun a s => a * 2 ^ s.toNat)
      (monotoneOnParts_two (fun P _ s _ => monoOn_shl_left P s) (fun Q _ x _ => monoOn_shl_right Q x))
      (parts_two_nonempty (singleton_nonempty hx0) (shiftItv_nonempty t hk1)) ⟨_, List.mem_singleton_self _, hx0⟩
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
  intro inv lay c t x k rt hti hx hx0 hk1 f hf
  have hs := shiftItv_mem_mod t hk1
  have hm0 : ∀ i, shrHull t c = some i →
      i.mem (fdivNat x (2 ^ (((k % t.bits : Nat) : Int)).toNat)) = true :=
    fun i hh => hull2_mem hc (g := fun a s => fdivNat a (2 ^ s.toNat))
      (monotoneOnParts_two (fun P _ s _ => monoOn_shr_left P s) (fun Q _ x _ => monoOn_shr_right Q x))
      (parts_two_nonempty (singleton_nonempty hx0) (shiftItv_nonempty t hk1)) ⟨_, List.mem_singleton_self _, hx0⟩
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
  intro inv lay c t x y rt hti hx hy hx0 hy1 f hf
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
  intro inv lay c t x y rt hti hx hy hx0 hy1 f hf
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
  intro inv lay c t x y rt hti hx hy hx0 hy1 f hf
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
  intro inv lay c t x y rt hti hx hy hx0 hy1 f hf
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
  intro inv lay c t x y rt hti hx hy hx0 hy1 f hf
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
  intro inv lay c t x y rt hti hx hy hx0 hy1 f hf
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
  intro inv lay c t x y rt _ hx hy hx0 hy1 f hf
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
  intro inv lay c t x y rt hti hx hy hx0 hy1 f hf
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
  intro inv lay c t x y rt hti hx hy hx0 hy1 f hf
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
  intro inv lay c t x rt hti _ _ f hf
  obtain rfl := List.mem_singleton.mp (mem_atIntTy hti hf)
  exact holdsEq (p := t.hi + t.lo - x) (q := t.hi + t.lo - x) arR (arSub (Term.arith_tK _ _) arA1) rfl

/-- `ipopcount` publishes, for a >= 0, [1 if a0 >= 1 else 0, bitlen(a1)], and
otherwise [0, K]. -/
theorem rowIpopcount_facts_sound : RowFactsSound rowIpopcount := by
  apply int1Total_sound
  intro inv lay c t x rt hti hx hx0 f hf
  have hr := envInt_appEnv_r [t.ty] [t.val x] rt IntTy.u32 (popcountK t.bits (twos t x) : Int)
  have hK := IntTy.bits_le t
  have hu := u32_range
  have hpk := popcountK_le t.bits (twos t x)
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
  intro inv lay c t x rt hti hx hx0 f hf
  have hr := envInt_appEnv_r [t.ty] [t.val x] rt IntTy.u32 (clzK t.bits (twos t x) : Int)
  have hK := IntTy.bits_le t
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
  intro inv lay c t x rt hti hx hx0 f hf
  have hr := envInt_appEnv_r [t.ty] [t.val x] rt IntTy.u32 (ctzK t.bits (twos t x) : Int)
  have hK := IntTy.bits_le t
  have hu := u32_range
  have hck := ctzK_le t.bits (twos t x)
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
