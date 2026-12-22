import Whitefoot.OpProof.Common

/-!
# The proofs of part L5: the accumulation identities

The proofs of `AccumulationIdentityBool`, `AccumulationIdentityMinMax`,
`AccumulationIdentityWrap`, `AccumulationIdentityBitwise`,
`AccumulationIdentitySatUnsigned` and `AccumulationIdentityLaws` (item 860),
which take no other piece's statement as a premise.

The eight integer rows with an accumulation identity are total rows of two
operands of one integer type (`int2Total`), so one lemma
(`Accumulate.int2Total_identityLaws`) gives `IdentityLaws` of such a row from
its value's arithmetic on the type's range, and each family proves only that
arithmetic. The bit rows compute bit by bit on K-bit two's complements
(`bitwiseK`), whose commutativity, associativity and identities follow by
induction on the bits. `Bool`'s rows are proved at a program's inventory,
which holds the prelude's declaration of `Bool` (`Inventory.of`), through its
two values. `AccumulationIdentityLaws` goes through the table's rows, of
which only these nine have an accumulation identity.
-/

namespace Kernel

namespace Accumulate

/-! ## Integer types -/

theorem lo_le_hi (t : IntTy) : t.lo ≤ t.hi := by
  cases t <;> first | decide | simp [IntTy.lo, IntTy.hi, IntTy.signed, IntTy.bits]

theorem mem_hi (t : IntTy) : t.mem t.hi = true :=
  IntTy.mem_iff.mpr ⟨lo_le_hi t, Int.le_refl _⟩

theorem mem_lo (t : IntTy) : t.mem t.lo = true :=
  IntTy.mem_iff.mpr ⟨Int.le_refl _, lo_le_hi t⟩

theorem mem_zero (t : IntTy) : t.mem 0 = true := by
  cases t <;> first | decide | simp [IntTy.mem, IntTy.lo, IntTy.hi, IntTy.signed, IntTy.bits]

theorem mem_one (t : IntTy) : t.mem 1 = true := by
  cases t <;> first | decide | simp [IntTy.mem, IntTy.lo, IntTy.hi, IntTy.signed, IntTy.bits]

theorem lo_of_unsigned {t : IntTy} (h : t.signed = false) : t.lo = 0 := by
  simp [IntTy.lo, h]

/-- The natural 2^n, as an integer, is the integer 2^n. -/
theorem natCast_two_pow : ∀ n : Nat, ((2 ^ n : Nat) : Int) = (2 : Int) ^ n
  | 0 => by first | rfl | decide
  | n + 1 => by
    have ih := natCast_two_pow n
    first
      | exact Int.natCast_pow 2 (n + 1)
      | (rw [Nat.pow_succ, Int.pow_succ, ← ih]; omega)
      | (push_cast; try rfl; done)

/-- An integer's range is its type's: `inRange` bounds it above strictly by
2^(K - 1) or 2^K, where the type's M is that power less one. -/
theorem inRange_iff (t : IntTy) (z : Int) : inRange t.bits t.signed z = true ↔ t.mem z = true := by
  rw [IntTy.mem_iff]
  have e1 := natCast_two_pow (t.bits - 1)
  have e2 := natCast_two_pow t.bits
  unfold inRange IntTy.lo IntTy.hi
  cases t.signed
  · show decide (0 ≤ z ∧ z < (2 : Int) ^ t.bits) = true ↔ 0 ≤ z ∧ z ≤ ((2 ^ t.bits : Nat) : Int) - 1
    constructor
    · intro h
      have h' := of_decide_eq_true h
      exact ⟨by omega, by omega⟩
    · intro h
      exact decide_eq_true ⟨by omega, by omega⟩
  · show decide (-((2 : Int) ^ (t.bits - 1)) ≤ z ∧ z < (2 : Int) ^ (t.bits - 1)) = true ↔
      -((2 ^ (t.bits - 1) : Nat) : Int) ≤ z ∧ z ≤ ((2 ^ (t.bits - 1) : Nat) : Int) - 1
    constructor
    · intro h
      have h' := of_decide_eq_true h
      exact ⟨by omega, by omega⟩
    · intro h
      exact decide_eq_true ⟨by omega, by omega⟩

/-- An integer type's row releases no handle. -/
theorem int_release_ne (inv : Inventory) (t : IntTy) : (rowOf inv t.ty).release ≠ .handle := by
  first
    | (have e : (rowOf inv t.ty).release = (rowOf ⟨[]⟩ t.ty).release := by cases t <;> rfl
       rw [e]
       cases t <;> decide)
    | (cases t <;> simp [rowOf, IntTy.ty, IntTy.bits, IntTy.signed, Rows.i8, Rows.i16, Rows.i32, Rows.i64])

/-- The values of an integer type are its integers in range. -/
theorem hasType_int_iff {inv : Inventory} {t : IntTy} {x : Owned} :
    HasType inv t.ty x ↔ ∃ z, x = t.val z ∧ t.mem z = true := by
  constructor
  · intro h
    generalize hT : t.ty = T at h
    cases h with
    | int b s z hz =>
      have hb : t.bits = b ∧ t.signed = s := by
        simp only [IntTy.ty, Ty.int.injEq] at hT
        exact hT
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨z, rfl, (inRange_iff t z).mp hz⟩
    | float => simp [IntTy.ty] at hT
    | unit => simp [IntTy.ty] at hT
    | struct_ => simp [IntTy.ty] at hT
    | fieldless => simp [IntTy.ty] at hT
    | enum_ => simp [IntTy.ty] at hT
    | array => simp [IntTy.ty] at hT
    | box => simp [IntTy.ty] at hT
    | handle _ _ hrel =>
      subst hT
      exact absurd hrel (int_release_ne inv t)
  · rintro ⟨z, rfl, hz⟩
    exact HasType.int t.bits t.signed z ((inRange_iff t z).mpr hz)

theorem int2?_val {t : IntTy} {a b : Int} (ha : t.mem a = true) (hb : t.mem b = true) :
    int2? [t.val a, t.val b] = some (t, a, b) := by
  simp [int2?, IntTy.val, IntTy.ofShape?_self, ha, hb]

/-- The integer type a type is, when `NumTy.ofTy?` gives one. -/
theorem ofTy?_int {t : Ty} {it : IntTy} (h : NumTy.ofTy? t = some (.int it)) : t = it.ty := by
  cases t
  case int b s =>
    cases hs : IntTy.ofShape? b s with
    | none => simp [NumTy.ofTy?, hs] at h
    | some it' =>
      simp [NumTy.ofTy?, hs] at h
      subst h
      obtain ⟨rfl, rfl⟩ := IntTy.ofShape?_some hs
      rfl
  case float b =>
    cases hf : FloatFmt.ofWidth? b with
    | none => simp [NumTy.ofTy?, hf] at h
    | some f => simp [NumTy.ofTy?, hf] at h
  all_goals simp [NumTy.ofTy?] at h

/-! ## A total row of two operands of one integer type -/

/-- The combination `Family.ofRow` gives a row: its value at the two
operands, and the first operand where it has none. -/
def rowComb (row : ScalarRow) (o : Op) (x y : Owned) : Owned :=
  (row.eval NanRule.canonical o [] [x, y]).getD x

/-- The family a row gives, from the row its family selects at `(t, t)` and
its identity there. -/
theorem ofRow_of {inv : Inventory} {o : Op} {t rt : Ty} {row : ScalarRow} {e : Owned}
    (hrows : Op.rows o = [row]) (hadm : row.admits inv [] o [] [t, t] = some rt)
    (hbeq : (rt == t) = true) (hid : row.identity o t = some e) :
    Family.ofRow inv o t = some (.op e (rowComb row o)) := by
  have hs : o.select? inv [] [] [t, t] = some (row, rt) := by
    unfold Op.select?
    rw [hrows]
    simp [List.findSome?, hadm]
  unfold Family.ofRow
  rw [hs]
  first
    | (simp only [hbeq, hid, ↓reduceIte, Option.map]; rfl)
    | (simp [hbeq, hid]; rfl)
    | simp [hbeq, hid, rowComb]

theorem int2Total_eval {o o' : Op} {v : IntTy → Int → Int → Int} {fs : FactCtx → List ResultFact}
    {ident : IntTy → Option Int} {n : NanRule} {targs : List Ty} {t : IntTy} {a b : Int}
    (ha : t.mem a = true) (hb : t.mem b = true) :
    (int2Total o v fs ident).eval n o' targs [t.val a, t.val b] = some (t.val (v t a b)) := by
  have hd : (int2Total o v fs ident).decode o' targs [t.val a, t.val b] = some (t, a, b) :=
    int2?_val ha hb
  unfold ScalarRow.eval
  rw [hd]
  rfl

theorem ty_beq_self (t : IntTy) : (t.ty == t.ty) = true := by
  cases t <;> first | decide +kernel | rfl

theorem int2Total_admits {o o' : Op} {v : IntTy → Int → Int → Int} {fs : FactCtx → List ResultFact}
    {ident : IntTy → Option Int} (inv : Inventory) (t : IntTy) :
    (int2Total o v fs ident).admits inv [] o' [] [t.ty, t.ty] = some t.ty := by
  have hc : (selfArg [] t.ty && isIntegerTy [] t.ty && t.ty == t.ty) = true := by
    cases t <;> first | decide +kernel | rfl
  show admitsInt2 id inv [] o' [] [t.ty, t.ty] = some t.ty
  first
    | (simp only [admitsInt2, hc, ↓reduceIte, id]; done)
    | simp [admitsInt2, hc]

theorem int2Total_identity {o o' : Op} {v : IntTy → Int → Int → Int} {fs : FactCtx → List ResultFact}
    {ident : IntTy → Option Int} (t : IntTy) :
    (int2Total o v fs ident).identity o' t.ty = (ident t).map t.val := by
  have hn : NumTy.ofTy? t.ty = some (.int t) := by
    first | (cases t <;> rfl) | simp [NumTy.ofTy?, IntTy.ty, IntTy.ofShape?_self]
  simp only [int2Total, hn]

/-- A row of this shape has an identity only at an integer type, where its
identity cell gives one. -/
theorem int2Total_identity_isSome {o o' : Op} {v : IntTy → Int → Int → Int}
    {fs : FactCtx → List ResultFact} {ident : IntTy → Option Int} {t : Ty}
    (h : ((int2Total o v fs ident).identity o' t).isSome = true) :
    ∃ it : IntTy, t = it.ty ∧ (ident it).isSome = true := by
  simp only [int2Total] at h
  cases hn : NumTy.ofTy? t with
  | none => rw [hn] at h; simp at h
  | some nt =>
    cases nt with
    | int it =>
      rw [hn] at h
      exact ⟨it, ofTy?_int hn, by simpa using h⟩
    | float f => rw [hn] at h; simp at h

theorem int2Total_ops {o o' : Op} {v : IntTy → Int → Int → Int} {fs : FactCtx → List ResultFact}
    {ident : IntTy → Option Int} (h : (int2Total o v fs ident).ops.contains o' = true) : o' = o := by
  have h' : [o].contains o' = true := h
  simp at h'
  first | exact h' | exact h'.symm

/-- A total row of two operands of one integer type with an identity e0 at
T satisfies the laws at T, when its value is a value of T at operands of T,
e0 is a left identity, and the value is commutative and associative there. -/
theorem int2Total_identityLaws {o : Op} {v : IntTy → Int → Int → Int} {fs : FactCtx → List ResultFact}
    {ident : IntTy → Option Int} (hrows : Op.rows o = [int2Total o v fs ident]) (t : IntTy) (e0 : Int)
    (hid : ident t = some e0) (he : t.mem e0 = true)
    (hmem : ∀ a b, t.mem a = true → t.mem b = true → t.mem (v t a b) = true)
    (hl : ∀ a, t.mem a = true → v t e0 a = a)
    (hc : ∀ a b, t.mem a = true → t.mem b = true → v t a b = v t b a)
    (has : ∀ a b c, t.mem a = true → t.mem b = true → t.mem c = true →
      v t (v t a b) c = v t a (v t b c))
    (inv : Inventory) : IdentityLaws inv o t.ty := by
  have hfam : Family.ofRow inv o t.ty = some (.op (t.val e0) (rowComb (int2Total o v fs ident) o)) :=
    ofRow_of hrows (int2Total_admits inv t) (ty_beq_self t) (by simp [int2Total_identity, hid])
  have comb : ∀ a b, t.mem a = true → t.mem b = true →
      rowComb (int2Total o v fs ident) o (t.val a) (t.val b) = t.val (v t a b) := by
    intro a b ha hb
    simp only [rowComb, int2Total_eval ha hb, Option.getD_some]
  refine ⟨t.val e0, rowComb (int2Total o v fs ident) o, hfam, hasType_int_iff.mpr ⟨e0, rfl, he⟩, ?_⟩
  intro x y z hx hy hz
  obtain ⟨a, rfl, ha⟩ := hasType_int_iff.mp hx
  obtain ⟨b, rfl, hb⟩ := hasType_int_iff.mp hy
  obtain ⟨c, rfl, hc'⟩ := hasType_int_iff.mp hz
  have hab := hmem a b ha hb
  have hbc := hmem b c hb hc'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Op.apply_single hrows, int2Total_eval ha hb]
  · rw [comb a b ha hb]
    exact hasType_int_iff.mpr ⟨_, rfl, hab⟩
  · rw [comb e0 a he ha, hl a ha]
  · rw [comb a e0 ha he, hc a e0 ha he, hl a ha]
  · rw [comb a b ha hb, comb b a hb ha, hc a b ha hb]
  · rw [comb a b ha hb, comb (v t a b) c hab hc', comb b c hb hc', comb a (v t b c) ha hbc,
      has a b c ha hb hc']

/-! ## Each family's row -/

theorem rows_addWrap : Op.rows .addWrap = [rowAddWrap] := rfl
theorem rows_mulWrap : Op.rows .mulWrap = [rowMulWrap] := rfl
theorem rows_addSat : Op.rows .addSat = [rowAddSat] := rfl
theorem rows_imin : Op.rows .imin = [rowImin] := rfl
theorem rows_imax : Op.rows .imax = [rowImax] := rfl
theorem rows_iand : Op.rows .iand = [rowIand] := rfl
theorem rows_ior : Op.rows .ior = [rowIor] := rfl
theorem rows_ixor : Op.rows .ixor = [rowIxor] := rfl
theorem rows_band : Op.rows .band = [rowBool2] := rfl
theorem rows_bor : Op.rows .bor = [rowBool2] := rfl
theorem rows_bxor : Op.rows .bxor = [rowBool2] := rfl

/-! ## `imin` and `imax` -/

theorem min_mem {t : IntTy} (a b : Int) (ha : t.mem a = true) (hb : t.mem b = true) :
    t.mem (min a b) = true := by
  obtain ⟨a1, a2⟩ := IntTy.mem_iff.mp ha
  obtain ⟨b1, b2⟩ := IntTy.mem_iff.mp hb
  exact IntTy.mem_iff.mpr ⟨by omega, by omega⟩

theorem max_mem {t : IntTy} (a b : Int) (ha : t.mem a = true) (hb : t.mem b = true) :
    t.mem (max a b) = true := by
  obtain ⟨a1, a2⟩ := IntTy.mem_iff.mp ha
  obtain ⟨b1, b2⟩ := IntTy.mem_iff.mp hb
  exact IntTy.mem_iff.mpr ⟨by omega, by omega⟩

theorem min_hi_left {t : IntTy} (a : Int) (ha : t.mem a = true) : min t.hi a = a := by
  obtain ⟨a1, a2⟩ := IntTy.mem_iff.mp ha
  omega

theorem max_lo_left {t : IntTy} (a : Int) (ha : t.mem a = true) : max t.lo a = a := by
  obtain ⟨a1, a2⟩ := IntTy.mem_iff.mp ha
  omega

theorem min_assoc' (a b c : Int) : min (min a b) c = min a (min b c) := by omega

theorem max_assoc' (a b c : Int) : max (max a b) c = max a (max b c) := by omega

theorem identityLaws_imin (t : IntTy) (inv : Inventory) : IdentityLaws inv .imin t.ty :=
  int2Total_identityLaws rows_imin t t.hi rfl (mem_hi t) (fun a b ha hb => min_mem a b ha hb)
    (fun a ha => min_hi_left a ha) (fun a b _ _ => Int.min_comm a b)
    (fun a b c _ _ _ => min_assoc' a b c) inv

theorem identityLaws_imax (t : IntTy) (inv : Inventory) : IdentityLaws inv .imax t.ty :=
  int2Total_identityLaws rows_imax t t.lo rfl (mem_lo t) (fun a b ha hb => max_mem a b ha hb)
    (fun a ha => max_lo_left a ha) (fun a b _ _ => Int.max_comm a b)
    (fun a b c _ _ _ => max_assoc' a b c) inv

/-! ## `+wrap` and `*wrap` -/

theorem addWrap_left {t : IntTy} (a : Int) (ha : t.mem a = true) : wrap t (0 + a) = a := by
  rw [Int.zero_add]
  exact wrap_of_mem ha

theorem addWrap_comm (t : IntTy) (a b : Int) : wrap t (a + b) = wrap t (b + a) := by
  rw [Int.add_comm]

theorem addWrap_assoc (t : IntTy) (a b c : Int) :
    wrap t (wrap t (a + b) + c) = wrap t (a + wrap t (b + c)) := by
  rw [wrap_add_wrap, wrap_add_wrap_right, Int.add_assoc]

theorem mulWrap_left {t : IntTy} (a : Int) (ha : t.mem a = true) : wrap t (1 * a) = a := by
  rw [Int.one_mul]
  exact wrap_of_mem ha

theorem mulWrap_comm (t : IntTy) (a b : Int) : wrap t (a * b) = wrap t (b * a) := by
  rw [Int.mul_comm]

theorem mulWrap_assoc (t : IntTy) (a b c : Int) :
    wrap t (wrap t (a * b) * c) = wrap t (a * wrap t (b * c)) := by
  rw [wrap_mul_wrap, wrap_mul_wrap_right, Int.mul_assoc]

theorem identityLaws_addWrap (t : IntTy) (inv : Inventory) : IdentityLaws inv .addWrap t.ty :=
  int2Total_identityLaws rows_addWrap t 0 rfl (mem_zero t) (fun a b _ _ => wrap_mem t (a + b))
    (fun a ha => addWrap_left a ha) (fun a b _ _ => addWrap_comm t a b)
    (fun a b c _ _ _ => addWrap_assoc t a b c) inv

theorem identityLaws_mulWrap (t : IntTy) (inv : Inventory) : IdentityLaws inv .mulWrap t.ty :=
  int2Total_identityLaws rows_mulWrap t 1 rfl (mem_one t) (fun a b _ _ => wrap_mem t (a * b))
    (fun a ha => mulWrap_left a ha) (fun a b _ _ => mulWrap_comm t a b)
    (fun a b c _ _ _ => mulWrap_assoc t a b c) inv

/-! ## Unsigned `+sat` -/

theorem sat_mem (t : IntTy) (a b : Int) : t.mem (clampTo t (a + b)) = true := by
  have h := lo_le_hi t
  unfold clampTo
  exact IntTy.mem_iff.mpr ⟨by omega, by omega⟩

theorem sat_left {t : IntTy} (a : Int) (ha : t.mem a = true) : clampTo t (0 + a) = a := by
  obtain ⟨a1, a2⟩ := IntTy.mem_iff.mp ha
  unfold clampTo
  omega

theorem sat_comm (t : IntTy) (a b : Int) : clampTo t (a + b) = clampTo t (b + a) := by
  rw [Int.add_comm]

/-- Unsigned saturation clamps a sum of nonnegative operands once, at M,
however it is grouped. -/
theorem sat_assoc {t : IntTy} (hs : t.signed = false) (a b c : Int) (ha : t.mem a = true)
    (hb : t.mem b = true) (hc : t.mem c = true) :
    clampTo t (clampTo t (a + b) + c) = clampTo t (a + clampTo t (b + c)) := by
  have h0 := lo_of_unsigned hs
  obtain ⟨a1, a2⟩ := IntTy.mem_iff.mp ha
  obtain ⟨b1, b2⟩ := IntTy.mem_iff.mp hb
  obtain ⟨c1, c2⟩ := IntTy.mem_iff.mp hc
  unfold clampTo
  omega

theorem identityLaws_addSat (t : IntTy) (hs : t.signed = false) (inv : Inventory) :
    IdentityLaws inv .addSat t.ty :=
  int2Total_identityLaws rows_addSat t 0 (by simp [hs]) (mem_zero t) (fun a b _ _ => sat_mem t a b)
    (fun a ha => sat_left a ha) (fun a b _ _ => sat_comm t a b)
    (fun a b c ha hb hc => sat_assoc hs a b c ha hb hc) inv

/-! ## Bits -/

theorem pow2_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have := pow2_pos k
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := (Nat.pow_succ 2 k).trans (Nat.mul_comm _ _)
    omega

theorem pow2_succ (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := (Nat.pow_succ 2 k).trans (Nat.mul_comm _ _)

theorem bitwiseK_succ (op : Bool → Bool → Bool) (k x y : Nat) :
    bitwiseK op (k + 1) x y =
      (if op (x % 2 == 1) (y % 2 == 1) then 1 else 0) + 2 * bitwiseK op k (x / 2) (y / 2) := by
  first | rfl | simp [bitwiseK]

theorem bitwiseK_lt (op : Bool → Bool → Bool) : ∀ (k x y : Nat), bitwiseK op k x y < 2 ^ k
  | 0, _, _ => Nat.zero_lt_one
  | k + 1, x, y => by
    rw [bitwiseK_succ]
    have ih := bitwiseK_lt op k (x / 2) (y / 2)
    have hp := pow2_succ k
    split <;> omega

theorem bitwiseK_mod_two (op : Bool → Bool → Bool) (k x y : Nat) :
    bitwiseK op (k + 1) x y % 2 = (if op (x % 2 == 1) (y % 2 == 1) then 1 else 0) := by
  rw [bitwiseK_succ]
  split <;> omega

theorem bitwiseK_div_two (op : Bool → Bool → Bool) (k x y : Nat) :
    bitwiseK op (k + 1) x y / 2 = bitwiseK op k (x / 2) (y / 2) := by
  rw [bitwiseK_succ]
  split <;> omega

theorem ite_bit_beq (c : Bool) : ((if c then 1 else 0 : Nat) == 1) = c := by
  cases c <;> decide

theorem ite_mod_two (x : Nat) : (if x % 2 == 1 then 1 else 0 : Nat) = x % 2 := by
  by_cases hx : x % 2 = 1
  · simp [hx]
  · have h0 : x % 2 = 0 := by omega
    simp [h0]

theorem bitwiseK_comm (op : Bool → Bool → Bool) (hop : ∀ p q, op p q = op q p) :
    ∀ (k x y : Nat), bitwiseK op k x y = bitwiseK op k y x
  | 0, _, _ => rfl
  | k + 1, x, y => by
    rw [bitwiseK_succ, bitwiseK_succ, hop (x % 2 == 1), bitwiseK_comm op hop k (x / 2) (y / 2)]

theorem bitwiseK_assoc (op : Bool → Bool → Bool) (hop : ∀ p q r, op (op p q) r = op p (op q r)) :
    ∀ (k x y z : Nat), bitwiseK op k (bitwiseK op k x y) z = bitwiseK op k x (bitwiseK op k y z)
  | 0, _, _, _ => rfl
  | k + 1, x, y, z => by
    rw [bitwiseK_succ op k (bitwiseK op (k + 1) x y) z, bitwiseK_succ op k x (bitwiseK op (k + 1) y z),
      bitwiseK_mod_two, bitwiseK_mod_two, bitwiseK_div_two, bitwiseK_div_two, ite_bit_beq, ite_bit_beq,
      hop, bitwiseK_assoc op hop k (x / 2) (y / 2) (z / 2)]

theorem bitwiseK_zero_left (op : Bool → Bool → Bool) (hop : ∀ q, op false q = q) :
    ∀ (k x : Nat), x < 2 ^ k → bitwiseK op k 0 x = x
  | 0, x, h => by
    have h1 : (2 : Nat) ^ 0 = 1 := rfl
    have : x = 0 := by omega
    subst this
    rfl
  | k + 1, x, h => by
    have hp := pow2_succ k
    rw [bitwiseK_succ, Nat.zero_mod, Nat.zero_div, bitwiseK_zero_left op hop k (x / 2) (by omega)]
    have e01 : ((0 : Nat) == 1) = false := rfl
    rw [e01, hop, ite_mod_two]
    omega

theorem bitwiseK_ones_left (op : Bool → Bool → Bool) (hop : ∀ q, op true q = q) :
    ∀ (k x : Nat), x < 2 ^ k → bitwiseK op k (2 ^ k - 1) x = x
  | 0, x, h => by
    have h1 : (2 : Nat) ^ 0 = 1 := rfl
    have : x = 0 := by omega
    subst this
    rfl
  | k + 1, x, h => by
    have hpos := pow2_pos k
    have hp := pow2_succ k
    have hm : (2 ^ (k + 1) - 1) % 2 = 1 := by omega
    have hd : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
    rw [bitwiseK_succ, hm, hd, bitwiseK_ones_left op hop k (x / 2) (by omega)]
    have e11 : ((1 : Nat) == 1) = true := rfl
    rw [e11, hop, ite_mod_two]
    omega

/-! ## Two's complements -/

theorem twos_lt (t : IntTy) (z : Int) : twos t z < 2 ^ t.bits := by
  have e := emodNat_cast t z
  unfold twos
  generalize emodNat z (2 ^ t.bits) = r at e ⊢
  cases t <;> simp [IntTy.bits] at e ⊢ <;> omega

theorem twos_ofTwos {t : IntTy} {n : Nat} (h : n < 2 ^ t.bits) : twos t (ofTwos t n) = n := by
  have e := emodNat_cast t (wrap t (n : Int))
  have w := wrap_emod t (n : Int)
  unfold twos ofTwos
  generalize emodNat (wrap t (n : Int)) (2 ^ t.bits) = r at e ⊢
  generalize wrap t (n : Int) = W at e w
  cases t <;> simp [IntTy.bits] at e w h ⊢ <;> omega

theorem ofTwos_twos {t : IntTy} {x : Int} (h : t.mem x = true) : ofTwos t (twos t x) = x := by
  have e := emodNat_cast t x
  have hc : wrap t ((twos t x : Nat) : Int) = wrap t x := by
    apply wrap_congr
    unfold twos
    generalize emodNat x (2 ^ t.bits) = r at e ⊢
    cases t <;> simp [IntTy.bits] at e ⊢ <;> omega
  unfold ofTwos
  rw [hc, wrap_of_mem h]

theorem twos_allOnes (t : IntTy) : twos t (allOnes t) = 2 ^ t.bits - 1 :=
  twos_ofTwos (by have := pow2_pos t.bits; omega)

theorem twos_zero (t : IntTy) : twos t 0 = 0 := by
  cases t <;> first | rfl | decide | simp [twos, emodNat]

/-! ## `iand`, `ior` and `ixor` -/

theorem bitValue_comm (op : Bool → Bool → Bool) (hop : ∀ p q, op p q = op q p) (t : IntTy) (a b : Int) :
    bitValue op t a b = bitValue op t b a := by
  unfold bitValue
  rw [bitwiseK_comm op hop]

theorem bitValue_assoc (op : Bool → Bool → Bool) (hop : ∀ p q r, op (op p q) r = op p (op q r))
    (t : IntTy) (a b c : Int) :
    bitValue op t (bitValue op t a b) c = bitValue op t a (bitValue op t b c) := by
  unfold bitValue
  rw [twos_ofTwos (bitwiseK_lt op t.bits (twos t a) (twos t b)),
    twos_ofTwos (bitwiseK_lt op t.bits (twos t b) (twos t c)), bitwiseK_assoc op hop]

theorem bitValue_ones_left (op : Bool → Bool → Bool) (hop : ∀ q, op true q = q) {t : IntTy} {a : Int}
    (ha : t.mem a = true) : bitValue op t (allOnes t) a = a := by
  unfold bitValue
  rw [twos_allOnes, bitwiseK_ones_left op hop _ _ (twos_lt t a), ofTwos_twos ha]

theorem bitValue_zero_left (op : Bool → Bool → Bool) (hop : ∀ q, op false q = q) {t : IntTy} {a : Int}
    (ha : t.mem a = true) : bitValue op t 0 a = a := by
  unfold bitValue
  rw [twos_zero, bitwiseK_zero_left op hop _ _ (twos_lt t a), ofTwos_twos ha]

theorem identityLaws_iand (t : IntTy) (inv : Inventory) : IdentityLaws inv .iand t.ty :=
  int2Total_identityLaws rows_iand t (allOnes t) rfl (wrap_mem t _) (fun a b _ _ => wrap_mem t _)
    (fun a ha => bitValue_ones_left _ (fun q => by cases q <;> rfl) ha)
    (fun a b _ _ => bitValue_comm _ (fun p q => by cases p <;> cases q <;> rfl) t a b)
    (fun a b c _ _ _ => bitValue_assoc _ (fun p q r => by cases p <;> cases q <;> cases r <;> rfl) t a b c)
    inv

theorem identityLaws_ior (t : IntTy) (inv : Inventory) : IdentityLaws inv .ior t.ty :=
  int2Total_identityLaws rows_ior t 0 rfl (mem_zero t) (fun a b _ _ => wrap_mem t _)
    (fun a ha => bitValue_zero_left _ (fun q => by cases q <;> rfl) ha)
    (fun a b _ _ => bitValue_comm _ (fun p q => by cases p <;> cases q <;> rfl) t a b)
    (fun a b c _ _ _ => bitValue_assoc _ (fun p q r => by cases p <;> cases q <;> cases r <;> rfl) t a b c)
    inv

theorem identityLaws_ixor (t : IntTy) (inv : Inventory) : IdentityLaws inv .ixor t.ty :=
  int2Total_identityLaws rows_ixor t 0 rfl (mem_zero t) (fun a b _ _ => wrap_mem t _)
    (fun a ha => bitValue_zero_left _ (fun q => by cases q <;> rfl) ha)
    (fun a b _ _ => bitValue_comm _ (fun p q => by cases p <;> cases q <;> rfl) t a b)
    (fun a b c _ _ _ => bitValue_assoc _ (fun p q r => by cases p <;> cases q <;> cases r <;> rfl) t a b c)
    inv

/-! ## `Bool` at a program's inventory -/

/-- A list's first element a predicate meets stays first after another list
is appended. -/
theorem find?_append_of_some {α : Type} {p : α → Bool} {a : α} :
    ∀ (l₁ l₂ : List α), l₁.find? p = some a → (l₁ ++ l₂).find? p = some a
  | [], _, h => by simp at h
  | x :: xs, l₂, h => by
    cases hx : p x with
    | true =>
      simp only [List.find?, hx] at h
      simp only [List.cons_append, List.find?, hx]
      exact h
    | false =>
      simp only [List.find?, hx] at h
      simp only [List.cons_append, List.find?, hx]
      exact find?_append_of_some xs l₂ h

/-- A program's inventory declares `Bool` as the prelude does: an enum of two
variants without payload fields. -/
theorem find_bool (own : List (String × Decl)) :
    ∃ D, (Inventory.of own).find? (.prelude "Bool") = some D ∧ D.kind = .enum ∧
      ∃ v0 v1, D.variants = [v0, v1] ∧ v0.fields = [] ∧ v1.fields = [] := by
  have hd : ((Prelude.decls.find? (·.1 == DeclId.prelude "Bool")).map fun e =>
      e.2.kind == .enum && e.2.variants.length == 2 && e.2.variants.all (·.fields.isEmpty)) = some true := by
    decide +kernel
  cases hX : Prelude.decls.find? (·.1 == DeclId.prelude "Bool") with
  | none => rw [hX] at hd; simp at hd
  | some e =>
    rw [hX] at hd
    have h1 : (e.2.kind == .enum && e.2.variants.length == 2 &&
        e.2.variants.all (·.fields.isEmpty)) = true := Option.some.inj hd
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨hk, hl⟩, ha⟩ := h1
    have hfind : (Inventory.of own).find? (.prelude "Bool") = some e.2 := by
      first
        | exact (congrArg (Option.map (·.2)) (find?_append_of_some _ _ (find?_append_of_some _ _ hX))).trans rfl
        | (simp only [Inventory.find?, Inventory.of]
           rw [find?_append_of_some _ _ (find?_append_of_some _ _ hX)]
           rfl)
    refine ⟨e.2, hfind, hk, ?_⟩
    rcases hv : e.2.variants with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, rest⟩⟩⟩
    · rw [hv] at hl; simp at hl
    · rw [hv] at hl; simp at hl
    · rw [hv] at ha
      simp at ha
      exact ⟨v0, v1, rfl, ha.1, ha.2⟩
    · rw [hv] at hl; simp at hl

theorem namedRow_bool : namedRow (.prelude "Bool") [] = none := by
  have h : (namedRow (.prelude "Bool") []).isNone = true := by decide +kernel
  revert h
  cases namedRow (.prelude "Bool") [] with
  | none => intro _; rfl
  | some r => intro h; simp at h

/-- `Bool` takes the enum row at a program's inventory. -/
theorem rowOf_bool (own : List (String × Decl)) : rowOf (Inventory.of own) Ty.bool = Rows.enum_ := by
  obtain ⟨D, hf, hk, _⟩ := find_bool own
  show rowOf (Inventory.of own) (.named (.prelude "Bool") [] [] []) = Rows.enum_
  first
    | (simp only [rowOf, namedRow_bool, hf, classRow, hk]; done)
    | simp [rowOf, namedRow_bool, hf, classRow, hk]

/-- `false` and `true` are values of `Bool` at a program's inventory. -/
theorem bool_hasType (own : List (String × Decl)) (b : Bool) :
    HasType (Inventory.of own) Ty.bool (Owned.bool b) := by
  obtain ⟨D, hf, _, v0, v1, hvs, h0, h1⟩ := find_bool own
  have hp : (rowOf (Inventory.of own) (.named (.prelude "Bool") [] [] [])).parts = .payloadFieldsOwned :=
    (congrArg TypeRow.parts (rowOf_bool own)).trans rfl
  cases b
  · exact HasType.enum_ (.prelude "Bool") [] [] [] D 0 v1 .nil hf hp
      (by simp [Decl.variantsByTag, hvs]) (by rw [h1]; exact .nil)
  · exact HasType.enum_ (.prelude "Bool") [] [] [] D 1 v0 .nil hf hp
      (by simp [Decl.variantsByTag, hvs]) (by rw [h0]; exact .nil)

/-- Every value of `Bool` at a program's inventory is `false` or `true`. -/
theorem bool_of_hasType {own : List (String × Decl)} {t : Ty} {x : Owned}
    (h : HasType (Inventory.of own) t x) (ht : t = Ty.bool) : ∃ b, x = Owned.bool b := by
  obtain ⟨D, hf', _, v0, v1, hvs, h0, h1⟩ := find_bool own
  have hr := rowOf_bool own
  rw [← ht] at hr
  cases h with
  | int => simp [Ty.bool, Ty.prelude] at ht
  | float => simp [Ty.bool, Ty.prelude] at ht
  | unit => simp [Ty.bool, Ty.prelude] at ht
  | struct_ _ _ _ _ _ _ _ hp _ => rw [hr] at hp; simp [Rows.enum_, Rows.struct_] at hp
  | fieldless _ _ _ _ hp _ => rw [hr] at hp; simp [Rows.enum_, Rows.struct_] at hp
  | enum_ d ts cs fas decl tag v ps hf _ hv hps =>
    simp only [Ty.bool, Ty.prelude, Ty.named.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
    rw [hf'] at hf
    cases hf
    change D.variants.reverse[tag]? = some v at hv
    rw [hvs] at hv
    rcases tag with _ | _ | tag
    · simp at hv
      subst hv
      simp only [h1, List.map_nil] at hps
      cases hps
      exact ⟨false, rfl⟩
    · simp at hv
      subst hv
      simp only [h0, List.map_nil] at hps
      cases hps
      exact ⟨true, rfl⟩
    · simp at hv
  | array => simp [Ty.bool, Ty.prelude] at ht
  | box => simp [Ty.bool, Ty.prelude] at ht
  | handle _ _ hrel => rw [hr] at hrel; simp [Rows.enum_, Rows.struct_] at hrel

theorem bool_beq_self : (Ty.bool == Ty.bool) = true := by
  first | decide +kernel | rfl

/-- `rowBool2` admits `(Bool, Bool)` at every inventory, with a Result type
that is `Bool`. -/
theorem rowBool2_admits (inv : Inventory) (o : Op) :
    ∃ rt, rowBool2.admits inv [] o [] [Ty.bool, Ty.bool] = some rt ∧ (rt == Ty.bool) = true := by
  have e : rowBool2.admits inv [] o [] [Ty.bool, Ty.bool] =
      rowBool2.admits ⟨[]⟩ [] .band [] [Ty.bool, Ty.bool] := by
    first | rfl | simp only [rowBool2, admitsBool]
  have hd : ((rowBool2.admits ⟨[]⟩ [] .band [] [Ty.bool, Ty.bool]).map (· == Ty.bool)) = some true := by
    decide +kernel
  rw [e]
  cases h : rowBool2.admits ⟨[]⟩ [] .band [] [Ty.bool, Ty.bool] with
  | none => rw [h] at hd; simp at hd
  | some rt => rw [h] at hd; exact ⟨rt, rfl, Option.some.inj hd⟩

theorem rowBool2_isSome (o : Op) (p q : Bool) :
    (rowBool2.eval NanRule.canonical o [] [Owned.bool p, Owned.bool q]).isSome = true := by
  cases p <;> cases q <;> first | rfl | simp [ScalarRow.eval, rowBool2, boolOf?, Owned.bool]

/-- A family of `rowBool2` whose combination is a Boolean operation with an
identity, commutative and associative, satisfies the laws at `Bool`. -/
theorem identityLaws_bool2 {o : Op} (f : Bool → Bool → Bool) (eb : Bool) (hrows : Op.rows o = [rowBool2])
    (hid : rowBool2.identity o Ty.bool = some (Owned.bool eb))
    (hcomb : ∀ p q, rowComb rowBool2 o (Owned.bool p) (Owned.bool q) = Owned.bool (f p q))
    (hl : ∀ p, f eb p = p) (hc : ∀ p q, f p q = f q p) (has : ∀ p q r, f (f p q) r = f p (f q r))
    (own : List (String × Decl)) : IdentityLaws (Inventory.of own) o Ty.bool := by
  obtain ⟨rt, hadm, hbeq⟩ := rowBool2_admits (Inventory.of own) o
  refine ⟨Owned.bool eb, rowComb rowBool2 o, ofRow_of hrows hadm hbeq hid, bool_hasType own eb, ?_⟩
  intro x y z hx hy hz
  obtain ⟨p, rfl⟩ := bool_of_hasType hx rfl
  obtain ⟨q, rfl⟩ := bool_of_hasType hy rfl
  obtain ⟨r, rfl⟩ := bool_of_hasType hz rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Op.apply_single hrows]
    exact rowBool2_isSome o p q
  · rw [hcomb]
    exact bool_hasType own _
  · rw [hcomb, hl]
  · rw [hcomb, hc, hl]
  · rw [hcomb, hcomb, hc]
  · simp only [hcomb, has]

theorem identityLaws_band (own : List (String × Decl)) : IdentityLaws (Inventory.of own) .band Ty.bool :=
  identityLaws_bool2 (· && ·) true rows_band
    (by first | decide +kernel | simp [rowBool2, bool_beq_self])
    (fun p q => by cases p <;> cases q <;> first | rfl | decide)
    (fun p => by cases p <;> rfl) (fun p q => by cases p <;> cases q <;> rfl)
    (fun p q r => by cases p <;> cases q <;> cases r <;> rfl) own

theorem identityLaws_bor (own : List (String × Decl)) : IdentityLaws (Inventory.of own) .bor Ty.bool :=
  identityLaws_bool2 (· || ·) false rows_bor
    (by first | decide +kernel | simp [rowBool2, bool_beq_self])
    (fun p q => by cases p <;> cases q <;> first | rfl | decide)
    (fun p => by cases p <;> rfl) (fun p q => by cases p <;> cases q <;> rfl)
    (fun p q r => by cases p <;> cases q <;> cases r <;> rfl) own

theorem identityLaws_bxor (own : List (String × Decl)) : IdentityLaws (Inventory.of own) .bxor Ty.bool :=
  identityLaws_bool2 (· != ·) false rows_bxor
    (by first | decide +kernel | simp [rowBool2, bool_beq_self])
    (fun p q => by cases p <;> cases q <;> first | rfl | decide)
    (fun p => by cases p <;> rfl) (fun p q => by cases p <;> cases q <;> rfl)
    (fun p q r => by cases p <;> cases q <;> cases r <;> rfl) own

/-! ## Which rows have an identity -/

theorem rowBool2_identity_isSome {o : Op} {t : Ty} (h : (rowBool2.identity o t).isSome = true) :
    (t == Ty.bool) = true := by
  cases hb : (t == Ty.bool) with
  | true => rfl
  | false => simp [rowBool2, hb] at h

/-- The one type `==` finds equal to `Bool` is `Bool`. -/
theorem eq_bool_of_beq {t : Ty} (h : (t == Ty.bool) = true) : t = Ty.bool := by
  have h' : Ty.beq t (.named (.prelude "Bool") [] [] []) = true := h
  clear h
  cases t
  case named d ts cs fas =>
    cases ts with
    | nil =>
      cases fas with
      | cons => simp [Ty.beq, Ty.beqList, FnTy.beqList] at h'
      | nil =>
        first
          | (simp [Ty.beq, Ty.beqList] at h'; simp_all [Ty.bool, Ty.prelude])
          | (unfold Ty.beq Ty.beqList at h'; simp_all [Ty.bool, Ty.prelude])
    | cons u us =>
      first
        | (simp [Ty.beq, Ty.beqList] at h'; done)
        | (unfold Ty.beq Ty.beqList at h'; simp at h')
  all_goals first
    | (simp [Ty.beq] at h'; done)
    | (unfold Ty.beq at h'; simp at h')

end Accumulate

open Accumulate

/-! ## The statements -/

theorem accumulationIdentityBool : AccumulationIdentityBool := by
  intro own o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact identityLaws_band own
  · exact identityLaws_bor own
  · exact identityLaws_bxor own

theorem accumulationIdentityMinMax : AccumulationIdentityMinMax := by
  intro inv o ho t _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact identityLaws_imin t inv
  · exact identityLaws_imax t inv

theorem accumulationIdentityWrap : AccumulationIdentityWrap := by
  intro inv o ho t _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact identityLaws_addWrap t inv
  · exact identityLaws_mulWrap t inv

theorem accumulationIdentityBitwise : AccumulationIdentityBitwise := by
  intro inv o ho t _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact identityLaws_iand t inv
  · exact identityLaws_ior t inv
  · exact identityLaws_ixor t inv

theorem accumulationIdentitySatUnsigned : AccumulationIdentitySatUnsigned := by
  intro inv t _ hs
  exact identityLaws_addSat t hs inv

/-- A family the table gives is one of the nine rows with an identity: a
row without one gives no family, nor does `-wrap`, `-sat`, `*sat` or
`imulhi`, whose identity cell is empty, nor `+sat` at a signed type. -/
theorem accumulationIdentityLaws : AccumulationIdentityLaws := by
  intro own o t fam h
  unfold Family.ofRow at h
  cases hs : o.select? (Inventory.of own) [] [] [t, t] with
  | none => rw [hs] at h; simp at h
  | some p =>
    obtain ⟨row, rt⟩ := p
    rw [hs] at h
    have hid : (row.identity o t).isSome = true := by
      cases hi : row.identity o t with
      | none => simp [hi] at h
      | some _ => rfl
    obtain ⟨hmem, hops, _⟩ := Op.select?_some hs
    simp only [scalarRows, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    all_goals first
      | exact (Bool.false_ne_true hid).elim
      | (obtain ⟨it, rfl, hi⟩ := int2Total_identity_isSome hid
         obtain rfl := int2Total_ops hops
         first
           | exact (Bool.false_ne_true hi).elim
           | exact identityLaws_addWrap it _
           | exact identityLaws_mulWrap it _
           | exact identityLaws_imin it _
           | exact identityLaws_imax it _
           | exact identityLaws_iand it _
           | exact identityLaws_ior it _
           | exact identityLaws_ixor it _
           | (cases hsg : it.signed
              all_goals first
                | (simp [hsg] at hi; done)
                | exact identityLaws_addSat it hsg _))
      | (obtain rfl := eq_bool_of_beq (rowBool2_identity_isSome hid)
         simp [rowBool2] at hops
         rcases hops with rfl | rfl | rfl
         all_goals first
           | exact identityLaws_band own
           | exact identityLaws_bor own
           | exact identityLaws_bxor own)

end Kernel
