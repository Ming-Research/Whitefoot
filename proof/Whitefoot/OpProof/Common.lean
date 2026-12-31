module

public import Whitefoot.OpStatements

/-!
# Lemmas the proofs of part L5 share

What the pieces of part L5's proofs read from one place
(`research/investigations/spec-redesign/LEAN-L5.md`, "The pieces of the
proofs"):

- `ResultFactsSound` at one row (`RowFactsSound`), and the row a family
  selects (`Op.select?_some`);
- an integer type's range (`IntTy.lo_of_signed`, `IntTy.lo_le_zero`,
  `inRange_iff`, ...) and the values it holds (`min_mem`, `clampTo_mem`, ...);
- the operands a row decodes (`ScalarRow.eval_some`, `int1?_some`,
  `int2?_some`, `sint1?_some`, `intShift?_some`, `rowReinterpretInt_decode`),
  the operand types that come with them (`OperandsTyped.one`,
  `OperandsTyped.int1`, `OperandsTyped.int2`, `OperandsTyped.shift`) and the integer type a step's facts read
  (`FactCtx.intTy?_of_tys`, `atIntTy_of`);
- what a relation of a fact means in an application's environment when its
  terms are integer literals, operands and r combined by `+`, `-` and `*`
  (`Term.arith`, `evalVal_arith`, `relHolds_le`, `relHolds_eq`,
  `relHolds_and`), and the integers an application's environment holds
  (`envInt`, `envInt_appEnv_r`, `envInt_appEnv2_a`, ...);
- the interval facts a hull publishes (`itvFacts_holds`, `hullFacts_holds`,
  `hullWhen_holds`);
- wrap_T: its value is in T, it is the identity on T's range, and it agrees
  with `+` and `*` modulo 2^K (`wrap_mem`, `wrap_of_mem`, `wrap_emod`,
  `wrap_congr`, `wrap_add_wrap`, `wrap_mul_wrap`);
- floor division by a positive divisor and the high half of a product, which
  stay in T (`fdivNat_eq`, `fdivNat_mem`, `mulhi_mem`), and the bounds of the
  bit counts and of a two's complement (`popcountK_le`, `ctzK_le`,
  `twos_lt`);
- the monotonicity `CornerHullExact` asks for, of an expression
  nondecreasing in each operand (`MonotoneOnParts.of_le`,
  `monotoneOnParts_add`) or monotone over each part (`MonoOn`,
  `monotoneOnParts_one`, `monotoneOnParts_two`, `monoOn_mul_left`, ...),
  operand values drawn from their parts (`inParts1`, `inParts2`), nonempty
  parts (`parts2_nonempty`, `splitSigned_nonempty`, `shiftItv_nonempty`), and
  the hull's bound (`hull1_mem`, `hull2_mem`);
- the prelude's enums without payload fields at a program's inventory
  (`hasType_tag`, `hasType_bool`);
- two rows' facts proved with them: `+`'s with no premise
  (`rowAdd_facts_sound`), and `+wrap`'s with `CornerHullExact` as a premise
  (`rowAddWrap_facts_sound`), the form in which a piece takes another
  piece's statement.
-/

@[expose] public section


namespace Kernel

/-! ## A row's part of `ResultFactsSound` -/

/-- `ResultFactsSound` at one row's facts cell: each Result fact the cell
publishes holds of the application it publishes it for. -/
def RowFactsSound (row : ScalarRow) : Prop :=
  ∀ (inv : Inventory) (o : Op) (targs tys : List Ty) (rt : Ty)
    (lay : Layouts) (c : FactCtx) (vs : List Owned) (v : Owned),
    o.select? inv [] targs tys = some (row, rt) → c.tys = tys → c.targs = targs → c.Admits vs →
      OperandsTyped inv tys vs → row.eval o targs vs = some v →
        ∀ f ∈ row.facts o c, f.Holds inv [] lay (appEnv tys vs rt v)

/-- The row a family selects is a row of the table that names the family,
and its Operand types cell admits the operand types with that Result type. -/
theorem Op.select?_some {inv : Inventory} {ctx : List Bound} {o : Op} {targs tys : List Ty}
    {row : ScalarRow} {rt : Ty} (h : o.select? inv ctx targs tys = some (row, rt)) :
    row ∈ scalarRows ∧ row.ops.contains o = true ∧ row.admits inv ctx o targs tys = some rt := by
  unfold Op.select? at h
  obtain ⟨row', hmem, hrow⟩ := List.exists_of_findSome?_eq_some h
  cases ha : row'.admits inv ctx o targs tys with
  | none => simp [ha] at hrow
  | some rt' =>
    simp [ha] at hrow
    obtain ⟨rfl, rfl⟩ := hrow
    unfold Op.rows at hmem
    rw [List.mem_filter] at hmem
    exact ⟨hmem.1, hmem.2, ha⟩

/-! ## Integer types and intervals -/

theorem IntTy.mem_iff {t : IntTy} {z : Int} : t.mem z = true ↔ t.lo ≤ z ∧ z ≤ t.hi := by
  simp [IntTy.mem]

theorem Itv.mem_iff {i : Itv} {z : Int} : i.mem z = true ↔ i.lo ≤ z ∧ z ≤ i.hi := by
  simp [Itv.mem]

theorem Itv.within_iff {i : Itv} {lo hi : Int} : i.within lo hi = true ↔ lo ≤ i.lo ∧ i.hi ≤ hi := by
  simp [Itv.within]

/-- An interval holding a value is nonempty. -/
theorem Itv.lo_le_hi {i : Itv} {z : Int} (h : i.mem z = true) : i.lo ≤ i.hi := by
  obtain ⟨h1, h2⟩ := Itv.mem_iff.mp h
  omega

theorem IntTy.ofShape?_self (t : IntTy) : IntTy.ofShape? t.bits t.signed = some t := by
  cases t <;> first | rfl | decide

theorem IntTy.ofShape?_some {b : Nat} {s : Bool} {t : IntTy} (h : IntTy.ofShape? b s = some t) :
    b = t.bits ∧ s = t.signed := by
  unfold IntTy.ofShape? at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hp.1.symm, hp.2.symm⟩

/-! ### An integer type's range -/

theorem IntTy.lo_of_unsigned {t : IntTy} (h : t.signed = false) : t.lo = 0 := by
  simp [IntTy.lo, h]

theorem IntTy.hi_of_unsigned {t : IntTy} (h : t.signed = false) : t.hi = ((2 ^ t.bits : Nat) : Int) - 1 := by
  simp [IntTy.hi, h]

theorem IntTy.lo_of_signed {t : IntTy} (h : t.signed = true) : t.lo = -((2 ^ (t.bits - 1) : Nat) : Int) := by
  simp [IntTy.lo, h]

theorem IntTy.hi_of_signed {t : IntTy} (h : t.signed = true) :
    t.hi = ((2 ^ (t.bits - 1) : Nat) : Int) - 1 := by
  simp [IntTy.hi, h]

/-- A signed T's m is -M - 1. -/
theorem IntTy.lo_eq_of_signed {t : IntTy} (h : t.signed = true) : t.lo = -t.hi - 1 := by
  rw [IntTy.lo_of_signed h, IntTy.hi_of_signed h]
  omega

theorem IntTy.lo_le_zero (t : IntTy) : t.lo ≤ 0 := by cases t <;> decide

theorem IntTy.zero_le_hi (t : IntTy) : 0 ≤ t.hi := by cases t <;> decide

theorem IntTy.bits_le (t : IntTy) : t.bits ≤ 64 := by cases t <;> decide

theorem IntTy.bits_pos (t : IntTy) : 0 < t.bits := by cases t <;> decide

/-- 2^K is twice 2^(K - 1). -/
theorem two_pow_bits (t : IntTy) : ((2 ^ t.bits : Nat) : Int) = 2 * ((2 ^ (t.bits - 1) : Nat) : Int) := by
  cases t <;> first | decide | rfl

theorem hi_lt_two_pow (t : IntTy) : t.hi < ((2 ^ t.bits : Nat) : Int) := by cases t <;> decide

theorem IntTy.mem_one (t : IntTy) : t.mem 1 = true := by
  cases t <;> first | decide | simp [IntTy.mem, IntTy.lo, IntTy.hi, IntTy.signed, IntTy.bits]

/-- The natural 2^n, as an integer, is the integer 2^n. -/
theorem natCast_two_pow (n : Nat) : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n :=
  Int.natCast_pow 2 n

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

theorem min_mem {t : IntTy} {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) :
    t.mem (min x y) = true := by
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨h3, h4⟩ := IntTy.mem_iff.mp hy
  rw [IntTy.mem_iff]
  constructor <;> omega

theorem max_mem {t : IntTy} {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) :
    t.mem (max x y) = true := by
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨h3, h4⟩ := IntTy.mem_iff.mp hy
  rw [IntTy.mem_iff]
  constructor <;> omega

theorem clampTo_mem (t : IntTy) (z : Int) : t.mem (clampTo t z) = true := by
  have h1 := IntTy.lo_le_zero t
  have h2 := IntTy.zero_le_hi t
  exact IntTy.mem_iff.mpr ⟨by unfold clampTo; omega, by unfold clampTo; omega⟩

/-! ## The operands a row decodes -/

/-- A row has a value only at operands it decodes, where its Domain holds,
and the value is its Result value there. -/
theorem ScalarRow.eval_some {row : ScalarRow} {o : Op} {targs : List Ty}
    {vs : List Owned} {v : Owned} (h : row.eval o targs vs = some v) :
    ∃ d, row.decode o targs vs = some d ∧ row.domain o d = true ∧ row.value o d = v := by
  unfold ScalarRow.eval at h
  cases hd : row.decode o targs vs with
  | none => simp [hd] at h
  | some d =>
    simp only [hd] at h
    split at h
    next hdom => exact ⟨d, rfl, hdom, Option.some.inj h⟩
    next => simp at h

theorem int1?_int {b : Nat} {s : Bool} {x' : Int} {t : IntTy} {x : Int}
    (h : int1? [.int b s x'] = some (t, x)) : [Owned.int b s x'] = [t.val x] ∧ t.mem x = true := by
  cases hs : IntTy.ofShape? b s with
  | none => simp [int1?, hs] at h
  | some t' =>
    obtain ⟨rfl, rfl⟩ := IntTy.ofShape?_some hs
    simp only [int1?, hs] at h
    split at h
    next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hc⟩
    next => simp at h

/-- One integer operand, in its type's range. -/
theorem int1?_some {vs : List Owned} {t : IntTy} {x : Int} (h : int1? vs = some (t, x)) :
    vs = [t.val x] ∧ t.mem x = true := by
  rcases vs with _ | ⟨v1, _ | ⟨v2, rest⟩⟩
  · simp [int1?] at h
  · cases v1 <;> first | exact int1?_int h | simp [int1?] at h
  · cases v1 <;> simp [int1?] at h

theorem int2?_int {b b' : Nat} {s s' : Bool} {x' y' : Int} {t : IntTy} {x y : Int}
    (h : int2? [.int b s x', .int b' s' y'] = some (t, x, y)) :
    [Owned.int b s x', .int b' s' y'] = [t.val x, t.val y] ∧ t.mem x = true ∧ t.mem y = true := by
  cases hs : IntTy.ofShape? b s with
  | none => simp [int2?, hs] at h
  | some t' =>
    obtain ⟨rfl, rfl⟩ := IntTy.ofShape?_some hs
    simp only [int2?, hs] at h
    split at h
    next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨rfl, rfl⟩, hx⟩, hy⟩ := hc
      exact ⟨rfl, hx, hy⟩
    next => simp at h

/-- Two integer operands of one type, each in its range. -/
theorem int2?_some {vs : List Owned} {t : IntTy} {x y : Int} (h : int2? vs = some (t, x, y)) :
    vs = [t.val x, t.val y] ∧ t.mem x = true ∧ t.mem y = true := by
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩
  · simp [int2?] at h
  · cases v1 <;> simp [int2?] at h
  · cases v1 <;> cases v2 <;> first | exact int2?_int h | simp [int2?] at h
  · cases v1 <;> cases v2 <;> simp [int2?] at h

theorem int2?_val {t : IntTy} {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) :
    int2? [t.val x, t.val y] = some (t, x, y) := by
  simp [int2?, IntTy.val, IntTy.ofShape?_self, hx, hy]

/-- One integer operand of a signed type, in its range. -/
theorem sint1?_some {vs : List Owned} {t : IntTy} {x : Int} (h : sint1? vs = some (t, x)) :
    vs = [t.val x] ∧ t.mem x = true ∧ t.signed = true := by
  unfold sint1? at h
  cases h1 : int1? vs with
  | none => simp [h1] at h
  | some d =>
    obtain ⟨t', x'⟩ := d
    simp only [h1] at h
    split at h
    next hs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hv, hm⟩ := int1?_some h1
      exact ⟨hv, hm, hs⟩
    next => simp at h

theorem intShift?_int {b b' : Nat} {s s' : Bool} {x' y' : Int} {t : IntTy} {x : Int} {k : Nat}
    (h : intShift? [.int b s x', .int b' s' y'] = some (t, x, k)) :
    [Owned.int b s x', .int b' s' y'] = [t.val x, IntTy.u32.val (k : Int)] ∧ t.mem x = true ∧
      IntTy.u32.mem (k : Int) = true := by
  by_cases hb : b' = 32
  · subst hb
    cases s'
    · cases hs : IntTy.ofShape? b s with
      | none => simp [intShift?, hs] at h
      | some t' =>
        obtain ⟨rfl, rfl⟩ := IntTy.ofShape?_some hs
        simp only [intShift?, hs] at h
        split at h
        next hc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hx, hy⟩ := hc
          have hy0 : 0 ≤ y' := by
            have h0 := (IntTy.mem_iff.mp hy).1
            simpa [IntTy.lo, IntTy.signed] using h0
          rw [Int.toNat_of_nonneg hy0]
          exact ⟨rfl, hx, hy⟩
        next => simp at h
    · simp [intShift?] at h
  · simp [intShift?, hb] at h

/-- An integer operand and a `u32` shift amount, each in its range. -/
theorem intShift?_some {vs : List Owned} {t : IntTy} {x : Int} {k : Nat}
    (h : intShift? vs = some (t, x, k)) :
    vs = [t.val x, IntTy.u32.val (k : Int)] ∧ t.mem x = true ∧ IntTy.u32.mem (k : Int) = true := by
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩
  · simp [intShift?] at h
  · cases v1 <;> simp [intShift?] at h
  · cases v1 <;> cases v2 <;> first | exact intShift?_int h | simp [intShift?] at h
  · cases v1 <;> cases v2 <;> simp [intShift?] at h

/-- The type of an integer value is the integer type of its width and
signedness. -/
theorem HasType.int_ty {inv : Inventory} {ty : Ty} {b : Nat} {s : Bool} {x : Int}
    (h : HasType inv ty (.int b s x)) : ty = .int b s := by
  cases h
  rfl

theorem OperandsTyped.int1 {inv : Inventory} {tys : List Ty} {t : IntTy} {x : Int}
    (h : OperandsTyped inv tys [t.val x]) : tys = [t.ty] := by
  obtain ⟨hl, hall⟩ := h
  rcases tys with _ | ⟨u, _ | ⟨_, _⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · have hu : u = .int t.bits t.signed := HasType.int_ty (hall (u, t.val x) (by simp))
    rw [hu]
    rfl
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

theorem OperandsTyped.int2 {inv : Inventory} {tys : List Ty} {t : IntTy} {x y : Int}
    (h : OperandsTyped inv tys [t.val x, t.val y]) : tys = [t.ty, t.ty] := by
  obtain ⟨hl, hall⟩ := h
  rcases tys with _ | ⟨u, _ | ⟨w, _ | ⟨_, _⟩⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · have hu : u = .int t.bits t.signed := HasType.int_ty (hall (u, t.val x) (by simp))
    have hw : w = .int t.bits t.signed := HasType.int_ty (hall (w, t.val y) (by simp))
    rw [hu, hw]
    rfl
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

theorem OperandsTyped.shift {inv : Inventory} {tys : List Ty} {t : IntTy} {x y : Int}
    (h : OperandsTyped inv tys [t.val x, IntTy.u32.val y]) : tys = [t.ty, Ty.u32] := by
  obtain ⟨hl, hall⟩ := h
  rcases tys with _ | ⟨u, _ | ⟨w, _ | ⟨_, _⟩⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · have hu : u = .int t.bits t.signed := HasType.int_ty (hall (u, t.val x) (by simp))
    have hw : w = .int 32 false := HasType.int_ty (hall (w, IntTy.u32.val y) (by simp))
    rw [hu, hw]
    rfl
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

theorem OperandsTyped.one {inv : Inventory} {tys : List Ty} {a : Owned} (h : OperandsTyped inv tys [a]) :
    ∃ t, tys = [t] := by
  obtain ⟨hl, _⟩ := h
  rcases tys with _ | ⟨u, _ | ⟨_, _⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · exact ⟨u, rfl⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

/-- The operand of an integer `reinterpret`, at its written pair. -/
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
              exact ⟨rfl, rfl, hm, hr⟩
            next => simp at hv
      | _ => simp [hp, intValueOf] at h
    · simp [hp] at h

/-- The integer type a step's facts read is its first operand's. -/
theorem FactCtx.intTy?_of_tys {c : FactCtx} {t : IntTy} {rest : List Ty} (h : c.tys = t.ty :: rest) :
    c.intTy? = some t := by
  simp [FactCtx.intTy?, h, IntTy.ty, NumTy.ofTy?, IntTy.ofShape?_self]

theorem atIntTy_of {c : FactCtx} {t : IntTy} (h : c.intTy? = some t) (k : IntTy → List ResultFact) :
    atIntTy c k = k t := by
  simp [atIntTy, h]

/-! ## What a fact's relation means -/

section Meaning

variable {inv : Inventory} {ctx : List Bound} {lay : Layouts}

/-- The integer a name of an environment holds, when it holds an integer. -/
def envInt (env : FactEnv) (x : String) : Option Int :=
  (List.lookup x env).bind fun p => (Val.ofOwned p.1).asInt

theorem envInt_cons_self (x : String) (w : Owned) (t : Ty) (env : FactEnv) :
    envInt ((x, w, t) :: env) x = (Val.ofOwned w).asInt := by
  simp [envInt, List.lookup]

theorem envInt_cons_ne {x y : String} (h : x ≠ y) (w : Owned) (t : Ty) (env : FactEnv) :
    envInt ((y, w, t) :: env) x = envInt env x := by
  have h2 : (x == y) = false := by simp [h]
  simp [envInt, List.lookup, h2]

theorem appEnv_one (t rt : Ty) (x r : Owned) : appEnv [t] [x] rt r = [("r", r, rt), ("a", x, t)] := rfl

theorem appEnv_two (t u rt : Ty) (x y r : Owned) :
    appEnv [t, u] [x, y] rt r = [("r", r, rt), ("a", x, t), ("b", y, u)] := rfl

/-- An application's result, when it is an integer. -/
theorem envInt_appEnv_r (tys : List Ty) (vs : List Owned) (rt : Ty) (t : IntTy) (z : Int) :
    envInt (appEnv tys vs rt (t.val z)) "r" = some z := by
  unfold appEnv
  rw [envInt_cons_self]
  rfl

theorem envInt_appEnv1_a (t rt : Ty) (s : IntTy) (x : Int) (r : Owned) :
    envInt (appEnv [t] [s.val x] rt r) "a" = some x := by
  rw [appEnv_one, envInt_cons_ne (x := "a") (y := "r") (by first | decide | simp), envInt_cons_self]
  rfl

theorem envInt_appEnv2_a (t u rt : Ty) (s : IntTy) (x : Int) (y r : Owned) :
    envInt (appEnv [t, u] [s.val x, y] rt r) "a" = some x := by
  rw [appEnv_two, envInt_cons_ne (x := "a") (y := "r") (by first | decide | simp), envInt_cons_self]
  rfl

theorem envInt_appEnv2_b (t u rt : Ty) (s : IntTy) (x : Owned) (y : Int) (r : Owned) :
    envInt (appEnv [t, u] [x, s.val y] rt r) "b" = some y := by
  rw [appEnv_two, envInt_cons_ne (x := "b") (y := "r") (by first | decide | simp),
    envInt_cons_ne (x := "b") (y := "a") (by first | decide | simp), envInt_cons_self]
  rfl

theorem factFrame_bound (env : FactEnv) : (factFrame inv ctx lay env).bound = [] := rfl

theorem factSetting_constant (x : String) : (factSetting inv ctx lay).constant x = none := rfl

end Meaning

/-- The root of a name in an environment's frame: the first entry of that
name, holding its value. -/
theorem factFrame_lookup {inv : Inventory} {ctx : List Bound} {lay : Layouts} (x : String) :
    ∀ env : FactEnv, (factFrame inv ctx lay env).lookup x =
      (List.lookup x env).map fun p =>
        ({ name := x, root := .binding ([], 0) x, held := .owned p.1, ty := p.2 } :
          RootEntry (factSetting inv ctx lay))
  | [] => rfl
  | (y, v, t) :: rest => by
    have ih := factFrame_lookup (inv := inv) (ctx := ctx) (lay := lay) x rest
    unfold RelFrame.lookup at ih ⊢
    show List.find? (fun e => e.name == x)
        ((⟨y, .binding ([], 0) y, .owned v, t⟩ : RootEntry (factSetting inv ctx lay)) ::
          (factFrame inv ctx lay rest).roots) = _
    first | rw [List.find?_cons] | simp only [List.find?]
    by_cases hxy : x = y
    · subst hxy
      simp [List.lookup]
    · have h1 : (y == x) = false := by simp [Ne.symm hxy]
      have h2 : (x == y) = false := by simp [hxy]
      simp only [h1, List.lookup, h2]
      exact ih

section Meaning

variable {inv : Inventory} {ctx : List Bound} {lay : Layouts}

/-- A read of a name in an environment's frame: the name's root, holding its
value. -/
theorem readAt_name_of {env : FactEnv} {x : String} {w : Owned} {t : Ty}
    (hx : List.lookup x env = some (w, t)) (b : Bool) :
    readAt (factSetting inv ctx lay) (factFrame inv ctx lay env) b (.name x) =
      some (.held (.binding ([], 0) x) (.owned w), t, false) := by
  have hl := factFrame_lookup (inv := inv) (ctx := ctx) (lay := lay) x env
  rw [hx] at hl
  have hb : List.lookup x (factFrame inv ctx lay env).bound = none := by
    first | rfl | simp [factFrame_bound]
  have hl' : (factFrame inv ctx lay env).lookup x =
      some ({ name := x, root := .binding ([], 0) x, held := .owned w, ty := t } :
        RootEntry (factSetting inv ctx lay)) := hl
  -- The two sides agree up to the setting's type of types, which `rfl`
  -- unfolds.
  first
  | (simp only [readAt, hb, hl']; done)
  | (simp only [readAt, hb, hl']; rfl)
  | (simp [readAt, hb, hl']; done)
  | (rw [readAt]; simp [hb, hl']; rfl)

/-- A name's value in an environment's frame. -/
theorem evalVal_name (env : FactEnv) (x : String) :
    evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) (.name x) =
      (List.lookup x env).map fun p => Val.ofOwned p.1 := by
  have hl := factFrame_lookup (inv := inv) (ctx := ctx) (lay := lay) x env
  have hb := factFrame_bound (inv := inv) (ctx := ctx) (lay := lay) env
  cases hk : List.lookup x env with
  | none =>
    rw [hk] at hl
    simp [evalVal, hb, hl, constRead, factSetting_constant]
  | some p =>
    rw [hk] at hl
    simp [evalVal, hb, hl]

theorem evalVal_name_int {env : FactEnv} {x : String} {z : Int} (h : envInt env x = some z) :
    evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) (.name x) = some (.int z) := by
  rw [evalVal_name]
  unfold envInt at h
  cases hk : List.lookup x env with
  | none => rw [hk] at h; simp at h
  | some p =>
    rw [hk] at h
    obtain ⟨w, t⟩ := p
    cases w with
    | int b s z' =>
      have hz : z' = z := by simpa [Val.ofOwned, Val.asInt] using h
      subst hz
      rfl
    | _ => simp [Val.ofOwned, Val.asInt] at h

end Meaning

/-- The integer value of a term built from integer literals, names, `+`, `-`
and `*`, each name read by `ρ`; none for any other term. A relation reads
these as mathematical integers [REL-2]. -/
def Term.arith (ρ : String → Option Int) : Term → Option Int
  | .lit _ _ z => some z
  | .name x => ρ x
  | .add a b => (Term.arith ρ a).bind fun x => (Term.arith ρ b).bind fun y => some (x + y)
  | .sub a b => (Term.arith ρ a).bind fun x => (Term.arith ρ b).bind fun y => some (x - y)
  | .mul a b => (Term.arith ρ a).bind fun x => (Term.arith ρ b).bind fun y => some (x * y)
  | _ => none

@[simp] theorem Term.arith_tK (ρ : String → Option Int) (z : Int) : (tK z).arith ρ = some z := by
  simp only [tK, Term.arith]

@[simp] theorem Term.arith_tR (ρ : String → Option Int) : tR.arith ρ = ρ "r" := by
  simp only [tR, Term.arith]

@[simp] theorem Term.arith_tOpd (ρ : String → Option Int) (i : Nat) : (tOpd i).arith ρ = ρ (opdName i) := by
  simp only [tOpd, Term.arith]

@[simp] theorem Term.arith_add (ρ : String → Option Int) (a b : Term) :
    (Term.add a b).arith ρ = (a.arith ρ).bind fun x => (b.arith ρ).bind fun y => some (x + y) := by
  simp only [Term.arith]

@[simp] theorem Term.arith_sub (ρ : String → Option Int) (a b : Term) :
    (Term.sub a b).arith ρ = (a.arith ρ).bind fun x => (b.arith ρ).bind fun y => some (x - y) := by
  simp only [Term.arith]

@[simp] theorem Term.arith_mul (ρ : String → Option Int) (a b : Term) :
    (Term.mul a b).arith ρ = (a.arith ρ).bind fun x => (b.arith ρ).bind fun y => some (x * y) := by
  simp only [Term.arith]

/-- A term of literals, names, `+`, `-` and `*` has the value `Term.arith`
gives it, its names read in the environment. -/
theorem evalVal_arith {inv : Inventory} {ctx : List Bound} {lay : Layouts} {env : FactEnv} :
    ∀ (t : Term) (z : Int), t.arith (envInt env) = some z →
      evalVal (factSetting inv ctx lay) (factFrame inv ctx lay env) t = some (.int z)
  | .lit _ _ z', z, h => by
    have hz : z' = z := by simpa [Term.arith] using h
    subst hz
    first | rfl | simp [evalVal]
  | .name x, z, h => by
    simp only [Term.arith] at h
    exact evalVal_name_int h
  | .add a b, z, h => by
    cases ha : a.arith (envInt env) with
    | none => rw [Term.arith_add, ha] at h; simp at h
    | some x =>
      cases hb : b.arith (envInt env) with
      | none => rw [Term.arith_add, ha, hb] at h; simp at h
      | some y =>
        rw [Term.arith_add, ha, hb] at h
        have hz : x + y = z := Option.some.inj h
        have iha := evalVal_arith (inv := inv) (ctx := ctx) (lay := lay) a x ha
        have ihb := evalVal_arith (inv := inv) (ctx := ctx) (lay := lay) b y hb
        simp [evalVal, iha, ihb, Val.asInt, hz]
  | .sub a b, z, h => by
    cases ha : a.arith (envInt env) with
    | none => rw [Term.arith_sub, ha] at h; simp at h
    | some x =>
      cases hb : b.arith (envInt env) with
      | none => rw [Term.arith_sub, ha, hb] at h; simp at h
      | some y =>
        rw [Term.arith_sub, ha, hb] at h
        have hz : x - y = z := Option.some.inj h
        have iha := evalVal_arith (inv := inv) (ctx := ctx) (lay := lay) a x ha
        have ihb := evalVal_arith (inv := inv) (ctx := ctx) (lay := lay) b y hb
        simp [evalVal, iha, ihb, Val.asInt, hz]
  | .mul a b, z, h => by
    cases ha : a.arith (envInt env) with
    | none => rw [Term.arith_mul, ha] at h; simp at h
    | some x =>
      cases hb : b.arith (envInt env) with
      | none => rw [Term.arith_mul, ha, hb] at h; simp at h
      | some y =>
        rw [Term.arith_mul, ha, hb] at h
        have hz : x * y = z := Option.some.inj h
        have iha := evalVal_arith (inv := inv) (ctx := ctx) (lay := lay) a x ha
        have ihb := evalVal_arith (inv := inv) (ctx := ctx) (lay := lay) b y hb
        simp [evalVal, iha, ihb, Val.asInt, hz]
  | .entry _, _, h => by simp [Term.arith] at h
  | .field .., _, h => by simp [Term.arith] at h
  | .payload .., _, h => by simp [Term.arith] at h
  | .deref _, _, h => by simp [Term.arith] at h
  | .index .., _, h => by simp [Term.arith] at h
  | .measure .., _, h => by simp [Term.arith] at h
  | .row .., _, h => by simp [Term.arith] at h

section Meaning

variable {inv : Inventory} {ctx : List Bound} {lay : Layouts}

/-- A comparison of two such terms is the comparison of their values. -/
theorem relHolds_cmp {env : FactEnv} {op : Cmp} {a b : Term} {x y : Int}
    (ha : a.arith (envInt env) = some x) (hb : b.arith (envInt env) = some y) :
    relHolds inv ctx lay env (.cmp op a b) ↔ op.eval x y = true := by
  have e1 := evalVal_arith (inv := inv) (ctx := ctx) (lay := lay) a x ha
  have e2 := evalVal_arith (inv := inv) (ctx := ctx) (lay := lay) b y hb
  unfold relHolds
  simp [evalRel, e1, e2]

theorem relHolds_le {env : FactEnv} {a b : Term} {x y : Int}
    (ha : a.arith (envInt env) = some x) (hb : b.arith (envInt env) = some y) :
    relHolds inv ctx lay env (rLe a b) ↔ x ≤ y := by
  unfold rLe
  rw [relHolds_cmp ha hb]
  simp [Cmp.eval]

theorem relHolds_eq {env : FactEnv} {a b : Term} {x y : Int}
    (ha : a.arith (envInt env) = some x) (hb : b.arith (envInt env) = some y) :
    relHolds inv ctx lay env (rEq a b) ↔ x = y := by
  unfold rEq
  rw [relHolds_cmp ha hb]
  simp [Cmp.eval]

/-- `x <= y` holds where both sides have values in that order; `simp` with
the environment's lemmas finds the values. -/
theorem relHolds_le_of {env : FactEnv} {a b : Term}
    (h : ∃ x y, a.arith (envInt env) = some x ∧ b.arith (envInt env) = some y ∧ x ≤ y) :
    relHolds inv ctx lay env (rLe a b) := by
  obtain ⟨x, y, ha, hb, hxy⟩ := h
  exact (relHolds_le ha hb).mpr hxy

theorem relHolds_eq_of {env : FactEnv} {a b : Term}
    (h : ∃ x y, a.arith (envInt env) = some x ∧ b.arith (envInt env) = some y ∧ x = y) :
    relHolds inv ctx lay env (rEq a b) := by
  obtain ⟨x, y, ha, hb, hxy⟩ := h
  exact (relHolds_eq ha hb).mpr hxy

theorem relHolds_and {env : FactEnv} {p q : Rel} :
    relHolds inv ctx lay env (rAnd p q) ↔ relHolds inv ctx lay env p ∧ relHolds inv ctx lay env q := by
  unfold relHolds rAnd
  cases hp : evalRel (factSetting inv ctx lay) (factFrame inv ctx lay env) p with
  | none => simp [evalRel, hp]
  | some x =>
    cases hq : evalRel (factSetting inv ctx lay) (factFrame inv ctx lay env) q with
    | none => simp [evalRel, hp, hq]
    | some y => simp [evalRel, hp, hq]

theorem ResultFact.holds_plain {r : Rel} {env : FactEnv} :
    (ResultFact.plain r).Holds inv ctx lay env ↔ relHolds inv ctx lay env r := by
  first | exact Iff.rfl | simp only [ResultFact.Holds]

theorem ResultFact.holds_whenC {c : Bool} {f : ResultFact} {env : FactEnv} :
    (ResultFact.whenC c f).Holds inv ctx lay env ↔ (c = true → f.Holds inv ctx lay env) := by
  first | exact Iff.rfl | simp only [ResultFact.Holds]

theorem ResultFact.holds_whenG {g : Rel} {f : ResultFact} {env : FactEnv} :
    (ResultFact.whenG g f).Holds inv ctx lay env ↔
      (relHolds inv ctx lay env g → f.Holds inv ctx lay env) := by
  first | exact Iff.rfl | simp only [ResultFact.Holds]

theorem intMax_le {a b c : Int} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c := by
  first | omega | (rw [Int.max_def]; split <;> omega)

theorem le_intMin {a b c : Int} (h1 : a ≤ b) (h2 : a ≤ c) : a ≤ min b c := by
  first | omega | (rw [Int.min_def]; split <;> omega)

/-! ## The interval facts of a hull -/

/-- The interval facts of [lo, hi] hold of a result of T in [lo, hi]. -/
theorem itvFacts_holds {env : FactEnv} {t : IntTy} {lo hi z : Int}
    (hr : envInt env "r" = some z) (hz : t.mem z = true) (hlo : lo ≤ z) (hhi : z ≤ hi) :
    ∀ f ∈ itvFacts t lo hi, f.Holds inv ctx lay env := by
  obtain ⟨hm1, hm2⟩ := IntTy.mem_iff.mp hz
  have hR : tR.arith (envInt env) = some z := (Term.arith_tR _).trans hr
  intro f hf
  unfold itvFacts at hf
  split at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ResultFact.holds_plain.mpr
        ((relHolds_le (Term.arith_tK _ (max lo t.lo)) hR).mpr (intMax_le hlo hm1))
    · exact ResultFact.holds_plain.mpr
        ((relHolds_le hR (Term.arith_tK _ (min hi t.hi))).mpr (le_intMin hhi hm2))
  · simp at hf

/-- The facts of a hull hold of a result of T in the hull. -/
theorem hullFacts_holds {env : FactEnv} {t : IntTy} {h : Option Itv} {z : Int}
    (hr : envInt env "r" = some z) (hz : t.mem z = true) (hin : ∀ i, h = some i → i.mem z = true) :
    ∀ f ∈ hullFacts t h, f.Holds inv ctx lay env := by
  cases h with
  | none => intro f hf; simp [hullFacts] at hf
  | some i =>
    obtain ⟨h1, h2⟩ := Itv.mem_iff.mp (hin i rfl)
    intro f hf
    exact itvFacts_holds hr hz h1 h2 f hf

/-- The facts of a hull published when a condition held hold of a result of
T in the hull wherever the condition holds. -/
theorem hullWhen_holds {env : FactEnv} {t : IntTy} {c : Bool} {h : Option Itv} {z : Int}
    (hr : envInt env "r" = some z) (hz : t.mem z = true)
    (hin : c = true → ∀ i, h = some i → i.mem z = true) :
    ∀ f ∈ hullWhen t c h, f.Holds inv ctx lay env := by
  intro f hf
  unfold hullWhen at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  exact ResultFact.holds_whenC.mpr fun hc => hullFacts_holds hr hz (hin hc) g hg

end Meaning

/-! ## wrap_T -/

/-- `emodNat` is the remainder `%` gives, modulo 2^K. -/
theorem emodNat_cast (t : IntTy) (z : Int) :
    ((emodNat z (2 ^ t.bits) : Nat) : Int) = z % ((2 ^ t.bits : Nat) : Int) := by
  unfold emodNat
  by_cases hz : 0 ≤ z
  · have e : ((z.toNat : Nat) : Int) = z := Int.toNat_of_nonneg hz
    rw [ite_eq_left hz]
    cases t <;> simp only [IntTy.bits, Nat.reducePow] <;> omega
  · have e : (((-z).toNat : Nat) : Int) = -z := Int.toNat_of_nonneg (by omega)
    rw [ite_eq_right hz]
    cases t <;> simp only [IntTy.bits, Nat.reducePow] <;> omega

/-- wrap_T(z) is r - 2^K where T is signed and r >= 2^(K - 1), r being z
modulo 2^K, and r otherwise. -/
theorem wrap_spec (t : IntTy) (z : Int) :
    (t.signed = true ∧ 2 ^ (t.bits - 1) ≤ emodNat z (2 ^ t.bits) ∧
        wrap t z = (emodNat z (2 ^ t.bits) : Int) - ((2 ^ t.bits : Nat) : Int)) ∨
      (¬(t.signed = true ∧ 2 ^ (t.bits - 1) ≤ emodNat z (2 ^ t.bits)) ∧
        wrap t z = (emodNat z (2 ^ t.bits) : Int)) := by
  by_cases h : t.signed = true ∧ 2 ^ (t.bits - 1) ≤ emodNat z (2 ^ t.bits)
  · refine Or.inl ⟨h.1, h.2, ?_⟩
    have hc : (t.signed && decide (2 ^ (t.bits - 1) ≤ emodNat z (2 ^ t.bits))) = true := by
      rw [h.1]
      first | exact decide_eq_true h.2 | simpa using h.2
    first | exact ite_eq_left hc | (unfold wrap; exact ite_eq_left hc)
  · refine Or.inr ⟨h, ?_⟩
    have hc : ¬(t.signed && decide (2 ^ (t.bits - 1) ≤ emodNat z (2 ^ t.bits))) = true := by
      intro hc
      apply h
      cases hs : t.signed
      · rw [hs] at hc
        simp at hc
      · rw [hs] at hc
        exact ⟨rfl, by simpa using hc⟩
    first | exact ite_eq_right hc | (unfold wrap; exact ite_eq_right hc)

/-- wrap_T(z) is a value of T. -/
theorem wrap_mem (t : IntTy) (z : Int) : t.mem (wrap t z) = true := by
  have e := emodNat_cast t z
  rw [IntTy.mem_iff]
  rcases wrap_spec t z with ⟨hs, hc, hw⟩ | ⟨hn, hw⟩
  · rw [hw]
    generalize emodNat z (2 ^ t.bits) = r at e hc ⊢
    cases t <;> simp [IntTy.bits, IntTy.signed, IntTy.lo, IntTy.hi] at e hs hc ⊢ <;> omega
  · rw [hw]
    generalize emodNat z (2 ^ t.bits) = r at e hn ⊢
    cases t <;> simp [IntTy.bits, IntTy.signed, IntTy.lo, IntTy.hi] at e hn ⊢ <;> omega

/-- wrap_T is the identity on T's range. -/
theorem wrap_of_mem {t : IntTy} {z : Int} (h : t.mem z = true) : wrap t z = z := by
  have e := emodNat_cast t z
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp h
  rcases wrap_spec t z with ⟨hs, hc, hw⟩ | ⟨hn, hw⟩
  · rw [hw]
    generalize emodNat z (2 ^ t.bits) = r at e hc ⊢
    cases t <;> simp [IntTy.bits, IntTy.signed, IntTy.lo, IntTy.hi] at e hs hc h1 h2 ⊢ <;> omega
  · rw [hw]
    generalize emodNat z (2 ^ t.bits) = r at e hn ⊢
    cases t <;> simp [IntTy.bits, IntTy.signed, IntTy.lo, IntTy.hi] at e hn h1 h2 ⊢ <;> omega

/-- wrap_T(z) is congruent to z modulo 2^K. -/
theorem wrap_emod (t : IntTy) (z : Int) :
    wrap t z % ((2 ^ t.bits : Nat) : Int) = z % ((2 ^ t.bits : Nat) : Int) := by
  have e := emodNat_cast t z
  unfold wrap
  generalize emodNat z (2 ^ t.bits) = r at e ⊢
  cases t <;> simp [IntTy.bits, IntTy.signed] at e ⊢ <;>
    first | omega | (split <;> omega)

/-- Integers congruent modulo 2^K wrap to one value. -/
theorem wrap_congr {t : IntTy} {z z' : Int}
    (h : z % ((2 ^ t.bits : Nat) : Int) = z' % ((2 ^ t.bits : Nat) : Int)) : wrap t z = wrap t z' := by
  have e := emodNat_cast t z
  have e' := emodNat_cast t z'
  unfold wrap
  generalize emodNat z (2 ^ t.bits) = r at e ⊢
  generalize emodNat z' (2 ^ t.bits) = r' at e' ⊢
  have hr : r = r' := by omega
  subst hr
  rfl

theorem wrap_add_wrap (t : IntTy) (x y : Int) : wrap t (wrap t x + y) = wrap t (x + y) := by
  apply wrap_congr
  rw [Int.add_emod, wrap_emod, ← Int.add_emod]

theorem wrap_add_wrap_right (t : IntTy) (x y : Int) : wrap t (x + wrap t y) = wrap t (x + y) := by
  apply wrap_congr
  rw [Int.add_emod, wrap_emod, ← Int.add_emod]

theorem wrap_mul_wrap (t : IntTy) (x y : Int) : wrap t (wrap t x * y) = wrap t (x * y) := by
  apply wrap_congr
  rw [Int.mul_emod, wrap_emod, ← Int.mul_emod]

theorem wrap_mul_wrap_right (t : IntTy) (x y : Int) : wrap t (x * wrap t y) = wrap t (x * y) := by
  apply wrap_congr
  rw [Int.mul_emod, wrap_emod, ← Int.mul_emod]

/-! ## Floor division by a positive divisor -/

theorem two_pow_pos_int (m : Nat) : (0 : Int) < ((2 ^ m : Nat) : Int) := by
  have := Nat.two_pow_pos m
  omega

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

/-- Floor division of a value of T by a positive divisor is a value of T. -/
theorem fdivNat_mem {t : IntTy} {x : Int} {d : Nat} (hx : t.mem x = true) (hd : 0 < d) :
    t.mem (fdivNat x d) = true := by
  rw [fdivNat_eq x hd]
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp hx
  have hl := IntTy.lo_le_zero t
  have hh := IntTy.zero_le_hi t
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

theorem mulhiValue_eq (t : IntTy) (a b : Int) : mulhiValue t a b = a * b / ((2 ^ t.bits : Nat) : Int) :=
  fdivNat_eq _ (Nat.two_pow_pos _)

/-- For a, b >= 0 with b in T, floor(a * b / 2^K) <= a. -/
theorem mulhi_le_left {t : IntTy} {x y : Int} (hx : 0 ≤ x) (hy : t.mem y = true) :
    mulhiValue t x y ≤ x := by
  rw [mulhiValue_eq]
  have hD := hi_lt_two_pow t
  obtain ⟨_, h2⟩ := IntTy.mem_iff.mp hy
  exact Int.ediv_le_of_le_mul (two_pow_pos_int _) (Int.mul_le_mul_of_nonneg_left (by omega) hx)

/-- floor(a * b / 2^K) is a value of T. -/
theorem mulhi_mem {t : IntTy} {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) :
    t.mem (mulhiValue t x y) = true := by
  obtain ⟨hx1, hx2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨hy1, hy2⟩ := IntTy.mem_iff.mp hy
  cases hs : t.signed
  · have hl := IntTy.lo_of_unsigned hs
    have h0x : 0 ≤ x := by omega
    have h0y : 0 ≤ y := by omega
    have e1 := mulhi_le_left h0x hy
    have e2 : 0 ≤ mulhiValue t x y := by
      rw [mulhiValue_eq]
      exact Int.ediv_nonneg (Int.mul_nonneg h0x h0y) (Int.le_of_lt (two_pow_pos_int _))
    exact IntTy.mem_iff.mpr ⟨by omega, by omega⟩
  · have hl := IntTy.lo_of_signed hs
    have hh := IntTy.hi_of_signed hs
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

/-! ## Bits -/

theorem popcountK_le : ∀ (k n : Nat), popcountK k n ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, n => by
    have := popcountK_le k (n / 2)
    have h2 : n % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [popcountK]
    omega

theorem ctzK_le : ∀ (k n : Nat), ctzK k n ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, n => by
    have := ctzK_le k (n / 2)
    simp only [ctzK]
    split <;> omega

theorem emodNat_lt (z : Int) {n : Nat} (hn : 0 < n) : emodNat z n < n := by
  unfold emodNat
  split
  · exact Nat.mod_lt _ hn
  · exact Nat.mod_lt _ hn

/-- A K-bit two's complement is below 2^K. -/
theorem twos_lt (t : IntTy) (z : Int) : twos t z < 2 ^ t.bits :=
  emodNat_lt z (Nat.two_pow_pos _)

/-! ## Monotone expressions and operand parts -/

/-- Setting one operand to a greater value makes no operand smaller. -/
theorem arg_set_mono : ∀ (base : List Int) (k i : Nat) (x y : Int), x ≤ y →
    arg (base.set k x) i ≤ arg (base.set k y) i
  | [], _, _, _, _, _ => by simp [arg]
  | _ :: _, 0, 0, _, _, h => by simpa [arg] using h
  | _ :: _, 0, _ + 1, _, _, _ => by simp [arg]
  | _ :: _, _ + 1, 0, _, _, _ => by simp [arg]
  | _ :: bs, k + 1, i + 1, x, y, h => by simpa [arg] using arg_set_mono bs k i x y h

/-- An expression nondecreasing in each operand whatever the others are is
monotone on any parts. -/
theorem MonotoneOnParts.of_le {g : List Int → Int} {parts : List (List Itv)}
    (h : ∀ (k : Nat) (base : List Int) (x y : Int), x ≤ y → g (base.set k x) ≤ g (base.set k y)) :
    MonotoneOnParts g parts :=
  fun k _ _ base _ _ _ => Or.inl fun x y _ _ hxy => h k base x y hxy

/-- a + b is monotone on any parts. -/
theorem monotoneOnParts_add (parts : List (List Itv)) :
    MonotoneOnParts (fun xs => arg xs 0 + arg xs 1) parts :=
  MonotoneOnParts.of_le fun k base x y h => by
    have h0 := arg_set_mono base k 0 x y h
    have h1 := arg_set_mono base k 1 x y h
    show arg (base.set k x) 0 + arg (base.set k x) 1 ≤ arg (base.set k y) 0 + arg (base.set k y) 1
    omega

/-- One operand's value drawn from its parts. -/
theorem inParts1 {ps : List Itv} {i : Itv} {x : Int} (hi : i ∈ ps) (hx : i.mem x = true) :
    InParts [ps] [x] := by
  refine ⟨rfl, ?_⟩
  intro p hp
  have hz : List.zip [x] [ps] = [(x, ps)] := rfl
  rw [hz, List.mem_singleton] at hp
  subst hp
  exact ⟨i, hi, hx⟩

/-- Two operands' values drawn from their parts. -/
theorem inParts2 {ps qs : List Itv} {i j : Itv} {x y : Int} (hi : i ∈ ps) (hj : j ∈ qs)
    (hx : i.mem x = true) (hy : j.mem y = true) : InParts [ps, qs] [x, y] := by
  refine ⟨rfl, ?_⟩
  intro p hp
  have hz : List.zip [x, y] [ps, qs] = [(x, ps), (y, qs)] := rfl
  rw [hz] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨i, hi, hx⟩
  · exact ⟨j, hj, hy⟩

/-- An interval that holds a value is a nonempty part. -/
theorem singleton_nonempty {I : Itv} {x : Int} (h : I.mem x = true) : ∀ j ∈ [I], j.lo ≤ j.hi := by
  intro j hj
  rw [List.mem_singleton] at hj
  subst hj
  exact Itv.lo_le_hi h

theorem parts_one_nonempty {ps : List Itv} (h : ∀ j ∈ ps, j.lo ≤ j.hi) : ∀ p ∈ [ps], ∀ j ∈ p, j.lo ≤ j.hi := by
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact h

theorem parts_two_nonempty {ps qs : List Itv} (h1 : ∀ j ∈ ps, j.lo ≤ j.hi) (h2 : ∀ j ∈ qs, j.lo ≤ j.hi) :
    ∀ p ∈ [ps, qs], ∀ j ∈ p, j.lo ≤ j.hi := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h1
  · exact h2

/-- A shift amount's interval, as the hulls read it, is nonempty. -/
theorem shiftItv_nonempty (t : IntTy) {J : Itv} {k : Int} (hk : J.mem k = true) :
    ∀ j ∈ [shiftItv t J], j.lo ≤ j.hi := by
  intro j hj
  rw [List.mem_singleton] at hj
  subst hj
  have h0 := Itv.lo_le_hi hk
  have hb := IntTy.bits_pos t
  unfold shiftItv
  split
  · exact h0
  · show (0 : Int) ≤ (t.bits : Int) - 1
    omega

/-- Two operands' intervals that hold their values are nonempty parts. -/
theorem parts2_nonempty {I J : Itv} {x y : Int} (hx : I.mem x = true) (hy : J.mem y = true) :
    ∀ p ∈ [[I], [J]], ∀ i ∈ p, i.lo ≤ i.hi :=
  parts_two_nonempty (singleton_nonempty hx) (singleton_nonempty hy)

/-- Each part of a sign split is nonempty. -/
theorem splitSigned_nonempty {I : Itv} (h : I.lo ≤ I.hi) : ∀ j ∈ splitSigned I, j.lo ≤ j.hi := by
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

/-! ### Products, absolute values and shifts, monotone over a part -/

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

/-! ### The hulls `CornerHullExact` gives -/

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

/-! ## `Bool` at a program's inventory -/

/-- A list's first element a predicate meets stays first after another list
is appended. -/
theorem find?_append_of_some {α : Type} {p : α → Bool} {a : α} (l₁ l₂ : List α)
    (h : l₁.find? p = some a) : (l₁ ++ l₂).find? p = some a := by
  rw [List.find?_append, h]
  rfl

/-- A prelude declaration is the one a program's inventory finds. -/
theorem Inventory.of_find?_prelude (own : List (String × Decl)) {n : String} {decl : Decl}
    (h : Prelude.decls.find? (fun x => x.1 == DeclId.prelude n) = some (DeclId.prelude n, decl)) :
    (Inventory.of own).find? (.prelude n) = some decl := by
  exact (congrArg (Option.map (·.2)) (find?_append_of_some _ _ (find?_append_of_some _ _ h))).trans rfl

/-- A declaration identity no row of the property table names. -/
theorem namedRow_none {d : DeclId} {cs : List CArg} (h : (namedRow d cs).isNone = true) :
    namedRow d cs = none := by
  cases hr : namedRow d cs with
  | none => rfl
  | some r => rw [hr] at h; cases h

/-- An enum no row of the property table names takes the enum row. -/
theorem rowOf_enum {inv : Inventory} {d : DeclId} {ts : List Ty} {cs : List CArg} {fas : List FnTy} {decl : Decl}
    (hn : namedRow d cs = none) (hf : inv.find? d = some decl) (hk : decl.kind = .enum) :
    (rowOf inv (.named d ts cs fas)).parts = .payloadFieldsOwned := by
  simp only [rowOf, hn, hf, classRow, hk] <;> rfl

/-- A prelude enum's variant with no payload field. -/
theorem hasType_tag (own : List (String × Decl)) {n : String} {decl : Decl} {tag : Nat} {v : Variant}
    (hd : Prelude.decls.find? (fun x => x.1 == DeclId.prelude n) = some (DeclId.prelude n, decl))
    (hn : namedRow (.prelude n) [] = none) (hk : decl.kind = .enum)
    (hv : (decl.variantsByTag (.prelude n))[tag]? = some v) (hfl : v.fields = []) :
    HasType (Inventory.of own) (Ty.prelude n) (tagValue tag) := by
  have hf := Inventory.of_find?_prelude own hd
  refine HasType.enum_ (.prelude n) [] [] [] decl tag v .nil hf (rowOf_enum hn hf hk) hv ?_
  rw [hfl]
  exact PartsTyped.nil

theorem prelude_bool : Prelude.decls.find? (fun x => x.1 == DeclId.prelude "Bool") =
    some (DeclId.prelude "Bool",
      { kind := .enum, variants := [{ name := "True" }, { name := "False" }] }) := by rfl

theorem namedRow_bool : namedRow (.prelude "Bool") [] = none :=
  namedRow_none (by decide +kernel)

/-- `True()` and `False()` are values of `Bool`. -/
theorem hasType_bool (own : List (String × Decl)) (b : Bool) :
    HasType (Inventory.of own) Ty.bool (Owned.bool b) := by
  cases b
  · exact hasType_tag own (tag := 0) prelude_bool namedRow_bool rfl rfl rfl
  · exact hasType_tag own (tag := 1) prelude_bool namedRow_bool rfl rfl rfl

/-! ## Two rows' facts -/

/-- `+` publishes r == a + b, which holds of its value. -/
theorem rowAdd_facts_sound : RowFactsSound rowAdd := by
  intro inv o targs tys rt lay c vs v hs _ _ _ hty hev f hf
  obtain ⟨_, hops, _⟩ := Op.select?_some hs
  have ho : o = .add := by simpa [rowAdd] using hops
  subst ho
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, _, _⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  have hv' : v = t.val (x + y) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int2 hty
  have hf' : f = .plain (rEq tR (.add (tOpd 0) (tOpd 1))) := by simpa [rowAdd] using hf
  subst hf'
  apply ResultFact.holds_plain.mpr
  refine relHolds_eq_of ⟨x + y, x + y, (Term.arith_tR _).trans (envInt_appEnv_r _ _ _ t (x + y)), ?_, rfl⟩
  simp [opdName, envInt_appEnv2_a, envInt_appEnv2_b]

/-- `+wrap` publishes, when the corner hull of a + b lies in T's range, that
hull and the differences r - a and r - b in b's and a's intervals. Where the
hull lies in the range, `CornerHullExact` puts a + b in it, so wrap_T(a + b)
is a + b. -/
theorem rowAddWrap_facts_sound (hc : CornerHullExact) : RowFactsSound rowAddWrap := by
  intro inv o targs tys rt lay c vs v _ hct _ hadm hty hev f hf
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, _, _⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  have hv' : v = t.val (wrap t (x + y)) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int2 hty
  have hti : c.intTy? = some t := FactCtx.intTy?_of_tys hct
  have hx0 : (iv c 0).mem x = true := hadm 0 t.bits t.signed x rfl
  have hy1 : (iv c 1).mem y = true := hadm 1 t.bits t.signed y rfl
  have hf' : f ∈ hullWhen t (hullWithin t (hull2 (· + ·) [iv c 0] [iv c 1])) (hull2 (· + ·) [iv c 0] [iv c 1]) ++
      [.whenC (hullWithin t (hull2 (· + ·) [iv c 0] [iv c 1]))
          (.plain (rLe (tK (iv c 1).lo) (.sub tR (tOpd 0)))),
        .whenC (hullWithin t (hull2 (· + ·) [iv c 0] [iv c 1]))
          (.plain (rLe (.sub tR (tOpd 0)) (tK (iv c 1).hi))),
        .whenC (hullWithin t (hull2 (· + ·) [iv c 0] [iv c 1]))
          (.plain (rLe (tK (iv c 0).lo) (.sub tR (tOpd 1)))),
        .whenC (hullWithin t (hull2 (· + ·) [iv c 0] [iv c 1]))
          (.plain (rLe (.sub tR (tOpd 1)) (tK (iv c 0).hi)))] := by
    have e : rowAddWrap.facts o c = addWrapFacts c := rfl
    rw [e, addWrapFacts, atIntTy_of hti] at hf
    exact hf
  generalize hH : hull2 (· + ·) [iv c 0] [iv c 1] = H at hf'
  have key : hullWithin t H = true → wrap t (x + y) = x + y ∧ ∀ i, H = some i → i.mem (x + y) = true := by
    intro hw
    cases H with
    | none => simp [hullWithin] at hw
    | some i =>
      have hm : i.mem (x + y) = true :=
        (hc (fun xs => arg xs 0 + arg xs 1) [[iv c 0], [iv c 1]] i (monotoneOnParts_add _)
          (parts2_nonempty hx0 hy1) hH).1 [x, y]
          (inParts2 (List.mem_singleton_self _) (List.mem_singleton_self _) hx0 hy1)
      obtain ⟨hw1, hw2⟩ := Itv.within_iff.mp (show i.within t.lo t.hi = true from hw)
      obtain ⟨hm1, hm2⟩ := Itv.mem_iff.mp hm
      have hmem : t.mem (x + y) = true := IntTy.mem_iff.mpr ⟨by omega, by omega⟩
      refine ⟨wrap_of_mem hmem, fun i' hi' => ?_⟩
      cases hi'
      exact hm
  have hr := envInt_appEnv_r [t.ty, t.ty] [t.val x, t.val y] rt t (wrap t (x + y))
  rcases List.mem_append.mp hf' with hf' | hf'
  · exact hullWhen_holds hr (wrap_mem t (x + y))
      (fun hw i hi => by rw [(key hw).1]; exact (key hw).2 i hi) f hf'
  · obtain ⟨hx1, hx2⟩ := Itv.mem_iff.mp hx0
    obtain ⟨hy1', hy2⟩ := Itv.mem_iff.mp hy1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl
    all_goals
      apply ResultFact.holds_whenC.mpr
      intro hw
      have hwr := (key hw).1
      apply ResultFact.holds_plain.mpr
      apply relHolds_le_of
      simp [hwr, opdName, envInt_appEnv_r, envInt_appEnv2_a, envInt_appEnv2_b] <;> omega

end Kernel
