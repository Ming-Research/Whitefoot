import Whitefoot.OpProof.Common

/-!
# The proofs of part L5: Result values and the NaN rule

The proofs of `ResultsInResultType` and `NanRuleAffectsOnlyNanBits` (item
863). `research/investigations/spec-redesign/LEAN-L5.md`, "The pieces of the
proofs", names the statements this file may take as premises; it takes none,
and reads `tableFixedNanBits`, which `OpStatements.lean` proves. The lemmas
are in the namespace `Values`, so that another piece's names do not meet
them:

- the values of a type: an integer in its range, a float's encoding below
  2^width (`hasType_int`, `hasType_float`, `hasType_of_isValueOf`), and the
  variants of the prelude's `Bool`, `Result`, `Overflow`, `DivError` and
  `NarrowError` at a program's inventory (`hasType_bool`, `hasType_ok`,
  `hasType_err`);
- the Result type each Operand types cell gives at the operand types of the
  values its row decodes;
- each integer row's value in its type's range; a bit row's value is
  `ofTwos`, a wrap, so in range whatever its bits;
- the rounding's bound: the significand `roundBinary` selects is below 2^p
  (`floorLog_below`, `roundBinary_m_lt`), so `roundBits` gives an encoding
  below 2^width (`roundBits_lt`) at any positive numerator and denominator;
- each float row's encoding below 2^width, and the conversions' values
  (`cvtValue_isValueOf`, `nearestValue_isValueOf`);
- each row's results typed (`RowResultsTyped`, `scalarRows_typed`), giving
  `resultsInResultType`;
- the NaN rule read only where a result is a NaN (`nanOnly_of_toBits`),
  giving with `tableFixedNanBits` `nanRuleAffectsOnlyNanBits`.
-/

namespace Kernel

namespace Values

/-! ## The values of a type -/

theorem IntTy.lo_of_unsigned {t : IntTy} (h : t.signed = false) : t.lo = 0 := by
  simp [IntTy.lo, h]

theorem IntTy.hi_of_unsigned {t : IntTy} (h : t.signed = false) : t.hi = ((2 ^ t.bits : Nat) : Int) - 1 := by
  simp [IntTy.hi, h]

theorem IntTy.lo_of_signed {t : IntTy} (h : t.signed = true) : t.lo = -((2 ^ (t.bits - 1) : Nat) : Int) := by
  simp [IntTy.lo, h]

theorem IntTy.hi_of_signed {t : IntTy} (h : t.signed = true) :
    t.hi = ((2 ^ (t.bits - 1) : Nat) : Int) - 1 := by
  simp [IntTy.hi, h]

/-- The natural 2^n, as an integer, is the integer 2^n. -/
theorem natCast_two_pow : ∀ n : Nat, ((2 ^ n : Nat) : Int) = (2 : Int) ^ n
  | 0 => by first | rfl | decide
  | n + 1 => by
    have ih := natCast_two_pow n
    first
      | exact Int.natCast_pow 2 (n + 1)
      | (rw [Nat.pow_succ, Int.pow_succ, ← ih]; omega)
      | (push_cast; try rfl; done)

/-- `inRange` bounds an integer above strictly by 2^(K - 1) or 2^K, where
the type's M is that power less one. -/
theorem inRange_of_mem {t : IntTy} {z : Int} (h : t.mem z = true) : inRange t.bits t.signed z = true := by
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp h
  have e1 := natCast_two_pow (t.bits - 1)
  have e2 := natCast_two_pow t.bits
  unfold inRange
  cases hs : t.signed
  · rw [IntTy.lo_of_unsigned hs] at h1
    rw [IntTy.hi_of_unsigned hs] at h2
    exact decide_eq_true ⟨by omega, by omega⟩
  · rw [IntTy.lo_of_signed hs] at h1
    rw [IntTy.hi_of_signed hs] at h2
    exact decide_eq_true ⟨by omega, by omega⟩

theorem hasType_int (inv : Inventory) {t : IntTy} {z : Int} (h : t.mem z = true) :
    HasType inv t.ty (t.val z) :=
  HasType.int t.bits t.signed z (inRange_of_mem h)

theorem FloatFmt.width_cases (f : FloatFmt) : f.width = 32 ∨ f.width = 64 := by
  cases f
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem hasType_float (inv : Inventory) {f : FloatFmt} {x : Nat} (h : x < 2 ^ f.width) :
    HasType inv f.ty (f.val x) :=
  HasType.float f.width x (FloatFmt.width_cases f) h

/-- A value of a numeric type, as `isValueOf` reads it, has the type. -/
theorem hasType_of_isValueOf (inv : Inventory) {d : NumTy} {a : Owned} (h : isValueOf d a = true) :
    HasType inv d.ty a := by
  cases d with
  | int t =>
    cases a with
    | int b s x =>
      simp only [isValueOf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hm⟩ := h
      exact hasType_int inv hm
    | _ => simp [isValueOf] at h
  | float f =>
    cases a with
    | float w x =>
      simp only [isValueOf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hx⟩ := h
      exact hasType_float inv hx
    | _ => simp [isValueOf] at h

theorem isValueOf_int {t : IntTy} {z : Int} (h : t.mem z = true) : isValueOf (.int t) (t.val z) = true := by
  simp [isValueOf, IntTy.val, h]

theorem isValueOf_float {f : FloatFmt} {x : Nat} (h : x < 2 ^ f.width) :
    isValueOf (.float f) (f.val x) = true := by
  simp [isValueOf, FloatFmt.val, h]

theorem FloatFmt.ofWidth?_some {b : Nat} {f : FloatFmt} (h : FloatFmt.ofWidth? b = some f) : f.width = b := by
  by_cases h32 : b = 32
  · subst h32
    simp only [FloatFmt.ofWidth?, Option.some.injEq] at h
    subst h
    rfl
  · by_cases h64 : b = 64
    · subst h64
      simp only [FloatFmt.ofWidth?, Option.some.injEq] at h
      subst h
      rfl
    · simp [FloatFmt.ofWidth?, h32, h64] at h

/-- The numeric type a type is, is that type. -/
theorem NumTy.ofTy?_ty {t : Ty} {d : NumTy} (h : NumTy.ofTy? t = some d) : d.ty = t := by
  cases t with
  | int b s =>
    cases hs : IntTy.ofShape? b s with
    | none => simp [NumTy.ofTy?, hs] at h
    | some it =>
      simp [NumTy.ofTy?, hs] at h
      subst h
      obtain ⟨rfl, rfl⟩ := IntTy.ofShape?_some hs
      rfl
  | float b =>
    cases hf : FloatFmt.ofWidth? b with
    | none => simp [NumTy.ofTy?, hf] at h
    | some g =>
      simp [NumTy.ofTy?, hf] at h
      subst h
      show Ty.float g.width = Ty.float b
      rw [FloatFmt.ofWidth?_some hf]
  | _ => simp [NumTy.ofTy?] at h

/-! ## The prelude's enums at a program's inventory -/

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

/-- A prelude declaration is the one a program's inventory finds. -/
theorem Inventory.of_find?_prelude (own : List (String × Decl)) {n : String} {decl : Decl}
    (h : Prelude.decls.find? (fun x => x.1 == DeclId.prelude n) = some (DeclId.prelude n, decl)) :
    (Inventory.of own).find? (.prelude n) = some decl := by
  first
    | exact (congrArg (Option.map (·.2)) (find?_append_of_some _ _ (find?_append_of_some _ _ h))).trans rfl
    | (simp only [Inventory.find?, Inventory.of]
       rw [find?_append_of_some _ _ (find?_append_of_some _ _ h)]
       rfl)
    | (simp only [Inventory.find?, Inventory.of, List.find?_append, h] <;> rfl)
    | simp [Inventory.find?, Inventory.of, List.find?_append, h]

/-- A declaration identity no row of the property table names. -/
theorem namedRow_none {d : DeclId} {cs : List CArg} (h : (namedRow d cs).isNone = true) :
    namedRow d cs = none := by
  cases hr : namedRow d cs with
  | none => rfl
  | some r => rw [hr] at h; cases h

/-- An enum no row of the property table names takes the enum row. -/
theorem rowOf_enum {inv : Inventory} {d : DeclId} {ts : List Ty} {cs : List CArg} {decl : Decl}
    (hn : namedRow d cs = none) (hf : inv.find? d = some decl) (hk : decl.kind = .enum) :
    (rowOf inv (.named d ts cs)).parts = .payloadFieldsOwned := by
  first
    | (simp only [rowOf, hn, hf, classRow, hk] <;> rfl)
    | simp [rowOf, hn, hf, classRow, hk, Rows.enum_]

/-- A prelude enum's variant with no payload field. -/
theorem hasType_tag (own : List (String × Decl)) {n : String} {decl : Decl} {tag : Nat} {v : Variant}
    (hd : Prelude.decls.find? (fun x => x.1 == DeclId.prelude n) = some (DeclId.prelude n, decl))
    (hn : namedRow (.prelude n) [] = none) (hk : decl.kind = .enum)
    (hv : decl.variants[tag]? = some v) (hfl : v.fields = []) :
    HasType (Inventory.of own) (Ty.prelude n) (tagValue tag) := by
  have hf := Inventory.of_find?_prelude own hd
  refine HasType.enum_ (.prelude n) [] [] decl tag v .nil hf (rowOf_enum hn hf hk) hv ?_
  rw [hfl]
  exact PartsTyped.nil

theorem prelude_bool : Prelude.decls.find? (fun x => x.1 == DeclId.prelude "Bool") =
    some (DeclId.prelude "Bool",
      { kind := .enum, variants := [{ name := "True" }, { name := "False" }] }) := by
  first | rfl | (simp [Prelude.decls]; done)

theorem prelude_result : Prelude.decls.find? (fun x => x.1 == DeclId.prelude "Result") =
    some (DeclId.prelude "Result",
      { kind := .enum, tparams := [.none, .none],
        variants := [{ name := "Ok", fields := [{ name := "value", ty := Ty.param 0 }] },
          { name := "Err", fields := [{ name := "error", ty := Ty.param 1 }] }] }) := by
  first | rfl | (simp [Prelude.decls]; done)

theorem prelude_overflow : Prelude.decls.find? (fun x => x.1 == DeclId.prelude "Overflow") =
    some (DeclId.prelude "Overflow", { kind := .enum, variants := [{ name := "Overflow" }] }) := by
  first | rfl | (simp [Prelude.decls]; done)

theorem prelude_divError : Prelude.decls.find? (fun x => x.1 == DeclId.prelude "DivError") =
    some (DeclId.prelude "DivError",
      { kind := .enum, variants := [{ name := "DivideByZero" }, { name := "DivOverflow" }] }) := by
  first | rfl | (simp [Prelude.decls]; done)

theorem prelude_narrowError : Prelude.decls.find? (fun x => x.1 == DeclId.prelude "NarrowError") =
    some (DeclId.prelude "NarrowError", { kind := .enum, variants := [{ name := "NarrowError" }] }) := by
  first | rfl | (simp [Prelude.decls]; done)

theorem namedRow_bool : namedRow (.prelude "Bool") [] = none := by
  first | exact namedRow_none (by decide +kernel) | rfl | (simp [namedRow]; done)

theorem namedRow_result : namedRow (.prelude "Result") [] = none := by
  first | exact namedRow_none (by decide +kernel) | rfl | (simp [namedRow]; done)

theorem namedRow_overflow : namedRow (.prelude "Overflow") [] = none := by
  first | exact namedRow_none (by decide +kernel) | rfl | (simp [namedRow]; done)

theorem namedRow_divError : namedRow (.prelude "DivError") [] = none := by
  first | exact namedRow_none (by decide +kernel) | rfl | (simp [namedRow]; done)

theorem namedRow_narrowError : namedRow (.prelude "NarrowError") [] = none := by
  first | exact namedRow_none (by decide +kernel) | rfl | (simp [namedRow]; done)

/-- `True()` and `False()` are values of `Bool`. -/
theorem hasType_bool (own : List (String × Decl)) (b : Bool) :
    HasType (Inventory.of own) Ty.bool (Owned.bool b) := by
  cases b
  · exact hasType_tag own (tag := 0) prelude_bool namedRow_bool rfl rfl rfl
  · exact hasType_tag own (tag := 1) prelude_bool namedRow_bool rfl rfl rfl

theorem hasType_overflow (own : List (String × Decl)) :
    HasType (Inventory.of own) Ty.overflow (tagValue 0) :=
  hasType_tag own prelude_overflow namedRow_overflow rfl rfl rfl

theorem hasType_divError (own : List (String × Decl)) {tag : Nat} (h : tag = 0 ∨ tag = 1) :
    HasType (Inventory.of own) Ty.divError (tagValue tag) := by
  rcases h with rfl | rfl
  · exact hasType_tag own prelude_divError namedRow_divError rfl rfl rfl
  · exact hasType_tag own prelude_divError namedRow_divError rfl rfl rfl

theorem hasType_narrowError (own : List (String × Decl)) :
    HasType (Inventory.of own) Ty.narrowError (tagValue 0) :=
  hasType_tag own prelude_narrowError namedRow_narrowError rfl rfl rfl

/-- A variant of `Result<T, E>` holding one payload field of the type its
type parameter's argument gives. -/
theorem hasType_result_variant (own : List (String × Decl)) {t e : Ty} {tag k : Nat} {name fname : String}
    {z : Owned}
    (hv : [({ name := "Ok", fields := [{ name := "value", ty := Ty.param 0 }] } : Variant),
        { name := "Err", fields := [{ name := "error", ty := Ty.param 1 }] }][tag]? =
      some { name := name, fields := [{ name := fname, ty := Ty.param k }] })
    (hz : HasType (Inventory.of own) ([t, e].getD k (.param k)) z) :
    HasType (Inventory.of own) (Ty.result t e) (.agg false tag (.full z .nil)) := by
  have hf := Inventory.of_find?_prelude own prelude_result
  refine HasType.enum_ (.prelude "Result") [t, e] [] _ tag _ (.full z .nil) hf
    (rowOf_enum namedRow_result hf rfl) hv ?_
  have hp : PartsTyped (Inventory.of own) [[t, e].getD k (.param k)] (.full z .nil) :=
    PartsTyped.cons _ [] z .nil hz PartsTyped.nil
  first
    | exact hp
    | (simp only [List.map, Ty.subst]; exact hp)
    | simpa [Ty.subst] using hp

/-- `Ok(value: z)` is a value of `Result<T, E>` where z is a value of T. -/
theorem hasType_ok (own : List (String × Decl)) {t e : Ty} {z : Owned} (h : HasType (Inventory.of own) t z) :
    HasType (Inventory.of own) (Ty.result t e) (okValue z) :=
  hasType_result_variant own (tag := 0) (k := 0) rfl h

/-- `Err(error: z)` is a value of `Result<T, E>` where z is a value of E. -/
theorem hasType_err (own : List (String × Decl)) {t e : Ty} {z : Owned} (h : HasType (Inventory.of own) e z) :
    HasType (Inventory.of own) (Ty.result t e) (errValue z) :=
  hasType_result_variant own (tag := 1) (k := 1) rfl h

/-! ## The Result type an Operand types cell gives -/

theorem admitsInt2_rt {res : Ty → Ty} {inv : Inventory} {o : Op} {targs : List Ty} {t rt : Ty}
    (h : admitsInt2 res inv [] o targs [t, t] = some rt) : rt = res t := by
  simp only [admitsInt2] at h
  split at h <;> first | exact (Option.some.inj h).symm | simp at h

theorem admitsInt1_rt {res : Ty → Ty} {inv : Inventory} {o : Op} {targs : List Ty} {t rt : Ty}
    (h : admitsInt1 res inv [] o targs [t] = some rt) : rt = res t := by
  simp only [admitsInt1] at h
  split at h <;> first | exact (Option.some.inj h).symm | simp at h

theorem admitsSigned1_rt {res : Ty → Ty} {inv : Inventory} {o : Op} {targs : List Ty} {t rt : Ty}
    (h : admitsSigned1 res inv [] o targs [t] = some rt) : rt = res t := by
  simp only [admitsSigned1] at h
  split at h <;> first | exact (Option.some.inj h).symm | simp at h

theorem admitsShift_rt {res : Ty → Ty} {inv : Inventory} {o : Op} {targs : List Ty} {t u rt : Ty}
    (h : admitsShift res inv [] o targs [t, u] = some rt) : rt = res t := by
  simp only [admitsShift] at h
  split at h <;> first | exact (Option.some.inj h).symm | simp at h

theorem admitsFloat_rt {k : Nat} {res : Ty → Ty} {inv : Inventory} {o : Op} {targs : List Ty} {t : Ty}
    {ts : List Ty} {rt : Ty} (h : admitsFloat k res inv [] o targs (t :: ts) = some rt) : rt = res t := by
  simp only [admitsFloat] at h
  split at h <;> first | exact (Option.some.inj h).symm | simp at h

theorem admitsBool_rt {k : Nat} {inv : Inventory} {o : Op} {targs tys : List Ty} {rt : Ty}
    (h : admitsBool k inv [] o targs tys = some rt) : rt = Ty.bool := by
  simp only [admitsBool] at h
  split at h <;> first | exact (Option.some.inj h).symm | simp at h

theorem admitsEq_rt {inv : Inventory} {o : Op} {targs tys : List Ty} {rt : Ty}
    (h : admitsEq inv [] o targs tys = some rt) : rt = Ty.bool := by
  rcases tys with _ | ⟨t, _ | ⟨u, _ | ⟨_, _⟩⟩⟩
  · simp [admitsEq] at h
  · simp [admitsEq] at h
  · simp only [admitsEq] at h
    split at h <;> first | exact (Option.some.inj h).symm | simp at h
  · simp [admitsEq] at h

theorem admitsBswap_rt {inv : Inventory} {o : Op} {targs : List Ty} {b : Nat} {s : Bool} {rt : Ty}
    (h : admitsBswap inv [] o targs [.int b s] = some rt) : rt = .int b s := by
  simp only [admitsBswap] at h
  split at h <;> first | exact (Option.some.inj h).symm | simp at h

theorem admitsConv_rt {sel : List Bound → Op → List Ty → Bool} {inv : Inventory} {o : Op} {ts td t rt : Ty}
    (h : admitsConv sel inv [] o [ts, td] [t] = some rt) : rt = td := by
  simp only [admitsConv] at h
  split at h <;> first | exact (Option.some.inj h).symm | simp at h

theorem admitsAnyConv_rt {pairOk : NumTy → NumTy → Bool} {res : Ty → Ty} {inv : Inventory} {o : Op}
    {ts td t rt : Ty} (h : admitsAnyConv pairOk res inv [] o [ts, td] [t] = some rt) : rt = res td := by
  simp only [admitsAnyConv] at h
  split at h <;> first | exact (Option.some.inj h).symm | simp at h

/-! ## The operands a row decodes, and their types -/

theorem HasType.float_ty {inv : Inventory} {ty : Ty} {w x : Nat} (h : HasType inv ty (.float w x)) :
    ty = .float w := by
  cases h
  rfl

theorem OperandsTyped.one {inv : Inventory} {tys : List Ty} {a : Owned} (h : OperandsTyped inv tys [a]) :
    ∃ t, tys = [t] := by
  obtain ⟨hl, _⟩ := h
  rcases tys with _ | ⟨u, _ | ⟨_, _⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · exact ⟨u, rfl⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

theorem OperandsTyped.flt1 {inv : Inventory} {tys : List Ty} {f : FloatFmt} {x : Nat}
    (h : OperandsTyped inv tys [f.val x]) : tys = [f.ty] := by
  obtain ⟨hl, hall⟩ := h
  rcases tys with _ | ⟨u, _ | ⟨_, _⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · have hu : u = .float f.width := HasType.float_ty (hall (u, f.val x) (by simp))
    rw [hu]
    rfl
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

theorem OperandsTyped.flt2 {inv : Inventory} {tys : List Ty} {f : FloatFmt} {x y : Nat}
    (h : OperandsTyped inv tys [f.val x, f.val y]) : tys = [f.ty, f.ty] := by
  obtain ⟨hl, hall⟩ := h
  rcases tys with _ | ⟨u, _ | ⟨w, _ | ⟨_, _⟩⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · have hu : u = .float f.width := HasType.float_ty (hall (u, f.val x) (by simp))
    have hw : w = .float f.width := HasType.float_ty (hall (w, f.val y) (by simp))
    rw [hu, hw]
    rfl
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

theorem OperandsTyped.flt3 {inv : Inventory} {tys : List Ty} {f : FloatFmt} {x y z : Nat}
    (h : OperandsTyped inv tys [f.val x, f.val y, f.val z]) : tys = [f.ty, f.ty, f.ty] := by
  obtain ⟨hl, hall⟩ := h
  rcases tys with _ | ⟨u, _ | ⟨w, _ | ⟨w', _ | ⟨_, _⟩⟩⟩⟩
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · simp only [List.length_cons, List.length_nil] at hl <;> omega
  · have hu : u = .float f.width := HasType.float_ty (hall (u, f.val x) (by simp))
    have hw : w = .float f.width := HasType.float_ty (hall (w, f.val y) (by simp))
    have hw' : w' = .float f.width := HasType.float_ty (hall (w', f.val z) (by simp))
    rw [hu, hw, hw']
    rfl
  · simp only [List.length_cons, List.length_nil] at hl <;> omega

/-- One float operand of a float type. -/
theorem flt1?_some {vs : List Owned} {f : FloatFmt} {x : Nat} (h : flt1? vs = some (f, x)) :
    vs = [f.val x] ∧ x < 2 ^ f.width := by
  rcases vs with _ | ⟨v1, _ | ⟨v2, rest⟩⟩
  · simp [flt1?] at h
  · cases v1 with
    | float w x' =>
      cases hf : FloatFmt.ofWidth? w with
      | none => simp [flt1?, hf] at h
      | some g =>
        have hw := FloatFmt.ofWidth?_some hf
        simp only [flt1?, hf] at h
        split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          subst hw
          exact ⟨rfl, hc⟩
        · simp at h
    | _ => simp [flt1?] at h
  · cases v1 <;> simp [flt1?] at h

/-- Two float operands of one float type. -/
theorem flt2?_some {vs : List Owned} {f : FloatFmt} {x y : Nat} (h : flt2? vs = some (f, x, y)) :
    vs = [f.val x, f.val y] ∧ x < 2 ^ f.width ∧ y < 2 ^ f.width := by
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩
  · simp [flt2?] at h
  · cases v1 <;> simp [flt2?] at h
  · cases v1 with
    | float w x' =>
      cases v2 with
      | float w' y' =>
        cases hf : FloatFmt.ofWidth? w with
        | none => simp [flt2?, hf] at h
        | some g =>
          have hw := FloatFmt.ofWidth?_some hf
          simp only [flt2?, hf] at h
          split at h
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨rfl, hx⟩, hy⟩ := hc
            subst hw
            exact ⟨rfl, hx, hy⟩
          · simp at h
      | _ => simp [flt2?] at h
    | _ => cases v2 <;> simp [flt2?] at h
  · cases v1 <;> cases v2 <;> simp [flt2?] at h

/-- Three float operands of one float type. -/
theorem flt3?_some {vs : List Owned} {f : FloatFmt} {x y z : Nat} (h : flt3? vs = some (f, x, y, z)) :
    vs = [f.val x, f.val y, f.val z] ∧ x < 2 ^ f.width ∧ y < 2 ^ f.width ∧ z < 2 ^ f.width := by
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, rest⟩⟩⟩⟩
  · simp [flt3?] at h
  · cases v1 <;> simp [flt3?] at h
  · cases v1 <;> cases v2 <;> simp [flt3?] at h
  · cases v1 with
    | float w x' =>
      cases v2 with
      | float w' y' =>
        cases v3 with
        | float w'' z' =>
          cases hf : FloatFmt.ofWidth? w with
          | none => simp [flt3?, hf] at h
          | some g =>
            have hw := FloatFmt.ofWidth?_some hf
            simp only [flt3?, hf] at h
            split at h
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨⟨rfl, rfl⟩, hx⟩, hy⟩, hz⟩ := hc
              subst hw
              exact ⟨rfl, hx, hy, hz⟩
            · simp at h
        | _ => simp [flt3?] at h
      | _ => cases v3 <;> simp [flt3?] at h
    | _ => cases v2 <;> cases v3 <;> simp [flt3?] at h
  · cases v1 <;> cases v2 <;> cases v3 <;> simp [flt3?] at h

/-- A written numeric pair `<Src, Dst>`. -/
theorem numPair?_some {targs : List Ty} {s d : NumTy} (h : numPair? targs = some (s, d)) :
    ∃ ts td, targs = [ts, td] ∧ NumTy.ofTy? ts = some s ∧ NumTy.ofTy? td = some d := by
  rcases targs with _ | ⟨ts, _ | ⟨td, _ | ⟨_, _⟩⟩⟩
  · simp [numPair?] at h
  · simp [numPair?] at h
  · refine ⟨ts, td, rfl, ?_⟩
    cases h1 : NumTy.ofTy? ts with
    | none => simp [numPair?, h1] at h
    | some a =>
      cases h2 : NumTy.ofTy? td with
      | none => simp [numPair?, h1, h2] at h
      | some b =>
        simp only [numPair?, h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
  · simp [numPair?] at h

/-- A written pair of integer types `<Src, Dst>`. -/
theorem intPair?_some {targs : List Ty} {s d : IntTy} (h : intPair? targs = some (s, d)) :
    ∃ ts td, targs = [ts, td] ∧ NumTy.ofTy? ts = some (.int s) ∧ NumTy.ofTy? td = some (.int d) := by
  rcases targs with _ | ⟨ts, _ | ⟨td, _ | ⟨_, _⟩⟩⟩
  · simp [intPair?] at h
  · simp [intPair?] at h
  · refine ⟨ts, td, rfl, ?_⟩
    cases h1 : NumTy.ofTy? ts with
    | none => simp [intPair?, h1] at h
    | some a =>
      cases h2 : NumTy.ofTy? td with
      | none => simp [intPair?, h1, h2] at h
      | some b =>
        cases a <;> cases b <;> simp [intPair?, h1, h2] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
  · simp [intPair?] at h

/-- A conversion's operand at its written pair. -/
theorem decodeConv_some {targs : List Ty} {vs : List Owned} {s d : NumTy} {a : Owned}
    (h : decodeConv targs vs = some (s, d, a)) :
    ∃ ts td, targs = [ts, td] ∧ NumTy.ofTy? ts = some s ∧ NumTy.ofTy? td = some d ∧ vs = [a] ∧
      isValueOf s a = true := by
  cases hp : numPair? targs with
  | none => simp [decodeConv, hp] at h
  | some p =>
    obtain ⟨s', d'⟩ := p
    rcases vs with _ | ⟨a', _ | ⟨_, _⟩⟩
    · simp [decodeConv, hp] at h
    · by_cases hv : isValueOf s' a' = true
      · simp [decodeConv, hp, hv] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨ts, td, rfl, h1, h2⟩ := numPair?_some hp
        exact ⟨ts, td, rfl, h1, h2, rfl, hv⟩
      · simp [decodeConv, hp, hv] at h
    · simp [decodeConv, hp] at h

/-- An integer value of an integer type. -/
theorem intValueOf_some {t : IntTy} {a : Owned} {x : Int} (h : intValueOf t a = some x) :
    a = t.val x ∧ t.mem x = true := by
  cases a with
  | int b s x' =>
    simp only [intValueOf] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, hm⟩ := hc
      exact ⟨rfl, hm⟩
    · simp at h
  | _ => simp [intValueOf] at h

/-! ## The integer rows' values in their type's range -/

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  first | exact Nat.two_pow_pos k | exact Nat.pos_pow_of_pos k (by decide) | exact Nat.pow_pos (by decide)

theorem IntTy.lo_le_zero (t : IntTy) : t.lo ≤ 0 := by
  cases t <;> simp [IntTy.lo, IntTy.signed, IntTy.bits] <;> omega

theorem IntTy.zero_le_hi (t : IntTy) : 0 ≤ t.hi := by
  cases t <;> simp [IntTy.hi, IntTy.signed, IntTy.bits] <;> omega

theorem IntTy.lo_unsigned {t : IntTy} (h : t.signed = false) : t.lo = 0 := by
  simp [IntTy.lo, h]

theorem IntTy.lo_signed {t : IntTy} (h : t.signed = true) : t.lo ≤ -2 := by
  cases t <;> simp [IntTy.lo, IntTy.signed, IntTy.bits] at h ⊢ <;> omega

theorem IntTy.hi_signed {t : IntTy} (h : t.signed = true) : t.hi = -t.lo - 1 := by
  cases t <;> simp [IntTy.lo, IntTy.hi, IntTy.signed, IntTy.bits] at h ⊢ <;> omega

theorem IntTy.bits_le (t : IntTy) : t.bits ≤ 64 := by
  cases t <;> decide

theorem IntTy.mem_of_le {t : IntTy} {z : Int} (h1 : t.lo ≤ z) (h2 : z ≤ t.hi) : t.mem z = true :=
  IntTy.mem_iff.mpr ⟨h1, h2⟩

theorem clampTo_mem (t : IntTy) (z : Int) : t.mem (clampTo t z) = true := by
  have h1 := IntTy.lo_le_zero t
  have h2 := IntTy.zero_le_hi t
  rw [IntTy.mem_iff]
  unfold clampTo
  constructor <;> first | omega | (simp only [Int.max_def, Int.min_def]; split <;> split <;> omega)

theorem min_mem {t : IntTy} {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) :
    t.mem (min x y) = true := by
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨h3, h4⟩ := IntTy.mem_iff.mp hy
  rw [IntTy.mem_iff]
  constructor <;> first | omega | (simp only [Int.min_def]; split <;> omega)

theorem max_mem {t : IntTy} {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) :
    t.mem (max x y) = true := by
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp hx
  obtain ⟨h3, h4⟩ := IntTy.mem_iff.mp hy
  rw [IntTy.mem_iff]
  constructor <;> first | omega | (simp only [Int.max_def]; split <;> omega)

theorem inot_mem {t : IntTy} {x : Int} (hx : t.mem x = true) : t.mem (t.hi + t.lo - x) = true := by
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp hx
  exact IntTy.mem_of_le (by omega) (by omega)

/-- The value of `ineg` and `iabs`, and of any other family `unaryValue`
reads as 0, where the Domain a != m holds. -/
theorem unaryValue_mem {t : IntTy} {a : Int} (o : Op) (hs : t.signed = true) (ha : t.mem a = true)
    (hd : unaryDomain t a = true) : t.mem (unaryValue o a) = true := by
  have hhi := IntTy.hi_signed hs
  have h1 := IntTy.lo_le_zero t
  have hne : a ≠ t.lo := by simpa [unaryDomain] using hd
  obtain ⟨ha1, ha2⟩ := IntTy.mem_iff.mp ha
  rw [IntTy.mem_iff]
  have hv : unaryValue o a = -a ∨ unaryValue o a = (a.natAbs : Int) ∨ unaryValue o a = 0 := by
    cases o <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  rcases hv with hv | hv | hv <;> rw [hv] <;> omega

/-- The value of `/`, the quotient truncated toward zero, where its Domain
holds. -/
theorem divValue_mem {t : IntTy} {a b : Int} (hd : divDomain t a b = true) (ha : t.mem a = true)
    (hb : t.mem b = true) : t.mem (divValue a b) = true := by
  have hb0 : b ≠ 0 := by intro h; simp [divDomain, h] at hd
  have hov : t.signed = true → a ≠ t.lo ∨ b ≠ -1 := by
    intro hs
    by_cases h1 : a = t.lo
    · by_cases h2 : b = -1
      · simp [divDomain, hs, h1, h2] at hd
      · exact Or.inr h2
    · exact Or.inl h1
  have hQA := Nat.div_le_self a.natAbs b.natAbs
  have hQ12 : (b.natAbs = 1 ∧ a.natAbs / b.natAbs = a.natAbs) ∨
      (2 ≤ b.natAbs ∧ 2 * (a.natAbs / b.natAbs) ≤ a.natAbs) := by
    rcases Nat.lt_or_ge b.natAbs 2 with h | h
    · have h1 : b.natAbs = 1 := by omega
      exact Or.inl ⟨h1, by rw [h1, Nat.div_one]⟩
    · refine Or.inr ⟨h, ?_⟩
      have h3 : b.natAbs * (a.natAbs / b.natAbs) ≤ a.natAbs := by
        first | exact Nat.mul_div_le _ _ | (rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
      exact Nat.le_trans (Nat.mul_le_mul_right _ h) h3
  obtain ⟨ha1, ha2⟩ := IntTy.mem_iff.mp ha
  obtain ⟨hb1, hb2⟩ := IntTy.mem_iff.mp hb
  have h1 := IntTy.lo_le_zero t
  have h2 := IntTy.zero_le_hi t
  rw [IntTy.mem_iff]
  simp only [divValue, tquot]
  generalize a.natAbs / b.natAbs = Q at hQA hQ12 ⊢
  cases hs : t.signed
  · have hlo : t.lo = 0 := IntTy.lo_unsigned hs
    by_cases ha0 : a < 0 <;> by_cases hb0' : b < 0 <;> simp [ha0, hb0'] <;> omega
  · have hhi := IntTy.hi_signed hs
    have hlo := IntTy.lo_signed hs
    have hov' := hov hs
    by_cases ha0 : a < 0 <;> by_cases hb0' : b < 0 <;> simp [ha0, hb0'] <;> omega

/-- Two decided propositions' Booleans are equal exactly when the
propositions are. -/
theorem beq_decide_iff {p q : Prop} [Decidable p] [Decidable q] :
    (decide p == decide q) = true ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- The remainder a - b * q, q the quotient truncated toward zero, has a's
sign and lies between 0 and a. -/
theorem remValue_sign {a b : Int} :
    (0 ≤ a → 0 ≤ remValue a b ∧ remValue a b ≤ a) ∧ (a < 0 → a ≤ remValue a b ∧ remValue a b ≤ 0) := by
  have hdm := Nat.div_add_mod a.natAbs b.natAbs
  simp only [remValue, divValue, tquot]
  generalize a.natAbs / b.natAbs = Q at hdm ⊢
  generalize a.natAbs % b.natAbs = R at hdm
  have hX : (0 ≤ b ∧ b * (Q : Int) = ((b.natAbs * Q : Nat) : Int)) ∨
      (b < 0 ∧ b * (Q : Int) = -((b.natAbs * Q : Nat) : Int)) := by
    rcases Int.natAbs_eq b with h | h
    · refine Or.inl ⟨by omega, ?_⟩
      calc b * (Q : Int) = (b.natAbs : Int) * (Q : Int) := by rw [← h]
        _ = ((b.natAbs * Q : Nat) : Int) := by first | exact (Int.natCast_mul _ _).symm | simp | norm_cast
    · by_cases hb : b = 0
      · subst hb
        refine Or.inl ⟨Int.le_refl 0, ?_⟩
        simp
      · refine Or.inr ⟨by omega, ?_⟩
        calc b * (Q : Int) = -(b.natAbs : Int) * (Q : Int) := by rw [← h]
          _ = -((b.natAbs * Q : Nat) : Int) := by first | simp [Int.neg_mul] | (push_cast; rw [Int.neg_mul])
  generalize b.natAbs * Q = P at hdm hX
  have hA := Int.natAbs_eq a
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  all_goals
    split
    · rename_i hc
      have hc' := beq_decide_iff.mp hc
      omega
    · rename_i hc
      have hc' : ¬(a < 0 ↔ b < 0) := fun h => hc (beq_decide_iff.mpr h)
      rw [Int.mul_neg]
      omega

theorem remValue_mem {t : IntTy} {a b : Int} (ha : t.mem a = true) : t.mem (remValue a b) = true := by
  have h1 := IntTy.lo_le_zero t
  have h2 := IntTy.zero_le_hi t
  obtain ⟨ha1, ha2⟩ := IntTy.mem_iff.mp ha
  rw [IntTy.mem_iff]
  by_cases h : 0 ≤ a
  · have := (remValue_sign (a := a) (b := b)).1 h; omega
  · have := (remValue_sign (a := a) (b := b)).2 (by omega); omega

/-- An exact row's value of two integer operands, where its Domain holds. -/
theorem exactValue_mem {o : Op} {t : IntTy} {a b : Int} (hd : exactDomain o t a b = true)
    (ha : t.mem a = true) (hb : t.mem b = true) : t.mem (exactValue o a b) = true := by
  cases o
  case add => exact hd
  case sub => exact hd
  case mul => exact hd
  case div => exact divValue_mem hd ha hb
  case rem => exact remValue_mem ha
  all_goals exact absurd (show false = true from hd) Bool.false_ne_true

/-- floor(a / d) lies between 0 and a. -/
theorem fdivNat_bounds (a : Int) {d : Nat} (hd : 0 < d) :
    (0 ≤ a → 0 ≤ fdivNat a d ∧ fdivNat a d ≤ a) ∧ (a < 0 → a ≤ fdivNat a d ∧ fdivNat a d ≤ 0) := by
  unfold fdivNat
  constructor
  · intro ha
    rw [ite_eq_left ha]
    have h1 := Nat.div_le_self a.toNat d
    have h2 : (a.toNat : Int) = a := Int.toNat_of_nonneg ha
    generalize a.toNat / d = q at h1 ⊢
    omega
  · intro ha
    rw [ite_eq_right (by omega)]
    obtain ⟨M, hM⟩ : ∃ M, (-a).toNat = M + 1 := ⟨(-a).toNat - 1, by omega⟩
    have h2 : (((-a).toNat : Nat) : Int) = -a := Int.toNat_of_nonneg (by omega)
    rw [hM] at h2 ⊢
    have e : M + 1 + d - 1 = M + d := by omega
    rw [e]
    have e2 : (M + d) / d = M / d + 1 := by
      first | exact Nat.add_div_right M hd | exact Nat.add_div_right _ hd | simp [Nat.add_div_right _ hd]
    rw [e2]
    have h3 := Nat.div_le_self M d
    generalize M / d = q at h3 ⊢
    omega

theorem fdivNat_mem {t : IntTy} {a : Int} {d : Nat} (hd : 0 < d) (ha : t.mem a = true) :
    t.mem (fdivNat a d) = true := by
  have h1 := IntTy.lo_le_zero t
  have h2 := IntTy.zero_le_hi t
  obtain ⟨ha1, ha2⟩ := IntTy.mem_iff.mp ha
  have hb := fdivNat_bounds a hd
  rw [IntTy.mem_iff]
  by_cases h : 0 ≤ a
  · have := hb.1 h; omega
  · have := hb.2 (by omega); omega

/-- floor(z / D) <= C - 1 where z < C * D. -/
theorem fdivNat_le_pred {z : Int} {D C : Nat} (hD : 0 < D) (hC : 0 < C) (h : z < ((C * D : Nat) : Int)) :
    fdivNat z D ≤ (C : Int) - 1 := by
  unfold fdivNat
  split
  · have h1 : z.toNat < C * D := by omega
    have h2 : z.toNat / D < C := (Nat.div_lt_iff_lt_mul hD).2 h1
    omega
  · generalize ((-z).toNat + D - 1) / D = q
    omega

/-- -c <= floor(z / D) where -(c * D) <= z. -/
theorem neg_le_fdivNat {z : Int} {D c : Nat} (hD : 0 < D) (h : -((c * D : Nat) : Int) ≤ z) :
    -(c : Int) ≤ fdivNat z D := by
  unfold fdivNat
  split
  · generalize z.toNat / D = q
    omega
  · have h1 : (-z).toNat + D - 1 < (c + 1) * D := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : ((-z).toNat + D - 1) / D < c + 1 := (Nat.div_lt_iff_lt_mul hD).2 h1
    omega

/-- x * y < D * D where x, y < D. -/
theorem mul_lt_mul_self {x y D : Nat} (hx : x < D) (hy : y < D) : x * y < D * D := by
  have h := Nat.mul_le_mul (Nat.succ_le_of_lt hx) (Nat.succ_le_of_lt hy)
  have e : Nat.succ x * Nat.succ y = x * y + x + y + 1 := by
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  omega

theorem IntTy.one_le_bits (t : IntTy) : 1 ≤ t.bits := by
  cases t <;> decide

/-- `imulhi`'s value floor(a * b / 2^K) lies in T's range: |a * b| is below
2^K * 2^K when T is unsigned and at most 2^(K - 1) * 2^(K - 1) when it is
signed. -/
theorem mulhiValue_mem {t : IntTy} {a b : Int} (ha : t.mem a = true) (hb : t.mem b = true) :
    t.mem (mulhiValue t a b) = true := by
  obtain ⟨ha1, ha2⟩ := IntTy.mem_iff.mp ha
  obtain ⟨hb1, hb2⟩ := IntTy.mem_iff.mp hb
  have hab := Int.natAbs_mul a b
  have hD : 0 < 2 ^ t.bits := pow2_pos _
  rw [IntTy.mem_iff]
  unfold mulhiValue
  cases hs : t.signed
  · rw [IntTy.lo_of_unsigned hs] at ha1 hb1 ⊢
    rw [IntTy.hi_of_unsigned hs] at ha2 hb2 ⊢
    have hz0 := Int.mul_nonneg ha1 hb1
    generalize 2 ^ t.bits = D at hD ha2 hb2 ⊢
    have hX : a.natAbs < D := by omega
    have hY : b.natAbs < D := by omega
    have hP := mul_lt_mul_self hX hY
    generalize a.natAbs * b.natAbs = Q at hab hP
    generalize hM : D * D = M at hP
    generalize a * b = z at hab hz0 ⊢
    refine ⟨?_, fdivNat_le_pred hD hD ?_⟩
    · have := neg_le_fdivNat (z := z) (c := 0) hD (by rw [Nat.zero_mul]; omega)
      omega
    · rw [hM]
      omega
  · rw [IntTy.lo_of_signed hs] at ha1 hb1 ⊢
    rw [IntTy.hi_of_signed hs] at ha2 hb2 ⊢
    have hK := IntTy.one_le_bits t
    have hDN : 2 ^ t.bits = 2 ^ (t.bits - 1) * 2 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    have hN : 0 < 2 ^ (t.bits - 1) := pow2_pos _
    rw [hDN] at hD ⊢
    generalize 2 ^ (t.bits - 1) = N at hN hD ha1 ha2 hb1 hb2 ⊢
    have hX : a.natAbs ≤ N := by omega
    have hY : b.natAbs ≤ N := by omega
    have hP := Nat.mul_le_mul hX hY
    have hNN := Nat.mul_pos hN hN
    have hND : N * (N * 2) = 2 * (N * N) := by
      rw [Nat.mul_comm N 2]
      exact Nat.mul_left_comm N 2 N
    generalize a.natAbs * b.natAbs = Q at hab hP
    generalize N * N = M at hP hNN hND
    generalize a * b = z at hab ⊢
    refine ⟨neg_le_fdivNat hD ?_, fdivNat_le_pred hD hN ?_⟩
    · rw [hND]
      omega
    · rw [hND]
      omega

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

theorem clzK_le (k n : Nat) : clzK k n ≤ k := by
  unfold clzK
  omega

/-- A count of at most 64 is a value of `u32`. -/
theorem hasType_u32 (own : List (String × Decl)) {n : Nat} (h : n ≤ 64) :
    HasType (Inventory.of own) Ty.u32 (u32V n) :=
  hasType_int (t := IntTy.u32) (z := (n : Int)) _
    (IntTy.mem_of_le (by simp [IntTy.lo, IntTy.signed] <;> omega)
      (by simp [IntTy.hi, IntTy.signed, IntTy.bits] <;> omega))

/-! ## The rounding's bound

`roundBinary` takes the floor of log2 x from `floorLog`, started at
log2(num) - log2(den), which is that floor or one more. Only the upper side
matters here: each step keeps x < 2^(g + 1) (`floorLog_below`), so the
significand, x scaled to the quantum at or above g - (p - 1), is below 2^p
(`roundBinary_m_lt`), and the encoding below 2^width (`roundBits_lt`). -/

theorem ofBinary_one (k : Int) : Ratio.ofBinary 1 k = ⟨2 ^ k.toNat, 2 ^ (-k).toNat⟩ := by
  unfold Ratio.ofBinary pow2
  split
  · have e : (-k).toNat = 0 := by omega
    simp [e]
  · have e : k.toNat = 0 := by omega
    simp [e]

/-- x < 2^k, as `Ratio.le` reads it: 2^k <= x fails. -/
theorem ratio_below_iff {x : Ratio} {k : Int} :
    Ratio.le (Ratio.ofBinary 1 k) x = false ↔ x.num * 2 ^ (-k).toNat < 2 ^ k.toNat * x.den := by
  rw [ofBinary_one]
  simp only [Ratio.le, decide_eq_false_iff_not, Nat.not_le]

theorem floorLog_up {x : Ratio} {g : Int} (h : Ratio.le (Ratio.ofBinary 1 (g + 1)) x = false) :
    Ratio.le (Ratio.ofBinary 1 ((if Ratio.le (Ratio.ofBinary 1 (g + 1)) x then g + 1 else g) + 1)) x = false := by
  rw [h]
  exact h

theorem floorLog_down {x : Ratio} {g : Int} (h : Ratio.le (Ratio.ofBinary 1 (g + 1)) x = false) :
    Ratio.le (Ratio.ofBinary 1 ((if Ratio.le (Ratio.ofBinary 1 g) x then g else g - 1) + 1)) x = false := by
  cases hg : Ratio.le (Ratio.ofBinary 1 g) x
  · have e : g - 1 + 1 = g := by omega
    rw [ite_eq_right Bool.false_ne_true, e]
    exact hg
  · rw [ite_eq_left rfl]
    exact h

/-- Each step of `floorLog` keeps x below 2^(g + 1). -/
theorem floorLog_below {x : Ratio} {g : Int} (h : Ratio.le (Ratio.ofBinary 1 (g + 1)) x = false) :
    Ratio.le (Ratio.ofBinary 1 (floorLog (fun g => Ratio.ofBinary 1 g) x g + 1)) x = false := by
  first
    | exact floorLog_up (floorLog_up (floorLog_up (floorLog_down (floorLog_down (floorLog_down h)))))
    | (unfold floorLog
       exact floorLog_up (floorLog_up (floorLog_up (floorLog_down (floorLog_down (floorLog_down h))))))

/-- x < 2^(log2(num) - log2(den) + 1). -/
theorem floorLog_start {x : Ratio} (hden : 0 < x.den) :
    Ratio.le (Ratio.ofBinary 1 ((Nat.log2 x.num : Int) - (Nat.log2 x.den : Int) + 1)) x = false := by
  rw [ratio_below_iff]
  have hn : x.num < 2 ^ (x.num.log2 + 1) := Nat.lt_log2_self
  have hd : 2 ^ x.den.log2 ≤ x.den := Nat.log2_self_le (by omega)
  generalize x.num.log2 = a at hn ⊢
  generalize x.den.log2 = b at hd ⊢
  by_cases hk : b ≤ a + 1
  · have e1 : ((a : Int) - (b : Int) + 1).toNat = a + 1 - b := by omega
    have e2 : (-((a : Int) - (b : Int) + 1)).toNat = 0 := by omega
    rw [e1, e2, Nat.pow_zero, Nat.mul_one]
    have e3 : 2 ^ (a + 1) = 2 ^ (a + 1 - b) * 2 ^ b := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc x.num < 2 ^ (a + 1) := hn
      _ = 2 ^ (a + 1 - b) * 2 ^ b := e3
      _ ≤ 2 ^ (a + 1 - b) * x.den := Nat.mul_le_mul_left _ hd
  · have e1 : ((a : Int) - (b : Int) + 1).toNat = 0 := by omega
    have e2 : (-((a : Int) - (b : Int) + 1)).toNat = b - (a + 1) := by omega
    rw [e1, e2, Nat.pow_zero, Nat.one_mul]
    have e3 : 2 ^ (a + 1) * 2 ^ (b - (a + 1)) = 2 ^ b := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc x.num * 2 ^ (b - (a + 1)) < 2 ^ (a + 1) * 2 ^ (b - (a + 1)) := by
          first
            | exact Nat.mul_lt_mul_of_pos_right hn (pow2_pos _)
            | exact Nat.mul_lt_mul_of_lt_of_le hn (Nat.le_refl _) (pow2_pos _)
      _ = 2 ^ b := e3
      _ ≤ x.den := hd

/-- From x < 2^u and u + w <= p, x * 2^w < 2^p, cross-multiplied. -/
theorem scale_below {num den p : Nat} {u w : Int}
    (hb : num * 2 ^ (-u).toNat < 2 ^ u.toNat * den) (huw : u + w ≤ p) :
    num * 2 ^ w.toNat < 2 ^ p * (den * 2 ^ (-w).toNat) := by
  have hexp : u.toNat + w.toNat ≤ p + (-u).toNat + (-w).toNat := by omega
  have hpow : 2 ^ u.toNat * 2 ^ w.toNat ≤ 2 ^ p * 2 ^ (-u).toNat * 2 ^ (-w).toNat := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hexp
  have h1 : num * 2 ^ w.toNat * 2 ^ (-u).toNat < 2 ^ p * (den * 2 ^ (-w).toNat) * 2 ^ (-u).toNat := by
    calc num * 2 ^ w.toNat * 2 ^ (-u).toNat = (num * 2 ^ (-u).toNat) * 2 ^ w.toNat := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ w.toNat), ← Nat.mul_assoc]
      _ < (2 ^ u.toNat * den) * 2 ^ w.toNat := by
          first
            | exact Nat.mul_lt_mul_of_pos_right hb (pow2_pos _)
            | exact Nat.mul_lt_mul_of_lt_of_le hb (Nat.le_refl _) (pow2_pos _)
      _ = den * (2 ^ u.toNat * 2 ^ w.toNat) := by
          first | ac_rfl | simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ den * (2 ^ p * 2 ^ (-u).toNat * 2 ^ (-w).toNat) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ p * (den * 2 ^ (-w).toNat) * 2 ^ (-u).toNat := by
          first | ac_rfl | simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.lt_of_mul_lt_mul_right h1

/-- The last step of `roundBinary`: the significand it gives is at most m. -/
theorem roundBinary_last {neg : Bool} {m : Nat} {q E : Int} {b : FloatBits}
    (h : (if m == 0 then some (⟨neg, 0, 0⟩ : FloatBits) else if q > E then none else some ⟨neg, m, q⟩) =
      some b) : b.m ≤ m := by
  split at h
  · cases h
    exact Nat.zero_le _
  · split at h
    · cases h
    · cases h
      exact Nat.le_refl _

/-- The significand `roundBinary` selects is below 2^p. -/
theorem roundBinary_m_lt {f : FloatFmt} {neg : Bool} {x : Ratio} {b : FloatBits} (hden : 0 < x.den)
    (h : roundBinary f neg x = some b) : b.m < 2 ^ f.prec := by
  have hlg := floorLog_below (floorLog_start hden)
  have hp1 : 1 ≤ f.prec := by cases f <;> decide
  have hpp : 2 ^ (f.prec - 1) < 2 ^ f.prec := by cases f <;> decide
  simp only [roundBinary] at h
  generalize floorLog (fun g => Ratio.ofBinary 1 g) x ((Nat.log2 x.num : Int) - (Nat.log2 x.den : Int)) = lg
    at hlg h
  have hq0 := Int.le_max_left (lg - ((f.prec - 1 : Nat) : Int)) f.qmin
  generalize max (lg - ((f.prec - 1 : Nat) : Int)) f.qmin = q0 at hq0 h
  rw [ratio_below_iff] at hlg
  have hsc := scale_below (p := f.prec) (w := -q0) hlg (by omega)
  rw [Int.neg_neg] at hsc
  have hdlt : x.num * 2 ^ (-q0).toNat / (x.den * 2 ^ q0.toNat) < 2 ^ f.prec := by
    first
      | exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hden (pow2_pos _))).2 hsc
      | exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsc)
  simp only [ofBinary_one, Int.neg_neg, pow2] at h
  generalize x.num * 2 ^ (-q0).toNat / (x.den * 2 ^ q0.toNat) = dd at hdlt h
  generalize x.num * 2 ^ (-q0).toNat % (x.den * 2 ^ q0.toNat) = rr at h
  generalize x.den * 2 ^ q0.toNat = sd at h
  have hm0 : (if 2 * rr > sd then dd + 1 else if 2 * rr < sd then dd else dd + dd % 2) ≤ dd + 1 := by
    split
    · exact Nat.le_refl _
    · split <;> omega
  generalize (if 2 * rr > sd then dd + 1 else if 2 * rr < sd then dd else dd + dd % 2) = m0 at hm0 h
  by_cases hc : (m0 == 2 ^ f.prec) = true
  · rw [ite_eq_left hc] at h
    have hb := roundBinary_last h
    generalize 2 ^ (f.prec - 1) = P1 at hb hpp
    generalize 2 ^ f.prec = P at hpp ⊢
    omega
  · rw [ite_eq_right hc] at h
    have hb := roundBinary_last h
    have hne : m0 ≠ 2 ^ f.prec := fun e => hc (by simp [e])
    generalize 2 ^ f.prec = P at hdlt hne ⊢
    omega

theorem zeroBits_lt (f : FloatFmt) (neg : Bool) : zeroBits f neg < 2 ^ f.width := by
  cases f <;> cases neg <;> decide

theorem infBits_lt (f : FloatFmt) (neg : Bool) : infBits f neg < 2 ^ f.width := by
  cases f <;> cases neg <;> decide

theorem canonicalNaN_lt (f : FloatFmt) : canonicalNaN f < 2 ^ f.width := by
  cases f <;> decide

theorem canonicalNaN_isNaN (f : FloatFmt) : isNaNBits f (canonicalNaN f) = true := by
  cases f <;> first | decide | rfl | decide +kernel

/-- The encoding of (-1)^neg * N * 2^q, N below 2^p. -/
theorem encodeFin_lt {f : FloatFmt} {neg : Bool} {N : Nat} {q : Int} (hN : N < 2 ^ f.prec) :
    encodeFin f neg N q < 2 ^ f.width := by
  simp only [encodeFin, Nat.not_le.mpr hN, ↓reduceIte]
  split
  · cases f <;> cases neg <;> simp [signBit, FloatFmt.width]
  · split
    · rename_i _ h2
      cases f <;> cases neg <;> simp [signBit, FloatFmt.width, FloatFmt.mbits] at h2 ⊢ <;> omega
    · split
      · exact infBits_lt f neg
      · rename_i _ h2 h3
        cases f <;> cases neg <;>
          simp [signBit, FloatFmt.width, FloatFmt.mbits, FloatFmt.ebits, FloatFmt.bias, FloatFmt.prec]
            at hN h2 h3 ⊢ <;> omega

theorem finBits_lt {f : FloatFmt} {b : FloatBits} (hm : b.m < 2 ^ f.prec) : finBits f b < 2 ^ f.width := by
  unfold finBits
  split
  · exact zeroBits_lt f b.neg
  · exact encodeFin_lt hm

/-- The rounding of a finite value encodes below 2^width. -/
theorem roundBits_lt (f : FloatFmt) (neg : Bool) (n : Nat) {d : Nat} (e : Int) (hd : 0 < d) :
    roundBits f neg n d e < 2 ^ f.width := by
  have hden : 0 < (if 0 ≤ e then (⟨n * 2 ^ e.toNat, d⟩ : Ratio) else ⟨n, d * 2 ^ (-e).toNat⟩).den := by
    split
    · exact hd
    · exact Nat.mul_pos hd (pow2_pos _)
  simp only [roundBits]
  split
  · rename_i b hb
    exact finBits_lt (roundBinary_m_lt hden hb)
  · exact infBits_lt f neg

/-! ## Each float row's encoding below 2^width -/

theorem sumBits_lt (f : FloatFmt) (s : Bool) (m : Nat) (e : Int) (t : Bool) (m' : Nat) (e' : Int) :
    sumBits f s m e t m' e' < 2 ^ f.width := by
  simp only [sumBits]
  split
  · exact zeroBits_lt _ _
  · exact roundBits_lt _ _ _ _ (by decide)

theorem sqrtBits_lt (f : FloatFmt) (m : Nat) (e : Int) : sqrtBits f m e < 2 ^ f.width := by
  simp only [sqrtBits]
  split
  · exact roundBits_lt _ _ _ _ (by decide)
  · exact roundBits_lt _ _ _ _ (by decide)

theorem NanRule.produce_lt (n : NanRule) (f : FloatFmt) (ops : List Nat) : n.produce f ops < 2 ^ f.width := by
  simp only [NanRule.produce]
  split
  · exact Nat.mod_lt _ (pow2_pos _)
  · exact canonicalNaN_lt f

theorem NanRule.produce_isNaN (n : NanRule) (f : FloatFmt) (ops : List Nat) :
    isNaNBits f (n.produce f ops) = true := by
  simp only [NanRule.produce]
  split
  · assumption
  · exact canonicalNaN_isNaN f

/-- Every encoding an operation's result gives is below 2^width. -/
def FRes.Below (f : FloatFmt) (r : FRes) : Prop := ∀ b, r = .bits b → b < 2 ^ f.width

theorem FRes.toBits_lt {f : FloatFmt} {r : FRes} (hr : FRes.Below f r) (n : NanRule) (ops : List Nat) :
    r.toBits n f ops < 2 ^ f.width := by
  cases r with
  | bits b => exact hr b rfl
  | nan => exact NanRule.produce_lt n f ops

theorem below_nan (f : FloatFmt) : FRes.Below f .nan := by
  intro b h
  cases h

theorem below_bits {f : FloatFmt} {b : Nat} (h : b < 2 ^ f.width) : FRes.Below f (.bits b) := by
  intro b' e
  cases e
  exact h

theorem below_ite {f : FloatFmt} {c : Prop} [Decidable c] {r s : FRes} (hr : c → FRes.Below f r)
    (hs : ¬c → FRes.Below f s) : FRes.Below f (if c then r else s) := by
  by_cases h : c
  · rw [ite_eq_left h]
    exact hr h
  · rw [ite_eq_right h]
    exact hs h

theorem ite_lt {c : Prop} [Decidable c] {a b n : Nat} (ha : a < n) (hb : b < n) :
    (if c then a else b) < n := by
  by_cases h : c
  · rw [ite_eq_left h]
    exact ha
  · rw [ite_eq_right h]
    exact hb

theorem pos_of_not_beq_zero {m : Nat} (h : ¬(m == 0) = true) : 0 < m := by
  cases m with
  | zero => simp at h
  | succ k => exact Nat.succ_pos k

theorem fadd_below (f : FloatFmt) (x y : Nat) : FRes.Below f (fadd f x y) := by
  unfold fadd
  generalize decode f x = va
  generalize decode f y = vb
  cases va <;> cases vb
  all_goals first
    | exact below_nan f
    | exact below_bits (infBits_lt _ _)
    | exact below_bits (sumBits_lt _ _ _ _ _ _ _)
    | exact below_ite (fun _ => below_bits (infBits_lt _ _)) (fun _ => below_nan f)

theorem fsub_below (f : FloatFmt) (x y : Nat) : FRes.Below f (fsub f x y) :=
  fadd_below f x _

theorem fmul_below (f : FloatFmt) (x y : Nat) : FRes.Below f (fmul f x y) := by
  unfold fmul
  generalize decode f x = va
  generalize decode f y = vb
  cases va <;> cases vb
  all_goals first
    | exact below_nan f
    | exact below_bits (infBits_lt _ _)
    | exact below_ite (fun _ => below_nan f) (fun _ => below_bits (infBits_lt _ _))
    | exact below_ite (fun _ => below_bits (zeroBits_lt _ _))
        (fun _ => below_bits (roundBits_lt _ _ _ _ Nat.one_pos))

theorem fdiv_below (f : FloatFmt) (x y : Nat) : FRes.Below f (fdiv f x y) := by
  unfold fdiv
  generalize decode f x = va
  generalize decode f y = vb
  cases va <;> cases vb
  all_goals first
    | exact below_nan f
    | exact below_bits (infBits_lt _ _)
    | exact below_bits (zeroBits_lt _ _)
    | exact below_ite (fun _ => below_ite (fun _ => below_nan f) (fun _ => below_bits (infBits_lt _ _)))
        (fun h => below_ite (fun _ => below_bits (zeroBits_lt _ _))
          (fun _ => below_bits (roundBits_lt _ _ _ _ (pos_of_not_beq_zero h))))

theorem fsqrt_below (f : FloatFmt) {x : Nat} (hx : x < 2 ^ f.width) : FRes.Below f (fsqrt f x) := by
  unfold fsqrt
  generalize decode f x = va
  cases va
  · exact below_nan f
  · exact below_ite (fun _ => below_nan f) (fun _ => below_bits hx)
  · exact below_ite (fun _ => below_bits hx)
      (fun _ => below_ite (fun _ => below_nan f) (fun _ => below_bits (sqrtBits_lt _ _ _)))

theorem ffma_below (f : FloatFmt) (x y z : Nat) : FRes.Below f (ffma f x y z) := by
  unfold ffma
  generalize decode f x = va
  generalize decode f y = vb
  generalize decode f z = vc
  cases va <;> cases vb <;> cases vc
  all_goals first
    | exact below_nan f
    | exact below_bits (infBits_lt _ _)
    | exact below_bits (sumBits_lt _ _ _ _ _ _ _)
    | exact below_ite (fun _ => below_bits (infBits_lt _ _)) (fun _ => below_nan f)
    | exact below_ite (fun _ => below_nan f) (fun _ => below_bits (infBits_lt _ _))
    | exact below_ite (fun _ => below_nan f)
        (fun _ => below_ite (fun _ => below_bits (infBits_lt _ _)) (fun _ => below_nan f))

theorem fminmax_below (isMax : Bool) (f : FloatFmt) {x y : Nat} (hx : x < 2 ^ f.width)
    (hy : y < 2 ^ f.width) : FRes.Below f (fminmax isMax f x y) := by
  unfold fminmax
  generalize decode f x = va
  generalize decode f y = vb
  cases va <;> cases vb
  all_goals first
    | exact below_nan f
    | exact below_bits (ite_lt hx hy)

theorem froundTo_below (d : Toward) (f : FloatFmt) {x : Nat} (hx : x < 2 ^ f.width) :
    FRes.Below f (froundTo d f x) := by
  unfold froundTo
  generalize decode f x = va
  cases va
  · exact below_nan f
  · exact below_bits hx
  · exact below_ite (fun _ => below_bits hx)
      (fun _ => below_ite (fun _ => below_bits (zeroBits_lt _ _))
        (fun _ => below_bits (roundBits_lt _ _ _ _ Nat.one_pos)))

theorem frem_below (f : FloatFmt) {x : Nat} (hx : x < 2 ^ f.width) (y : Nat) : FRes.Below f (frem f x y) := by
  unfold frem
  generalize decode f x = va
  generalize decode f y = vb
  cases va <;> cases vb
  all_goals first
    | exact below_nan f
    | exact below_bits hx
    | exact below_ite (fun _ => below_nan f)
        (fun _ => below_ite (fun _ => below_bits (zeroBits_lt _ _))
          (fun _ => below_bits (roundBits_lt _ _ _ _ Nat.one_pos)))

theorem fnegBits_lt {f : FloatFmt} {a : Nat} (h : a < 2 ^ f.width) : fnegBits f a < 2 ^ f.width := by
  unfold fnegBits signBit
  by_cases hc : a / 2 ^ (f.width - 1) % 2 = 1
  · rw [ite_eq_left (by simpa using hc)]
    cases f <;> simp [FloatFmt.width] at h hc ⊢ <;> omega
  · rw [ite_eq_right (by simpa using hc)]
    cases f <;> simp [FloatFmt.width] at h hc ⊢ <;> omega

theorem fabsBits_lt (f : FloatFmt) (a : Nat) : fabsBits f a < 2 ^ f.width := by
  unfold fabsBits signBit
  cases f <;> simp [FloatFmt.width] <;> omega

theorem fcopysignBits_lt (f : FloatFmt) (a b : Nat) : fcopysignBits f a b < 2 ^ f.width := by
  unfold fcopysignBits signBit
  cases f <;> simp [FloatFmt.width] <;> omega

theorem intToFloatBits_lt (f : FloatFmt) (z : Int) : intToFloatBits f z < 2 ^ f.width := by
  unfold intToFloatBits
  split
  · exact zeroBits_lt _ _
  · exact roundBits_lt _ _ _ _ (by decide)

theorem floatToFloatBits_lt (g f : FloatFmt) (b : Nat) : floatToFloatBits g f b < 2 ^ f.width := by
  unfold floatToFloatBits
  split
  · exact canonicalNaN_lt _
  · exact infBits_lt _ _
  · split
    · exact zeroBits_lt _ _
    · exact roundBits_lt _ _ _ _ (by decide)

/-! ## Two's complements and the conversions' values -/

theorem emodNat_lt (z : Int) {n : Nat} (hn : 0 < n) : emodNat z n < n := by
  unfold emodNat
  split
  · exact Nat.mod_lt _ hn
  · exact Nat.mod_lt _ hn

/-- A K-bit two's complement is below 2^K. -/
theorem twos_below (t : IntTy) (z : Int) : twos t z < 2 ^ t.bits :=
  emodNat_lt z (pow2_pos _)

/-- `cvt`'s value at a pair where its Domain holds is a value of Dst. -/
theorem cvtValue_isValueOf (s d : NumTy) (a : Owned) (hd : cvtDomain s d a = true)
    (ha : isValueOf s a = true) : isValueOf d (cvtValue s d a) = true := by
  by_cases hsd : s = d
  · subst hsd
    have hc : convClass s s = .same := by simp [convClass]
    simp only [cvtValue, hc]
    exact ha
  · have hne : (s == d) = false := by simp [hsd]
    cases s with
    | int ts =>
      cases a with
      | int b sg x =>
        simp only [isValueOf, Bool.and_eq_true, beq_iff_eq] at ha
        obtain ⟨⟨rfl, rfl⟩, _⟩ := ha
        cases d with
        | int td =>
          have hc : convClass (.int ts) (.int td) = .intInt := by
            first | simp [convClass, hne] | simp [convClass, hsd]
          simp only [cvtDomain, hc] at hd
          simp only [cvtValue, hc]
          exact isValueOf_int hd
        | float f =>
          have hc : convClass (.int ts) (.float f) = .intFloat := by
            first | simp [convClass, hne] | simp [convClass, hsd]
          simp only [cvtValue, hc]
          exact isValueOf_float (intToFloatBits_lt f x)
      | _ => simp [isValueOf] at ha
    | float g =>
      cases a with
      | float w b =>
        simp only [isValueOf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
        obtain ⟨rfl, _⟩ := ha
        cases d with
        | int td =>
          have hc : convClass (.float g) (.int td) = .floatInt := by
            first | simp [convClass, hne] | simp [convClass, hsd]
          simp only [cvtValue, hc]
          cases hi : integralOf? g b with
          | none => simp [cvtDomain, hc, hi] at hd
          | some z =>
            simp only [cvtDomain, hc, hi] at hd
            exact isValueOf_int hd
        | float f =>
          cases g <;> cases f
          · exact absurd rfl hsd
          · have hc : convClass (.float .f32) (.float .f64) = .f32f64 := by first | rfl | decide
            simp only [cvtValue, hc]
            exact isValueOf_float (floatToFloatBits_lt _ _ _)
          · have hc : convClass (.float .f64) (.float .f32) = .f64f32 := by first | rfl | decide
            simp only [cvtValue, hc]
            exact isValueOf_float (floatToFloatBits_lt _ _ _)
          · exact absurd rfl hsd
      | _ => simp [isValueOf] at ha

/-- `cvt.nearest`'s value at a float Dst is a value of Dst. -/
theorem nearestValue_isValueOf {s d : NumTy} {a : Owned} (hd : d.isInt = false)
    (ha : isValueOf s a = true) : isValueOf d (nearestValue s d a) = true := by
  unfold nearestValue
  split
  · rename_i h
    exact cvtValue_isValueOf s d a h ha
  · cases d with
    | int _ => simp [NumTy.isInt] at hd
    | float f =>
      cases s with
      | int t =>
        cases a with
        | int b sg x => exact isValueOf_float (intToFloatBits_lt f x)
        | _ => simp [isValueOf] at ha
      | float g =>
        cases a with
        | float w b => exact isValueOf_float (floatToFloatBits_lt g f b)
        | _ => simp [isValueOf] at ha

/-! ## Each row's results typed -/

/-- `ResultsInResultType` at one row: at a program's inventory, where the
row's Operand types cell admits the operand types with a Result type, its
value at operands of those types is a value of the Result type. -/
def RowResultsTyped (row : ScalarRow) : Prop :=
  ∀ (own : List (String × Decl)) (o : Op) (targs tys : List Ty) (rt : Ty) (n : NanRule)
    (vs : List Owned) (v : Owned),
    row.admits (Inventory.of own) [] o targs tys = some rt → OperandsTyped (Inventory.of own) tys vs →
      row.eval n o targs vs = some v → HasType (Inventory.of own) rt v

/-- `+`, `-`, `*`, `/` and `%`: the exact value where the Domain holds. -/
theorem exact2_typed :
    RowResultsTyped rowAdd ∧ RowResultsTyped rowSub ∧ RowResultsTyped rowMul ∧ RowResultsTyped rowDiv ∧
      RowResultsTyped rowRem := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro own o targs tys rt n vs v hadm hty hev
    obtain ⟨d, hd, hdom, hv⟩ := ScalarRow.eval_some hev
    obtain ⟨t, x, y⟩ := d
    obtain ⟨rfl, hx, hy⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
    obtain rfl := OperandsTyped.int2 hty
    obtain rfl := admitsInt2_rt (show admitsInt2 id (Inventory.of own) [] o targs [t.ty, t.ty] = some rt from hadm)
    subst hv
    exact hasType_int _ (exactValue_mem (show exactDomain o t x y = true from hdom) hx hy)

/-- `ineg` and `iabs`: -a and abs(a) where a != m. -/
theorem exact1_typed : RowResultsTyped rowIneg ∧ RowResultsTyped rowIabs := by
  refine ⟨?_, ?_⟩
  all_goals
    intro own o targs tys rt n vs v hadm hty hev
    obtain ⟨d, hd, hdom, hv⟩ := ScalarRow.eval_some hev
    obtain ⟨t, x⟩ := d
    obtain ⟨rfl, hx, hs⟩ := sint1?_some (show sint1? vs = some (t, x) from hd)
    obtain rfl := OperandsTyped.int1 hty
    obtain rfl := admitsSigned1_rt (show admitsSigned1 id (Inventory.of own) [] o targs [t.ty] = some rt from hadm)
    subst hv
    exact hasType_int _ (unaryValue_mem o hs hx (show unaryDomain t x = true from hdom))

/-- `ishl` and `ishr`: wrap_T(a * 2^b) and floor(a / 2^b). -/
theorem exactShift_typed : RowResultsTyped rowIshl ∧ RowResultsTyped rowIshr := by
  refine ⟨?_, ?_⟩
  · intro own o targs tys rt n vs v hadm hty hev
    obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
    obtain ⟨t, x, k⟩ := d
    obtain ⟨rfl, hx, _⟩ := intShift?_some (show intShift? vs = some (t, x, k) from hd)
    obtain rfl := OperandsTyped.shift hty
    obtain rfl := admitsShift_rt
      (show admitsShift id (Inventory.of own) [] o targs [t.ty, Ty.u32] = some rt from hadm)
    subst hv
    exact hasType_int _ (wrap_mem t _)
  · intro own o targs tys rt n vs v hadm hty hev
    obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
    obtain ⟨t, x, k⟩ := d
    obtain ⟨rfl, hx, _⟩ := intShift?_some (show intShift? vs = some (t, x, k) from hd)
    obtain rfl := OperandsTyped.shift hty
    obtain rfl := admitsShift_rt
      (show admitsShift id (Inventory.of own) [] o targs [t.ty, Ty.u32] = some rt from hadm)
    subst hv
    exact hasType_int _ (fdivNat_mem (pow2_pos k) hx)

/-- A total row of two operands of one integer type, whose value is in the
type's range. -/
theorem int2Total_typed (o0 : Op) (V : IntTy → Int → Int → Int) (fs : FactCtx → List ResultFact)
    (ident : IntTy → Option Int)
    (hV : ∀ (t : IntTy) (x y : Int), t.mem x = true → t.mem y = true → t.mem (V t x y) = true) :
    RowResultsTyped (int2Total o0 V fs ident) := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, hx, hy⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  obtain rfl := OperandsTyped.int2 hty
  obtain rfl := admitsInt2_rt (show admitsInt2 id (Inventory.of own) [] o targs [t.ty, t.ty] = some rt from hadm)
  subst hv
  exact hasType_int _ (hV t x y hx hy)

/-- A total row of one signed integer operand. -/
theorem signed1Total_typed (o0 : Op) (V : IntTy → Int → Int) (fs : FactCtx → List ResultFact)
    (hV : ∀ (t : IntTy) (x : Int), t.mem x = true → t.mem (V t x) = true) :
    RowResultsTyped (signed1Total o0 V fs) := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, hx, _⟩ := sint1?_some (show sint1? vs = some (t, x) from hd)
  obtain rfl := OperandsTyped.int1 hty
  obtain rfl := admitsSigned1_rt (show admitsSigned1 id (Inventory.of own) [] o targs [t.ty] = some rt from hadm)
  subst hv
  exact hasType_int _ (hV t x hx)

/-- A total shift row. -/
theorem shiftTotal_typed (o0 : Op) (V : IntTy → Int → Nat → Int) (fs : FactCtx → List ResultFact)
    (hV : ∀ (t : IntTy) (x : Int) (k : Nat), t.mem x = true → t.mem (V t x k) = true) :
    RowResultsTyped (shiftTotal o0 V fs) := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, k⟩ := d
  obtain ⟨rfl, hx, _⟩ := intShift?_some (show intShift? vs = some (t, x, k) from hd)
  obtain rfl := OperandsTyped.shift hty
  obtain rfl := admitsShift_rt (show admitsShift id (Inventory.of own) [] o targs [t.ty, Ty.u32] = some rt from hadm)
  subst hv
  exact hasType_int _ (hV t x k hx)

/-- A total row of one integer operand. -/
theorem int1Total_typed (o0 : Op) (res : Ty → Ty) (V : IntTy → Int → Owned) (fs : FactCtx → List ResultFact)
    (hV : ∀ (own : List (String × Decl)) (t : IntTy) (x : Int), t.mem x = true →
      HasType (Inventory.of own) (res t.ty) (V t x)) :
    RowResultsTyped (int1Total o0 res V fs) := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, hx⟩ := int1?_some (show int1? vs = some (t, x) from hd)
  obtain rfl := OperandsTyped.int1 hty
  obtain rfl := admitsInt1_rt (show admitsInt1 res (Inventory.of own) [] o targs [t.ty] = some rt from hadm)
  subst hv
  exact hV own t x hx

theorem rowAddWrap_typed : RowResultsTyped rowAddWrap := by
  refine int2Total_typed _ _ _ _ ?_
  intro t _ _ _ _
  exact wrap_mem t _

theorem rowSubWrap_typed : RowResultsTyped rowSubWrap := by
  refine int2Total_typed _ _ _ _ ?_
  intro t _ _ _ _
  exact wrap_mem t _

theorem rowMulWrap_typed : RowResultsTyped rowMulWrap := by
  refine int2Total_typed _ _ _ _ ?_
  intro t _ _ _ _
  exact wrap_mem t _

theorem rowInegWrap_typed : RowResultsTyped rowInegWrap := by
  refine signed1Total_typed _ _ _ ?_
  intro t _ _
  exact wrap_mem t _

theorem rowIabsWrap_typed : RowResultsTyped rowIabsWrap := by
  refine signed1Total_typed _ _ _ ?_
  intro t _ _
  exact wrap_mem t _

theorem rowIshlWrap_typed : RowResultsTyped rowIshlWrap := by
  refine shiftTotal_typed _ _ _ ?_
  intro t _ _ _
  exact wrap_mem t _

theorem rowIshrWrap_typed : RowResultsTyped rowIshrWrap := by
  refine shiftTotal_typed _ _ _ ?_
  intro t x k hx
  exact fdivNat_mem (pow2_pos _) hx

theorem rowAddSat_typed : RowResultsTyped rowAddSat := by
  refine int2Total_typed _ _ _ _ ?_
  intro t _ _ _ _
  exact clampTo_mem t _

theorem rowSubSat_typed : RowResultsTyped rowSubSat := by
  refine int2Total_typed _ _ _ _ ?_
  intro t _ _ _ _
  exact clampTo_mem t _

theorem rowMulSat_typed : RowResultsTyped rowMulSat := by
  refine int2Total_typed _ _ _ _ ?_
  intro t _ _ _ _
  exact clampTo_mem t _

theorem rowImin_typed : RowResultsTyped rowImin := by
  refine int2Total_typed _ _ _ _ ?_
  intro t x y hx hy
  exact min_mem hx hy

theorem rowImax_typed : RowResultsTyped rowImax := by
  refine int2Total_typed _ _ _ _ ?_
  intro t x y hx hy
  exact max_mem hx hy

theorem rowImulhi_typed : RowResultsTyped rowImulhi := by
  refine int2Total_typed _ _ _ _ ?_
  intro t x y hx hy
  exact mulhiValue_mem hx hy

theorem rowIand_typed : RowResultsTyped rowIand := by
  refine int2Total_typed _ _ _ _ ?_
  intro t _ _ _ _
  exact wrap_mem t _

theorem rowIor_typed : RowResultsTyped rowIor := by
  refine int2Total_typed _ _ _ _ ?_
  intro t _ _ _ _
  exact wrap_mem t _

theorem rowIxor_typed : RowResultsTyped rowIxor := by
  refine int2Total_typed _ _ _ _ ?_
  intro t _ _ _ _
  exact wrap_mem t _

theorem rowInot_typed : RowResultsTyped rowInot := by
  refine int1Total_typed _ _ _ _ ?_
  intro own t x hx
  exact hasType_int _ (inot_mem hx)

theorem rowIpopcount_typed : RowResultsTyped rowIpopcount := by
  refine int1Total_typed _ _ _ _ ?_
  intro own t x _
  exact hasType_u32 own (Nat.le_trans (popcountK_le _ _) (IntTy.bits_le t))

theorem rowIclz_typed : RowResultsTyped rowIclz := by
  refine int1Total_typed _ _ _ _ ?_
  intro own t x _
  exact hasType_u32 own (Nat.le_trans (clzK_le _ _) (IntTy.bits_le t))

theorem rowIctz_typed : RowResultsTyped rowIctz := by
  refine int1Total_typed _ _ _ _ ?_
  intro own t x _
  exact hasType_u32 own (Nat.le_trans (ctzK_le _ _) (IntTy.bits_le t))

/-- `+defined` to `%defined`, and `<`, `<=`, `>`, `>=`: a `Bool` of two
integer operands. -/
theorem int2Bool_typed : RowResultsTyped rowDefined2 ∧ RowResultsTyped rowOrder := by
  refine ⟨?_, ?_⟩
  all_goals
    intro own o targs tys rt n vs v hadm hty hev
    obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
    obtain ⟨t, x, y⟩ := d
    obtain ⟨rfl, _, _⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
    obtain rfl := OperandsTyped.int2 hty
    obtain rfl := admitsInt2_rt
      (show admitsInt2 (fun _ => Ty.bool) (Inventory.of own) [] o targs [t.ty, t.ty] = some rt from hadm)
    subst hv
    exact hasType_bool own _

theorem rowDefined1_typed : RowResultsTyped rowDefined1 := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, _, _⟩ := sint1?_some (show sint1? vs = some (t, x) from hd)
  obtain rfl := OperandsTyped.int1 hty
  obtain rfl := admitsSigned1_rt (show admitsSigned1 (fun _ => Ty.bool) (Inventory.of own) [] o targs [t.ty] = some rt from hadm)
  subst hv
  exact hasType_bool own _

theorem rowDefinedShift_typed : RowResultsTyped rowDefinedShift := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, k⟩ := d
  obtain ⟨rfl, _, _⟩ := intShift?_some (show intShift? vs = some (t, x, k) from hd)
  obtain rfl := OperandsTyped.shift hty
  obtain rfl := admitsShift_rt
    (show admitsShift (fun _ => Ty.bool) (Inventory.of own) [] o targs [t.ty, Ty.u32] = some rt from hadm)
  subst hv
  exact hasType_bool own _

/-- `+checked`, `-checked`, `*checked`: `Ok` of the exact value where the
exact row's Domain holds, and `Err(error: Overflow())` otherwise. -/
theorem rowChecked3_typed : RowResultsTyped rowChecked3 := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, hx, hy⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  obtain rfl := OperandsTyped.int2 hty
  obtain rfl := admitsInt2_rt
    (show admitsInt2 (fun t => Ty.result t Ty.overflow) (Inventory.of own) [] o targs [t.ty, t.ty] = some rt from hadm)
  subst hv
  show HasType _ (Ty.result t.ty Ty.overflow)
    (if exactDomain o.exactOf t x y then okValue (t.val (exactValue o.exactOf x y)) else errValue (tagValue 0))
  split
  · rename_i h
    exact hasType_ok own (hasType_int _ (exactValue_mem h hx hy))
  · exact hasType_err own (hasType_overflow own)

/-- `/checked`, `%checked`: `Err(error: DivideByZero())`,
`Err(error: DivOverflow())`, or `Ok` of the exact value. -/
theorem rowCheckedDiv_typed : RowResultsTyped rowCheckedDiv := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, hx, hy⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  obtain rfl := OperandsTyped.int2 hty
  obtain rfl := admitsInt2_rt
    (show admitsInt2 (fun t => Ty.result t Ty.divError) (Inventory.of own) [] o targs [t.ty, t.ty] = some rt from hadm)
  subst hv
  show HasType _ (Ty.result t.ty Ty.divError)
    (if y == 0 then errValue (tagValue 0)
     else if !exactDomain o.exactOf t x y then errValue (tagValue 1)
     else okValue (t.val (exactValue o.exactOf x y)))
  split
  · exact hasType_err own (hasType_divError own (Or.inl rfl))
  · split
    · exact hasType_err own (hasType_divError own (Or.inr rfl))
    · rename_i h
      have hd' : exactDomain o.exactOf t x y = true := by simpa using h
      exact hasType_ok own (hasType_int _ (exactValue_mem hd' hx hy))

/-- `ineg.checked`, `iabs.checked`. -/
theorem rowChecked1_typed : RowResultsTyped rowChecked1 := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, hx, hs⟩ := sint1?_some (show sint1? vs = some (t, x) from hd)
  obtain rfl := OperandsTyped.int1 hty
  obtain rfl := admitsSigned1_rt
    (show admitsSigned1 (fun t => Ty.result t Ty.overflow) (Inventory.of own) [] o targs [t.ty] = some rt from hadm)
  subst hv
  show HasType _ (Ty.result t.ty Ty.overflow)
    (if unaryDomain t x then okValue (t.val (unaryValue o.exactOf x)) else errValue (tagValue 0))
  split
  · rename_i h
    exact hasType_ok own (hasType_int _ (unaryValue_mem o.exactOf hs hx h))
  · exact hasType_err own (hasType_overflow own)

/-- `irotl`, `irotr`: a's K bits rotated, read back as a value of T. -/
theorem rowIrot_typed : RowResultsTyped rowIrot := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, k⟩ := d
  obtain ⟨rfl, _, _⟩ := intShift?_some (show intShift? vs = some (t, x, k) from hd)
  obtain rfl := OperandsTyped.shift hty
  obtain rfl := admitsShift_rt (show admitsShift id (Inventory.of own) [] o targs [t.ty, Ty.u32] = some rt from hadm)
  subst hv
  have key : ∀ s, HasType (Inventory.of own) t.ty (t.val (rotlValue t x s)) :=
    fun s => hasType_int _ (wrap_mem t _)
  simp only [ScalarRow.valueAt, rowIrot]
  split <;> exact key _

/-- `ibswap`: a's bytes reversed, read back as a value of T. -/
theorem rowIbswap_typed : RowResultsTyped rowIbswap := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  have h1 : int1? vs = some (t, x) := by
    simp only [rowIbswap] at hd
    split at hd
    next p hp =>
      split at hd
      next =>
        cases hd
        exact hp
      next => cases hd
    next => cases hd
  obtain ⟨rfl, _⟩ := int1?_some h1
  obtain rfl := OperandsTyped.int1 hty
  obtain rfl := admitsBswap_rt (inv := Inventory.of own) (o := o) (b := t.bits) (s := t.signed) hadm
  subst hv
  exact hasType_int _ (wrap_mem t _)

/-- `==`, `!=`. -/
theorem rowEq_typed : RowResultsTyped rowEq := by
  intro own o targs tys rt n vs v hadm _ hev
  obtain ⟨d, _, _, hv⟩ := ScalarRow.eval_some hev
  subst hv
  obtain rfl := admitsEq_rt (show admitsEq (Inventory.of own) [] o targs tys = some rt from hadm)
  have key : ∀ b, HasType (Inventory.of own) Ty.bool (Owned.bool b) := hasType_bool own
  simp only [ScalarRow.valueAt, rowEq]
  split <;> exact key _

/-- The integer reinterpretation's operand, at its written pair. -/
theorem reinterpretInt_decode {o : Op} {targs : List Ty} {vs : List Owned} {s d : IntTy} {x : Int}
    (h : rowReinterpretInt.decode o targs vs = some (s, d, x)) :
    intPair? targs = some (s, d) ∧ vs = [s.val x] ∧ s.mem x = true := by
  cases hp : intPair? targs with
  | none => simp [rowReinterpretInt, hp] at h
  | some p =>
    obtain ⟨s', d'⟩ := p
    rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [rowReinterpretInt, hp] at h
    · simp only [rowReinterpretInt, hp] at h
      by_cases hr : reinterpretIntPair s' d' = true
      · rw [ite_eq_left hr] at h
        cases hi : intValueOf s' a with
        | none => rw [hi] at h; cases h
        | some x' =>
          rw [hi] at h
          have h' : s' = s ∧ d' = d ∧ x' = x := by simpa using h
          obtain ⟨rfl, rfl, rfl⟩ := h'
          obtain ⟨rfl, hm⟩ := intValueOf_some hi
          exact ⟨rfl, rfl, hm⟩
      · rw [ite_eq_right hr] at h
        cases h
    · simp [rowReinterpretInt, hp] at h

/-- The integer reinterpretation's Result type is its written Dst. -/
theorem reinterpretInt_admits {inv : Inventory} {o : Op} {targs tys : List Ty} {s d : IntTy} {rt : Ty}
    (hp : intPair? targs = some (s, d)) (h : rowReinterpretInt.admits inv [] o targs tys = some rt) :
    rt = d.ty := by
  rcases tys with _ | ⟨t, _ | ⟨u, rest⟩⟩
  · simp [rowReinterpretInt, hp] at h
  · simp only [rowReinterpretInt, hp] at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  · simp [rowReinterpretInt, hp] at h

theorem rowReinterpretInt_typed : RowResultsTyped rowReinterpretInt := by
  intro own o targs tys rt n vs v hadm _ hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dd, x⟩ := d
  obtain ⟨hp, _, _⟩ := reinterpretInt_decode hd
  obtain rfl := reinterpretInt_admits hp hadm
  subst hv
  exact hasType_int _ (wrap_mem dd _)

/-- The float reinterpretation's operand, at its written pair. -/
theorem reinterpretFloat_decode {o : Op} {targs : List Ty} {vs : List Owned} {s d : NumTy} {a : Owned}
    (h : rowReinterpretFloat.decode o targs vs = some (s, d, a)) :
    numPair? targs = some (s, d) ∧ reinterpretFloatPair s d = true ∧ isValueOf s a = true := by
  cases hp : numPair? targs with
  | none => simp [rowReinterpretFloat, hp] at h
  | some p =>
    obtain ⟨s', d'⟩ := p
    rcases vs with _ | ⟨a', _ | ⟨b, rest⟩⟩
    · simp [rowReinterpretFloat, hp] at h
    · simp only [rowReinterpretFloat, hp] at h
      by_cases hc : (reinterpretFloatPair s' d' && isValueOf s' a') = true
      · rw [ite_eq_left hc] at h
        have h' : s' = s ∧ d' = d ∧ a' = a := by simpa using h
        obtain ⟨rfl, rfl, rfl⟩ := h'
        simp only [Bool.and_eq_true] at hc
        exact ⟨rfl, hc.1, hc.2⟩
      · rw [ite_eq_right hc] at h
        cases h
    · simp [rowReinterpretFloat, hp] at h

/-- The float reinterpretation's Result type is its written Dst. -/
theorem reinterpretFloat_admits {inv : Inventory} {o : Op} {targs tys : List Ty} {s d : NumTy} {rt : Ty}
    (hp : numPair? targs = some (s, d)) (h : rowReinterpretFloat.admits inv [] o targs tys = some rt) :
    rt = d.ty := by
  rcases tys with _ | ⟨t, _ | ⟨u, rest⟩⟩
  · simp [rowReinterpretFloat, hp] at h
  · simp only [rowReinterpretFloat, hp] at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  · simp [rowReinterpretFloat, hp] at h

/-- An integer's bits read as a float of its width, and a float's as an
integer of its width. -/
theorem reinterpretFloat_value_typed (own : List (String × Decl)) {s d : NumTy} {a : Owned}
    (hr : reinterpretFloatPair s d = true) (ha : isValueOf s a = true) (n : NanRule) (o : Op) :
    HasType (Inventory.of own) d.ty (rowReinterpretFloat.valueAt n o (s, d, a)) := by
  cases s with
  | int t =>
    cases d with
    | int t' => simp [reinterpretFloatPair] at hr
    | float f =>
      cases a with
      | int b sg x =>
        simp only [isValueOf, Bool.and_eq_true, beq_iff_eq] at ha
        obtain ⟨⟨rfl, rfl⟩, _⟩ := ha
        have hw : t.bits = f.width := by simpa [reinterpretFloatPair] using hr
        have hlt : twos t x < 2 ^ f.width := by
          rw [← hw]
          exact twos_below t x
        exact hasType_float _ hlt
      | _ => simp [isValueOf] at ha
  | float g =>
    cases d with
    | int t =>
      cases a with
      | float w b => exact hasType_int _ (wrap_mem t _)
      | _ => simp [isValueOf] at ha
    | float f => simp [reinterpretFloatPair] at hr

theorem rowReinterpretFloat_typed : RowResultsTyped rowReinterpretFloat := by
  intro own o targs tys rt n vs v hadm _ hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dd, a⟩ := d
  obtain ⟨hp, hr, ha⟩ := reinterpretFloat_decode hd
  obtain rfl := reinterpretFloat_admits hp hadm
  subst hv
  exact reinterpretFloat_value_typed own hr ha n o

/-- A float row of two operands of one float type. -/
theorem float2Row_typed (os : List Op) (res : Ty → Ty) (value : ValueFn (FloatFmt × Nat × Nat))
    (hV : ∀ (own : List (String × Decl)) (n : NanRule) (o : Op) (f : FloatFmt) (x y : Nat),
      x < 2 ^ f.width → y < 2 ^ f.width →
        HasType (Inventory.of own) (res f.ty) ((float2Row os res value).valueAt n o (f, x, y))) :
    RowResultsTyped (float2Row os res value) := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨f, x, y⟩ := d
  obtain ⟨rfl, hx, hy⟩ := flt2?_some (show flt2? vs = some (f, x, y) from hd)
  obtain rfl := OperandsTyped.flt2 hty
  obtain rfl := admitsFloat_rt (show admitsFloat 2 res (Inventory.of own) [] o targs [f.ty, f.ty] = some rt from hadm)
  subst hv
  exact hV own n o f x y hx hy

/-- A float row of one operand. -/
theorem float1Row_typed (os : List Op) (value : ValueFn (FloatFmt × Nat))
    (hV : ∀ (own : List (String × Decl)) (n : NanRule) (o : Op) (f : FloatFmt) (x : Nat),
      x < 2 ^ f.width → HasType (Inventory.of own) f.ty ((float1Row os value).valueAt n o (f, x))) :
    RowResultsTyped (float1Row os value) := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨f, x⟩ := d
  obtain ⟨rfl, hx⟩ := flt1?_some (show flt1? vs = some (f, x) from hd)
  obtain rfl := OperandsTyped.flt1 hty
  obtain rfl := admitsFloat_rt (show admitsFloat 1 id (Inventory.of own) [] o targs [f.ty] = some rt from hadm)
  subst hv
  exact hV own n o f x hx

theorem rowFArith_typed : RowResultsTyped rowFArith := by
  refine float2Row_typed _ _ _ ?_
  intro own n o f x y _ _
  simp only [ScalarRow.valueAt, float2Row]
  apply hasType_float
  apply FRes.toBits_lt
  split
  · exact fsub_below f x y
  · exact fmul_below f x y
  · exact fdiv_below f x y
  · exact fadd_below f x y

theorem rowFsqrt_typed : RowResultsTyped rowFsqrt := by
  refine float1Row_typed _ _ ?_
  intro own n o f x hx
  exact hasType_float _ (FRes.toBits_lt (fsqrt_below f hx) n _)

theorem rowFneg_typed : RowResultsTyped rowFneg := by
  refine float1Row_typed _ _ ?_
  intro own n o f x hx
  exact hasType_float _ (fnegBits_lt hx)

theorem rowFabs_typed : RowResultsTyped rowFabs := by
  refine float1Row_typed _ _ ?_
  intro own n o f x _
  exact hasType_float _ (fabsBits_lt f x)

theorem rowFround_typed : RowResultsTyped rowFround := by
  refine float1Row_typed _ _ ?_
  intro own n o f x hx
  exact hasType_float _ (FRes.toBits_lt (froundTo_below _ f hx) n _)

theorem rowFcopysign_typed : RowResultsTyped rowFcopysign := by
  refine float2Row_typed _ _ _ ?_
  intro own n o f x y _ _
  exact hasType_float _ (fcopysignBits_lt f x y)

theorem rowFminmax_typed : RowResultsTyped rowFminmax := by
  refine float2Row_typed _ _ _ ?_
  intro own n o f x y hx hy
  exact hasType_float _ (FRes.toBits_lt (fminmax_below _ f hx hy) n _)

theorem rowFrem_typed : RowResultsTyped rowFrem := by
  refine float2Row_typed _ _ _ ?_
  intro own n o f x y hx _
  exact hasType_float _ (FRes.toBits_lt (frem_below f hx y) n _)

theorem rowFcmp_typed : RowResultsTyped rowFcmp := by
  refine float2Row_typed _ _ _ ?_
  intro own n o f x y _ _
  exact hasType_bool own _

theorem rowFne_typed : RowResultsTyped rowFne := by
  refine float2Row_typed _ _ _ ?_
  intro own n o f x y _ _
  exact hasType_bool own _

theorem rowFfma_typed : RowResultsTyped rowFfma := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨f, x, y, z⟩ := d
  obtain ⟨rfl, _, _, _⟩ := flt3?_some (show flt3? vs = some (f, x, y, z) from hd)
  obtain rfl := OperandsTyped.flt3 hty
  obtain rfl := admitsFloat_rt (show admitsFloat 3 id (Inventory.of own) [] o targs [f.ty, f.ty, f.ty] = some rt from hadm)
  subst hv
  exact hasType_float _ (FRes.toBits_lt (ffma_below f x y z) n _)

/-- `finf` and `fnan` decode their written format, with no operand. -/
theorem rowFconst_decode {o : Op} {targs : List Ty} {vs : List Owned} {f : FloatFmt}
    (h : rowFconst.decode o targs vs = some f) : targs = [f.ty] ∧ vs = [] := by
  rcases targs with _ | ⟨t, _ | ⟨t2, rest⟩⟩
  · simp [rowFconst] at h
  · rcases vs with _ | ⟨a, rest⟩
    · simp only [rowFconst] at h
      split at h
      next g hg =>
        cases h
        exact ⟨congrArg (fun x => [x]) (NumTy.ofTy?_ty hg).symm, rfl⟩
      next => cases h
    · simp [rowFconst] at h
  · simp [rowFconst] at h

/-- `finf`, `fnan`: positive infinity and the canonical quiet NaN of the
written format. -/
theorem rowFconst_typed : RowResultsTyped rowFconst := by
  intro own o targs tys rt n vs v hadm _ hev
  obtain ⟨f, hd, _, hv⟩ := ScalarRow.eval_some hev
  subst hv
  obtain ⟨rfl, rfl⟩ := rowFconst_decode hd
  have hrt : rt = f.ty := by
    rcases tys with _ | ⟨u, rest⟩
    · simp only [rowFconst] at hadm
      split at hadm
      next => exact (Option.some.inj hadm).symm
      next => cases hadm
    · simp [rowFconst] at hadm
  subst hrt
  simp only [ScalarRow.valueAt, rowFconst]
  split
  · exact hasType_float _ (canonicalNaN_lt f)
  · exact hasType_float _ (infBits_lt f false)

/-- `band`, `bor`, `bxor`. -/
theorem rowBool2_typed : RowResultsTyped rowBool2 := by
  intro own o targs tys rt n vs v hadm _ hev
  obtain ⟨d, _, _, hv⟩ := ScalarRow.eval_some hev
  subst hv
  obtain rfl := admitsBool_rt (show admitsBool 2 (Inventory.of own) [] o targs tys = some rt from hadm)
  exact hasType_bool own _

/-- `bnot`. -/
theorem rowBnot_typed : RowResultsTyped rowBnot := by
  intro own o targs tys rt n vs v hadm _ hev
  obtain ⟨d, _, _, hv⟩ := ScalarRow.eval_some hev
  subst hv
  obtain rfl := admitsBool_rt (show admitsBool 1 (Inventory.of own) [] o targs tys = some rt from hadm)
  exact hasType_bool own _

/-- A row of `cvt`: where its Domain holds, its value is a value of Dst. -/
theorem cvtRow_typed (k : ConvClass) (facts : FactCtx → List ResultFact) (route : FactCtx → DomRoute) :
    RowResultsTyped (cvtRow k facts route) := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, hdom, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dd, a⟩ := d
  have hdc : decodeConv targs vs = some (s, dd, a) := by
    simp only [cvtRow] at hd
    split at hd
    next p hp =>
      split at hd
      next =>
        cases hd
        exact hp
      next => cases hd
    next => cases hd
  obtain ⟨ts, td, rfl, _, htd, rfl, hva⟩ := decodeConv_some hdc
  obtain ⟨t, rfl⟩ := OperandsTyped.one hty
  obtain rfl := admitsConv_rt (show admitsConv (selectsClass k) (Inventory.of own) [] o [ts, td] [t] = some rt from hadm)
  subst hv
  rw [← NumTy.ofTy?_ty htd]
  exact hasType_of_isValueOf _ (cvtValue_isValueOf s dd a (show cvtDomain s dd a = true from hdom) hva)

/-- `cvt.checked`: `Ok` of `cvt`'s value where its Domain holds, and
`Err(error: NarrowError())` otherwise. -/
theorem rowCvtChecked_typed : RowResultsTyped rowCvtChecked := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dd, a⟩ := d
  obtain ⟨ts, td, rfl, _, htd, rfl, hva⟩ :=
    decodeConv_some (show decodeConv targs vs = some (s, dd, a) from hd)
  obtain ⟨t, rfl⟩ := OperandsTyped.one hty
  obtain rfl := admitsAnyConv_rt
    (show admitsAnyConv (fun _ _ => true) (fun d => Ty.result d Ty.narrowError) (Inventory.of own) [] o [ts, td] [t] = some rt
      from hadm)
  subst hv
  rw [← NumTy.ofTy?_ty htd]
  show HasType _ (Ty.result dd.ty Ty.narrowError)
    (if cvtDomain s dd a then okValue (cvtValue s dd a) else errValue (tagValue 0))
  split
  · rename_i h
    exact hasType_ok own (hasType_of_isValueOf _ (cvtValue_isValueOf s dd a h hva))
  · exact hasType_err own (hasType_narrowError own)

/-- `cvt.defined`. -/
theorem rowCvtDefined_typed : RowResultsTyped rowCvtDefined := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dd, a⟩ := d
  obtain ⟨ts, td, rfl, _, _, rfl, _⟩ := decodeConv_some (show decodeConv targs vs = some (s, dd, a) from hd)
  obtain ⟨t, rfl⟩ := OperandsTyped.one hty
  obtain rfl := admitsAnyConv_rt
    (show admitsAnyConv (fun _ _ => true) (fun _ => Ty.bool) (Inventory.of own) [] o [ts, td] [t] = some rt from hadm)
  subst hv
  exact hasType_bool own _

/-- `cvt.wrap`'s operand, at its written pair of integer types. -/
theorem cvtWrap_decode {o : Op} {targs : List Ty} {vs : List Owned} {s d : IntTy} {x : Int}
    (h : rowCvtWrap.decode o targs vs = some (s, d, x)) : intPair? targs = some (s, d) ∧ vs = [s.val x] := by
  cases hp : intPair? targs with
  | none => simp [rowCvtWrap, hp] at h
  | some p =>
    obtain ⟨s', d'⟩ := p
    rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [rowCvtWrap, hp] at h
    · simp only [rowCvtWrap, hp] at h
      cases hi : intValueOf s' a with
      | none => rw [hi] at h; cases h
      | some x' =>
        rw [hi] at h
        have h' : s' = s ∧ d' = d ∧ x' = x := by simpa using h
        obtain ⟨rfl, rfl, rfl⟩ := h'
        obtain ⟨rfl, _⟩ := intValueOf_some hi
        exact ⟨rfl, rfl⟩
    · simp [rowCvtWrap, hp] at h

/-- `cvt.wrap`: wrap_Dst(a). -/
theorem rowCvtWrap_typed : RowResultsTyped rowCvtWrap := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dd, x⟩ := d
  obtain ⟨hp, rfl⟩ := cvtWrap_decode hd
  obtain ⟨ts, td, rfl, _, htd⟩ := intPair?_some hp
  obtain ⟨t, rfl⟩ := OperandsTyped.one hty
  obtain rfl := admitsAnyConv_rt
    (show admitsAnyConv (fun s d => s.isInt && d.isInt) id (Inventory.of own) [] o [ts, td] [t] = some rt from hadm)
  subst hv
  rw [← NumTy.ofTy?_ty htd]
  exact hasType_int _ (wrap_mem dd _)

/-- `cvt.nearest`: `cvt`'s value where its Domain holds, and otherwise the
rounding to the float Dst. -/
theorem rowCvtNearest_typed : RowResultsTyped rowCvtNearest := by
  intro own o targs tys rt n vs v hadm hty hev
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨s, dd, a⟩ := d
  have hdc : decodeConv targs vs = some (s, dd, a) ∧ dd.isInt = false := by
    simp only [rowCvtNearest] at hd
    split at hd
    next p hp =>
      split at hd
      next => cases hd
      next hi =>
        cases hd
        exact ⟨hp, by simpa using hi⟩
    next => cases hd
  obtain ⟨hdc, hfl⟩ := hdc
  obtain ⟨ts, td, rfl, _, htd, rfl, hva⟩ := decodeConv_some hdc
  obtain ⟨t, rfl⟩ := OperandsTyped.one hty
  obtain rfl := admitsAnyConv_rt
    (show admitsAnyConv (fun _ d => !d.isInt) id (Inventory.of own) [] o [ts, td] [t] = some rt from hadm)
  subst hv
  rw [← NumTy.ofTy?_ty htd]
  exact hasType_of_isValueOf _ (nearestValue_isValueOf hfl hva)

/-- Every row of the table gives values of its Result type. -/
theorem scalarRows_typed : ∀ row ∈ scalarRows, RowResultsTyped row := by
  intro row h
  simp only [scalarRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exact2_typed.1
  · exact exact2_typed.2.1
  · exact exact2_typed.2.2.1
  · exact exact2_typed.2.2.2.1
  · exact exact2_typed.2.2.2.2
  · exact exact1_typed.1
  · exact exact1_typed.2
  · exact exactShift_typed.1
  · exact exactShift_typed.2
  · exact rowAddWrap_typed
  · exact rowSubWrap_typed
  · exact rowMulWrap_typed
  · exact rowInegWrap_typed
  · exact rowIabsWrap_typed
  · exact rowIshlWrap_typed
  · exact rowIshrWrap_typed
  · exact int2Bool_typed.1
  · exact rowDefined1_typed
  · exact rowDefinedShift_typed
  · exact rowChecked3_typed
  · exact rowCheckedDiv_typed
  · exact rowChecked1_typed
  · exact rowAddSat_typed
  · exact rowSubSat_typed
  · exact rowMulSat_typed
  · exact rowImin_typed
  · exact rowImax_typed
  · exact rowImulhi_typed
  · exact rowIand_typed
  · exact rowIor_typed
  · exact rowIxor_typed
  · exact rowInot_typed
  · exact rowIrot_typed
  · exact rowIpopcount_typed
  · exact rowIclz_typed
  · exact rowIctz_typed
  · exact rowIbswap_typed
  · exact rowEq_typed
  · exact int2Bool_typed.2
  · exact rowReinterpretInt_typed
  · exact rowReinterpretFloat_typed
  · exact rowFArith_typed
  · exact rowFsqrt_typed
  · exact rowFfma_typed
  · exact rowFneg_typed
  · exact rowFabs_typed
  · exact rowFcopysign_typed
  · exact rowFminmax_typed
  · exact rowFround_typed
  · exact rowFrem_typed
  · exact rowFcmp_typed
  · exact rowFne_typed
  · exact rowFconst_typed
  · exact rowBool2_typed
  · exact rowBnot_typed
  · exact cvtRow_typed _ _ _
  · exact cvtRow_typed _ _ _
  · exact cvtRow_typed _ _ _
  · exact cvtRow_typed _ _ _
  · exact cvtRow_typed _ _ _
  · exact cvtRow_typed _ _ _
  · exact rowCvtChecked_typed
  · exact rowCvtDefined_typed
  · exact rowCvtWrap_typed
  · exact rowCvtNearest_typed

/-! ## The NaN rule read only where a result is a NaN -/

/-- `NanRuleAffectsOnlyNanBits` at one row. -/
def NanOnlyAffectsNan (row : ScalarRow) : Prop :=
  ∀ (n n' : NanRule) (o : Op) (targs : List Ty) (vs : List Owned),
    row.eval n o targs vs = row.eval n' o targs vs ∨
    ∃ (f : FloatFmt) (x y : Nat), row.eval n o targs vs = some (f.val x) ∧
      row.eval n' o targs vs = some (f.val y) ∧ isNaNBits f x = true ∧ isNaNBits f y = true

/-- A row whose value under a rule is the encoding an operation's result has
under it: the rule picks bits only where that result is a NaN, and every
encoding it gives there is a NaN of the format. -/
theorem nanOnly_of_toBits {row : ScalarRow}
    (h : ∀ o d, ∃ (f : FloatFmt) (r : FRes) (ops : List Nat),
      ∀ n, row.valueAt n o d = f.val (r.toBits n f ops)) :
    NanOnlyAffectsNan row := by
  intro n n' o targs vs
  cases hdec : row.decode o targs vs with
  | none =>
    left
    simp [ScalarRow.eval, hdec]
  | some d =>
    by_cases hdom : row.domain o d = true
    · have e : ∀ m, row.eval m o targs vs = some (row.valueAt m o d) := fun m => by
        simp [ScalarRow.eval, hdec, hdom]
      rw [e n, e n']
      obtain ⟨f, r, ops, hv⟩ := h o d
      rw [hv n, hv n']
      cases r with
      | bits b => exact Or.inl rfl
      | nan =>
        exact Or.inr ⟨f, _, _, rfl, rfl, NanRule.produce_isNaN n f ops, NanRule.produce_isNaN n' f ops⟩
    · left
      simp [ScalarRow.eval, hdec, hdom]

theorem rowFArith_nan : NanOnlyAffectsNan rowFArith :=
  nanOnly_of_toBits fun _ _ => ⟨_, _, _, fun _ => rfl⟩

theorem rowFsqrt_nan : NanOnlyAffectsNan rowFsqrt :=
  nanOnly_of_toBits fun _ _ => ⟨_, _, _, fun _ => rfl⟩

theorem rowFfma_nan : NanOnlyAffectsNan rowFfma :=
  nanOnly_of_toBits fun _ _ => ⟨_, _, _, fun _ => rfl⟩

theorem rowFminmax_nan : NanOnlyAffectsNan rowFminmax :=
  nanOnly_of_toBits fun _ _ => ⟨_, _, _, fun _ => rfl⟩

theorem rowFround_nan : NanOnlyAffectsNan rowFround :=
  nanOnly_of_toBits fun _ _ => ⟨_, _, _, fun _ => rfl⟩

theorem rowFrem_nan : NanOnlyAffectsNan rowFrem :=
  nanOnly_of_toBits fun _ _ => ⟨_, _, _, fun _ => rfl⟩

end Values

open Values

/-! ## The statements -/

theorem resultsInResultType : ResultsInResultType := by
  intro own o targs tys row rt n vs v hs hty hev
  obtain ⟨hmem, _, hadm⟩ := Op.select?_some hs
  exact scalarRows_typed row hmem own o targs tys rt n vs v hadm hty hev

theorem nanRuleAffectsOnlyNanBits : NanRuleAffectsOnlyNanBits := by
  intro row hrow n n' o targs vs
  cases hr : row.readsNanRule
  · exact Or.inl (tableFixedNanBits.2 row hrow hr n n' o targs vs)
  · have hrow' := hrow
    simp only [scalarRows, List.mem_cons, List.not_mem_nil, or_false] at hrow'
    rcases hrow' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact absurd hr (by decide))
    · exact rowFArith_nan n n' o targs vs
    · exact rowFsqrt_nan n n' o targs vs
    · exact rowFfma_nan n n' o targs vs
    · exact rowFminmax_nan n n' o targs vs
    · exact rowFround_nan n n' o targs vs
    · exact rowFrem_nan n n' o targs vs

end Kernel
