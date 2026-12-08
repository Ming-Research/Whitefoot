import Whitefoot.OpProof.Common

/-!
# The proofs of part L5: Result values and the NaN rule

The proofs of `ResultsInResultType` and `NanRuleAffectsOnlyNanBits` (item
863). `research/investigations/spec-redesign/LEAN-L5.md`, "The pieces of the
proofs", names the statements this file may take as premises; it takes none,
and reads `tableFixedNanBits`, which `OpStatements.lean` proves.

- the values of a type: an integer in its range, a float's encoding below
  2^width (`hasType_int`, `hasType_float`, `hasType_of_isValueOf`), and the
  variants of the prelude's `Bool`, `Result`, `Overflow`, `DivError` and
  `NarrowError` at a program's inventory (`hasType_bool`, `hasType_ok`,
  `hasType_err`);
- the Result type each Operand types cell gives at the operand types of the
  values its row decodes;
- each integer row's value in its type's range;
- the rounding's bound: the significand `roundBinary` selects is below 2^p
  (`floorLog_below`, `roundBinary_m_lt`), so `roundBits` gives an encoding
  below 2^width (`roundBits_lt`);
- each float row's encoding below 2^width, and the conversions' values;
- each row's results typed (`RowResultsTyped`), giving `resultsInResultType`;
- the NaN rule read only where a result is a NaN, giving
  `nanRuleAffectsOnlyNanBits`.
-/

namespace Kernel

/-! ## The values of a type -/

theorem inRange_of_mem {t : IntTy} {z : Int} (h : t.mem z = true) : inRange t.bits t.signed z = true := by
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp h
  cases t <;> simp [inRange, IntTy.lo, IntTy.hi, IntTy.bits, IntTy.signed] at h1 h2 ⊢ <;> omega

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
  unfold FloatFmt.ofWidth? at h
  split at h <;> first | simp_all [FloatFmt.width] | (cases h; rfl) | cases h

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

/-- A prelude declaration is the one a program's inventory finds. -/
theorem Inventory.of_find?_prelude (own : List (String × Decl)) {n : String} {decl : Decl}
    (h : Prelude.decls.find? (fun x => x.1 == DeclId.prelude n) = some (DeclId.prelude n, decl)) :
    (Inventory.of own).find? (.prelude n) = some decl := by
  first
    | (simp only [Inventory.find?, Inventory.of, List.find?_append, h] <;> rfl)
    | simp [Inventory.find?, Inventory.of, List.find?_append, h]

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
  first | rfl | (simp [namedRow]; done)

theorem namedRow_result (cs : List CArg) : namedRow (.prelude "Result") cs = none := by
  first | rfl | (simp [namedRow]; done) | (cases cs <;> first | rfl | (simp [namedRow]; done))

theorem namedRow_overflow : namedRow (.prelude "Overflow") [] = none := by
  first | rfl | (simp [namedRow]; done)

theorem namedRow_divError : namedRow (.prelude "DivError") [] = none := by
  first | rfl | (simp [namedRow]; done)

theorem namedRow_narrowError : namedRow (.prelude "NarrowError") [] = none := by
  first | rfl | (simp [namedRow]; done)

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
    (rowOf_enum (namedRow_result []) hf rfl) hv ?_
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
  have h1 := t.lo_le_zero
  have h2 := t.zero_le_hi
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
  have h1 := t.lo_le_zero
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
  have h1 := t.lo_le_zero
  have h2 := t.zero_le_hi
  rw [IntTy.mem_iff]
  simp only [divValue, tquot]
  generalize a.natAbs / b.natAbs = Q at hQA hQ12 ⊢
  cases hs : t.signed
  · have hlo : t.lo = 0 := IntTy.lo_unsigned hs
    by_cases ha0 : a < 0 <;> by_cases hb0' : b < 0 <;> simp [ha0, hb0'] <;> omega
  · have hhi := IntTy.hi_signed hs
    have hlo := IntTy.lo_signed hs
    have hov' := hov rfl
    by_cases ha0 : a < 0 <;> by_cases hb0' : b < 0 <;> simp [ha0, hb0'] <;> omega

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
  constructor
  · intro ha
    by_cases hb0 : b < 0 <;> simp [Int.not_lt.mpr ha, hb0] <;> omega
  · intro ha
    by_cases hb0 : b < 0 <;> simp [ha, hb0] <;> omega

theorem remValue_mem {t : IntTy} {a b : Int} (ha : t.mem a = true) : t.mem (remValue a b) = true := by
  have h1 := t.lo_le_zero
  have h2 := t.zero_le_hi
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
    rw [if_pos ha]
    have h1 := Nat.div_le_self a.toNat d
    have h2 : (a.toNat : Int) = a := Int.toNat_of_nonneg ha
    generalize a.toNat / d = q at h1 ⊢
    omega
  · intro ha
    rw [if_neg (by omega)]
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
  have h1 := t.lo_le_zero
  have h2 := t.zero_le_hi
  obtain ⟨ha1, ha2⟩ := IntTy.mem_iff.mp ha
  have hb := fdivNat_bounds a hd
  rw [IntTy.mem_iff]
  by_cases h : 0 ≤ a
  · have := hb.1 h; omega
  · have := hb.2 (by omega); omega

/-- `imulhi`'s value floor(a * b / 2^K) lies in T's range. -/
theorem mulhiValue_mem {t : IntTy} {a b : Int} (ha : t.mem a = true) (hb : t.mem b = true) :
    t.mem (mulhiValue t a b) = true := by
  have hM : ∀ z, t.mem z = true → z.natAbs ≤ t.lo.natAbs + (if t.signed then 0 else t.hi.natAbs) := by
    intro z hz
    obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp hz
    cases t <;> simp [IntTy.lo, IntTy.hi, IntTy.signed, IntTy.bits] at h1 h2 ⊢ <;> omega
  have hP : (a * b).natAbs ≤ (t.lo.natAbs + (if t.signed then 0 else t.hi.natAbs)) *
      (t.lo.natAbs + (if t.signed then 0 else t.hi.natAbs)) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hM a ha) (hM b hb)
  have hz0 : t.signed = false → 0 ≤ a * b := by
    intro hs
    have hlo := IntTy.lo_unsigned hs
    obtain ⟨h1, _⟩ := IntTy.mem_iff.mp ha
    obtain ⟨h2, _⟩ := IntTy.mem_iff.mp hb
    exact Int.mul_nonneg (by omega) (by omega)
  unfold mulhiValue fdivNat
  generalize a * b = z at hP hz0 ⊢
  by_cases hz : 0 ≤ z
  · rw [if_pos hz]
    cases t <;> simp [IntTy.mem, IntTy.lo, IntTy.hi, IntTy.signed, IntTy.bits] at hP hz0 ⊢ <;> omega
  · rw [if_neg hz]
    cases t <;> simp [IntTy.mem, IntTy.lo, IntTy.hi, IntTy.signed, IntTy.bits] at hP hz0 ⊢ <;> omega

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
    rw [if_neg Bool.false_ne_true, e]
    exact hg
  · rw [if_pos rfl]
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
  · rw [if_pos hc] at h
    have hb := roundBinary_last h
    generalize 2 ^ (f.prec - 1) = P1 at hb hpp
    generalize 2 ^ f.prec = P at hpp ⊢
    omega
  · rw [if_neg hc] at h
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

/-- Closes `b < 2 ^ f.width` for an encoding a float operation gives. -/
macro "fres_lt" : tactic => `(tactic| first
  | assumption
  | exact infBits_lt _ _
  | exact zeroBits_lt _ _
  | exact canonicalNaN_lt _
  | exact sumBits_lt _ _ _ _ _ _ _
  | exact sqrtBits_lt _ _ _
  | exact roundBits_lt _ _ _ _ (by decide)
  | exact roundBits_lt _ _ _ _ (by simp_all [Nat.pos_iff_ne_zero])
  | exact roundBits_lt _ _ _ _ (by omega)
  | ((repeat' split) <;> assumption))

/-- Closes `FRes.Below f r` for an operation `r` unfolds to by `simp only`. -/
macro "fres_below" : tactic => `(tactic| (
  intro b h
  repeat' split at h
  all_goals cases h
  all_goals fres_lt))

theorem fadd_below (f : FloatFmt) (x y : Nat) : FRes.Below f (fadd f x y) := by
  unfold FRes.Below; simp only [fadd]; fres_below

theorem fsub_below (f : FloatFmt) (x y : Nat) : FRes.Below f (fsub f x y) :=
  fadd_below f x _

theorem fmul_below (f : FloatFmt) (x y : Nat) : FRes.Below f (fmul f x y) := by
  unfold FRes.Below; simp only [fmul]; fres_below

theorem fdiv_below (f : FloatFmt) (x y : Nat) : FRes.Below f (fdiv f x y) := by
  unfold FRes.Below; simp only [fdiv]; fres_below

theorem fsqrt_below (f : FloatFmt) {x : Nat} (hx : x < 2 ^ f.width) : FRes.Below f (fsqrt f x) := by
  unfold FRes.Below; simp only [fsqrt]; fres_below

theorem ffma_below (f : FloatFmt) (x y z : Nat) : FRes.Below f (ffma f x y z) := by
  unfold FRes.Below; simp only [ffma]; fres_below

theorem fminmax_below (isMax : Bool) (f : FloatFmt) {x y : Nat} (hx : x < 2 ^ f.width)
    (hy : y < 2 ^ f.width) : FRes.Below f (fminmax isMax f x y) := by
  unfold FRes.Below; simp only [fminmax]; fres_below

theorem froundTo_below (d : Toward) (f : FloatFmt) {x : Nat} (hx : x < 2 ^ f.width) :
    FRes.Below f (froundTo d f x) := by
  unfold FRes.Below; simp only [froundTo]; fres_below

theorem frem_below (f : FloatFmt) {x : Nat} (hx : x < 2 ^ f.width) (y : Nat) : FRes.Below f (frem f x y) := by
  unfold FRes.Below; simp only [frem]; fres_below

theorem fnegBits_lt {f : FloatFmt} {a : Nat} (h : a < 2 ^ f.width) : fnegBits f a < 2 ^ f.width := by
  unfold fnegBits signBit
  by_cases hc : a / 2 ^ (f.width - 1) % 2 = 1
  · rw [if_pos (by simpa using hc)]
    cases f <;> simp [FloatFmt.width] at h hc ⊢ <;> omega
  · rw [if_neg (by simpa using hc)]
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

end Kernel
