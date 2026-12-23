import Whitefoot.OpStatements

/-!
# Lemmas the proofs of part L5 share

What the pieces of part L5's proofs read from one place
(`research/investigations/spec-redesign/LEAN-L5.md`, "The pieces of the
proofs"):

- `ResultFactsSound` at one row (`RowFactsSound`), and the row a family
  selects (`Op.select?_some`);
- the operands a row decodes (`ScalarRow.eval_some`, `int1?_some`,
  `int2?_some`, `sint1?_some`, `intShift?_some`), the operand types that come
  with them (`OperandsTyped.int1`, `OperandsTyped.int2`,
  `OperandsTyped.shift`) and the integer type a step's facts read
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
- the monotonicity `CornerHullExact` asks for, of an expression
  nondecreasing in each operand (`MonotoneOnParts.of_le`,
  `monotoneOnParts_add`), and operand values drawn from their parts
  (`inParts1`, `inParts2`, `parts2_nonempty`);
- two rows' facts proved with them: `+`'s with no premise
  (`rowAdd_facts_sound`), and `+wrap`'s with `CornerHullExact` as a premise
  (`rowAddWrap_facts_sound`), the form in which a piece takes another
  piece's statement.
-/

universe u v

namespace Kernel

/-! ## A row's part of `ResultFactsSound` -/

/-- `ResultFactsSound` at one row's facts cell: each Result fact the cell
publishes holds of the application it publishes it for. -/
def RowFactsSound (row : ScalarRow) : Prop :=
  ∀ (inv : Inventory) (o : Op) (targs tys : List Ty) (rt : Ty) (n : NanRule)
    (lay : Layouts) (c : FactCtx) (vs : List Owned) (v : Owned),
    o.select? inv [] targs tys = some (row, rt) → c.tys = tys → c.targs = targs → c.Admits vs →
      OperandsTyped inv tys vs → row.eval n o targs vs = some v →
        ∀ f ∈ row.facts o c, f.Holds inv [] n lay (appEnv tys vs rt v)

/-- An element `List.findSome?` gives some value for is one of the list's. -/
theorem mem_of_findSome? {α : Type u} {β : Type v} {f : α → Option β} {b : β} :
    ∀ (l : List α), l.findSome? f = some b → ∃ a, a ∈ l ∧ f a = some b
  | [], h => by simp at h
  | a :: l, h => by
    cases ha : f a with
    | none =>
      have h' : l.findSome? f = some b := by simpa [List.findSome?, ha] using h
      obtain ⟨a', hm, h''⟩ := mem_of_findSome? l h'
      exact ⟨a', List.mem_cons.mpr (Or.inr hm), h''⟩
    | some b' =>
      have hb : b' = b := by simpa [List.findSome?, ha] using h
      subst hb
      exact ⟨a, List.mem_cons.mpr (Or.inl rfl), ha⟩

/-- The row a family selects is a row of the table that names the family,
and its Operand types cell admits the operand types with that Result type. -/
theorem Op.select?_some {inv : Inventory} {ctx : List Bound} {o : Op} {targs tys : List Ty}
    {row : ScalarRow} {rt : Ty} (h : o.select? inv ctx targs tys = some (row, rt)) :
    row ∈ scalarRows ∧ row.ops.contains o = true ∧ row.admits inv ctx o targs tys = some rt := by
  unfold Op.select? at h
  obtain ⟨row', hmem, hrow⟩ := mem_of_findSome? _ h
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

/-! ## The operands a row decodes -/

/-- A row has a value only at operands it decodes, where its Domain holds,
and the value is its Result value there. -/
theorem ScalarRow.eval_some {row : ScalarRow} {n : NanRule} {o : Op} {targs : List Ty}
    {vs : List Owned} {v : Owned} (h : row.eval n o targs vs = some v) :
    ∃ d, row.decode o targs vs = some d ∧ row.domain o d = true ∧ row.valueAt n o d = v := by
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

/-- The integer type a step's facts read is its first operand's. -/
theorem FactCtx.intTy?_of_tys {c : FactCtx} {t : IntTy} {rest : List Ty} (h : c.tys = t.ty :: rest) :
    c.intTy? = some t := by
  simp [FactCtx.intTy?, h, IntTy.ty, NumTy.ofTy?, IntTy.ofShape?_self]

theorem atIntTy_of {c : FactCtx} {t : IntTy} (h : c.intTy? = some t) (k : IntTy → List ResultFact) :
    atIntTy c k = k t := by
  simp [atIntTy, h]

/-! ## What a fact's relation means -/

section Meaning

variable {inv : Inventory} {ctx : List Bound} {n : NanRule} {lay : Layouts}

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

theorem factFrame_bound (env : FactEnv) : (factFrame inv ctx n lay env).bound = [] := rfl

theorem factSetting_constant (x : String) : (factSetting inv ctx n lay).constant x = none := rfl

end Meaning

/-- The root of a name in an environment's frame: the first entry of that
name, holding its value. -/
theorem factFrame_lookup {inv : Inventory} {ctx : List Bound} {n : NanRule} {lay : Layouts} (x : String) :
    ∀ env : FactEnv, (factFrame inv ctx n lay env).lookup x =
      (List.lookup x env).map fun p =>
        ({ name := x, root := .binding ([], 0) x, held := .owned p.1, ty := p.2 } :
          RootEntry (factSetting inv ctx n lay))
  | [] => rfl
  | (y, v, t) :: rest => by
    have ih := factFrame_lookup (inv := inv) (ctx := ctx) (n := n) (lay := lay) x rest
    unfold RelFrame.lookup at ih ⊢
    show List.find? (fun e => e.name == x)
        ((⟨y, .binding ([], 0) y, .owned v, t⟩ : RootEntry (factSetting inv ctx n lay)) ::
          (factFrame inv ctx n lay rest).roots) = _
    first | rw [List.find?_cons] | simp only [List.find?]
    by_cases hxy : x = y
    · subst hxy
      simp [List.lookup]
    · have h1 : (y == x) = false := by simp [Ne.symm hxy]
      have h2 : (x == y) = false := by simp [hxy]
      simp only [h1, List.lookup, h2]
      exact ih

section Meaning

variable {inv : Inventory} {ctx : List Bound} {n : NanRule} {lay : Layouts}

/-- A read of a name in an environment's frame: the name's root, holding its
value. -/
theorem readAt_name_of {env : FactEnv} {x : String} {w : Owned} {t : Ty}
    (hx : List.lookup x env = some (w, t)) (b : Bool) :
    readAt (factSetting inv ctx n lay) (factFrame inv ctx n lay env) b (.name x) =
      some (.held (.binding ([], 0) x) (.owned w), t, false) := by
  have hl := factFrame_lookup (inv := inv) (ctx := ctx) (n := n) (lay := lay) x env
  rw [hx] at hl
  have hb : List.lookup x (factFrame inv ctx n lay env).bound = none := by
    first | rfl | simp [factFrame_bound]
  have hl' : (factFrame inv ctx n lay env).lookup x =
      some ({ name := x, root := .binding ([], 0) x, held := .owned w, ty := t } :
        RootEntry (factSetting inv ctx n lay)) := hl
  -- The two sides agree up to the setting's type of types, which `rfl`
  -- unfolds.
  first
  | (simp only [readAt, hb, hl']; done)
  | (simp only [readAt, hb, hl']; rfl)
  | (simp [readAt, hb, hl']; done)
  | (rw [readAt]; simp [hb, hl']; rfl)

/-- A name's value in an environment's frame. -/
theorem evalVal_name (env : FactEnv) (x : String) :
    evalVal (factSetting inv ctx n lay) (factFrame inv ctx n lay env) (.name x) =
      (List.lookup x env).map fun p => Val.ofOwned p.1 := by
  have hl := factFrame_lookup (inv := inv) (ctx := ctx) (n := n) (lay := lay) x env
  have hb := factFrame_bound (inv := inv) (ctx := ctx) (n := n) (lay := lay) env
  cases hk : List.lookup x env with
  | none =>
    rw [hk] at hl
    simp [evalVal, hb, hl, constRead, factSetting_constant]
  | some p =>
    rw [hk] at hl
    simp [evalVal, hb, hl]

theorem evalVal_name_int {env : FactEnv} {x : String} {z : Int} (h : envInt env x = some z) :
    evalVal (factSetting inv ctx n lay) (factFrame inv ctx n lay env) (.name x) = some (.int z) := by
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
theorem evalVal_arith {inv : Inventory} {ctx : List Bound} {n : NanRule} {lay : Layouts} {env : FactEnv} :
    ∀ (t : Term) (z : Int), t.arith (envInt env) = some z →
      evalVal (factSetting inv ctx n lay) (factFrame inv ctx n lay env) t = some (.int z)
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
        have iha := evalVal_arith (inv := inv) (ctx := ctx) (n := n) (lay := lay) a x ha
        have ihb := evalVal_arith (inv := inv) (ctx := ctx) (n := n) (lay := lay) b y hb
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
        have iha := evalVal_arith (inv := inv) (ctx := ctx) (n := n) (lay := lay) a x ha
        have ihb := evalVal_arith (inv := inv) (ctx := ctx) (n := n) (lay := lay) b y hb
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
        have iha := evalVal_arith (inv := inv) (ctx := ctx) (n := n) (lay := lay) a x ha
        have ihb := evalVal_arith (inv := inv) (ctx := ctx) (n := n) (lay := lay) b y hb
        simp [evalVal, iha, ihb, Val.asInt, hz]
  | .entry _, _, h => by simp [Term.arith] at h
  | .field .., _, h => by simp [Term.arith] at h
  | .payload .., _, h => by simp [Term.arith] at h
  | .deref _, _, h => by simp [Term.arith] at h
  | .index .., _, h => by simp [Term.arith] at h
  | .measure .., _, h => by simp [Term.arith] at h
  | .row .., _, h => by simp [Term.arith] at h

section Meaning

variable {inv : Inventory} {ctx : List Bound} {n : NanRule} {lay : Layouts}

/-- A comparison of two such terms is the comparison of their values. -/
theorem relHolds_cmp {env : FactEnv} {op : Cmp} {a b : Term} {x y : Int}
    (ha : a.arith (envInt env) = some x) (hb : b.arith (envInt env) = some y) :
    relHolds inv ctx n lay env (.cmp op a b) ↔ op.eval x y = true := by
  have e1 := evalVal_arith (inv := inv) (ctx := ctx) (n := n) (lay := lay) a x ha
  have e2 := evalVal_arith (inv := inv) (ctx := ctx) (n := n) (lay := lay) b y hb
  unfold relHolds
  simp [evalRel, e1, e2]

theorem relHolds_le {env : FactEnv} {a b : Term} {x y : Int}
    (ha : a.arith (envInt env) = some x) (hb : b.arith (envInt env) = some y) :
    relHolds inv ctx n lay env (rLe a b) ↔ x ≤ y := by
  unfold rLe
  rw [relHolds_cmp ha hb]
  simp [Cmp.eval]

theorem relHolds_eq {env : FactEnv} {a b : Term} {x y : Int}
    (ha : a.arith (envInt env) = some x) (hb : b.arith (envInt env) = some y) :
    relHolds inv ctx n lay env (rEq a b) ↔ x = y := by
  unfold rEq
  rw [relHolds_cmp ha hb]
  simp [Cmp.eval]

/-- `x <= y` holds where both sides have values in that order; `simp` with
the environment's lemmas finds the values. -/
theorem relHolds_le_of {env : FactEnv} {a b : Term}
    (h : ∃ x y, a.arith (envInt env) = some x ∧ b.arith (envInt env) = some y ∧ x ≤ y) :
    relHolds inv ctx n lay env (rLe a b) := by
  obtain ⟨x, y, ha, hb, hxy⟩ := h
  exact (relHolds_le ha hb).mpr hxy

theorem relHolds_eq_of {env : FactEnv} {a b : Term}
    (h : ∃ x y, a.arith (envInt env) = some x ∧ b.arith (envInt env) = some y ∧ x = y) :
    relHolds inv ctx n lay env (rEq a b) := by
  obtain ⟨x, y, ha, hb, hxy⟩ := h
  exact (relHolds_eq ha hb).mpr hxy

theorem relHolds_and {env : FactEnv} {p q : Rel} :
    relHolds inv ctx n lay env (rAnd p q) ↔ relHolds inv ctx n lay env p ∧ relHolds inv ctx n lay env q := by
  unfold relHolds rAnd
  cases hp : evalRel (factSetting inv ctx n lay) (factFrame inv ctx n lay env) p with
  | none => simp [evalRel, hp]
  | some x =>
    cases hq : evalRel (factSetting inv ctx n lay) (factFrame inv ctx n lay env) q with
    | none => simp [evalRel, hp, hq]
    | some y => simp [evalRel, hp, hq]

theorem ResultFact.holds_plain {r : Rel} {env : FactEnv} :
    (ResultFact.plain r).Holds inv ctx n lay env ↔ relHolds inv ctx n lay env r := by
  first | exact Iff.rfl | simp only [ResultFact.Holds]

theorem ResultFact.holds_whenC {c : Bool} {f : ResultFact} {env : FactEnv} :
    (ResultFact.whenC c f).Holds inv ctx n lay env ↔ (c = true → f.Holds inv ctx n lay env) := by
  first | exact Iff.rfl | simp only [ResultFact.Holds]

theorem ResultFact.holds_whenG {g : Rel} {f : ResultFact} {env : FactEnv} :
    (ResultFact.whenG g f).Holds inv ctx n lay env ↔
      (relHolds inv ctx n lay env g → f.Holds inv ctx n lay env) := by
  first | exact Iff.rfl | simp only [ResultFact.Holds]

theorem intMax_le {a b c : Int} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c := by
  first | omega | (rw [Int.max_def]; split <;> omega)

theorem le_intMin {a b c : Int} (h1 : a ≤ b) (h2 : a ≤ c) : a ≤ min b c := by
  first | omega | (rw [Int.min_def]; split <;> omega)

/-! ## The interval facts of a hull -/

/-- The interval facts of [lo, hi] hold of a result of T in [lo, hi]. -/
theorem itvFacts_holds {env : FactEnv} {t : IntTy} {lo hi z : Int}
    (hr : envInt env "r" = some z) (hz : t.mem z = true) (hlo : lo ≤ z) (hhi : z ≤ hi) :
    ∀ f ∈ itvFacts t lo hi, f.Holds inv ctx n lay env := by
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
    ∀ f ∈ hullFacts t h, f.Holds inv ctx n lay env := by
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
    ∀ f ∈ hullWhen t c h, f.Holds inv ctx n lay env := by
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

/-- Two operands' intervals that hold their values are nonempty parts. -/
theorem parts2_nonempty {I J : Itv} {x y : Int} (hx : I.mem x = true) (hy : J.mem y = true) :
    ∀ p ∈ [[I], [J]], ∀ i ∈ p, i.lo ≤ i.hi := by
  intro p hp i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [List.mem_singleton] at hi
    subst hi
    exact Itv.lo_le_hi hx
  · rw [List.mem_singleton] at hi
    subst hi
    exact Itv.lo_le_hi hy

/-! ## Two rows' facts -/

/-- `+` publishes r == a + b, which holds of its value. -/
theorem rowAdd_facts_sound : RowFactsSound rowAdd := by
  intro inv o targs tys rt n lay c vs v hs _ _ _ hty hev f hf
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
  intro inv o targs tys rt n lay c vs v _ hct _ hadm hty hev f hf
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
