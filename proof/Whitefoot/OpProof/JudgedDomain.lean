module

public import Whitefoot.OpProof.FactsExact
public import Whitefoot.OpProof.Accumulate
public import Whitefoot.OpProof.Values
public import Whitefoot.OpProof.Rounding
public import Whitefoot.OpProof.Hull

/-!
# An operation OP-17 accepts is inside its Domain

`judgeOp17` accepts an occurrence by the row it selects. `judged_domain` says
that where it does, and where each relation the derivation gives it holds of
the operand values, the family's Domain does not fail at those values
[OP-17]. It is the operation table's part of the statement that an accepted
program reaches no operation outside its Domain.
-/

@[expose] public section


namespace Kernel

/-- The families whose rows have a Domain that is not always. -/
def Op.isPartial : Op → Bool
  | .add | .sub | .mul | .div | .rem | .ineg | .iabs | .ishl | .ishr | .cvt => true
  | _ => false

/-- The Domain of every other row is always. -/
theorem total_domain : ∀ row ∈ scalarRows, ∀ o, row.ops.contains o = true → o.isPartial = false →
    ∀ d, row.domain o d = true := by
  have step : ∀ {row : ScalarRow} {rows : List ScalarRow},
      (∀ o, row.ops.contains o = true → o.isPartial = false → ∀ d, row.domain o d = true) →
      (∀ r ∈ rows, ∀ o, r.ops.contains o = true → o.isPartial = false → ∀ d, r.domain o d = true) →
      ∀ r ∈ row :: rows, ∀ o, r.ops.contains o = true → o.isPartial = false → ∀ d, r.domain o d = true := by
    intro row rows h1 h2 r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h1
    · exact h2 r hr
  have of_partial : ∀ {row : ScalarRow} {o' : Op}, row.ops = [o'] → o'.isPartial = true →
      ∀ o, row.ops.contains o = true → o.isPartial = false → ∀ d, row.domain o d = true := by
    intro row o' ho hp o hc hn
    rw [ho] at hc
    have e : o = o' := by simpa using hc
    rw [e, hp] at hn
    exact absurd hn (by decide)
  unfold scalarRows
  repeat' first
    | exact fun r h => absurd h List.not_mem_nil
    | refine step ?_ ?_
    | exact of_partial rfl rfl
    | exact fun _ _ _ _ => rfl

/-- A family's rows are those of the table that name it. -/
theorem Op.mem_rows {o : Op} {row : ScalarRow} (h : row ∈ o.rows) :
    row ∈ scalarRows ∧ row.ops.contains o = true := by
  unfold Op.rows at h
  exact List.mem_filter.mp h

/-- A family with no partial row never fails its Domain. -/
theorem domainAt_total {o : Op} (h : o.isPartial = false) (targs : List Ty) (ws : List Owned) :
    o.domainAt targs ws ≠ some false := by
  intro hf
  unfold Op.domainAt at hf
  split at hf
  · rename_i row hr
    obtain ⟨hm, ho⟩ := Op.mem_rows (List.mem_of_find?_eq_some hr)
    unfold ScalarRow.domainAt at hf
    obtain ⟨d, _, hd⟩ := Option.map_eq_some_iff.mp hf
    rw [total_domain row hm o ho h d] at hd
    exact absurd hd (by decide)
  · exact absurd hf (by simp)

/-! ## The routes an occurrence is accepted by -/

/-- An occurrence of a row with a Domain predicate is accepted by the
judgment over that row, where its written type arguments are numeric types. -/
theorem stands_of_accept {inv : Inventory} {bounds : List Bound} {derive : Rel → DerivedAs} {hasFact : Bool}
    {occ : Occurrence} {row : ScalarRow} {rt : Ty} {p : Op}
    (sel : occ.op.select? inv bounds occ.targs occ.tys = some (row, rt)) (hp : row.pred occ.op = some p)
    (concrete : ∀ t ∈ occ.targs, t.isParam = false) (h : judgeOp17 inv bounds derive hasFact occ = .accept) :
    obligationStands derive hasFact (row.route occ.op occ.ctx) (constDomain row occ) = .derived := by
  have hs : occurrenceStands bounds derive hasFact row occ =
      obligationStands derive hasFact (row.route occ.op occ.ctx) (constDomain row occ) := by
    obtain ⟨op, targs, tys, ctx, consts⟩ := occ
    dsimp only at concrete
    unfold occurrenceStands
    cases op <;> try rfl
    match targs, concrete with
    | [], _ => rfl
    | [_], _ => rfl
    | [ts, td], concrete =>
      simp [concrete ts (by simp), concrete td (by simp)]
    | _ :: _ :: _ :: _, _ => rfl
  unfold judgeOp17 at h
  rw [sel] at h
  simp only [obligationOf, hp, hs] at h
  cases ho : obligationStands derive hasFact (row.route occ.op occ.ctx) (constDomain row occ) with
  | derived => rfl
  | refuted => rw [ho] at h; exact absurd h (by simp)
  | unproved => rw [ho] at h; exact absurd h (by simp)

theorem stands_cases {derive : Rel → DerivedAs} {hasFact : Bool} {route : DomRoute} {value : Option Bool}
    (h : obligationStands derive hasFact route value = .derived) :
    value = some true ∨ hasFact = true ∨ route = .always ∨ (∃ r, route = .rel r ∧ derive r = .derived) ∨
      route = .corners true := by
  unfold obligationStands at h
  cases value with
  | some b =>
    cases b
    · exact absurd h (by simp)
    · exact .inl rfl
  | none =>
    cases hasFact with
    | true => exact .inr (.inl rfl)
    | false =>
      cases route with
      | always => exact .inr (.inr (.inl rfl))
      | rel r =>
        cases hr : derive r with
        | derived => exact .inr (.inr (.inr (.inl ⟨r, rfl, hr⟩)))
        | refuted => simp [hr] at h
        | unproved => simp [hr] at h
      | corners ok =>
        cases ok
        · simp at h
        · exact .inr (.inr (.inr (.inr rfl)))
      | atomOnly => simp at h

/-! ## The operands -/

/-- Literal operands identify the interval exactly. -/
def SingletonIntervals (occ : Occurrence) (ws : List Owned) : Prop :=
  ∀ (i : Nat) (I : Itv), occ.ctx.itvs[i]? = some (some I) →
    ∃ b s z, ws[i]? = some (.int b s z) ∧ I = ⟨z, z⟩

/-- For a derived interval the operand need only lie between its endpoints. -/
def IntervalsRead (occ : Occurrence) (ws : List Owned) : Prop :=
  ∀ (i : Nat) (I : Itv), occ.ctx.itvs[i]? = some (some I) →
    ∃ b s z, ws[i]? = some (.int b s z) ∧ I.mem z = true

theorem SingletonIntervals.mem {occ : Occurrence} {ws : List Owned}
    (h : SingletonIntervals occ ws) : IntervalsRead occ ws := by
  intro i I hi
  obtain ⟨b, s, z, hz, rfl⟩ := h i I hi
  exact ⟨b, s, z, hz, Itv.mem_iff.mpr ⟨Int.le_refl _, Int.le_refl _⟩⟩

/-- What an occurrence read from a state says of the operand values `ws`, and
of the terms that read them in a frame: its types and intervals are of these
values, its constants are among them, and each term has its value. -/
structure ReadOperands (intervals : Occurrence → List Owned → Prop) (σ : RelSetting) (f : RelFrame σ) (occ : Occurrence) (operands : List Term)
    (ws : List Owned) : Prop where
  tys : occ.ctx.tys = occ.tys
  targs : occ.ctx.targs = occ.targs
  numeric : ∀ t ∈ occ.targs, ∃ n ∈ NumTy.all, t = n.ty
  shape : ∀ (i : Nat) (b : Nat) (s : Bool) (w : Owned), occ.tys[i]? = some (.int b s) → ws[i]? = some w →
    ∃ z, w = .int b s z
  consts : ∀ (i : Nat) (w : Owned), occ.consts[i]? = some (some w) → ws[i]? = some w
  length : occ.consts.length = ws.length
  itvs : intervals occ ws
  vals : operands.map (evalVal σ f) = ws.map fun w => some (Val.ofOwned w)

abbrev OperandsRead := ReadOperands SingletonIntervals

/-- The names a row's cells read its operands by, each with its term. -/
def operandNames (operands : List Term) : List (String × Term) :=
  operands.zipIdx.map fun (t, i) => (opdName i, t)

/-- Whether a term is integer arithmetic over literals and these names. -/
def Term.overNames (ns : List String) : Term → Bool
  | .lit .. => true
  | .name x => ns.contains x
  | .add a b | .sub a b | .mul a b => a.overNames ns && b.overNames ns
  | _ => false

/-- Whether a relation compares such terms, or combines two that do. -/
def Rel.overNames (ns : List String) : Rel → Bool
  | .cmp _ a b => a.overNames ns && b.overNames ns
  | .truth2 _ p q => p.overNames ns && q.overNames ns
  | _ => false

theorem NumTy.ty_isParam (n : NumTy) : n.ty.isParam = false := by
  rcases n with t | f
  · cases t <;> rfl
  · cases f <;> rfl

namespace ReadOperands

variable {σ : RelSetting} {f : RelFrame σ} {occ : Occurrence} {operands : List Term} {ws : List Owned}

theorem concrete {intervals : Occurrence → List Owned → Prop} (R : ReadOperands intervals σ f occ operands ws) : ∀ t ∈ occ.targs, t.isParam = false := by
  intro t ht
  obtain ⟨n, _, rfl⟩ := R.numeric t ht
  exact n.ty_isParam

theorem one {intervals : Occurrence → List Owned → Prop} (R : ReadOperands intervals σ f occ operands ws) {a : Owned} (h : ws = [a]) :
    ∃ ta, operands = [ta] ∧ evalVal σ f ta = some (Val.ofOwned a) := by
  have v := R.vals
  subst h
  match operands, v with
  | [], v => simp at v
  | [ta], v => exact ⟨ta, rfl, by simpa using v⟩
  | _ :: _ :: _, v => simp at v

theorem two {intervals : Occurrence → List Owned → Prop} (R : ReadOperands intervals σ f occ operands ws) {a b : Owned} (h : ws = [a, b]) :
    ∃ ta tb, operands = [ta, tb] ∧ evalVal σ f ta = some (Val.ofOwned a) ∧
      evalVal σ f tb = some (Val.ofOwned b) := by
  have v := R.vals
  subst h
  match operands, v with
  | [], v => simp at v
  | [_], v => simp at v
  | [ta, tb], v =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at v
    exact ⟨ta, tb, rfl, v.1, v.2⟩
  | _ :: _ :: _ :: _, v => simp at v

/-- The integer type the row reads is that of the first value. -/
theorem intTy {intervals : Occurrence → List Owned → Prop} (R : ReadOperands intervals σ f occ operands ws) {t t' : IntTy} {x : Int} {rest : List Owned}
    (h : ws = t'.val x :: rest) (hc : occ.ctx.intTy? = some t) : t = t' := by
  unfold FactCtx.intTy? at hc
  rw [R.tys] at hc
  split at hc
  · rename_i ty _ htys
    split at hc
    · rename_i i hi
      cases hc
      have hty := Accumulate.ofTy?_int hi
      obtain ⟨z, hz⟩ := R.shape 0 t.bits t.signed (t'.val x) (by rw [htys, hty]; rfl) (by rw [h]; rfl)
      unfold IntTy.val at hz
      injection hz with hb hs _
      have e := IntTy.ofShape?_self t'
      rw [hb, hs, IntTy.ofShape?_self t] at e
      exact Option.some.inj e
    · exact absurd hc (by simp)
  · exact absurd hc (by simp)

/-- An operand's interval holds its value. -/
theorem itv_mem (R : ReadOperands IntervalsRead σ f occ operands ws) {t : IntTy} {x : Int} {i : Nat}
    (h : ws[i]? = some (t.val x)) (hx : t.mem x = true) : (iv occ.ctx i).mem x = true := by
  unfold iv FactCtx.itv
  split
  · rename_i I hI
    obtain ⟨b, s, z, hz, mem⟩ := R.itvs i I hI
    rw [h] at hz
    unfold IntTy.val at hz
    injection Option.some.inj hz with _ _ e
    subst e
    exact mem
  · obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp hx
    have l : -(2 ^ 127 : Int) ≤ t.lo := by cases t <;> decide +kernel
    have u : t.hi ≤ (2 ^ 127 : Int) - 1 := by cases t <;> decide +kernel
    exact Itv.mem_iff.mpr ⟨Int.le_trans l h1, Int.le_trans h2 u⟩

/-- Where every operand is constant, the Domain read is that at the values. -/
theorem const {intervals : Occurrence → List Owned → Prop} (R : ReadOperands intervals σ f occ operands ws) {row : ScalarRow} (h : constDomain row occ = some true) :
    row.domainAt occ.op occ.targs ws = some true := by
  unfold constDomain at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have e : occ.consts.filterMap id = ws := by
      have key : ∀ (cs : List (Option Owned)) (vs : List Owned), cs.length = vs.length →
          cs.all Option.isSome = true → (∀ (i : Nat) (w : Owned), cs[i]? = some (some w) → vs[i]? = some w) →
          cs.filterMap id = vs := by
        intro cs
        induction cs with
        | nil => intro vs hl _ _; cases vs with
          | nil => rfl
          | cons _ _ => simp at hl
        | cons c cs ih =>
          intro vs hl ha hv
          cases vs with
          | nil => simp at hl
          | cons v vs =>
            simp only [List.all_cons, Bool.and_eq_true] at ha
            obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.mp ha.1
            have e0 := hv 0 w (by simp)
            have e1 : v = w := by simpa using e0
            subst e1
            have r := ih vs (by simpa using hl) ha.2 fun i w h => by
              have := hv (i + 1) w (by simpa using h)
              simpa using this
            simp [r]
      exact key _ _ R.length hc.2 R.consts
    rwa [e] at h
  · exact absurd h (by simp)

end ReadOperands

/-! ## What the relations of the Domain cells say -/

section Relations

variable {σ : RelSetting} {f : RelFrame σ}

theorem evalVal_add_int {a b : Term} {x y : Int} (ha : evalVal σ f a = some (.int x))
    (hb : evalVal σ f b = some (.int y)) : evalVal σ f (.add a b) = some (.int (x + y)) := by
  simp [evalVal, ha, hb, Val.asInt]

theorem evalVal_sub_int {a b : Term} {x y : Int} (ha : evalVal σ f a = some (.int x))
    (hb : evalVal σ f b = some (.int y)) : evalVal σ f (.sub a b) = some (.int (x - y)) := by
  simp [evalVal, ha, hb, Val.asInt]

theorem evalVal_mul_int {a b : Term} {x y : Int} (ha : evalVal σ f a = some (.int x))
    (hb : evalVal σ f b = some (.int y)) : evalVal σ f (.mul a b) = some (.int (x * y)) := by
  simp [evalVal, ha, hb, Val.asInt]

theorem evalVal_constant (z : Int) : evalVal σ f (tK z) = some (.int z) := by
  simp [tK, evalVal]

theorem evalRel_cmp_int {op : Cmp} {a b : Term} {x y : Int} (ha : evalVal σ f a = some (.int x))
    (hb : evalVal σ f b = some (.int y)) : evalRel σ f (.cmp op a b) = some (op.eval x y) := by
  simp [evalRel, ha, hb]

theorem evalRel_and {p q : Rel} (h : evalRel σ f (rAnd p q) = some true) :
    evalRel σ f p = some true ∧ evalRel σ f q = some true := by
  unfold rAnd at h
  cases hp : evalRel σ f p with
  | none => simp [evalRel, hp] at h
  | some x =>
    cases hq : evalRel σ f q with
    | none => simp [evalRel, hp, hq] at h
    | some y => simpa [evalRel, hp, hq] using h

theorem evalRel_rangeRel {t : IntTy} {e : Term} {z : Int} (he : evalVal σ f e = some (.int z))
    (h : evalRel σ f (rangeRel t e) = some true) : t.mem z = true := by
  obtain ⟨h1, h2⟩ := evalRel_and (show evalRel σ f (rAnd (rLe (tK t.lo) e) (rLe e (tK t.hi))) = some true from h)
  unfold rLe at h1 h2
  rw [evalRel_cmp_int (evalVal_constant _) he] at h1
  rw [evalRel_cmp_int he (evalVal_constant _)] at h2
  exact IntTy.mem_iff.mpr ⟨by simpa [Cmp.eval] using h1, by simpa [Cmp.eval] using h2⟩

/-- The substitution of the operands' terms in the cells' relations. -/
theorem substMany_first (a : Term) (m : List (String × Term)) : (tOpd 0).substMany (("a", a) :: m) = a := by
  simp [tOpd, opdName, Term.substMany, List.lookup]

theorem substMany_second (a b : Term) : (tOpd 1).substMany [("a", a), ("b", b)] = b := by
  simp [tOpd, opdName, Term.substMany, List.lookup]

theorem substMany_rangeRel (t : IntTy) (e : Term) (m : List (String × Term)) :
    (rangeRel t e).substMany m = rangeRel t (e.substMany m) := by
  simp [rangeRel, rAnd, rLe, tK, Rel.substMany, Term.substMany]

theorem substMany_constant (z : Int) (m : List (String × Term)) : (tK z).substMany m = tK z := by
  simp [tK, Term.substMany]

theorem substMany_cmp (op : Cmp) (a b : Term) (m : List (String × Term)) :
    (Rel.cmp op a b).substMany m = .cmp op (a.substMany m) (b.substMany m) := by
  simp [Rel.substMany]

theorem evalRel_divRel {t : IntTy} {a b : Term} {x y : Int} (ha : evalVal σ f a = some (.int x))
    (hb : evalVal σ f b = some (.int y))
    (h : evalRel σ f ((divRel t).substMany [("a", a), ("b", b)]) = some true) : divDomain t x y = true := by
  have ne : ∀ {u : Term} {v k : Int}, evalVal σ f u = some (.int v) →
      evalRel σ f (.cmp .ne u (tK k)) = some (decide (v ≠ k)) := fun hu => evalRel_cmp_int hu (evalVal_constant _)
  unfold divRel at h
  unfold divDomain
  cases hs : t.signed with
  | false =>
    rw [hs] at h
    have h' : evalRel σ f ((Rel.cmp .ne (tOpd 1) (tK 0)).substMany [("a", a), ("b", b)]) = some true := h
    rw [substMany_cmp, substMany_second, substMany_constant, ne hb] at h'
    simpa using h'
  | true =>
    rw [hs] at h
    have h' : evalRel σ f (rAnd ((Rel.cmp .ne (tOpd 1) (tK 0)).substMany [("a", a), ("b", b)])
        (.truth2 .bor ((Rel.cmp .ne (tOpd 0) (tK t.lo)).substMany [("a", a), ("b", b)])
          ((Rel.cmp .ne (tOpd 1) (tK (-1))).substMany [("a", a), ("b", b)]))) = some true := h
    rw [substMany_cmp, substMany_cmp, substMany_cmp, substMany_second, substMany_first, substMany_constant,
      substMany_constant, substMany_constant] at h'
    obtain ⟨h1, h2⟩ := evalRel_and h'
    rw [ne hb] at h1
    have h3 : evalRel σ f (.truth2 .bor (.cmp .ne a (tK t.lo)) (.cmp .ne b (tK (-1)))) =
        some (decide (x ≠ t.lo) || decide (y ≠ -1)) := by
      have u1 := ne (k := t.lo) ha
      have u2 := ne (k := -1) hb
      simp only [evalRel] at u1 u2 ⊢
      rw [u1, u2]
    rw [h3] at h2
    simp only [Option.some.injEq, decide_eq_true_eq, Bool.or_eq_true] at h1 h2
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true]
    exact ⟨h1, h2⟩

end Relations

/-! ## The partial rows -/

section Rows

variable {σ : RelSetting} {f : RelFrame σ} {occ : Occurrence} {operands : List Term} {ws : List Owned}
  {inv : Inventory} {bounds : List Bound} {row : ScalarRow} {rt : Ty} {derive : Rel → DerivedAs} {hasFact : Bool}

/-- What an accepted occurrence is judged by, once the row is known: a route
that a failed Domain at the values excludes leaves none. -/
theorem judged_row {intervals : Occurrence → List Owned → Prop} (R : ReadOperands intervals σ f occ operands ws)
    (sel : occ.op.select? inv bounds occ.targs occ.tys = some (row, rt)) {p : Op} (hp : row.pred occ.op = some p)
    (derived : ∀ r, r.overNames ((operandNames operands).map (·.1)) = true → derive r = .derived →
      evalRel σ f (r.substMany (operandNames operands)) = some true)
    (fact : hasFact = true → occ.op.domainAt occ.targs ws = some true)
    (accept : judgeOp17 inv bounds derive hasFact occ = .accept)
    (hf : occ.op.domainAt occ.targs ws = some false)
    (hconst : row.domainAt occ.op occ.targs ws ≠ some true)
    (halways : row.route occ.op occ.ctx ≠ .always) (hcorners : row.route occ.op occ.ctx ≠ .corners true)
    (hrel : ∀ r, row.route occ.op occ.ctx = .rel r → r.overNames ((operandNames operands).map (·.1)) = true ∧
      evalRel σ f (r.substMany (operandNames operands)) ≠ some true) : False := by
  rcases stands_cases (stands_of_accept sel hp R.concrete accept) with h | h | h | ⟨r, h, hr⟩ | h
  · exact hconst (R.const h)
  · have := fact h
    rw [hf] at this
    exact absurd this (by simp)
  · exact halways h
  · exact (hrel r h).2 (derived r (hrel r h).1 hr)
  · exact hcorners h

/-- A family of one row selects it. -/
theorem select_single {o : Op} {row0 : ScalarRow} (hr : o.rows = [row0]) {targs tys : List Ty}
    (sel : o.select? inv bounds targs tys = some (row, rt)) : row = row0 := by
  unfold Op.select? at sel
  rw [hr] at sel
  simp only [List.findSome?_cons, List.findSome?_nil] at sel
  cases ha : row0.admits inv bounds o targs tys with
  | none => simp [ha] at sel
  | some r => simp [ha] at sel; exact sel.1.symm

/-- The rows of two integer operands. `rel` reads the cell's route at the
type and terms of the operands, and `corners` the hull of `*`. -/
theorem judged_int2 (R : ReadOperands IntervalsRead σ f occ operands ws) {row0 : ScalarRow} {o p : Op} (ho : occ.op = o)
    (hr : o.rows = [row0]) (hp : row0.pred o = some p)
    (hdom : ∀ targs vs, row0.domainAt o targs vs = (int2? vs).map fun d => exactDomain o d.1 d.2.1 d.2.2)
    (halways : row0.route o occ.ctx ≠ .always)
    (hcorners : ∀ t x y, occ.ctx.intTy? = some t → (iv occ.ctx 0).mem x = true → (iv occ.ctx 1).mem y = true →
      row0.route o occ.ctx = .corners true → exactDomain o t x y = true)
    (hty : occ.ctx.intTy? = none → ∀ r, row0.route o occ.ctx ≠ .rel r ∧ row0.route o occ.ctx ≠ .corners true)
    (hover : ∀ t r, occ.ctx.intTy? = some t → row0.route o occ.ctx = .rel r → r.overNames ["a", "b"] = true)
    (hrel : ∀ t ta tb x y, occ.ctx.intTy? = some t → evalVal σ f ta = some (.int x) →
      evalVal σ f tb = some (.int y) → (iv occ.ctx 0).mem x = true → (iv occ.ctx 1).mem y = true →
      ∀ r, row0.route o occ.ctx = .rel r →
        evalRel σ f (r.substMany [("a", ta), ("b", tb)]) = some true → exactDomain o t x y = true)
    (sel : occ.op.select? inv bounds occ.targs occ.tys = some (row, rt))
    (derived : ∀ r, r.overNames ((operandNames operands).map (·.1)) = true → derive r = .derived →
      evalRel σ f (r.substMany (operandNames operands)) = some true)
    (fact : hasFact = true → occ.op.domainAt occ.targs ws = some true)
    (accept : judgeOp17 inv bounds derive hasFact occ = .accept) :
    occ.op.domainAt occ.targs ws ≠ some false := by
  intro hf
  have hrow : row = row0 := select_single (by rw [ho]; exact hr) sel
  subst hrow
  have hr' : occ.op.rows = [row] := by rw [ho]; exact hr
  have hf' := hf
  rw [ho, Op.domainAt_single hr, hdom] at hf'
  obtain ⟨⟨t', x, y⟩, hd, hv⟩ := Option.map_eq_some_iff.mp hf'
  obtain ⟨hws, hx, hy⟩ := int2?_some hd
  obtain ⟨ta, tb, hops, ha, hb⟩ := R.two hws
  have i0 := R.itv_mem (i := 0) (by rw [hws]; rfl) hx
  have i1 := R.itv_mem (i := 1) (by rw [hws]; rfl) hy
  have hv' : exactDomain o t' x y = false := hv
  refine judged_row R sel (p := p) (by rw [ho]; exact hp) derived fact accept hf ?_ (by rw [ho]; exact halways) ?_ ?_
  · rw [← Op.domainAt_single hr', hf]
    simp
  · rw [ho]
    intro hc
    cases ht : occ.ctx.intTy? with
    | none => exact (hty ht (.unchanged (.name ""))).2 hc
    | some t =>
      obtain rfl := R.intTy hws ht
      rw [hcorners t x y ht i0 i1 hc] at hv'
      exact absurd hv' (by simp)
  · rw [ho]
    intro r hc
    cases ht : occ.ctx.intTy? with
    | none => exact absurd hc (hty ht r).1
    | some t =>
      obtain rfl := R.intTy hws ht
      rw [hops]
      refine ⟨hover t r ht hc, fun hev => ?_⟩
      rw [hrel t ta tb x y ht ha hb i0 i1 r hc hev] at hv'
      exact absurd hv' (by simp)

/-- `ineg` and `iabs`. -/
theorem judged_int1 {intervals : Occurrence → List Owned → Prop} (R : ReadOperands intervals σ f occ operands ws) {row0 : ScalarRow} {o p : Op} (ho : occ.op = o)
    (hr : o.rows = [row0]) (hp : row0.pred o = some p)
    (hdom : ∀ targs vs, row0.domainAt o targs vs = (sint1? vs).map fun d => unaryDomain d.1 d.2)
    (hroute : row0.route o occ.ctx =
      match occ.ctx.intTy? with
      | some t => .rel (.cmp .ne (tOpd 0) (tK t.lo))
      | none => .atomOnly)
    (sel : occ.op.select? inv bounds occ.targs occ.tys = some (row, rt))
    (derived : ∀ r, r.overNames ((operandNames operands).map (·.1)) = true → derive r = .derived →
      evalRel σ f (r.substMany (operandNames operands)) = some true)
    (fact : hasFact = true → occ.op.domainAt occ.targs ws = some true)
    (accept : judgeOp17 inv bounds derive hasFact occ = .accept) :
    occ.op.domainAt occ.targs ws ≠ some false := by
  intro hf
  have hrow : row = row0 := select_single (by rw [ho]; exact hr) sel
  subst hrow
  have hr' : occ.op.rows = [row] := by rw [ho]; exact hr
  have hf' := hf
  rw [ho, Op.domainAt_single hr, hdom] at hf'
  obtain ⟨⟨t', x⟩, hd, hv⟩ := Option.map_eq_some_iff.mp hf'
  obtain ⟨hws, hx, _⟩ := sint1?_some hd
  obtain ⟨ta, hops, ha⟩ := R.one hws
  have hv' : unaryDomain t' x = false := hv
  refine judged_row R sel (p := p) (by rw [ho]; exact hp) derived fact accept hf ?_ ?_ ?_ ?_
  · rw [← Op.domainAt_single hr', hf]
    simp
  · rw [ho, hroute]
    cases occ.ctx.intTy? <;> simp
  · rw [ho, hroute]
    cases occ.ctx.intTy? <;> simp
  · rw [ho, hroute]
    intro r hc
    cases ht : occ.ctx.intTy? with
    | none => rw [ht] at hc; exact absurd hc (by simp)
    | some t =>
      obtain rfl := R.intTy hws ht
      rw [ht] at hc
      cases hc
      rw [hops]
      refine ⟨by simp [operandNames, Rel.overNames, Term.overNames, tK, tOpd, opdName], fun hev => ?_⟩
      have hev' : evalRel σ f ((Rel.cmp .ne (tOpd 0) (tK t.lo)).substMany [("a", ta)]) = some true := hev
      rw [substMany_cmp, substMany_first, substMany_constant, evalRel_cmp_int (x := x) ha (evalVal_constant _)] at hev'
      have hne : x ≠ t.lo := by simpa [Cmp.eval] using hev'
      unfold unaryDomain at hv'
      exact hne (by simpa using hv')

/-- `ishl` and `ishr`. -/
theorem judged_shift {intervals : Occurrence → List Owned → Prop} (R : ReadOperands intervals σ f occ operands ws) {row0 : ScalarRow} {o p : Op} (ho : occ.op = o)
    (hr : o.rows = [row0]) (hp : row0.pred o = some p)
    (hdom : ∀ targs vs, row0.domainAt o targs vs =
      (intShift? vs).map fun d => decide (d.2.2 + 1 ≤ d.1.bits))
    (hroute : row0.route o occ.ctx =
      match occ.ctx.intTy? with
      | some t => .rel (rLe (tOpd 1) (tK ((t.bits : Int) - 1)))
      | none => .atomOnly)
    (sel : occ.op.select? inv bounds occ.targs occ.tys = some (row, rt))
    (derived : ∀ r, r.overNames ((operandNames operands).map (·.1)) = true → derive r = .derived →
      evalRel σ f (r.substMany (operandNames operands)) = some true)
    (fact : hasFact = true → occ.op.domainAt occ.targs ws = some true)
    (accept : judgeOp17 inv bounds derive hasFact occ = .accept) :
    occ.op.domainAt occ.targs ws ≠ some false := by
  intro hf
  have hrow : row = row0 := select_single (by rw [ho]; exact hr) sel
  subst hrow
  have hr' : occ.op.rows = [row] := by rw [ho]; exact hr
  have hf' := hf
  rw [ho, Op.domainAt_single hr, hdom] at hf'
  obtain ⟨⟨t', x, k⟩, hd, hv⟩ := Option.map_eq_some_iff.mp hf'
  obtain ⟨hws, hx, _⟩ := intShift?_some hd
  obtain ⟨ta, tb, hops, ha, hb⟩ := R.two hws
  have hv' : ¬ k + 1 ≤ t'.bits := of_decide_eq_false hv
  refine judged_row R sel (p := p) (by rw [ho]; exact hp) derived fact accept hf ?_ ?_ ?_ ?_
  · rw [← Op.domainAt_single hr', hf]
    simp
  · rw [ho, hroute]
    cases occ.ctx.intTy? <;> simp
  · rw [ho, hroute]
    cases occ.ctx.intTy? <;> simp
  · rw [ho, hroute]
    intro r hc
    cases ht : occ.ctx.intTy? with
    | none => rw [ht] at hc; exact absurd hc (by simp)
    | some t =>
      obtain rfl := R.intTy hws ht
      rw [ht] at hc
      cases hc
      rw [hops]
      refine ⟨by simp [operandNames, Rel.overNames, Term.overNames, rLe, tK, tOpd, opdName], fun hev => ?_⟩
      have hev' : evalRel σ f ((Rel.cmp .le (tOpd 1) (tK ((t.bits : Int) - 1))).substMany
          [("a", ta), ("b", tb)]) = some true := hev
      rw [substMany_cmp, substMany_second, substMany_constant, evalRel_cmp_int (x := (k : Int)) hb (evalVal_constant _)] at hev'
      have hle : (k : Int) ≤ (t.bits : Int) - 1 := by simpa [Cmp.eval] using hev'
      omega

/-! ### Conversions -/

theorem convPairs_num (ctx : List Bound) (s d : NumTy) : convPairs ctx s.ty d.ty = [(s, d)] := by
  rcases s with s | s <;> rcases d with d | d <;> cases s <;> cases d <;> rfl

/-- The row of `cvt` an occurrence at two numeric types selects is the one of
the pair's class. -/
theorem select_cvt {targs tys : List Ty} {s d : NumTy} (ht : targs = [s.ty, d.ty])
    (sel : Op.cvt.select? inv bounds targs tys = some (row, rt)) :
    (row = rowCvtSame ∧ convClass s d = .same) ∨ (row = rowCvtIntInt ∧ convClass s d = .intInt) ∨
      (row = rowCvtIntFloat ∧ convClass s d = .intFloat) ∨ (row = rowCvtFloatInt ∧ convClass s d = .floatInt) ∨
      (row = rowCvtF32F64 ∧ convClass s d = .f32f64) ∨ (row = rowCvtF64F32 ∧ convClass s d = .f64f32) := by
  have hm : row ∈ Op.cvt.rows := by
    unfold Op.select? at sel
    obtain ⟨r, hr, hs⟩ := List.exists_of_findSome?_eq_some sel
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hs
    cases he
    exact hr
  obtain ⟨_, _, ha⟩ := Op.select?_some sel
  have hk : ∀ k, row.admits = admitsConv (selectsClass k) → convClass s d = k := by
    intro k hk
    rw [hk, ht] at ha
    match tys, ha with
    | [], ha => simp [admitsConv] at ha
    | [t], ha =>
      have ha' : (if selectsClass k bounds .cvt [s.ty, d.ty] && t == s.ty then some d.ty else none) = some rt := ha
      split at ha'
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have h1 := hc.1
        unfold selectsClass at h1
        simpa [convPairs_num] using h1
      · exact absurd ha' (by simp)
    | _ :: _ :: _, ha => simp [admitsConv] at ha
  rw [rows_cvt] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, hk _ rfl⟩
  · exact .inr (.inl ⟨rfl, hk _ rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, hk _ rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, hk _ rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hk _ rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, hk _ rfl⟩))))

/-- A conversion's operand and its written pair. -/
theorem decodeConv_operand {targs : List Ty} {ws : List Owned} {s d : NumTy} {a : Owned}
    (h : decodeConv targs ws = some (s, d, a)) :
    targs = [s.ty, d.ty] ∧ numPair? targs = some (s, d) ∧ ws = [a] ∧ isValueOf s a = true := by
  unfold decodeConv at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rename_i hn _
      obtain ⟨ts, td, e, hs, hd⟩ := Values.numPair?_some hn
      exact ⟨by rw [e, Values.NumTy.ofTy?_ty hs, Values.NumTy.ofTy?_ty hd], hn, rfl, by assumption⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem judged_cvt {intervals : Occurrence → List Owned → Prop} (R : ReadOperands intervals σ f occ operands ws) (ho : occ.op = .cvt)
    (sel : occ.op.select? inv bounds occ.targs occ.tys = some (row, rt))
    (derived : ∀ r, r.overNames ((operandNames operands).map (·.1)) = true → derive r = .derived →
      evalRel σ f (r.substMany (operandNames operands)) = some true)
    (fact : hasFact = true → occ.op.domainAt occ.targs ws = some true)
    (accept : judgeOp17 inv bounds derive hasFact occ = .accept) :
    occ.op.domainAt occ.targs ws ≠ some false := by
  intro hf
  have hf' := hf
  rw [ho, Op.domainAt_cvt] at hf'
  obtain ⟨⟨s, d, a⟩, hdec, hv⟩ := Option.map_eq_some_iff.mp hf'
  have hv' : cvtDomain s d a = false := hv
  obtain ⟨ht, hn, hws, hval⟩ := decodeConv_operand hdec
  obtain ⟨ta, hops, ha⟩ := R.one hws
  have sel' := sel
  rw [ho] at sel'
  have hconst : ∀ k fs rs, row = cvtRow k fs rs → row.domainAt occ.op occ.targs ws ≠ some true := by
    intro k fs rs hk hc
    rw [hk] at hc
    obtain ⟨x, hx, hy⟩ := Option.map_eq_some_iff.mp
      (show ((match decodeConv occ.targs ws with
        | some d => if convClass d.1 d.2.1 == k then some d else none
        | none => none).map fun (d : NumTy × NumTy × Owned) => cvtDomain d.1 d.2.1 d.2.2) = some true from hc)
    rw [hdec] at hx
    dsimp only at hx
    split at hx
    · cases hx
      have hy' : cvtDomain s d a = true := hy
      rw [hv'] at hy'
      exact absurd hy' (by simp)
    · exact absurd hx (by simp)
  have hctx : numPair? occ.ctx.targs = some (s, d) := by rw [R.targs]; exact hn
  have always : convClass s d = .same ∨ convClass s d = .f32f64 → False := by
    intro hc
    have e : cvtDomain s d a = true := by
      unfold cvtDomain
      rcases hc with hc | hc <;> (rw [hc]) <;> rfl
    rw [hv'] at e
    exact absurd e (by simp)
  rcases select_cvt ht sel' with ⟨hrow, hc⟩ | ⟨hrow, hc⟩ | ⟨hrow, hc⟩ | ⟨hrow, hc⟩ | ⟨hrow, hc⟩ | ⟨hrow, hc⟩
  · exact always (.inl hc)
  · -- between two integer types
    have hr : row.route occ.op occ.ctx = (match numPair? occ.ctx.targs with
        | some (_, .int d) => .rel (rangeRel d (tOpd 0))
        | _ => .atomOnly) := by rw [hrow]; rfl
    refine judged_row R sel (p := .cvtDefined) (by rw [hrow]; rfl) derived fact accept hf (hconst _ _ _ hrow) ?_ ?_ ?_
    · rw [hr, hctx]; cases d <;> simp
    · rw [hr, hctx]; cases d <;> simp
    · intro r h
      rw [hr, hctx] at h
      cases d with
      | float g => exact absurd h (by simp)
      | int dt =>
        have h' : DomRoute.rel (rangeRel dt (tOpd 0)) = .rel r := h
        cases h'
        rw [hops]
        refine ⟨by simp [operandNames, Rel.overNames, Term.overNames, rangeRel, rAnd, rLe, tK, tOpd, opdName],
          fun hev => ?_⟩
        have hev' : evalRel σ f ((rangeRel dt (tOpd 0)).substMany [("a", ta)]) = some true := hev
        rw [substMany_rangeRel, substMany_first] at hev'
        cases s with
        | float g => exact absurd hc (by simp [convClass])
        | int st =>
          cases a with
          | int b sg x =>
            have hm := evalRel_rangeRel (z := x) ha hev'
            have e : cvtDomain (.int st) (.int dt) (.int b sg x) = dt.mem x := by
              unfold cvtDomain
              (rw [hc]) <;> rfl
            rw [hv', hm] at e
            exact absurd e (by simp)
          | _ => exact absurd hval (by simp [isValueOf])
  · -- from an integer type to a float type
    have hr : row.route occ.op occ.ctx = (match numPair? occ.ctx.targs with
        | some (_, .float f) =>
          .rel (rAnd (rLe (tK (-(2 ^ f.prec : Int))) (tOpd 0)) (rLe (tOpd 0) (tK (2 ^ f.prec : Int))))
        | _ => .atomOnly) := by rw [hrow]; rfl
    refine judged_row R sel (p := .cvtDefined) (by rw [hrow]; rfl) derived fact accept hf (hconst _ _ _ hrow) ?_ ?_ ?_
    · rw [hr, hctx]; cases d <;> simp
    · rw [hr, hctx]; cases d <;> simp
    · intro r h
      rw [hr, hctx] at h
      cases d with
      | int g => exact absurd h (by simp)
      | float g =>
        have h' : DomRoute.rel (rAnd (rLe (tK (-(2 ^ g.prec : Int))) (tOpd 0))
          (rLe (tOpd 0) (tK (2 ^ g.prec : Int)))) = .rel r := h
        cases h'
        rw [hops]
        refine ⟨by simp [operandNames, Rel.overNames, Term.overNames, rAnd, rLe, tK, tOpd, opdName],
          fun hev => ?_⟩
        have hev' : evalRel σ f (rAnd ((Rel.cmp .le (tK (-(2 ^ g.prec : Int))) (tOpd 0)).substMany [("a", ta)])
            ((Rel.cmp .le (tOpd 0) (tK (2 ^ g.prec : Int))).substMany [("a", ta)])) = some true := hev
        rw [substMany_cmp, substMany_cmp, substMany_first, substMany_constant, substMany_constant] at hev'
        cases s with
        | float g' => exact absurd hc (by cases g' <;> cases g <;> decide)
        | int st =>
          cases a with
          | int b sg x =>
            simp only [isValueOf, Bool.and_eq_true, beq_iff_eq] at hval
            obtain ⟨⟨rfl, rfl⟩, hm⟩ := hval
            obtain ⟨h1, h2⟩ := evalRel_and hev'
            rw [evalRel_cmp_int (y := x) (evalVal_constant _) ha] at h1
            rw [evalRel_cmp_int (x := x) ha (evalVal_constant _)] at h2
            have e := natCast_two_pow g.prec
            have h1' : -(2 ^ g.prec : Int) ≤ x := by simpa [Cmp.eval] using h1
            have h2' : x ≤ (2 ^ g.prec : Int) := by simpa [Cmp.eval] using h2
            have hd : cvtDomain (.int st) (.float g) (.int st.bits st.signed x) = true :=
              intToFloatDerivedDomainSound st g x hm (by rw [e]; exact h1') (by rw [e]; exact h2')
            rw [hv'] at hd
            exact absurd hd (by simp)
          | _ => exact absurd hval (by simp [isValueOf])
  · have hr : row.route occ.op occ.ctx = .atomOnly := by rw [hrow]; rfl
    refine judged_row R sel (p := .cvtDefined) (by rw [hrow]; rfl) derived fact accept hf (hconst _ _ _ hrow) ?_ ?_ ?_ <;>
      rw [hr] <;> simp
  · exact always (.inr hc)
  · have hr : row.route occ.op occ.ctx = .atomOnly := by rw [hrow]; rfl
    refine judged_row R sel (p := .cvtDefined) (by rw [hrow]; rfl) derived fact accept hf (hconst _ _ _ hrow) ?_ ?_ ?_ <;>
      rw [hr] <;> simp

/-- An occurrence OP-17 accepts is not outside its Domain at the values its
operands have, where the relations derived for it hold of them and a positive
domain atom is one that holds. -/
theorem judged_domain_intervals (R : ReadOperands IntervalsRead σ f occ operands ws)
    (sel : occ.op.select? inv bounds occ.targs occ.tys = some (row, rt))
    (derived : ∀ r, r.overNames ((operandNames operands).map (·.1)) = true → derive r = .derived →
      evalRel σ f (r.substMany (operandNames operands)) = some true)
    (fact : hasFact = true → occ.op.domainAt occ.targs ws = some true)
    (accept : judgeOp17 inv bounds derive hasFact occ = .accept) :
    occ.op.domainAt occ.targs ws ≠ some false := by
  have over : ∀ {o : Op} {row0 : ScalarRow} {k : IntTy → Rel},
      (∀ t r, occ.ctx.intTy? = some t → row0.route o occ.ctx = .rel r → r = k t) →
      (∀ t, (k t).overNames ["a", "b"] = true) →
      ∀ t r, occ.ctx.intTy? = some t → row0.route o occ.ctx = .rel r → r.overNames ["a", "b"] = true := by
    intro o row0 k h1 h2 t r ht hr
    rw [h1 t r ht hr]
    exact h2 t
  have divOver : ∀ t, (divRel t).overNames ["a", "b"] = true := by
    intro t
    unfold divRel
    cases t.signed <;> simp [Rel.overNames, Term.overNames, rAnd, tK, tOpd, opdName]
  have noInt : ∀ {o : Op} {row0 : ScalarRow} {k : IntTy → Rel},
      (row0.route o occ.ctx = match occ.ctx.intTy? with | some t => .rel (k t) | none => .atomOnly) →
      row0.route o occ.ctx ≠ .always ∧ row0.route o occ.ctx ≠ .corners true ∧
      (occ.ctx.intTy? = none → ∀ r, row0.route o occ.ctx ≠ .rel r ∧ row0.route o occ.ctx ≠ .corners true) ∧
      ∀ t r, occ.ctx.intTy? = some t → row0.route o occ.ctx = .rel r → r = k t := by
    intro o row0 k h
    rw [h]
    cases occ.ctx.intTy? with
    | none => exact ⟨by simp, by simp, fun _ r => ⟨by simp, by simp⟩, fun t r h => absurd h (by simp)⟩
    | some t => exact ⟨by simp, by simp, fun h => absurd h (by simp), fun t' r h1 h2 => by cases h1; cases h2; rfl⟩
  cases hop : occ.op with
  | add =>
    rw [← hop]
    obtain ⟨n1, n2, n3, n4⟩ := noInt (o := .add) (row0 := rowAdd)
      (k := fun t => rangeRel t (.add (tOpd 0) (tOpd 1))) rfl
    refine judged_int2 R hop rows_add rfl (fun _ _ => rfl) n1 (fun _ _ _ _ _ _ h => absurd h n2) n3
      (over n4 (fun t => by simp [Rel.overNames, Term.overNames, rangeRel, rAnd, rLe, tK, tOpd, opdName])) ?_ sel derived fact accept
    intro t ta tb x y ht ha hb _ _ r hr hev
    rw [n4 t r ht hr] at hev
    rw [substMany_rangeRel, Term.substMany, substMany_first, substMany_second] at hev
    exact evalRel_rangeRel (evalVal_add_int ha hb) hev
  | sub =>
    rw [← hop]
    obtain ⟨n1, n2, n3, n4⟩ := noInt (o := .sub) (row0 := rowSub)
      (k := fun t => rangeRel t (.sub (tOpd 0) (tOpd 1))) rfl
    refine judged_int2 R hop rows_sub rfl (fun _ _ => rfl) n1 (fun _ _ _ _ _ _ h => absurd h n2) n3
      (over n4 (fun t => by simp [Rel.overNames, Term.overNames, rangeRel, rAnd, rLe, tK, tOpd, opdName])) ?_ sel derived fact accept
    intro t ta tb x y ht ha hb _ _ r hr hev
    rw [n4 t r ht hr] at hev
    rw [substMany_rangeRel, Term.substMany, substMany_first, substMany_second] at hev
    exact evalRel_rangeRel (evalVal_sub_int ha hb) hev
  | mul =>
    rw [← hop]
    have route : rowMul.route .mul occ.ctx = (match occ.ctx.intTy?, occ.ctx.constInt? 0, occ.ctx.constInt? 1 with
        | some t, some k, _ => .rel (rangeRel t (.mul (tK k) (tOpd 1)))
        | some t, none, some k => .rel (rangeRel t (.mul (tK k) (tOpd 0)))
        | some t, none, none => mulProducts occ.ctx t
        | none, _, _ => .atomOnly) := rfl
    have products : ∀ t, mulProducts occ.ctx t = .corners (hullWithin t (mulHull occ.ctx)) ∨
        mulProducts occ.ctx t = .rel (rangeRel t (.mul (tOpd 0) (tOpd 1))) := by
      intro t
      unfold mulProducts
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    refine judged_int2 R hop rows_mul rfl (fun _ _ => rfl) ?_ ?_ ?_ ?_ ?_ sel derived fact accept
    · rw [route]
      cases occ.ctx.intTy? with
      | none => cases occ.ctx.constInt? 0 <;> cases occ.ctx.constInt? 1 <;> simp
      | some t =>
        cases occ.ctx.constInt? 0 <;> cases occ.ctx.constInt? 1 <;> try simp
        rcases products t with h | h <;> rw [h] <;> simp
    · intro t x y ht hx hy hc
      rw [route, ht] at hc
      cases h0 : occ.ctx.constInt? 0 with
      | some k => rw [h0] at hc; exact absurd hc (by simp)
      | none =>
        cases h1 : occ.ctx.constInt? 1 with
        | some k => rw [h0, h1] at hc; exact absurd hc (by simp)
        | none =>
          rw [h0, h1] at hc
          have hw : hullWithin t (mulHull occ.ctx) = true := by
            have hc' : mulProducts occ.ctx t = .corners true := hc
            rcases products t with h | h <;> rw [h] at hc'
            · simpa using hc'
            · exact absurd hc' (by simp)
          cases hh : mulHull occ.ctx with
          | none => rw [hh] at hw; exact absurd hw (by simp [hullWithin])
          | some i =>
            rw [hh] at hw
            have hi := hull2_mem cornerHullExact (g := fun a b => a * b) (FactsExact.mono_mul _ _)
              (parts2_nonempty hx hy) ⟨_, List.mem_singleton_self _, hx⟩ ⟨_, List.mem_singleton_self _, hy⟩ hh
            obtain ⟨l1, l2⟩ := Itv.mem_iff.mp hi
            obtain ⟨m1, m2⟩ := Itv.within_iff.mp hw
            exact IntTy.mem_iff.mpr ⟨Int.le_trans m1 l1, Int.le_trans l2 m2⟩
    · intro ht r
      rw [route, ht]
      simp
    · intro t r ht hc
      rw [route, ht] at hc
      cases h0 : occ.ctx.constInt? 0 with
      | some k =>
        rw [h0] at hc
        have hc' : DomRoute.rel (rangeRel t (.mul (tK k) (tOpd 1))) = .rel r := hc
        cases hc'
        simp [Rel.overNames, Term.overNames, rangeRel, rAnd, rLe, tK, tOpd, opdName]
      | none =>
        cases h1 : occ.ctx.constInt? 1 with
        | some k =>
          rw [h0, h1] at hc
          have hc' : DomRoute.rel (rangeRel t (.mul (tK k) (tOpd 0))) = .rel r := hc
          cases hc'
          simp [Rel.overNames, Term.overNames, rangeRel, rAnd, rLe, tK, tOpd, opdName]
        | none =>
          rw [h0, h1] at hc
          have hc' : mulProducts occ.ctx t = .rel r := hc
          rcases products t with h | h <;> rw [h] at hc'
          · exact absurd hc' (by simp)
          · cases hc'
            simp [Rel.overNames, Term.overNames, rangeRel, rAnd, rLe, tK, tOpd, opdName]
    · intro t ta tb x y ht ha hb hx hy r hc hev
      rw [route, ht] at hc
      cases h0 : occ.ctx.constInt? 0 with
      | some k =>
        rw [h0] at hc
        have hc' : DomRoute.rel (rangeRel t (.mul (tK k) (tOpd 1))) = .rel r := hc
        cases hc'
        rw [substMany_rangeRel, Term.substMany, substMany_constant, substMany_second] at hev
        have hm : t.mem (k * y) = true := evalRel_rangeRel (evalVal_mul_int (evalVal_constant k) hb) hev
        rw [← FactsExact.const_eq h0 hx] at hm
        exact hm
      | none =>
        cases h1 : occ.ctx.constInt? 1 with
        | some k =>
          rw [h0, h1] at hc
          have hc' : DomRoute.rel (rangeRel t (.mul (tK k) (tOpd 0))) = .rel r := hc
          cases hc'
          rw [substMany_rangeRel, Term.substMany, substMany_constant, substMany_first] at hev
          have hm : t.mem (k * x) = true := evalRel_rangeRel (evalVal_mul_int (evalVal_constant k) ha) hev
          rw [← FactsExact.const_eq h1 hy, Int.mul_comm] at hm
          exact hm
        | none =>
          rw [h0, h1] at hc
          have hc' : mulProducts occ.ctx t = .rel r := hc
          rcases products t with h | h <;> rw [h] at hc'
          · exact absurd hc' (by simp)
          · cases hc'
            rw [substMany_rangeRel, Term.substMany, substMany_first, substMany_second] at hev
            exact evalRel_rangeRel (evalVal_mul_int ha hb) hev
  | div =>
    rw [← hop]
    obtain ⟨n1, n2, n3, n4⟩ := noInt (o := .div) (row0 := rowDiv) (k := divRel) rfl
    refine judged_int2 R hop rows_div rfl (fun _ _ => rfl) n1 (fun _ _ _ _ _ _ h => absurd h n2) n3
      (over n4 divOver) ?_ sel derived fact accept
    intro t ta tb x y ht ha hb _ _ r hr hev
    rw [n4 t r ht hr] at hev
    exact evalRel_divRel ha hb hev
  | rem =>
    rw [← hop]
    obtain ⟨n1, n2, n3, n4⟩ := noInt (o := .rem) (row0 := rowRem) (k := divRel) rfl
    refine judged_int2 R hop rows_rem rfl (fun _ _ => rfl) n1 (fun _ _ _ _ _ _ h => absurd h n2) n3
      (over n4 divOver) ?_ sel derived fact accept
    intro t ta tb x y ht ha hb _ _ r hr hev
    rw [n4 t r ht hr] at hev
    exact evalRel_divRel ha hb hev
  | ineg => rw [← hop]; exact judged_int1 R hop rows_ineg rfl (fun _ _ => rfl) rfl sel derived fact accept
  | iabs => rw [← hop]; exact judged_int1 R hop rows_iabs rfl (fun _ _ => rfl) rfl sel derived fact accept
  | ishl => rw [← hop]; exact judged_shift R hop rows_ishl rfl (fun _ _ => rfl) rfl sel derived fact accept
  | ishr => rw [← hop]; exact judged_shift R hop rows_ishr rfl (fun _ _ => rfl) rfl sel derived fact accept
  | cvt => rw [← hop]; exact judged_cvt R hop sel derived fact accept
  | _ => exact domainAt_total rfl _ _

/-- The original literal-only reading is a special case. -/
theorem judged_domain (R : OperandsRead σ f occ operands ws)
    (sel : occ.op.select? inv bounds occ.targs occ.tys = some (row, rt))
    (derived : ∀ r, r.overNames ((operandNames operands).map (·.1)) = true → derive r = .derived →
      evalRel σ f (r.substMany (operandNames operands)) = some true)
    (fact : hasFact = true → occ.op.domainAt occ.targs ws = some true)
    (accept : judgeOp17 inv bounds derive hasFact occ = .accept) :
    occ.op.domainAt occ.targs ws ≠ some false :=
  judged_domain_intervals ⟨R.tys, R.targs, R.numeric, R.shape, R.consts, R.length, R.itvs.mem, R.vals⟩
    sel derived fact accept

end Rows

end Kernel
