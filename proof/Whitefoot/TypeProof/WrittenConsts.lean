module

public import Whitefoot.TypeProof.EntryConsts
public import Whitefoot.TypeProof.IntegerReceivers
public import Whitefoot.TypeProof.ScopeTypes
public import Whitefoot.TypeProof.ConstApplications
public import Whitefoot.TypeProof.ModuleInputCompose
public import Whitefoot.TypeProof.Constants

/-! # Written const arguments at literal instances (L3, part 7, item 3)

A const argument written for a const parameter elaborates in its own
source, and at literal values of the enclosing parameters its
substitution is the literal its evaluation gives, in the receiver's range
[CONST-1]. No such argument holds a named const by its name
(`written_noName`), since CONST-1 reports a term outside `u64` where it is
written. A symbolic argument reaches this through the instance's empty
const questions, a closed one through the module's empty reports. Both
read the names' values through `ConstNameValues`.

Substitution folds an operation over two literals only where both operands
and the value lie in `u64` (`CArg.foldOp`), as evaluation does, so a
written operand of any size keeps the two in agreement (`foldOp_iff`).
-/

@[expose] public section


namespace Kernel
namespace L3
open Modules (Generic Site ConstW CTerm)

/-! ## Values over literals -/

private theorem inU64_ok {x : Nat} (h : x < 2 ^ 64) : inU64 (x : Int) = .ok x := by
  have small : x < 18446744073709551616 := by simpa using h
  simp [inU64, Int.natCast_nonneg x]
  omega

private theorem inU64_nat (v : Nat) :
    (v < 2 ^ 64 ∧ inU64 (v : Int) = .ok v) ∨
      (¬ v < 2 ^ 64 ∧ ∃ e, inU64 (v : Int) = .error e) := by
  by_cases h : v < 2 ^ 64
  · exact .inl ⟨h, inU64_ok h⟩
  · refine .inr ⟨h, .outside (v : Int) Ty.u64, ?_⟩
    have big : 18446744073709551616 ≤ v := by simpa using h
    simp [inU64]
    omega

private theorem foldOp_lt {o : String} {x y v : Nat} (h : CArg.foldOp o x y = some v) :
    v < 2 ^ 64 := by
  unfold CArg.foldOp at h
  split at h
  · cases e : CArg.evalOp o x y with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      simp only [Option.bind_some] at h
      split at h
      · rename_i range
        cases h
        have eq : (w.toNat : Int) = w := Int.toNat_of_nonneg range.1
        have bound : ((w.toNat : Nat) : Int) < 2 ^ 64 := by
          rw [eq]
          exact range.2
        exact_mod_cast bound
      · cases h
  · cases h

/-- Substitution folds an operation over two literals exactly where its
value is one: both operands and the result lie in `u64` and a divisor is
not zero, the same conditions under which `CArg.value` succeeds. -/
theorem foldOp_iff (named : String → Option Int) (o : String) (x y v : Nat) :
    CArg.foldOp o x y = some v ↔ CArg.value named (.op o (.lit x) (.lit y)) = some (.ok v) := by
  have value : CArg.value named (.op o (.lit x) (.lit y)) =
      some ((inU64 x).bind fun a => (inU64 y).bind fun b =>
        match CArg.evalOp o a b with
        | some w => inU64 w
        | none => .error .zeroDivisor) := rfl
  rw [value, Option.some.injEq]
  unfold CArg.foldOp
  rcases inU64_nat x with ⟨hx, ox⟩ | ⟨hx, ex, ox⟩
  · rcases inU64_nat y with ⟨hy, oy⟩ | ⟨hy, ey, oy⟩
    · rw [ox, oy, ite_eq_left ⟨hx, hy⟩]
      simp only [Except.bind]
      cases e : CArg.evalOp o x y with
      | none => simp
      | some w =>
        simp only [Option.bind_some]
        by_cases range : 0 ≤ w ∧ w < 2 ^ 64
        · have small : w < 18446744073709551616 := by simpa using range.2
          have ok : inU64 w = .ok w.toNat := by simp [inU64, range.1, small]
          rw [ite_eq_left range, ok]
          simp
        · obtain ⟨e', bad⟩ : ∃ e, inU64 w = .error e := by
            unfold inU64
            split
            · rename_i c
              simp only [Bool.and_eq_true, decide_eq_true_eq] at c
              exact absurd c range
            · exact ⟨_, rfl⟩
          rw [ite_eq_right range, bad]
          simp
    · rw [ox, oy, ite_eq_right (fun h => hy h.2)]
      simp [Except.bind]
  · rw [ox, ite_eq_right (fun h => hx h.1)]
    simp [Except.bind]

/-- An operation's value reads only its operands' values. -/
private theorem value_op_congr {nm : String → Option Int} {o : String} {x x' y y' : CArg}
    (hx : CArg.value nm x' = CArg.value nm x) (hy : CArg.value nm y' = CArg.value nm y) :
    CArg.value nm (.op o x' y') = CArg.value nm (.op o x y) := by
  simp only [CArg.value, hx, hy]

/-- Substitution changes no value of an expression with no parameter. -/
private theorem value_subst_closed (nm : String → Option Int) (σ : List CArg) (a : CArg)
    (h : a.closed = true) : CArg.value nm (a.subst σ) = CArg.value nm a := by
  induction a with
  | lit | named => rfl
  | param => simp [CArg.closed] at h
  | op o x y ihx ihy =>
    simp only [CArg.closed, Bool.and_eq_true] at h
    have hx := ihx h.1
    have hy := ihy h.2
    rw [CArg.subst]
    generalize CArg.subst σ x = x' at hx ⊢
    generalize CArg.subst σ y = y' at hy ⊢
    cases x' <;> cases y' <;> try exact value_op_congr hx hy
    rename_i lx ly
    show CArg.value nm (match CArg.foldOp o lx ly with
      | some v => CArg.lit v
      | none => CArg.op o (.lit lx) (.lit ly)) = _
    cases hf : CArg.foldOp o lx ly with
    | none => exact value_op_congr hx hy
    | some v =>
      have folded := (foldOp_iff nm o lx ly v).mp hf
      rw [← value_op_congr (o := o) hx hy, folded]
      simp [CArg.value, inU64_ok (foldOp_lt hf)]

/-- A substituted argument: a literal that is its own value, or a fault. -/
def Shape (nm : String → Option Int) (b : CArg) : Prop :=
  (∃ v, b = .lit v ∧ CArg.value nm b = some (.ok v)) ∨ ∃ e, CArg.value nm b = some (.error e)

private theorem single_shape {nm : String → Option Int} {σ : List CArg} {x : CArg}
    (h : ∃ v, x.subst σ = .lit v) : Shape nm (x.subst σ) := by
  obtain ⟨v, hv⟩ := h
  rw [hv]
  rcases inU64_nat v with ⟨_, ok⟩ | ⟨_, e, bad⟩
  · exact Or.inl ⟨v, rfl, by simp [CArg.value, ok]⟩
  · exact Or.inr ⟨e, by simp [CArg.value, bad]⟩

private theorem op_error {nm : String → Option Int} {o : String} {x y : CArg}
    {r1 r2 : Except ConstFault Nat}
    (hx : CArg.value nm x = some r1) (hy : CArg.value nm y = some r2)
    (bad : (∃ e, r1 = .error e) ∨ ∃ e, r2 = .error e) :
    ∃ e, CArg.value nm (.op o x y) = some (.error e) := by
  rcases bad with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨e, by simp [CArg.value, hx, hy, Except.bind]⟩
  · cases r1 with
    | error e1 => exact ⟨e1, by simp [CArg.value, hx, hy, Except.bind]⟩
    | ok v => exact ⟨e, by simp [CArg.value, hx, hy, Except.bind]⟩

private theorem op_shape {nm : String → Option Int} {σ : List CArg} {o : String} {x y : CArg}
    (hx : ∃ v, x.subst σ = .lit v) (hy : ∃ v, y.subst σ = .lit v) :
    Shape nm (CArg.subst σ (.op o x y)) := by
  obtain ⟨lx, ex⟩ := hx
  obtain ⟨ly, ey⟩ := hy
  cases hf : CArg.foldOp o lx ly with
  | some v =>
    have eq : CArg.subst σ (.op o x y) = .lit v := by
      rw [CArg.subst, ex, ey]
      simp [hf]
    rw [eq]
    exact Or.inl ⟨v, rfl, by simp [CArg.value, inU64_ok (foldOp_lt hf)]⟩
  | none =>
    have eq : CArg.subst σ (.op o x y) = .op o (.lit lx) (.lit ly) := by
      rw [CArg.subst, ex, ey]
      simp [hf]
    rw [eq]
    refine Or.inr ?_
    cases r : CArg.value nm (.op o (.lit lx) (.lit ly)) with
    | none => simp [CArg.value] at r
    | some res =>
      cases res with
      | error e => exact ⟨e, rfl⟩
      | ok v =>
        have folded := (foldOp_iff nm o lx ly v).mpr r
        rw [hf] at folded
        cases folded

/-- With no fault a shape is a literal in the receiver's range. -/
private theorem evaluates {nm : String → Option Int} {ty : Ty} {b : CArg} {bits : Nat}
    {signed : Bool} (range : ty.intRange? = some (bits, signed)) (shape : Shape nm b)
    (clean : ∀ e, evalConstArg (some ty) nm b ≠ some (.error e)) :
    ∃ n, b = .lit n ∧ evalConstArg (some ty) nm b = some (.ok n) ∧ inRange bits signed n = true := by
  rcases shape with ⟨v, rfl, value⟩ | ⟨e, value⟩
  · cases fits : inRange bits signed v with
    | true =>
      exact ⟨v, rfl, by simp [evalConstArg, value, range, fits, Except.bind], fits⟩
    | false =>
      exact (clean (.outside v ty) (by simp [evalConstArg, value, range, fits, Except.bind])).elim
  · exact (clean e (by simp [evalConstArg, value, Except.bind])).elim

/-! ## Elaborated terms -/

/-- A term elaborates to a literal, a parameter, or a name it keeps when
CONST-2 gives the name no value or a negative one. -/
theorem elabCTerm_cases {sc : NameScope} {pt : Point} {site : Site} {t : CTerm} {x : CArg}
    (h : elabCTerm sc pt site t = .ok x) :
    (∃ v, x = .lit v) ∨ (∃ k, x = .param k) ∨
      ∃ s, x = .named s ∧ t = .name s ∧
        (∃ tg cls, lookup sc (constNameUse s pt site) = .ok (.target tg cls)) ∧
        ∀ v, constNameInt sc pt site s = some v → v < 0 := by
  cases t with
  | num n =>
    simp only [elabCTerm, Except.ok.injEq] at h
    exact .inl ⟨n, h.symm⟩
  | name n =>
    rw [elabCTerm] at h
    cases e : lookup sc (constNameUse n pt site) with
    | error miss => rw [e] at h; cases h
    | ok y =>
      rw [e] at h
      cases y with
      | «local» l => cases h; exact .inr (.inl ⟨_, rfl⟩)
      | target dst cls =>
        cases dst with
        | decl r d =>
          cases h
          cases hv : namedConstInt sc r d with
          | none =>
            exact .inr (.inr ⟨n, rfl, rfl, ⟨_, _, e⟩, fun v get => by
              simp [constNameInt, e, hv] at get⟩)
          | some w =>
            by_cases neg : 0 ≤ w
            · exact .inl ⟨w.toNat, by simp [neg]⟩
            · refine .inr (.inr ⟨n, by simp [neg], rfl, ⟨_, _, e⟩, fun v get => ?_⟩)
              simp only [constNameInt, e, hv, Option.some.injEq] at get
              omega
        | _ =>
          cases h
          exact .inr (.inr ⟨n, rfl, rfl, ⟨_, _, e⟩, fun v get => by simp [constNameInt, e] at get⟩)

/-- A const argument as written: one term, or an operation over two. -/
theorem elabConst_shape {sc : NameScope} {pt : Point} {site : Site} {c : ConstW} {a : CArg}
    (h : elabConst sc pt site c = .ok a) :
    (elabCTerm sc pt site c.left = .ok a ∧ c.op = none) ∨
      ∃ o mode r x y, c.op = some (o, mode, r) ∧ elabCTerm sc pt site c.left = .ok x ∧
        elabCTerm sc pt site r = .ok y ∧ a = .op (o ++ mode) x y := by
  unfold elabConst at h
  cases left : elabCTerm sc pt site c.left with
  | error => rw [left] at h; cases h
  | ok x =>
    cases op : c.op with
    | none =>
      rw [left, op] at h
      cases h
      exact .inl ⟨rfl, rfl⟩
    | some pair =>
      obtain ⟨o, mode, r⟩ := pair
      cases right : elabCTerm sc pt site r with
      | error => simp only [left, op, right] at h; cases h
      | ok y =>
        simp only [left, op, right] at h
        cases h
        exact .inr ⟨o, mode, r, x, y, rfl, rfl, right, rfl⟩

private theorem term_shape {sc : NameScope} {pt : Point} {site : Site} {t : CTerm} {x : CArg}
    {σ : List CArg} {n : Nat} (h : elabCTerm sc pt site t = .ok x) (bounded : ConstScoped n x)
    (lits : ∀ k, k < n → ∃ v, σ[k]? = some (.lit v)) (noName : x.holdsName = false) :
    ∃ v, x.subst σ = .lit v := by
  rcases elabCTerm_cases h with ⟨v, rfl⟩ | ⟨k, rfl⟩ | ⟨s, rfl, _⟩
  · exact ⟨v, rfl⟩
  · obtain ⟨v, get⟩ := lits k bounded
    exact ⟨v, by simp [CArg.subst, List.getD_eq_getElem?_getD, get]⟩
  · simp [CArg.holdsName] at noName

private theorem ready_of_scoped {n : Nat} {σ : List CArg}
    (lits : ∀ k, k < n → ∃ v, σ[k]? = some (.lit v)) {a : CArg} (h : ConstScoped n a) :
    a.inputsReady σ = true := by
  induction a with
  | lit | named => rfl
  | param k =>
    obtain ⟨v, get⟩ := lits k h
    simp [CArg.inputsReady, get, CArg.isValue]
  | op o x y ihx ihy =>
    have parts : ConstScoped n x ∧ ConstScoped n y := h
    simp only [CArg.inputsReady, ihx parts.1, ihy parts.2, Bool.and_self]

/-! ## The module's reports at a written argument -/

private theorem written_reports {src : NameScope} {errors : List Staged}
    (coverage : ConstCoverage src errors) (facts : ConstApplicationFacts src)
    {slot : ConstSlot} {a : CArg} {ty : Ty} (written : WrittenConst src slot ty)
    (elaborated : elabConst slot.source slot.point slot.sites.argument slot.value = .ok a) :
    slot ∈ src.d.constSlots src ∧ WrittenReports slot ty errors := by
  obtain ⟨pt, s, dom, q, items, app, _⟩ := written.2
  obtain ⟨agree, inputs, ⟨xs, expanded⟩, _⟩ :=
    facts slot a elaborated (.inr ⟨ty, written⟩) pt s dom q items app
  have trace := (coverage.2.2 _ _ _ _ _ _ _ app).2.2 inputs xs expanded
  have typed := trace.2.2 agree slot ty rfl rfl
  exact ⟨(typed.1.mpr written).1, typed.2 written⟩

/-- No report: each name has the receiver's type, a closed argument has no
fault, and no term of a symbolic one lies outside `u64`. -/
private theorem reports_clean {slot : ConstSlot} {ty : Ty} (h : WrittenReports slot ty []) :
    let terms := slot.value.left :: (slot.value.op.map (·.2.2)).toList
    (∀ s, CTerm.name s ∈ terms →
      ∀ tt, ctermTy slot.source slot.point slot.sites.argument (.name s) = some tt → tt = ty) ∧
    (∀ arg fault, elabConst slot.source slot.point slot.sites.argument slot.value = .ok arg →
      arg.closed = true →
      evalConstArg (some ty) (constNameInt slot.source slot.point slot.sites.argument) arg ≠
        some (.error fault)) ∧
    (terms.any (ctermSymbolic slot.source slot.point slot.sites.argument) = true →
      ∀ t ∈ terms, outsideTerm slot t = none) := by
  dsimp only [WrittenReports] at h ⊢
  split at h
  · cases h
  split at h
  · cases h
  rename_i hm
  refine ⟨fun s mem tt typed => ?_, fun arg fault elaborated closed failed => ?_, fun symbolic => ?_⟩
  · have quiet := List.findSome?_eq_none_iff.mp hm _ mem
    by_cases ht : (tt == ty) = true
    · exact ConstTyping.sameType tt ty ht
    · simp [typed, ht] at quiet
  · cases h.1 arg fault elaborated closed failed
  · cases first : (slot.value.left :: (slot.value.op.map (·.2.2)).toList).findSome? (outsideTerm slot) with
    | none => exact List.findSome?_eq_none_iff.mp first
    | some v => cases h.2 v symbolic first

/-- A written argument that CONST-1 does not report, and whose named consts
have values, elaborates to one that holds no named const by its name. So the
types of a module that passes compare by the values of their consts, never by
the names a record writes. -/
theorem written_noName {slot : ConstSlot} {ty : Ty} {a : CArg} (h : WrittenReports slot ty [])
    (elaborated : elabConst slot.source slot.point slot.sites.argument slot.value = .ok a)
    (valued : ∀ s, CTerm.name s ∈ slot.value.left :: (slot.value.op.map (·.2.2)).toList →
      (∃ tg cls, lookup slot.source (constNameUse s slot.point slot.sites.argument) =
        .ok (.target tg cls)) →
      ∃ v, constNameInt slot.source slot.point slot.sites.argument s = some v) :
    a.holdsName = false := by
  obtain ⟨_, closedClean, openClean⟩ := reports_clean h
  -- A term's name is held only where its value lies below zero.
  have term : ∀ t ∈ slot.value.left :: (slot.value.op.map (·.2.2)).toList, ∀ x,
      elabCTerm slot.source slot.point slot.sites.argument t = .ok x →
      (x.closed = true →
        ∃ r, x.value (constNameInt slot.source slot.point slot.sites.argument) = some r) ∧
      (x.holdsName = false ∨ outsideTerm slot t ≠ none ∧
        ∃ e, x.value (constNameInt slot.source slot.point slot.sites.argument) = some (.error e)) := by
    intro t mem x read
    rcases elabCTerm_cases read with ⟨v, rfl⟩ | ⟨k, rfl⟩ | ⟨s, rfl, rfl, found, neg⟩
    · exact ⟨fun _ => ⟨_, rfl⟩, .inl rfl⟩
    · exact ⟨fun closed => by simp [CArg.closed] at closed, .inl rfl⟩
    · obtain ⟨v, get⟩ := valued s mem found
      have low := neg v get
      have below : ¬ 0 ≤ v := by omega
      have value : CArg.value (constNameInt slot.source slot.point slot.sites.argument) (.named s) =
          some (.error (.outside v Ty.u64)) := by
        simp [CArg.value, get, inU64, below]
      exact ⟨fun _ => ⟨_, value⟩, .inr ⟨by simp [outsideTerm, ctermInt, get, below], _, value⟩⟩
  cases closed : a.closed with
  | false =>
    have quiet := openClean ((elabConst_symbolic elaborated).mpr closed)
    have each : ∀ t ∈ slot.value.left :: (slot.value.op.map (·.2.2)).toList, ∀ x,
        elabCTerm slot.source slot.point slot.sites.argument t = .ok x → x.holdsName = false :=
      fun t mem x read => (term t mem x read).2.resolve_right fun bad => bad.1 (quiet t mem)
    rcases elabConst_shape elaborated with ⟨left, _⟩ | ⟨o, mode, r, x, y, op, left, right, rfl⟩
    · exact each _ List.mem_cons_self _ left
    · simp only [CArg.holdsName, each _ List.mem_cons_self _ left, each r (by simp [op]) _ right,
        Bool.or_self]
  | true =>
    have sound : ∀ e, a.value (constNameInt slot.source slot.point slot.sites.argument) ≠
        some (.error e) := fun e failed =>
      closedClean a e elaborated closed (by simp [evalConstArg, failed, Except.bind])
    rcases elabConst_shape elaborated with ⟨left, _⟩ | ⟨o, mode, r, x, y, op, left, right, rfl⟩
    · exact (term _ List.mem_cons_self _ left).2.resolve_right fun ⟨_, e, bad⟩ => sound e bad
    · simp only [CArg.closed, Bool.and_eq_true] at closed
      have first := term _ List.mem_cons_self _ left
      have second := term r (by simp [op]) _ right
      obtain ⟨vx, hx⟩ := first.1 closed.1
      obtain ⟨vy, hy⟩ := second.1 closed.2
      have keep : x.holdsName = false := first.2.resolve_right fun ⟨_, e, bad⟩ => by
        rw [hx] at bad
        obtain ⟨e', failed⟩ := op_error (o := o ++ mode) hx hy (.inl ⟨e, Option.some.inj bad⟩)
        exact sound e' failed
      have keep' : y.holdsName = false := second.2.resolve_right fun ⟨_, e, bad⟩ => by
        rw [hy] at bad
        obtain ⟨e', failed⟩ := op_error (o := o ++ mode) hx hy (.inr ⟨e, Option.some.inj bad⟩)
        exact sound e' failed
      simp only [CArg.holdsName, keep, keep', Bool.or_self]

/-! ## Arguments without an instance

The module's own reports suffice here. A function no entry reaches has
instances in the reader, and no entry check has read them. -/

/-- No named const, and each literal in `u64`. A parameter may remain. -/
def PlainConst : CArg → Prop
  | .lit n => n < 2 ^ 64
  | .param _ => True
  | .named _ => False
  | .op _ a b => PlainConst a ∧ PlainConst b

theorem PlainConst.noName {a : CArg} (h : PlainConst a) : a.holdsName = false := by
  induction a with
  | lit | param => rfl
  | named => exact h.elim
  | op o x y ihx ihy => simp only [CArg.holdsName, ihx h.1, ihy h.2, Bool.or_self]

/-- A fold succeeds only where its value lies in `u64`. -/
theorem PlainConst.subst {ρ : List CArg} {a : CArg} (h : PlainConst a)
    (actuals : ∀ x ∈ ρ, PlainConst x) : PlainConst (a.subst ρ) := by
  induction a with
  | lit => exact h
  | named => exact h.elim
  | param k =>
    rw [CArg.subst, List.getD_eq_getElem?_getD]
    cases get : ρ[k]? with
    | none => exact trivial
    | some x => exact actuals x (List.mem_of_getElem? get)
  | op o x y ihx ihy =>
    have hx := ihx h.1
    have hy := ihy h.2
    rw [CArg.subst]
    generalize CArg.subst ρ x = x' at hx ⊢
    generalize CArg.subst ρ y = y' at hy ⊢
    cases x' <;> cases y' <;> try exact ⟨hx, hy⟩
    rename_i lx ly
    show PlainConst (match CArg.foldOp o lx ly with
      | some v => CArg.lit v
      | none => CArg.op o (.lit lx) (.lit ly))
    cases fold : CArg.foldOp o lx ly with
    | none => exact ⟨hx, hy⟩
    | some v => exact foldOp_lt fold

private theorem closed_value {nm : String → Option Int} {a : CArg} (closed : a.closed = true)
    (noName : a.holdsName = false) : ∃ r, CArg.value nm a = some r := by
  induction a with
  | lit n => exact ⟨_, rfl⟩
  | param => simp [CArg.closed] at closed
  | named => simp [CArg.holdsName] at noName
  | op o x y ihx ihy =>
    simp only [CArg.closed, Bool.and_eq_true] at closed
    simp only [CArg.holdsName, Bool.or_eq_false_iff] at noName
    obtain ⟨_, hx⟩ := ihx closed.1 noName.1
    obtain ⟨_, hy⟩ := ihy closed.2 noName.2
    rw [CArg.value, hx, hy]
    exact ⟨_, rfl⟩

private theorem closed_plain {nm : String → Option Int} {a : CArg} (closed : a.closed = true)
    (noName : a.holdsName = false) (sound : ∀ e, CArg.value nm a ≠ some (.error e)) :
    PlainConst a := by
  induction a with
  | lit n =>
    rcases inU64_nat n with ⟨small, _⟩ | ⟨_, e, bad⟩
    · exact small
    · exact (sound e (by rw [CArg.value, bad])).elim
  | param => simp [CArg.closed] at closed
  | named => simp [CArg.holdsName] at noName
  | op o x y ihx ihy =>
    simp only [CArg.closed, Bool.and_eq_true] at closed
    simp only [CArg.holdsName, Bool.or_eq_false_iff] at noName
    obtain ⟨_, hx⟩ := closed_value (nm := nm) closed.1 noName.1
    obtain ⟨_, hy⟩ := closed_value (nm := nm) closed.2 noName.2
    refine ⟨ihx closed.1 noName.1 fun e bad => ?_, ihy closed.2 noName.2 fun e bad => ?_⟩
    · obtain ⟨e', failed⟩ := op_error (o := o) hx hy (.inl ⟨e, Option.some.inj (hx.symm.trans bad)⟩)
      exact sound e' failed
    · obtain ⟨e', failed⟩ := op_error (o := o) hx hy (.inr ⟨e, Option.some.inj (hy.symm.trans bad)⟩)
      exact sound e' failed

/-- A term that elaborates to a literal has the literal's value. -/
private theorem literal_value {sc : NameScope} {pt : Point} {site : Site} {t : CTerm} {v : Nat}
    (h : elabCTerm sc pt site t = .ok (.lit v)) : ctermInt sc pt site t = some (v : Int) := by
  cases t with
  | num n =>
    simp only [elabCTerm, Except.ok.injEq, CArg.lit.injEq] at h
    subst h
    rfl
  | name n =>
    rw [elabCTerm] at h
    cases e : lookup sc (constNameUse n pt site) with
    | error miss => rw [e] at h; cases h
    | ok y =>
      rw [e] at h
      cases y with
      | «local» l => cases h
      | target dst cls =>
        cases dst with
        | decl r d =>
          cases hv : namedConstInt sc r d with
          | none => simp [hv] at h
          | some w =>
            by_cases neg : 0 ≤ w
            · simp only [hv, ge_iff_le, neg, ↓reduceIte, Except.ok.injEq, CArg.lit.injEq] at h
              have back : (w.toNat : Int) = w := Int.toNat_of_nonneg neg
              simp only [ctermInt, constNameInt, e, hv, ← h, back]
            · simp [hv, neg] at h
        | _ => cases h

/-- An open argument has each term checked where it is written, and a
closed one has its value checked there. -/
theorem written_plain {slot : ConstSlot} {ty : Ty} {a : CArg} (h : WrittenReports slot ty [])
    (elaborated : elabConst slot.source slot.point slot.sites.argument slot.value = .ok a)
    (noName : a.holdsName = false) : PlainConst a := by
  obtain ⟨_, closedClean, openClean⟩ := reports_clean h
  cases closed : a.closed with
  | true =>
    exact closed_plain (nm := constNameInt slot.source slot.point slot.sites.argument) closed noName
      fun e failed => closedClean a e elaborated closed (by simp [evalConstArg, failed, Except.bind])
  | false =>
    have quiet := openClean ((elabConst_symbolic elaborated).mpr closed)
    have term : ∀ t ∈ slot.value.left :: (slot.value.op.map (·.2.2)).toList, ∀ x,
        elabCTerm slot.source slot.point slot.sites.argument t = .ok x → x.holdsName = false →
        PlainConst x := by
      intro t mem x read named
      rcases elabCTerm_cases read with ⟨v, rfl⟩ | ⟨k, rfl⟩ | ⟨s, rfl, _⟩
      · have inside := quiet t mem
        unfold outsideTerm at inside
        rw [literal_value read, Option.bind_some] at inside
        split at inside
        · rename_i range
          show v < 2 ^ 64
          exact_mod_cast range.2
        · cases inside
      · exact trivial
      · simp [CArg.holdsName] at named
    rcases elabConst_shape elaborated with ⟨left, _⟩ | ⟨o, mode, r, x, y, op, left, right, rfl⟩
    · exact term _ List.mem_cons_self _ left noName
    · simp only [CArg.holdsName, Bool.or_eq_false_iff] at noName
      exact ⟨term _ List.mem_cons_self _ left noName.1, term r (by simp [op]) _ right noName.2⟩

/-- What the module's check gives of one written argument, at no instance. -/
theorem written_facts (sources : ConstApplicationSources) (names : ConstNameValues)
    {pr l3 sel p u} (passed : ModulesPass pr l3 sel p u) {m f d} (hm : m ∈ p.unitModules)
    (hd : (f, d) ∈ moduleDecls p m) {ρ src σ}
    (ctx : ConstContext (NameScope.of pr l3 p m f d) ρ src σ) {slot ty}
    (use : WrittenConst src slot ty) :
    ∃ a, elabConst slot.source slot.point slot.sites.argument slot.value = .ok a ∧
      ConstScoped (Scope.ncOf src) a ∧ WrittenReports slot ty [] ∧ ty.intRange?.isSome = true ∧
      a.holdsName = false := by
  have applications := sources pr l3 sel p u passed
  have original := moduleReportSources pr l3 sel p u passed
  obtain ⟨srcHome, srcListed, srcEq⟩ := context_record hm hd ctx
  obtain ⟨facts, cover⟩ := context_coverage applications hm hd ctx
  rw [(original src.m srcHome).2.staged] at cover
  -- The argument elaborates in its own source, a declaration of the unit.
  have use' : WrittenConst (NameScope.of pr l3 p src.m src.f src.d) slot ty := by
    rw [← srcEq]
    exact use
  obtain ⟨⟨a, elaborated, bounded⟩, home, homeUnit, file, decl, homeDecl, sourceEq⟩ :=
    Scope.writtenConst_of lookupByRoleOnly lookupUnique constArgumentSources inventorySources
      moduleReportSources passed srcHome srcListed slot ty use'
  have bounded' : ConstScoped (Scope.ncOf src) a := by
    rw [srcEq]
    exact bounded
  -- The module checked the argument with its receiver.
  obtain ⟨_, reports⟩ := written_reports cover facts use elaborated
  have typedNames := (reports_clean reports).1
  -- The receiver is an integer type.
  have hint : ty.intRange?.isSome = true :=
    IntegerReceivers.supplied passed ⟨srcHome, srcListed, srcEq⟩ use
  -- Each name of the argument has a value.
  have valued : ∀ s, CTerm.name s ∈ slot.value.left :: (slot.value.op.map (·.2.2)).toList →
      (∃ tg cls, lookup slot.source (constNameUse s slot.point slot.sites.argument) =
        .ok (.target tg cls)) →
      ∃ v, constNameInt slot.source slot.point slot.sites.argument s = some v := by
    rintro s mem ⟨tg, cls, found⟩
    have typed := typedNames s mem
    rw [sourceEq] at found typed ⊢
    exact names pr l3 sel p u passed home homeUnit file decl homeDecl s slot.point
      slot.sites.argument tg cls ty found hint typed
  exact ⟨a, elaborated, bounded', reports, hint, written_noName reports elaborated valued⟩

/-! ## Written evaluation -/

theorem writtenEvaluation_of (sources : ConstApplicationSources) (names : ConstNameValues)
    {pr l3 sel p u} (passed : ModulesPass pr l3 sel p u) :
    WrittenEvaluation pr l3 p := by
  intro m hm f d hd
  dsimp only
  intro ρ hlen lits quiet src σ ctx slot ty use
  have applications := sources pr l3 sel p u passed
  have original := moduleReportSources pr l3 sel p u passed
  obtain ⟨srcHome, _, _⟩ := context_record hm hd ctx
  obtain ⟨facts, cover⟩ := context_coverage applications hm hd ctx
  rw [(original src.m srcHome).2.staged] at cover
  obtain ⟨a, elaborated, bounded', reports, hint, noName⟩ :=
    written_facts sources names passed hm hd ctx use
  have closedClean := (reports_clean reports).2.1
  obtain ⟨⟨bits, signed⟩, range⟩ := Option.isSome_iff_exists.mp hint
  -- Every parameter of the source has a literal value.
  have sigma : ∀ k, k < Scope.ncOf src → ∃ v, σ[k]? = some (.lit v) := by
    rcases ctx with ⟨srcIs, sigmaIs⟩ | ⟨gi, g, r, index, kind, group, sigmaIs⟩
    · intro k hk
      rw [srcIs] at hk
      have bound : k < ρ.length := by
        rw [hlen]
        exact hk
      obtain ⟨v, eq⟩ := lits _ (List.getElem_mem bound)
      refine ⟨v, ?_⟩
      rw [sigmaIs, List.getElem?_eq_getElem bound, eq]
    · intro k hk
      have hg := List.mem_of_getElem? index
      have count := Scope.introducedConstCount moduleReportSources passed hm hd hg group
      have binders : constBinders [g] = g.binders.filter (!Modules.isTypeId ·) := by
        simp [constBinders, kind]
      rw [count, ← binders] at hk
      obtain ⟨b, hb⟩ : ∃ b, (constBinders [g])[k]? = some b :=
        ⟨_, List.getElem?_eq_getElem hk⟩
      have inG : b ∈ constBinders (NameScope.of pr l3 p m f d).d.header.generics := by
        have mem := List.mem_of_getElem? hb
        unfold constBinders at mem ⊢
        obtain ⟨g', hg', inner⟩ := List.mem_flatMap.mp mem
        rw [List.mem_singleton.mp hg'] at inner
        exact List.mem_flatMap.mpr ⟨g, hg, inner⟩
      have idx : constParamIndex (NameScope.of pr l3 p m f d).d b < ρ.length := by
        rw [hlen]
        exact Scope.indexBound inG
      obtain ⟨v, eq⟩ := lits _ (List.getElem_mem idx)
      refine ⟨v, ?_⟩
      rw [sigmaIs, constants_forwards _ gi g kind, List.map_map, List.getElem?_map, hb]
      show some (CArg.subst ρ (CArg.param (constParamIndex (NameScope.of pr l3 p m f d).d b))) =
        some (CArg.lit v)
      rw [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx, eq]
      try rfl
  -- The substituted argument is a literal or a fault.
  have shape : Shape (constNameInt slot.source slot.point slot.sites.argument) (a.subst σ) := by
    rcases elabConst_shape elaborated with ⟨left, _⟩ | ⟨o, mode, r, x, y, op, left, right, rfl⟩
    · exact single_shape (term_shape left bounded' sigma noName)
    · have parts : ConstScoped (Scope.ncOf src) x ∧ ConstScoped (Scope.ncOf src) y := bounded'
      simp only [CArg.holdsName, Bool.or_eq_false_iff] at noName
      exact op_shape (term_shape left parts.1 sigma noName.1) (term_shape right parts.2 sigma noName.2)
  -- No check reports a fault.
  have clean : ∀ e, evalConstArg (some ty) (constNameInt slot.source slot.point slot.sites.argument)
      (a.subst σ) ≠ some (.error e) := by
    intro e failed
    cases closed : a.closed
    · have ready : ConstInputs σ a := (inputsReady_iff σ a).mp (ready_of_scoped sigma bounded')
      have fails : Fails σ slot ty (condRej "CONST-1" 4
          (slot.sites.instanceSite.getD slot.sites.argument) (slot.value.spelling :: e.payload)) :=
        ⟨a, e, elaborated, closed, ready, failed, rfl⟩
      have question := (local_failure cover facts σ _).mpr ⟨slot, ty, use, fails⟩
      have bad := (constQuestions_mem (NameScope.of pr l3 p m f d) ρ _).mpr ⟨src, σ, ctx, question⟩
      rw [quiet] at bad
      cases bad
    · have same : evalConstArg (some ty) (constNameInt slot.source slot.point slot.sites.argument)
          (a.subst σ) =
          evalConstArg (some ty) (constNameInt slot.source slot.point slot.sites.argument) a := by
        simp only [evalConstArg, value_subst_closed _ σ a closed]
      exact closedClean a e elaborated closed (by rw [← same]; exact failed)
  obtain ⟨n, lit, eval, fits⟩ := evaluates range shape clean
  exact ⟨a, n, bits, signed, elaborated, lit, eval, range, fits⟩

end L3
open L3

/-- #1318. Written const arguments evaluate at literal instances, given the
application facts of #1379 and the values of named consts (#1551). -/
theorem writtenConstsEvaluate_of (sources : ConstApplicationSources) (names : ConstNameValues) :
    WrittenConstsEvaluate := by
  intro pr l3 sel p u passed
  exact writtenEvaluation_of sources names passed

example (instances : RootInstanceChecks) (sources : ConstApplicationSources)
    (names : ConstNameValues) (arguments : RootArgumentsLiteral) (values : RootValuesConcrete)
    (fields : RootFieldsConcrete) (cycles : RootCycleTransfer) : SuccessfulRootsHold :=
  successfulRootsHold_of_parts instances (writtenConstsEvaluate_of sources names) arguments values
    fields cycles

example (sources : ConstApplicationSources) (names : ConstNameValues)
    (verdicts : ModuleVerdictSources) (once : InventoryConditionsGiveOnce) : EntryConstChecks :=
  entryConstChecks_of sources verdicts once (writtenConstsEvaluate_of sources names)

end Kernel
