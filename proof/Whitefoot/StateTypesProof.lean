module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Whitefoot.ArrayRows
public import Whitefoot.StateTypes
public import Whitefoot.SecondCaseState
public import Whitefoot.OpProof.Accumulate
public import Whitefoot.OpProof.Values

/-!
# The types the readings of the two whole programs give are their sources'

`firstCaseTypes_read` and `secondCaseTypes_read` prove `TypesRead` of the two
whole programs. The kernel decides the equations of each program's finite list
of statements and expressions (`TypingFacts`). What a row makes of every value
of its operands' types is proved of each row the programs apply (`firstRows`,
`secondRows`), from part L5's `RowResultsTyped`.
-/

@[expose] public section


namespace Kernel

/-! ## Deciding the equations -/

section Facts

variable {σ : StateSetting} [DecidableEq σ.Ty]

/-- `Fixes`, decided. -/
def fixesB (l : List (Option σ.Ty × Option σ.Ty)) : Bool :=
  l.all fun x => x.1.all fun t => decide (x.2 = some t)

theorem fixesB_iff {l : List (Option σ.Ty × Option σ.Ty)} : fixesB l = true ↔ Fixes l := by
  constructor
  · intro h x hx t ht
    have hx' := List.all_eq_true.mp h x hx
    rw [ht] at hx'
    simp only [Option.all_some, decide_eq_true_eq] at hx'
    exact hx'
  · intro h
    refine List.all_eq_true.mpr fun x hx => ?_
    cases ht : x.1 with
    | none => rfl
    | some t =>
      simp only [Option.all_some, decide_eq_true_eq]
      exact h x hx t ht

/-- `AllGiven`, decided. -/
def givesB (l : List (Option σ.Ty × Option σ.Ty)) : Bool :=
  l.all fun x => x.1.isSome && decide (x.2 = x.1)

theorem gives_of_givesB {l : List (Option σ.Ty × Option σ.Ty)} (h : givesB l = true) : AllGiven l := by
  intro x hx
  have hx' := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hx'.1
  exact ⟨t, ht, hx'.2.trans ht⟩

/-- What `TypesRead.borrows` asks of an expression, decided. -/
def borrowRead (prm : RowParams) (src : Source) (sp : SourceStateParams σ) (f : SourceFn) (x : SPos × Tree) : Bool :=
  match borrowedOutright x.2, sp.exprTy f x.1 x.2 with
  | some p, some ty => (σ.referent ty).any fun target =>
    match descriptorBorrow? (prm.storage src) p with
    | none => decide (sp.exprTy f x.1 (placeExpr p) = some target)
    | some d => contiguousTarget σ target && (σ.element target).any fun el =>
      decide (sp.exprTy f x.1 (placeExpr p) = some (match d.selector with | .page _ => target | _ => el))
  | _, _ => true

/-- What `TypesRead.signatures` asks of a declaration, decided. -/
def signatureRead (sp : SourceStateParams σ) (typeAt : Tree → Option σ.Ty) (d : Tree) : Bool :=
  d.prod != "fn_decl" ||
    ((((writtenParams d).map (·.2.1) ++ (writtenResults d).map (·.2)).all fun n => (typeAt n).isSome) &&
      fixesB (signatureEquations sp typeAt d))

/-- The rows a program applies, each with its operands' types and its
expression's. -/
abbrev KnownRows (σ : StateSetting) := List (String × List σ.Ty × σ.Ty)

/-- Whether a row an expression applies to operands that have types is a known
one, at those types and the expression's. -/
def rowRead (known : KnownRows σ) (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (x : SPos × Tree) : Bool :=
  match rowApplied prm src x.2, sp.exprTy f x.1 x.2 with
  | some (r, args), some ty =>
    (args.map (operandTy sp f x.1)).any Option.isNone ||
      known.any fun k => k.1 == r && decide (args.map (operandTy sp f x.1) = k.2.1.map some) && decide (ty = k.2.2)
  | _, _ => true

/-- What `TypesRead.objects` asks of an expression, decided where a type that
has a state type is one of handles. -/
def objectRead (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (x : SPos × Tree) : Bool :=
  match objectOf prm src x.2, sp.exprTy f x.1 x.2 with
  | some (op, [a]), some ty =>
    (sp.stateOf ty).isSome &&
      match op with
      | .create .shared _ => decide (sp.stateOf ty = operandTy sp f x.1 a)
      | .create .. => true
      | .share =>
        match (operandTy sp f x.1 a).bind σ.referent with
        | some t => decide (sp.stateOf ty = sp.stateOf t)
        | none => false
  | _, _ => true

/-- What the kernel decides of the types a reading gives a source that
constructs no value, borrows no run of elements and has no function of
several results. `pageTy` gives the type of each page it selects. -/
structure TypingFacts (src : Source) (prm : RowParams) (sp : SourceStateParams σ) (typeAt : Tree → Option σ.Ty)
    (rootTy : SourceFn → String → Option σ.Ty) (known : KnownRows σ)
    (pageTy : σ.Ty → Option σ.Ty := fun _ => none) : Prop where
  pages : PageTypes pageTy
  signatures : (src.decls.all (signatureRead sp typeAt)) = true
  expressions : (src.fns.all fun f => givesB (typeEquations prm sp src f (rootTy f) pageTy)) = true
  borrows : (src.fns.all fun f => (typedExprs f).all (borrowRead prm src sp f)) = true
  passed : (src.fns.all fun f => fixesB (passedEquations prm sp src f)) = true
  rows : (src.fns.all fun f => (typedExprs f).all (rowRead known prm sp src f)) = true
  objects : (src.fns.all fun f => (typedExprs f).all (objectRead prm sp src f)) = true
  noOther : (src.fns.all fun f => (typedExprs f).all fun x =>
    (constructionOf prm src x.2).isNone && (borrowedRun x.2).isNone) = true
  single : (src.fns.all fun f => decide (f.results.length = 1)) = true

theorem map_some_inj {α : Type} : ∀ {a b : List α}, a.map some = b.map some → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
    rw [h.1, map_some_inj h.2]

theorem TypesRead.of_facts {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {typeAt : Tree → Option σ.Ty}
    {rootTy : SourceFn → String → Option σ.Ty} {known : KnownRows σ}
    {pageTy : σ.Ty → Option σ.Ty} (facts : TypingFacts src prm sp typeAt rootTy known pageTy)
    (keys : ∀ s, prm.key src s = none)
    (typed : ∀ k ∈ known, ∀ (ws : List Owned) (w : Owned),
      TypedAs σ k.2.1 ws → σ.apply k.1 ws = some w → σ.typed w k.2.2 = true)
    (handles : ∀ t u : σ.Ty, sp.stateOf t = some u → ∀ o, σ.typed (.handle o) t = true)
    (unit : ∀ ty, sp.litTy .unit = some ty → σ.typed .unit ty = true)
    (one : ∀ ty, sp.litTy (.int 64 false 1) = some ty → σ.typed (.int 64 false 1) ty = true)
    (next : ∀ ty (w z : Owned), sp.litTy (.int 64 false 1) = some ty → σ.typed w ty = true →
      σ.apply (rowKeyOf "+" []) [w, .int 64 false 1] = some z → σ.typed z ty = true) :
    TypesRead src prm sp where
  signatures := by
    refine ⟨typeAt, fun d hd hp => ?_⟩
    have h := List.all_eq_true.mp facts.signatures d hd
    unfold signatureRead at h
    simp only [hp, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1, fixesB_iff.mp h.2⟩
  expressions f hf := ⟨rootTy f, pageTy, facts.pages, gives_of_givesB (List.all_eq_true.mp facts.expressions f hf)⟩
  borrows := by
    intro f hf x hx p ty hp he
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.borrows f hf) x hx
    unfold borrowRead at h
    rw [hp, he] at h
    obtain ⟨t, ht, h⟩ := (Option.any_eq_true _ _).mp h
    refine ⟨t, ht, ?_⟩
    unfold BorrowTarget
    cases e : descriptorBorrow? (prm.storage src) p with
    | none => simp only [e, decide_eq_true_eq] at h ⊢; exact h
    | some d =>
      cases sel : d.selector <;>
        simp only [e, sel, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h ⊢ <;> exact h
  entries := by
    intro f hf x hx p m set ty hp chosen
    rw [entriesBorrow?_unkeyed keys] at chosen
    cases chosen
  passed f hf := fixesB_iff.mp (List.all_eq_true.mp facts.passed f hf)
  rows := by
    intro f hf x hx r args ty ts ws w hr he hts operands applied
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.rows f hf) x hx
    unfold rowRead at h
    rw [hr, he] at h
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨o, ho, hn⟩ | ⟨k, hk, ⟨hkr, hka⟩, hkt⟩
    · rw [hts] at ho
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ho
      exact absurd hn (by simp)
    · have e : ts = k.2.1 := map_some_inj (hts.symm.trans hka)
      rw [e] at operands
      rw [← hkr] at applied
      rw [hkt]
      exact typed k hk ws w operands applied
  constructions := by
    intro f hf x hx tag args ty ts ws hc
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.noOther f hf) x hx
    rw [hc] at h
    exact absurd h (by simp)
  lists := by
    intro f hf several
    exact absurd (of_decide_eq_true (List.all_eq_true.mp facts.single f hf)) several
  objects := by
    intro f hf x hx op a ty ho he
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.objects f hf) x hx
    unfold objectRead at h
    rw [ho, he] at h
    obtain ⟨hs, hop⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨fun o => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
      exact handles ty u hu o
    · cases op with
      | create kind walk =>
        cases kind with
        | shared =>
          have hop' : decide (sp.stateOf ty = operandTy sp f x.1 a) = true := hop
          have e : sp.stateOf ty = operandTy sp f x.1 a := of_decide_eq_true hop'
          exact e
        | frozen => exact trivial
        | word => exact trivial
      | share =>
        have hop' : (match (operandTy sp f x.1 a).bind σ.referent with
          | some t => decide (sp.stateOf ty = sp.stateOf t)
          | none => false) = true := hop
        show ∃ r t, operandTy sp f x.1 a = some r ∧ σ.referent r = some t ∧ sp.stateOf ty = sp.stateOf t
        generalize operandTy sp f x.1 a = arg at hop' ⊢
        cases arg with
        | none => exact absurd hop' (by simp)
        | some r =>
          cases hr : σ.referent r with
          | none => simp [hr] at hop'
          | some t =>
            simp only [Option.bind_some, hr, decide_eq_true_eq] at hop'
            exact ⟨r, t, rfl, hr, hop'⟩
  runs := by
    intro f hf x hx run ty hr
    have h := List.all_eq_true.mp (List.all_eq_true.mp facts.noOther f hf) x hx
    rw [hr] at h
    exact absurd h (by simp)
  unit := unit
  one := one
  next := next

end Facts

/-! ## The rows the two programs apply -/

local instance typeDecEq : DecidableEq Ty := Ty.decEq
deriving instance DecidableEq for RefKind
deriving instance DecidableEq for MT
instance : DecidableEq firstCaseStateSetting.Ty := inferInstanceAs (DecidableEq MT)
instance : DecidableEq secondCaseStateSetting.Ty := inferInstanceAs (DecidableEq MT)

/-- The type `u64` as both settings have it. -/
def wordMT : MT := .owned (.int 64 false)

/-- A value of an integer type is an integer of its width and signedness. -/
theorem mtTyped_int {w : Owned} {bits : Nat} {signed : Bool} (h : mtTyped w (.owned (.int bits signed)) = true) :
    ∃ z, w = .int bits signed z := by
  unfold mtTyped at h
  split at h
  · rename_i b s z t u heq
    cases heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, _⟩ := h
    exact ⟨z, rfl⟩
  · rename_i k t heq
    cases heq
    exact absurd h (by simp [show (Ty.int bits signed == Ty.bool) = false from rfl])
  · rename_i heq
    cases heq
  · rename_i heq
    cases heq
  · rename_i t heq
    cases heq
    exact absurd h (by simp [show (Ty.int bits signed == exitStatusTy) = false from rfl])
  · exact absurd h (by simp)

/-- A `u64` is an integer in its range. -/
theorem mtTyped_word {z : Int} : mtTyped (.int 64 false z) wordMT = true ↔ IntTy.u64.mem z = true := by
  refine Iff.trans ?_ (inRange_iff IntTy.u64 z)
  show (decide (0 ≤ z) && decide (z ≤ (2 : Int) ^ 64 - 1)) = true ↔ decide (0 ≤ z ∧ z < (2 : Int) ^ 64) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> (intro h; constructor <;> omega)

theorem mtTyped_bool (t : Bool) : mtTyped (Owned.bool t) (.owned Ty.bool) = true := by
  cases t <;> rfl

theorem typedAs_one {σ : StateSetting} {t : σ.Ty} {ws : List Owned} (h : TypedAs σ [t] ws) :
    ∃ a, ws = [a] ∧ σ.typed a t = true := by
  obtain ⟨hl, ht⟩ := h
  rcases ws with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact absurd hl (by simp)
  · exact ⟨a, rfl, ht (a, t) List.mem_cons_self⟩
  · exact absurd hl (by simp)

theorem typedAs_two {σ : StateSetting} {t u : σ.Ty} {ws : List Owned} (h : TypedAs σ [t, u] ws) :
    ∃ a b, ws = [a, b] ∧ σ.typed a t = true ∧ σ.typed b u = true := by
  obtain ⟨hl, ht⟩ := h
  rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact absurd hl (by simp)
  · exact absurd hl (by simp)
  · exact ⟨a, b, rfl, ht (a, t) List.mem_cons_self, ht (b, u) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · exact absurd hl (by simp)

/-- Where the table gives a row a result, the row's family does. -/
theorem table_applies {spelling : String} {o : Op} {ws : List Owned} {w : Owned}
    (spelled : OpFamily.ofSpelling? spelling = some (.op o))
    (h : (tableOperation spelling [] ws).toOption = some w) : Op.apply o [] ws = some w := by
  unfold tableOperation at h
  split at h
  · rename_i o' ho
    rw [spelled] at ho
    cases ho
    split at h
    · simp [Except.toOption] at h
    · rename_i ts hts
      have hts' : some ([] : List Ty) = some ts := hts
      cases hts'
      split at h
      · simp only [Except.toOption, Option.some.injEq] at h
        subst h
        assumption
      · simp [Except.toOption] at h
      · simp [Except.toOption] at h
  · simp [Except.toOption] at h
  · simp [Except.toOption] at h

/-- A row of two `u64`s whose result type is `u64` gives a `u64`. -/
theorem wordRow_typed {o : Op} {row : ScalarRow} (rows : Op.rows o = [row]) (typed : Values.RowResultsTyped row)
    (admits : row.admits (Inventory.of []) [] o [] [.int 64 false, .int 64 false] = some (.int 64 false))
    {a b w : Owned} (ha : mtTyped a wordMT = true) (hb : mtTyped b wordMT = true)
    (h : Op.apply o [] [a, b] = some w) : mtTyped w wordMT = true := by
  obtain ⟨x, rfl⟩ := mtTyped_int ha
  obtain ⟨y, rfl⟩ := mtTyped_int hb
  rw [Op.apply_single rows] at h
  have word : ∀ z : Int, mtTyped (.int 64 false z) wordMT = true →
      HasType (Inventory.of []) (.int 64 false) (.int 64 false z) := fun z hz =>
    (Accumulate.hasType_int_iff (t := IntTy.u64)).mpr ⟨z, rfl, mtTyped_word.mp hz⟩
  have operands : OperandsTyped (Inventory.of []) [.int 64 false, .int 64 false] [.int 64 false x, .int 64 false y] := by
    refine ⟨rfl, fun p hp => ?_⟩
    have hp' : p ∈ [(Ty.int 64 false, Owned.int 64 false x), (Ty.int 64 false, Owned.int 64 false y)] := hp
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact word x ha
    · rcases List.mem_cons.mp hp' with rfl | hp'
      · exact word y hb
      · exact absurd hp' List.not_mem_nil
  obtain ⟨z, hz, mem⟩ := (Accumulate.hasType_int_iff (t := IntTy.u64)).mp (typed [] o [] _ _ _ _ admits operands h)
  rw [hz]
  exact mtTyped_word.mpr mem

/-- An equality row gives a truth value. -/
theorem equalityRow_typed {o : Op} (rows : Op.rows o = [rowEq]) (truth : ∀ a b, ∃ t, rowEq.eval o [] [a, b] = some (Owned.bool t))
    {a b w : Owned} (h : Op.apply o [] [a, b] = some w) : mtTyped w (.owned Ty.bool) = true := by
  rw [Op.apply_single rows] at h
  obtain ⟨t, ht⟩ := truth a b
  rw [ht] at h
  cases h
  exact mtTyped_bool t

theorem spelled_exit : OpFamily.ofSpelling? "std::process::exit_status" = none := by decide +kernel
theorem spelled_arrayFilled : OpFamily.ofSpelling? "array_filled" = none := by decide +kernel
theorem spelled_ne : OpFamily.ofSpelling? "!=" = some (.op .ne) := by decide +kernel
theorem spelled_eq : OpFamily.ofSpelling? "==" = some (.op .eq) := by decide +kernel
theorem spelled_add : OpFamily.ofSpelling? "+" = some (.op .add) := by decide +kernel
theorem spelled_addWrap : OpFamily.ofSpelling? "+wrap" = some (.op .addWrap) := by decide +kernel

/-! ## The first case -/

/-- The rows of the first case run the operation table at its value rows. -/
theorem firstCase_table (row : String) (targs : List String) (ws : List Owned) (o : Op)
    (h : OpFamily.ofSpelling? row = some (.op o)) :
    firstCaseParams.operation row targs ws = tableOperation row targs ws := by
  revert h
  unfold firstCaseParams
  dsimp only
  split
  · intro h
    rw [spelled_exit] at h
    cases h
  · exact fun _ => rfl

theorem firstCase_apply {r row : String} {targs : List String} (h : rowKeyParts r = (row, targs)) (ws : List Owned) :
    firstCaseStateSetting.apply r ws = (firstCaseParams.operation row targs ws).toOption := by
  show (firstCaseParams.operation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption = _
  rw [h]

/-- A value row the first case applies at no written type argument is its
family's. -/
theorem firstCase_applies {r row : String} {o : Op} {ws : List Owned} {w : Owned} (parts : rowKeyParts r = (row, []))
    (spelled : OpFamily.ofSpelling? row = some (.op o)) (h : firstCaseStateSetting.apply r ws = some w) :
    Op.apply o [] ws = some w := by
  rw [firstCase_apply parts, firstCase_table row [] ws o spelled] at h
  exact table_applies spelled h

/-- The rows the first case applies. -/
def firstRows : KnownRows firstCaseStateSetting :=
  [("!=", [wordMT, wordMT], MT.owned Ty.bool),
   ("std::process::exit_status", [MT.owned (.int 8 false)], MT.owned exitStatusTy)]

theorem exitStatus_typed (z : Int) : mtTyped (exitStatusValue z) (.owned exitStatusTy) = true := by
  show (exitStatusTy == exitStatusTy) = true
  decide +kernel

theorem firstRows_typed : ∀ k ∈ firstRows, ∀ (ws : List Owned) (w : Owned),
    TypedAs firstCaseStateSetting k.2.1 ws → firstCaseStateSetting.apply k.1 ws = some w →
    firstCaseStateSetting.typed w k.2.2 = true := by
  intro k hk ws w operands h
  rcases List.mem_cons.mp hk with rfl | hk
  · obtain ⟨a, b, rfl, _, _⟩ := typedAs_two (σ := firstCaseStateSetting) (t := wordMT) (u := wordMT) operands
    exact equalityRow_typed (o := .ne) rfl (fun a b => ⟨neqValue a b, rfl⟩)
      (firstCase_applies (r := "!=") (row := "!=") (by decide +kernel) spelled_ne h)
  · rcases List.mem_cons.mp hk with rfl | hk
    · obtain ⟨a, rfl, ha⟩ := typedAs_one (σ := firstCaseStateSetting) (t := MT.owned (.int 8 false)) operands
      obtain ⟨z, rfl⟩ := mtTyped_int ha
      have h' : firstCaseStateSetting.apply "std::process::exit_status" [.int 8 false z] = some w := h
      rw [firstCase_apply (row := "std::process::exit_status") (targs := []) (by decide +kernel)] at h'
      have e : some (exitStatusValue z) = some w := h'
      cases e
      exact exitStatus_typed z
    · exact absurd hk List.not_mem_nil

/-- The type a type node of the first case names. -/
def firstTypeAt (n : Tree) : Option firstCaseStateSetting.Ty := (firstCaseTyOf (n.tokens.map (·.text))).map MT.owned

theorem firstCaseTypingFacts :
    TypingFacts firstCaseSource firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) firstTypeAt
      (fun f b => List.lookup b (firstCaseBindings firstCaseParams firstCaseSource f)) firstRows where
  pages := PageTypes.none
  signatures := by decide +kernel
  expressions := by decide +kernel
  borrows := by decide +kernel
  passed := by decide +kernel
  rows := by decide +kernel
  objects := by decide +kernel
  noOther := by decide +kernel
  single := by decide +kernel

theorem firstCaseStateOf_handles {t u : MT} (h : firstCaseStateOf t = some u) (o : ObjId) :
    mtTyped (.handle o) t = true := by
  unfold firstCaseStateOf at h
  split at h
  · rfl
  · exact absurd h (by simp)

theorem litTy_unit {ty : MT} (h : firstCaseLitTy .unit = some ty) : mtTyped .unit ty = true := by
  have e : some (MT.owned .unit) = some ty := h
  cases e
  rfl

theorem litTy_word {z : Int} {ty : MT} (h : firstCaseLitTy (.int 64 false z) = some ty) : ty = wordMT := by
  have e : some wordMT = some ty := h
  cases e
  rfl

theorem word_one : mtTyped (.int 64 false 1) wordMT = true := by decide +kernel

/-- The types the reading of the first case gives are its source's. -/
theorem firstCaseTypes_read :
    TypesRead firstCaseSource firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) := by
  refine TypesRead.of_facts firstCaseTypingFacts (fun _ => rfl) firstRows_typed (fun _ _ h o => firstCaseStateOf_handles h o)
    (fun _ h => litTy_unit h) ?_ ?_
  · intro ty h
    rw [litTy_word (z := 1) h]
    exact word_one
  · intro ty w z h hw applied
    rw [litTy_word (z := 1) h] at hw ⊢
    exact wordRow_typed rows_add Values.exact2_typed.1 (by decide +kernel) hw word_one
      (firstCase_applies (row := "+") (by decide +kernel) spelled_add applied)

/-! ## The second case -/

/-- The rows of the second case run the operation table at its value rows. -/
theorem secondCase_table (row : String) (targs : List String) (ws : List Owned) (o : Op)
    (h : OpFamily.ofSpelling? row = some (.op o)) :
    secondCaseParams.operation row targs ws = tableOperation row targs ws := by
  revert h
  unfold secondCaseParams
  dsimp only
  split
  · intro h
    rw [spelled_exit] at h
    cases h
  · intro h
    rw [spelled_arrayFilled] at h
    cases h
  · exact fun _ => rfl

theorem secondCase_apply {r row : String} {targs : List String} (h : rowKeyParts r = (row, targs)) (ws : List Owned) :
    secondCaseStateSetting.apply r ws = (secondCaseParams.operation row targs ws).toOption := by
  show (secondCaseParams.operation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption = _
  rw [h]

theorem secondCase_applies {r row : String} {o : Op} {ws : List Owned} {w : Owned} (parts : rowKeyParts r = (row, []))
    (spelled : OpFamily.ofSpelling? row = some (.op o)) (h : secondCaseStateSetting.apply r ws = some w) :
    Op.apply o [] ws = some w := by
  rw [secondCase_apply parts, secondCase_table row [] ws o spelled] at h
  exact table_applies spelled h

/-- The rows the second case applies. -/
def secondRows : KnownRows secondCaseStateSetting :=
  [("+wrap", [wordMT, wordMT], wordMT), ("==", [wordMT, wordMT], MT.owned Ty.bool),
   ("array_filled u64 4", [wordMT], MT.owned (arrayTy (.int 64 false) 4)),
   ("std::process::exit_status", [MT.owned (.int 8 false)], MT.owned exitStatusTy)]

/-- An array filled with a `u64` holds four of them. -/
theorem arrayFilled_typed {z : Int} (h : mtTyped (.int 64 false z) wordMT = true) :
    secondCaseTyped (Prelude.arrayFilled 4 (.int 64 false z)) (.owned (arrayTy (.int 64 false) 4)) = true := by
  have slots : (Prelude.arrayFilled 4 (.int 64 false z)).arraySlots =
      some (Parts.ofList (List.replicate 4 (some (.int 64 false z)))) := rfl
  show ((Prelude.arrayFilled 4 (.int 64 false z)).arraySlots.any fun ps =>
    ps.length == 4 && partsTyped (.int 64 false) ps.toList) = true
  rw [slots]
  show (true && (mtTyped (.int 64 false z) wordMT && (mtTyped (.int 64 false z) wordMT &&
    (mtTyped (.int 64 false z) wordMT && (mtTyped (.int 64 false z) wordMT && true))))) = true
  rw [h]
  rfl

/-- What the second case's `array_filled` gives. -/
theorem secondCase_fills (z : Int) :
    secondCaseStateSetting.apply "array_filled u64 4" [.int 64 false z] =
      some (Prelude.arrayFilled 4 (.int 64 false z)) := by
  rw [secondCase_apply (row := "array_filled") (targs := ["u64", "4"]) (by decide +kernel)]
  have suffix : (intSuffixes.find? (·.1 == "u64")).map (·.2) = some (64, false) := by decide +kernel
  have count : (arrayCount "4").val = some 4 := by decide +kernel
  show (arrayFilledRow ["u64", "4"] [.int 64 false z]).toOption = _
  unfold arrayFilledRow
  simp [suffix, count, Except.toOption]

theorem secondRows_typed : ∀ k ∈ secondRows, ∀ (ws : List Owned) (w : Owned),
    TypedAs secondCaseStateSetting k.2.1 ws → secondCaseStateSetting.apply k.1 ws = some w →
    secondCaseStateSetting.typed w k.2.2 = true := by
  intro k hk ws w operands h
  rcases List.mem_cons.mp hk with rfl | hk
  · obtain ⟨a, b, rfl, ha, hb⟩ := typedAs_two (σ := secondCaseStateSetting) (t := wordMT) (u := wordMT) operands
    exact wordRow_typed Accumulate.rows_addWrap Values.rowAddWrap_typed (by decide +kernel) ha hb
      (secondCase_applies (r := "+wrap") (row := "+wrap") (by decide +kernel) spelled_addWrap h)
  · rcases List.mem_cons.mp hk with rfl | hk
    · obtain ⟨a, b, rfl, _, _⟩ := typedAs_two (σ := secondCaseStateSetting) (t := wordMT) (u := wordMT) operands
      exact equalityRow_typed (o := .eq) rfl (fun a b => ⟨eqValue a b, rfl⟩)
        (secondCase_applies (r := "==") (row := "==") (by decide +kernel) spelled_eq h)
    · rcases List.mem_cons.mp hk with rfl | hk
      · obtain ⟨a, rfl, ha⟩ := typedAs_one (σ := secondCaseStateSetting) (t := wordMT) operands
        obtain ⟨z, rfl⟩ := mtTyped_int (bits := 64) (signed := false) ha
        have e : some (Prelude.arrayFilled 4 (.int 64 false z)) = some w := (secondCase_fills z).symm.trans h
        cases e
        exact arrayFilled_typed ha
      · rcases List.mem_cons.mp hk with rfl | hk
        · obtain ⟨a, rfl, ha⟩ := typedAs_one (σ := secondCaseStateSetting) (t := MT.owned (.int 8 false)) operands
          obtain ⟨z, rfl⟩ := mtTyped_int (bits := 8) (signed := false) ha
          have h' : secondCaseStateSetting.apply "std::process::exit_status" [.int 8 false z] = some w := h
          rw [secondCase_apply (row := "std::process::exit_status") (targs := []) (by decide +kernel)] at h'
          have e : some (exitStatusValue z) = some w := h'
          cases e
          exact exitStatus_typed z
        · exact absurd hk List.not_mem_nil

/-- The type a type node of the second case names. -/
def secondTypeAt (n : Tree) : Option secondCaseStateSetting.Ty :=
  (secondCaseTyOf secondCaseSource (n.tokens.map (·.text))).map MT.owned

theorem secondCaseTypingFacts :
    TypingFacts secondCaseSource secondCaseParams (secondCaseStateParams secondCaseSource) secondTypeAt
      (fun f b => List.lookup b (secondCaseBindings secondCaseSource f)) secondRows where
  pages := PageTypes.none
  signatures := by decide +kernel
  expressions := by decide +kernel
  borrows := by decide +kernel
  passed := by decide +kernel
  rows := by decide +kernel
  objects := by decide +kernel
  noOther := by decide +kernel
  single := by decide +kernel

theorem secondCase_unit {ty : MT} (h : firstCaseLitTy .unit = some ty) : secondCaseTyped .unit ty = true := by
  have e : some (MT.owned .unit) = some ty := h
  cases e
  rfl

/-- The types the reading of the second case gives are its source's. -/
theorem secondCaseTypes_read :
    TypesRead secondCaseSource secondCaseParams (secondCaseStateParams secondCaseSource) := by
  refine TypesRead.of_facts secondCaseTypingFacts (fun _ => rfl) secondRows_typed
    (fun _ _ h => absurd h (by simp [secondCaseStateParams])) (fun _ h => secondCase_unit h) ?_ ?_
  · intro ty h
    rw [litTy_word (z := 1) h]
    exact word_one
  · intro ty w z h hw applied
    rw [litTy_word (z := 1) h] at hw ⊢
    exact wordRow_typed rows_add Values.exact2_typed.1 (by decide +kernel) hw word_one
      (secondCase_applies (row := "+") (by decide +kernel) spelled_add applied)

end Kernel
