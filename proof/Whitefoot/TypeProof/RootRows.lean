module

import all Init.Data.Repr
public import Whitefoot.TypeProof.Capabilities
public import Whitefoot.TypeProof.Sources
public import Whitefoot.OpProof.Values

/-! # Result types at an operation or prelude use

A template can only introduce fixed heads. The caller supplies every
variable type and constant. A scalar row either returns one input or
constructs one of the same fixed templates.
-/

@[expose] public section


namespace Kernel.L3.RootRows

variable {inv : Inventory} {P : Ty → Prop} {C : CArg → Prop}

/-- Closure required of the property of a value and of its const arguments.
In particular the named case needs no rule for a new program nominal. -/
structure Builders (inv : Inventory) (P : Ty → Prop) (C : CArg → Prop) : Prop where
  unit : P .unit
  int : ∀ b s, primTy (Ty.int b s).text = some (.int b s) → P (.int b s)
  float : ∀ b, primTy (Ty.float b).text = some (.float b) → P (.float b)
  lit : ∀ n, C (.lit n)
  named : ∀ id ts cs, (∀ m n, id ≠ .program m n) → Arity inv id ts cs [] →
    (∀ t ∈ ts, P t) → (∀ a ∈ cs, C a) → P (.named id ts cs [])

private theorem primitive {t : Ty} (h : (primTy t.text == some t) = true) :
    primTy t.text = some t := by
  cases e : primTy t.text with
  | none => rw [e] at h; cases h
  | some u =>
    rw [e] at h
    exact congrArg some (Capabilities.eq_ty u t h)

private theorem runtime {id : DeclId} (h : hasRuntimeCapacity id = true) : RuntimeForm id := by
  unfold hasRuntimeCapacity at h
  cases hr : namedRow id [] with
  | none => simp [hr] at h
  | some r =>
    cases hs : namedRow id [.lit 0] with
    | none => simp [hs] at h
    | some s =>
      simp only [hr, hs, Option.any_some, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      exact ⟨r, s, hr, hs, h⟩

private theorem head {id : DeclId} {ts : List Ty} {cs ρ : List CArg} {fs φ : List FnTy}
    (lits : ∀ n, C (.lit n)) (args : ∀ a ∈ ρ, C a)
    (test : ((inv.find? id).any fun d =>
      ts.length == d.tparams.length &&
      (cs.length == d.cparams || (cs.isEmpty && hasRuntimeCapacity id)) &&
      (fs.isEmpty && d.fparams == 0) &&
      cs.all fun
        | .param k => decide (k < ρ.length)
        | .lit n => decide (n < 2 ^ 64)
        | _ => false) = true) (σ : List Ty) :
    fs = [] ∧ Arity inv id (ts.map (Ty.subst σ ρ φ)) (cs.map (CArg.subst ρ)) [] ∧
      ∀ a ∈ cs.map (CArg.subst ρ), C a := by
  cases found : inv.find? id with
  | none => simp [found] at test
  | some d =>
    simp only [found, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at test
    refine ⟨by simpa using test.1.2.1, ⟨d, found, by simpa using test.1.1.1, ?_, ?_⟩, ?_⟩
    · rcases test.1.1.2 with n | ⟨empty, form⟩
      · exact .inl (by simpa using n)
      · exact .inr ⟨by simp [show cs = [] by simpa using empty], runtime form⟩
    · rw [test.1.2.2]
      rfl
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have ok := List.all_eq_true.mp test.2 b hb
      cases b with
      | lit n => exact lits n
      | param k => exact args _ (getD_mem (of_decide_eq_true ok) (.param k))
      | named | op => cases ok

theorem template (build : Builders inv P C) {σ : List Ty} {ρ : List CArg} {φ : List FnTy}
    (tys : ∀ t ∈ σ, P t) (args : ∀ a ∈ ρ, C a)
    {nt : Nat} (len : nt ≤ σ.length) {t : Ty}
    (test : resultTemplate inv nt ρ.length t = true) : P (t.subst σ ρ φ) := by
  induction t using tyInduction with
  | unit => exact build.unit
  | int b s =>
    have ok := List.all_eq_true.mp test (.int b s) List.mem_cons_self
    exact build.int b s (primitive ok)
  | float b =>
    have ok := List.all_eq_true.mp test (.float b) List.mem_cons_self
    exact build.float b (primitive ok)
  | param k =>
    have ok : decide (k < nt) = true := List.all_eq_true.mp test (.param k) List.mem_cons_self
    exact tys _ (getD_mem (Nat.lt_of_lt_of_le (of_decide_eq_true ok) len) (.param k))
  | run b e _ =>
    have ok : false = true := List.all_eq_true.mp test (.run b e) List.mem_cons_self
    cases ok
  | named id ts cs fs ih =>
    have ok := List.all_eq_true.mp test (.named id ts cs fs) List.mem_cons_self
    have children : ∀ u ∈ ts.map (Ty.subst σ ρ φ), P u := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      apply ih v hv
      apply List.all_eq_true.mpr
      intro x hx
      exact List.all_eq_true.mp test x (List.mem_cons_of_mem _
        (by rw [withArgsList_eq]; exact List.mem_flatMap.mpr ⟨v, hv, hx⟩))
    rw [Ty.subst, substList_eq_map]
    cases id with
    | program => cases ok
    | prelude n | host n =>
      try dsimp only at ok
      obtain ⟨none, arity, consts⟩ := head (φ := φ) build.lit args ok σ
      subst none
      exact build.named _ _ _ (by intro m name eq; cases eq) arity children consts

/-- A prelude or host field has the same restrictions as a result
template. This includes the shared state of a cancellation handle. -/
theorem fixedField (program : ProgramInventory inv) {id : DeclId} {d : Decl} {f : Field}
    (fixed : (id, d) ∈ Prelude.decls ++ Host.decls) (hf : f ∈ d.allFields) (nc : Nat) :
    resultTemplate inv d.tparams.length nc f.ty = true := by
  have table : (Prelude.decls ++ Host.decls).all (fun x =>
      x.2.allFields.all fun field => resultTemplate inv x.2.tparams.length nc field.ty) = true := by
    obtain ⟨_, decls⟩ := program
    simp only [resultTemplate, Inventory.find?, decls]
    rfl
  exact List.all_eq_true.mp (List.all_eq_true.mp table _ fixed) f hf

/-! ## The results of a prelude signature -/

/-- The declarations every program's inventory begins with. -/
def fixedDecls : Inventory := { decls := Prelude.decls ++ Host.decls }

private theorem find_fixed (program : ProgramInventory inv) {id : DeclId} {d : Decl}
    (h : fixedDecls.find? id = some d) : inv.find? id = some d := by
  obtain ⟨own, eq⟩ := program
  unfold Inventory.find? at h ⊢
  obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp h
  have found : (Prelude.decls ++ Host.decls).find? (·.1 == id) = some x := found
  rw [eq, List.find?_append, found]
  rfl

private theorem template_fixed (program : ProgramInventory inv) {nt nc : Nat} {t : Ty}
    (h : resultTemplate fixedDecls nt nc t = true) : resultTemplate inv nt nc t = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  have ok := List.all_eq_true.mp h x hx
  cases x with
  | named id ts cs fs =>
    have keep : ∀ test : Decl → Bool, (fixedDecls.find? id).any test = true →
        (inv.find? id).any test = true := by
      intro test pass
      cases get : fixedDecls.find? id with
      | none => rw [get] at pass; cases pass
      | some d => rw [get] at pass; rw [find_fixed program get]; exact pass
    cases id with
    | program => cases ok
    | prelude n => exact keep _ ok
    | host n => exact keep _ ok
  | _ => exact ok

/-- Read a signature's results in its own scope, where a call reads them. -/
def resultsFit (n : String) (sig : Modules.Sig) : Bool :=
  let sc := preludeScope n sig
  sig.results.all fun x =>
    x.kind != "&" && (elabTy sc none default x.ty).toOption.any
      (resultTemplate fixedDecls (typeBinders sig.generics).length (constBinders sig.generics).length)

private theorem results_fit : (Prelude.functions.all fun f => resultsFit f.name f.header) = true := by
  decide +kernel

/-- Each result of a prelude function is an owned value whose type is a
template of the signature's own binders [PRE-1]. -/
theorem preludeResult (program : ProgramInventory inv) {n : String} {sig : Modules.Sig}
    (get : Prelude.signature n = some sig) {x : Modules.Param} (hx : x ∈ sig.results) :
    (x.kind == "&") = false ∧ ∃ t, elabTy (preludeScope n sig) none default x.ty = .ok t ∧
      resultTemplate inv (typeBinders sig.generics).length (constBinders sig.generics).length t = true := by
  unfold Prelude.signature Prelude.function? at get
  obtain ⟨f, found, rfl⟩ := Option.map_eq_some_iff.mp get
  have name : f.name = n := by simpa using List.find?_some found
  subst name
  have fit := List.all_eq_true.mp results_fit f (List.mem_of_find?_eq_some found)
  have one := List.all_eq_true.mp fit x hx
  obtain ⟨own, read⟩ := Bool.and_eq_true_iff.mp one
  refine ⟨by simpa using own, ?_⟩
  cases ok : elabTy (preludeScope f.name f.header) none default x.ty with
  | error r => rw [ok] at read; cases read
  | ok t => rw [ok] at read; exact ⟨t, rfl, template_fixed program read⟩

/-! ## The Result cells of the scalar rows -/

/-- What a property must give the fixed Result templates of the scalar rows:
every other Result type is a type argument or an operand type. -/
structure Fixed (P : Ty → Prop) : Prop where
  bool : P Ty.bool
  u32 : P Ty.u32
  overflow : ∀ t, P t → P (Ty.result t Ty.overflow)
  divError : ∀ t, P t → P (Ty.result t Ty.divError)
  narrowError : ∀ t, P t → P (Ty.result t Ty.narrowError)

theorem fixed (build : Builders inv P C) (program : ProgramInventory inv) :
    Fixed P := by
  obtain ⟨own, decls⟩ := program
  have closed {t : Ty} (h : resultTemplate inv 0 0 t = true) : P (t.subst [] [] []) :=
    template build (by simp) (by simp) (Nat.le_refl _) h
  have wrap {t : Ty} (v : Ty) (hv : P v) (h : resultTemplate inv 1 0 t = true) :
      P (t.subst [v] [] []) :=
    template build (by simpa using hv) (by simp) (Nat.le_refl _) h
  refine ⟨closed (t := Ty.bool) ?_, build.int 32 false rfl,
    fun t h => wrap (t := Ty.result (.param 0) Ty.overflow) t h ?_,
    fun t h => wrap (t := Ty.result (.param 0) Ty.divError) t h ?_,
    fun t h => wrap (t := Ty.result (.param 0) Ty.narrowError) t h ?_⟩
  all_goals
    simp only [resultTemplate, Inventory.find?, decls]
    rfl

def Preserves (P : Ty → Prop)
    (cell : Inventory → List Bound → Op → List Ty → List Ty → Option Ty) : Prop :=
  ∀ inv ctx op ts us t, cell inv ctx op ts us = some t →
    (∀ u ∈ ts, P u) → (∀ u ∈ us, P u) → P t

private theorem fromInput {f : Ty → Ty} (lift : ∀ t, P t → P (f t)) :
    Preserves P (admitsInt2 f) ∧ Preserves P (admitsInt1 f) ∧
    Preserves P (admitsSigned1 f) ∧ Preserves P (admitsShift f) ∧
    (∀ n, Preserves P (admitsFloat n f)) ∧
    ∀ pair, Preserves P (admitsAnyConv pair f) := by
  refine ⟨?_, ?_, ?_, ?_, fun n => ?_, fun pair => ?_⟩
  all_goals
    intro inv ctx op ts us t h tys vals
    first
      | unfold admitsInt2 at h
      | unfold admitsInt1 at h
      | unfold admitsSigned1 at h
      | unfold admitsShift at h
      | unfold admitsFloat at h
      | unfold admitsAnyConv at h
    split at h
    · try dsimp only at h
      split at h
      · cases h
        first
          | exact lift _ (vals _ List.mem_cons_self)
          | exact lift _ (tys _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · cases h
    · cases h

private theorem cast (sel : List Bound → Op → List Ty → Bool) : Preserves P (admitsConv sel) := by
  intro inv ctx op ts us t h tys vals
  unfold admitsConv at h
  split at h
  · split at h
    · cases h
      exact tys _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · cases h
  · cases h

private theorem bitcastInt : Preserves P rowReinterpretInt.admits := by
  intro inv ctx op ts us t h tys vals
  simp only [rowReinterpretInt] at h
  split at h
  · rename_i s d u pair
    split at h
    · cases h
      obtain ⟨a, b, rfl, _, hb⟩ := Values.intPair?_some pair
      have eq : d.ty = b := Values.NumTy.ofTy?_ty hb
      rw [eq]
      exact tys _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · cases h
  · cases h

private theorem bitcastFloat : Preserves P rowReinterpretFloat.admits := by
  intro inv ctx op ts us t h tys vals
  simp only [rowReinterpretFloat] at h
  split at h
  · rename_i s d u pair
    split at h
    · cases h
      obtain ⟨a, b, rfl, _, hb⟩ := Values.numPair?_some pair
      rw [Values.NumTy.ofTy?_ty hb]
      exact tys _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · cases h
  · cases h

private theorem fixedRows (h : Fixed P) :
    Preserves P admitsEq ∧ (∀ n, Preserves P (admitsBool n)) ∧
    Preserves P rowFconst.admits ∧ Preserves P admitsBswap := by
  refine ⟨?_, fun n => ?_, ?_, ?_⟩
  all_goals
    intro inv ctx op ts us t get tys vals
    simp only [admitsEq, admitsBool, rowFconst, admitsBswap] at get
    repeat' split at get
    all_goals cases get
    all_goals first
      | exact h.bool
      | exact tys _ List.mem_cons_self
      | exact vals _ List.mem_cons_self

set_option maxHeartbeats 1500000 in
private theorem scalar (h : Fixed P) : ∀ row ∈ scalarRows, Preserves P row.admits := by
  obtain ⟨two, one, signed, shift, float, conv⟩ := fromInput (P := P) (f := id) (fun _ v => v)
  obtain ⟨twoB, _, signedB, shiftB, floatB, convB⟩ :=
    fromInput (P := P) (f := fun _ => Ty.bool) (fun _ _ => h.bool)
  have count := (fromInput (P := P) (f := fun _ => Ty.u32) (fun _ _ => h.u32)).2.1
  have over := fromInput (P := P) (f := fun t => Ty.result t Ty.overflow) h.overflow
  have div := (fromInput (P := P) (f := fun t => Ty.result t Ty.divError) h.divError).1
  have narrow := (fromInput (P := P) (f := fun t => Ty.result t Ty.narrowError) h.narrowError).2.2.2.2.2
  obtain ⟨eq, bool, fconst, swap⟩ := fixedRows h
  simp only [scalarRows, List.forall_mem_cons]
  -- In table order. The common row constructors reduce to the same
  -- admission test regardless of the operation's domain or value cell.
  exact ⟨two, two, two, two, two, signed, signed, shift, shift,
    two, two, two, signed, signed, shift, shift,
    twoB, signedB, shiftB, over.1, div, over.2.2.1,
    two, two, two, two, two, two, two, two, two,
    one, shift, count, count, count, swap, eq, twoB,
    bitcastInt, bitcastFloat, float 2, float 1, float 3, float 1, float 1,
    float 2, float 2, float 1, float 2, floatB 2, floatB 2, fconst, bool 2, bool 1,
    cast (selectsClass .same), cast (selectsClass .intInt), cast (selectsClass .intFloat),
    cast (selectsClass .floatInt), cast (selectsClass .f32f64), cast (selectsClass .f64f32),
    narrow (fun _ _ => true), convB (fun _ _ => true),
    conv (fun s d => s.isInt && d.isInt), conv (fun _ d => !d.isInt),
    fun _ mem => False.elim (List.not_mem_nil mem)⟩

/-- A row's Result type has each property that the fixed Result templates
keep and that its type arguments and operand types have. -/
theorem rowType (h : Fixed P) {ctx : List Bound} {name : String} {ts us : List Ty} {t : Ty}
    (get : opRowType inv ctx name ts us = some t)
    (tys : ∀ u ∈ ts, P u) (vals : ∀ u ∈ us, P u) : P t := by
  unfold opRowType at get
  split at get
  · obtain ⟨⟨row, u⟩, found, rfl⟩ := Option.map_eq_some_iff.mp get
    obtain ⟨mem, _, admitted⟩ := Op.select?_some found
    exact scalar h row mem _ _ _ _ _ _ admitted tys vals
  · cases get

/-- An operation's result, for every property a template keeps. -/
theorem operation (build : Builders inv P C) (program : ProgramInventory inv)
    {ctx : List Bound} {name : String} {ts us : List Ty} {t : Ty}
    (get : opRowType inv ctx name ts us = some t)
    (tys : ∀ u ∈ ts, P u) (vals : ∀ u ∈ us, P u) : P t :=
  rowType (fixed build program) get tys vals

end Kernel.L3.RootRows
