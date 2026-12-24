import Whitefoot.TypeProof.EntryConsts

/-! # Literal arguments along calls and requests (L3, piece 11, part 7)

The root of a successful entry has no arguments. Each call and each
request substitutes a written argument by the arguments of the instance
that reads it. A const of the result is one of those arguments, literal by
induction, or a written const `c` substituted by their consts.
`ConstsTraced` names the source of `c`, and `WrittenEvaluation`, with the
const questions `RootChecks` finds silent at the reading scope, gives it a
literal value; at an interface declaration silence comes from the
definition by `BoundaryConstsQuiet`. A parameter out of range would leave
a parameter in the result, which `ViewOf`'s closed arguments and full
requests exclude.
-/

namespace Kernel
namespace L3
open Modules (Params DeclRef Site FieldView)

namespace RootArguments

/-! ## Consts of a substituted argument -/

section Substitution
variable {xs : List Argument} {a b : Argument} {v : CArg}

theorem subst_const (hs : substitute xs a = some (.constant v)) :
    Argument.constant v ∈ xs ∨ ∃ c, a = .constant c ∧ c.subst (constants xs) = v := by
  cases a with
  | typeParam j => exact .inl (GeneratedProof.actual_mem (k := .ty) (j := j) hs)
  | fnParam j => exact .inl (GeneratedProof.actual_mem (k := .fn) (j := j) hs)
  | constant c =>
    rw [substitute] at hs
    exact .inr ⟨c, rfl, Argument.constant.inj (Option.some.inj hs)⟩
  | nominal d ys =>
    rw [substitute] at hs
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hs
    cases h
  | function r ys =>
    rw [substitute] at hs
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hs
    cases h
  | _ => simp [substitute] at hs

/-- A const of the result comes from a supplied argument, or is an
operand of a written const after substitution. The written const is one
an argument position of `a` holds, not an operand of another. -/
theorem const_origin {t : Argument} (hp : Subterm b t) (ht : t = .constant v)
    (hs : substitute xs a = some b) :
    (∃ x ∈ xs, Subterm x (.constant v)) ∨
    ∃ c, Subterm a (.constant c) ∧ Subterm (.constant (c.subst (constants xs))) (.constant v) := by
  induction hp generalizing a with
  | self b =>
    subst ht
    rcases subst_const hs with hm | ⟨c, rfl, eq⟩
    · exact .inl ⟨_, hm, .self _⟩
    · exact .inr ⟨c, .self _, by rw [eq]; exact .self _⟩
  | nominal id l y t hy hp ih =>
    rcases GeneratedProof.subst_head (d := .nominal id) (bs := l) hs with hm | ⟨zs, rfl, hz⟩
    · exact .inl ⟨_, hm, ht ▸ Subterm.nominal id l y t hy hp⟩
    obtain ⟨x, hx, he⟩ := subst_member hz hy
    rcases ih ht he with h | ⟨c, hw, hc⟩
    · exact .inl h
    · exact .inr ⟨c, .nominal id zs x _ hx hw, hc⟩
  | function r l y t hy hp ih =>
    rcases GeneratedProof.subst_head (d := .function r) (bs := l) hs with hm | ⟨zs, rfl, hz⟩
    · exact .inl ⟨_, hm, ht ▸ Subterm.function r l y t hy hp⟩
    obtain ⟨x, hx, he⟩ := subst_member hz hy
    rcases ih ht he with h | ⟨c, hw, hc⟩
    · exact .inl h
    · exact .inr ⟨c, .function r zs x _ hx hw, hc⟩
  | left o x y t hp _ =>
    subst ht
    rcases subst_const hs with hm | ⟨c, rfl, eq⟩
    · exact .inl ⟨_, hm, .left o x y _ hp⟩
    · exact .inr ⟨c, .self _, by rw [eq]; exact .left o x y _ hp⟩
  | right o x y t hp _ =>
    subst ht
    rcases subst_const hs with hm | ⟨c, rfl, eq⟩
    · exact .inl ⟨_, hm, .right o x y _ hp⟩
    · exact .inr ⟨c, .self _, by rw [eq]; exact .right o x y _ hp⟩

theorem lit_part {n : Nat} (h : Subterm (.constant (.lit n)) (.constant v)) : v = .lit n := by
  cases h
  rfl

theorem param_part {k : Nat} (h : Subterm (.constant (.param k)) (.constant v)) : v = .param k := by
  cases h
  rfl

end Substitution

/-! ## Literal values -/

/-- An operation substitutes to a literal only when both operands do. -/
theorem op_lit {o : String} {x y : CArg} {ρ : List CArg} {n : Nat}
    (h : (CArg.op o x y).subst ρ = .lit n) :
    (∃ m, x.subst ρ = .lit m) ∧ ∃ m, y.subst ρ = .lit m := by
  rw [CArg.subst] at h
  revert h
  generalize CArg.subst ρ x = a
  generalize CArg.subst ρ y = b
  intro h
  cases a <;> cases b <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | simp at h

/-- A literal result leaves no parameter beyond the vector. -/
theorem scoped_of_lit {σ : List CArg} {a : CArg} {n : Nat} (h : a.subst σ = .lit n) :
    ConstScoped σ.length a := by
  induction a generalizing n with
  | lit | named => trivial
  | param k =>
    show k < σ.length
    by_cases hk : k < σ.length
    · exact hk
    · rw [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hk),
        Option.getD_none] at h
      cases h
  | op o x y ihx ihy =>
    obtain ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ := op_lit h
    show ConstScoped σ.length x ∧ ConstScoped σ.length y
    exact ⟨ihx hx, ihy hy⟩

theorem closed_of_scoped {a : CArg} (h : ConstScoped 0 a) : a.closed = true := by
  induction a with
  | lit | named => rfl
  | param k => exact absurd h (Nat.not_lt_zero k)
  | op o x y ihx ihy =>
    obtain ⟨hx, hy⟩ := h
    simp only [CArg.closed, ihx hx, ihy hy, Bool.and_self]

variable {pr : Params} {l3 : L3Params} {p : Modules.Program}

/-- The const of a declaration with no parameters takes a literal value at
the empty vector, at which that declaration asks no const question. -/
theorem closed_literal (evals : WrittenEvaluation pr l3 p) {c : CArg} (h : ClosedConst pr l3 p c) :
    ∃ n, c.subst [] = .lit n := by
  induction h with
  | written m f d slot ty c hm hd empty written elaborated =>
    have quiet := constQuestions_nil (NameScope.of pr l3 p m f d) empty
    have len : ([] : List CArg).length = (constBinders d.header.generics).length := by
      rw [empty]
      try rfl
    obtain ⟨a, n, _, _, ha, hn, _⟩ := evals m hm f d hd [] len (fun _ h => by cases h) quiet _ _
      (.inl ⟨rfl, rfl⟩) slot ty written
    cases elaborated.symm.trans ha
    exact ⟨n, hn⟩
  | left o x y _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact (op_lit hn).1
  | right o x y _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact (op_lit hn).2

/-- At a literal vector at which the reading scope asks no failed const
question, a const of a traced source substitutes to a literal, unless it
is a parameter beyond the vector. -/
theorem literal_of_from {r : DeclRef} {sc : NameScope} {ρ : List CArg} {c : CArg}
    (scope : ScopeOf pr l3 p r sc) (lits : ∀ x ∈ ρ, ∃ n, x = .lit n)
    (len : ρ.length = (constBinders sc.d.header.generics).length)
    (quiet : constQuestions sc ρ = []) (evals : WrittenEvaluation pr l3 p) (h : ConstFrom sc c) :
    (∃ n, c.subst ρ = .lit n) ∨ ∃ k, c = .param k ∧ ρ.length ≤ k := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  induction h with
  | param k =>
    by_cases hk : k < ρ.length
    · obtain ⟨n, hn⟩ := lits _ (List.getElem_mem hk)
      refine .inl ⟨n, ?_⟩
      rw [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hn]
    · exact .inr ⟨k, rfl, Nat.le_of_not_gt hk⟩
  | written slot ty c written elaborated =>
    obtain ⟨a, n, _, _, ha, hn, _⟩ := evals m hm f d hd ρ len lits quiet _ _ (.inl ⟨rfl, rfl⟩)
      slot ty written
    cases elaborated.symm.trans ha
    exact .inl ⟨n, hn⟩
  | member gi g r' src slot ty c hg kind group written elaborated =>
    obtain ⟨a, n, _, _, ha, hn, _⟩ := evals m hm f d hd ρ len lits quiet src _
      (.inr ⟨gi, g, r', hg, kind, group, rfl⟩) slot ty written
    cases elaborated.symm.trans ha
    have inRange := scoped_of_lit hn
    rw [List.length_map] at inRange
    exact .inl ⟨n, (constSubst_comp ρ inRange).trans hn⟩
  | memberClosed gi g r' src c hg kind group hc =>
    -- A closed const takes its value at the empty vector whatever the
    -- forwarding substitutes first.
    obtain ⟨n, hn⟩ := closed_literal evals hc
    have noParams : c.closed = true := closed_of_scoped (scoped_of_lit hn)
    refine .inl ⟨n, ?_⟩
    rw [GeneratedProof.const_closed _ c noParams, hn] <;> rfl
  | closed c hc =>
    obtain ⟨n, hn⟩ := closed_literal evals hc
    have noParams : c.closed = true := closed_of_scoped (scoped_of_lit hn)
    exact .inl ⟨n, (GeneratedProof.const_closed ρ c noParams).trans hn⟩
  | left o x y _ ih =>
    rcases ih with ⟨n, hn⟩ | ⟨k, hk, _⟩
    · exact .inl (op_lit hn).1
    · cases hk
  | right o x y _ ih =>
    rcases ih with ⟨n, hn⟩ | ⟨k, hk, _⟩
    · exact .inl (op_lit hn).2
    · cases hk

/-! ## Closed consts -/

theorem closedArgs_mem {xs : List Argument} {x : Argument} (h : closedArgs xs = true) (hx : x ∈ xs) :
    x.closed = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [closedArgs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hm
    · exact h.1
    · exact ih h.2 hm

theorem closed_part {a t : Argument} (hs : Subterm a t) : a.closed = true → t.closed = true := by
  induction hs with
  | self => exact id
  | nominal d xs x t hx _ ih =>
    intro h
    rw [Argument.closed] at h
    exact ih (closedArgs_mem h hx)
  | function r xs x t hx _ ih =>
    intro h
    rw [Argument.closed] at h
    exact ih (closedArgs_mem h hx)
  | left o x y t _ ih =>
    intro h
    rw [Argument.closed, CArg.closed, Bool.and_eq_true] at h
    apply ih
    rw [Argument.closed]
    exact h.1
  | right o x y t _ ih =>
    intro h
    rw [Argument.closed, CArg.closed, Bool.and_eq_true] at h
    apply ih
    rw [Argument.closed]
    exact h.2

theorem const_closed_of {a : Argument} {v : CArg} (hs : Subterm a (.constant v)) (h : a.closed = true) :
    v.closed = true := by
  have hv := closed_part hs h
  rwa [Argument.closed] at hv

theorem inScope_closed {c : CArg} (h : constInScope 0 c = true) : c.closed = true := by
  induction c with
  | lit | named => rfl
  | param k => simp [constInScope] at h
  | op o x y ihx ihy =>
    rw [constInScope, Bool.and_eq_true] at h
    simp only [CArg.closed, ihx h.1, ihy h.2, Bool.and_self]

mutual
/-- A term full at an empty header names no parameter. -/
theorem full_closed (sc : NameScope) (a : Argument) (h : fullArgument sc [] a = true) :
    a.closed = true := by
  cases a with
  | typeParam j =>
    have empty : fullArgument sc [] (.typeParam j) = false := by
      first | rfl | simp [fullArgument, ordinal?, positions]
    rw [empty] at h
    cases h
  | fnParam j =>
    have empty : fullArgument sc [] (.fnParam j) = false := by
      first | rfl | simp [fullArgument, ordinal?, positions]
    rw [empty] at h
    cases h
  | constant c =>
    simp only [fullArgument, List.count_nil] at h
    rw [Argument.closed]
    exact inScope_closed h
  | nominal d xs =>
    rw [fullArgument, Bool.and_eq_true] at h
    rw [Argument.closed]
    exact fullList_closed sc xs h.2
  | function r xs =>
    rw [fullArgument, Bool.and_eq_true] at h
    rw [Argument.closed]
    exact fullList_closed sc xs h.2
  | int | float | unit => rfl

theorem fullList_closed (sc : NameScope) (xs : List Argument) (h : fullList sc [] xs = true) :
    closedArgs xs = true := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [fullList, Bool.and_eq_true] at h
    simp only [closedArgs, full_closed sc a h.1, fullList_closed sc xs h.2, Bool.and_self]
end

/-! ## From a written use to the arguments it supplies -/

/-- Every closed const of `b` is a literal. -/
def ClosedLiteral (b : Argument) : Prop :=
  ∀ v, Subterm b (.constant v) → v.closed = true → ∃ n, v = .lit n

theorem consts_literal {xs : List Argument} (h : LiteralArguments xs) :
    ∀ c ∈ constants xs, ∃ n, c = .lit n :=
  fun c hc => h _ (GeneratedProof.constant_mem hc) c (.self _)

/-- Substitute a traced use at literal arguments of matching kinds, at
which the reading scope asks no failed const question. -/
theorem use_literal {r : DeclRef} {sc : NameScope} {xs : List Argument} {a b : Argument}
    (scope : ScopeOf pr l3 p r sc) (lits : LiteralArguments xs)
    (kinds : xs.map Argument.kind = header sc) (quiet : constQuestions sc (constants xs) = [])
    (evals : WrittenEvaluation pr l3 p) (traced : ∀ c, Subterm a (.constant c) → ConstFrom sc c)
    (hs : substitute xs a = some b) : ClosedLiteral b := by
  intro v hv closed
  rcases const_origin hv rfl hs with ⟨x, hx, part⟩ | ⟨c, hc, part⟩
  · exact lits x hx v part
  · rcases literal_of_from scope (consts_literal lits) (const_length kinds) quiet evals (traced c hc) with
      ⟨n, hn⟩ | ⟨k, rfl, hk⟩
    · rw [hn] at part
      exact ⟨n, lit_part part⟩
    · have eq : (CArg.param k).subst (constants xs) = .param k := by
        rw [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none]
      rw [eq] at part
      rw [param_part part] at closed
      cases closed

theorem constant_literal (evals : WrittenEvaluation pr l3 p) {a b : Argument}
    (closedSrc : ∀ c, Subterm a (.constant c) → ClosedConst pr l3 p c)
    (sub : substitute [] a = some b) : ClosedLiteral b := by
  intro v hv _
  rcases const_origin hv rfl sub with ⟨x, hx, _⟩ | ⟨c, hc, part⟩
  · cases hx
  · obtain ⟨n, hn⟩ := closed_literal evals (closedSrc c hc)
    rw [show constants ([] : List Argument) = [] from rfl, hn] at part
    exact ⟨n, lit_part part⟩

theorem function_literal {r : DeclRef} {xs : List Argument} (h : LiteralArguments xs) :
    ClosedLiteral (.function r xs) := by
  intro v hv _
  cases hv with
  | function _ _ x _ hx hp => exact h x hx v hp

theorem callee_literal {r : DeclRef} {xs : List Argument} (h : ClosedLiteral (.function r xs))
    (closed : closedArgs xs = true) : LiteralArguments xs := by
  intro x hx v hv
  exact h v (.function r xs x _ hx hv) (const_closed_of hv (closedArgs_mem closed hx))

theorem demand_literal {b : Argument} {d : NominalDemand} (h : ClosedLiteral b)
    (part : Subterm b d.term) (full : fullArgument d.scope [] d.term = true) :
    LiteralArguments d.args := by
  intro x hx v hv
  have hsub : Subterm d.term (.constant v) := .nominal _ _ x _ hx hv
  exact h v (GeneratedProof.trans part hsub) (const_closed_of hsub (full_closed _ _ full))

theorem instance_of_defined {r : DeclRef} {sc : NameScope} (h : Defined pr l3 p r sc) :
    instanceScope pr l3 p r = some sc := by
  obtain ⟨m, f, d, defn, rfl⟩ := h
  simp only [instanceScope, defn]

theorem traced_at (traced : ConstsTraced) {sel u} (passed : ModulesPass pr l3 sel p u)
    {r : DeclRef} {sc : NameScope} (scope : ScopeOf pr l3 p r sc) :
    (∀ a, ((∃ s, Use sc s a) ∨ SignatureItem sc a) → ∀ c, Subterm a (.constant c) → ConstFrom sc c) ∧
    ∀ s src, (s, src) ∈ constantSources sc → ∀ a, ItemAt src none src.d.site src.d.constTy a →
      ∀ c, Subterm a (.constant c) → ClosedConst pr l3 p c := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  exact traced pr l3 sel p u passed m hm f d hd

/-! ## The scopes at a reachable function -/

theorem definition_facts (e : SuccessfulEntry) (checks : RootChecks e)
    (i : Instance) (sc : NameScope) (reach : e.reaches i) (defined : Defined e.pr e.l3 e.p i.fn sc) :
    ScopeOf e.pr e.l3 e.p i.fn sc ∧ i.args.map Argument.kind = header sc ∧
      constQuestions sc (constants i.args) = [] := by
  obtain ⟨_, _, passed⟩ := e.modules
  obtain ⟨_, bound⟩ := typedUnitOk passed.raw.bound
  obtain ⟨_, headers, _⟩ := e.view e.r e.entry i reach
  obtain ⟨_, _, quiet, _⟩ := (checks i reach).1 sc (instance_of_defined defined)
  exact ⟨reachable_definition_scope bound e.entry reach defined, (headers sc (.inl defined)).1, quiet⟩

/-- Both the inferred requests and the types returned to a caller use
the boundary. The instance may have checked a separate definition. -/
theorem boundary_facts (boundary : BoundaryConstsQuiet) (e : SuccessfulEntry) (checks : RootChecks e)
    {i : Instance} (reach : e.reaches i) (lits : LiteralArguments i.args)
    (sb : NameScope) (hb : boundaryScope e.pr e.l3 e.p i.fn = some sb) :
    ScopeOf e.pr e.l3 e.p i.fn sb ∧ i.args.map Argument.kind = header sb ∧
      constQuestions sb (constants i.args) = [] := by
  obtain ⟨sel, u, passed⟩ := e.modules
  obtain ⟨_, bound⟩ := typedUnitOk passed.raw.bound
  obtain ⟨_, headers, _⟩ := e.view e.r e.entry i reach
  have home : GeneratedProof.SelectedHead e.p (.function i.fn) := by
    intro m n eq
    exact reachable_module bound e.entry reach m n (GeneratedProof.Head.function.inj eq)
  refine ⟨GeneratedProof.boundary_scope home hb, (headers sb (.inr hb)).1, ?_⟩
  cases defn : Modules.definitionOf e.p i.fn with
  | none =>
    have hsc : instanceScope e.pr e.l3 e.p i.fn = some sb := by
      simpa only [instanceScope, defn] using hb
    obtain ⟨_, _, quiet, _⟩ := (checks i reach).1 sb hsc
    exact quiet
  | some x =>
    obtain ⟨m, f, d⟩ := x
    have defined : Defined e.pr e.l3 e.p i.fn (NameScope.of e.pr e.l3 e.p m f d) :=
      ⟨m, f, d, defn, rfl⟩
    obtain ⟨scope, kinds, quiet⟩ := definition_facts e checks i _ reach defined
    obtain ⟨_, _, _, clean⟩ := e.entry
    exact boundary e.pr e.l3 sel e.p u passed clean i.fn _ sb scope defined hb (constants i.args)
      (const_length kinds) (consts_literal lits) quiet

/-! ## Field types -/

/-- A field's written type is a written item of its declaration. -/
theorem field_use {sc : NameScope} {w : FieldView} {a : Argument} (hw : w ∈ sc.d.fields)
    (hi : ItemAt sc none w.site w.ty a) : Use sc w.site a := by
  have mem : ((none : Point), w.ty, w.site) ∈ sc.d.fields.map
      (fun y => ((none : Point), y.ty, y.site)) := List.mem_map.mpr ⟨w, hw, rfl⟩
  have written : WrittenItem sc none w.site w.ty := by
    refine .inl ?_
    simp only [expansionItems, nonInitializerItems, Modules.DeclView.writtenTypes, List.mem_append, mem,
      or_true, true_or]
  exact .inr (.inr (.inl ⟨none, w.ty, written, hi⟩))

/-- Each const of a field's written type has a traced source in its
declaration. -/
theorem field_consts_from (traced : ConstsTraced) {sel u} (passed : ModulesPass pr l3 sel p u)
    {r : DeclRef} {sc : NameScope} (scope : ScopeOf pr l3 p r sc) {w : FieldView} {a : Argument}
    {c : CArg} (hw : w ∈ sc.d.fields) (hi : ItemAt sc none w.site w.ty a)
    (hc : Subterm a (.constant c)) : ConstFrom sc c :=
  (traced_at traced passed scope).1 a (.inl ⟨w.site, field_use hw hi⟩) c hc

theorem takeItems_zero (f : Nat) (ts : Modules.TyW) : takeItems f 0 ts = some ([], ts) := by
  cases f <;> simp only [takeItems]

end RootArguments
open RootArguments

/-- A field of a requested nominal: each const of its written type takes a
literal value at the request's arguments, unless it is a parameter beyond
them. -/
example (traced : ConstsTraced) (e : SuccessfulEntry) (checks : RootChecks e)
    (evals : WrittenEvaluation e.pr e.l3 e.p) (literals : EntryLiterals e)
    (once : InventoryConditionsGiveOnce) (args : ArgumentsPass e.pr e.l3 e.p)
    {i : Instance} {d : NominalDemand} (reach : e.reaches i) (req : Requested e.pr e.l3 e.p i d)
    {w : FieldView} {a : Argument} {c : CArg} (hw : w ∈ d.scope.d.fields)
    (hi : ItemAt d.scope none w.site w.ty a) (hc : Subterm a (.constant c)) :
    (∃ n, c.subst (constants d.args) = .lit n) ∨
      ∃ k, c = .param k ∧ (constants d.args).length ≤ k := by
  obtain ⟨sel, u, passed⟩ := e.modules
  obtain ⟨a', source⟩ := requested_source req
  have scope := PartTypes.scope_of_demand source
  obtain ⟨_, _, _, full, _⟩ := e.view e.r e.entry i reach
  have kinds := requested_header once args source (full d req)
  obtain ⟨quiet, _⟩ := (checks i reach).2 d req
  exact literal_of_from scope (consts_literal ((literals i reach).2 d req)) (const_length kinds) quiet
    evals (field_consts_from traced passed scope hw hi hc)


namespace RootArguments

theorem formal_exists {ks : List Kind} {xs : List Argument}
    (kinds : xs.map Argument.kind = ks) (k : Kind) (j : Nat) (pos : (ordinal? ks k j).isSome = true) :
    ∃ b, substitute xs (.formal k j) = some b := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp pos
  have num := argumentNumbering ks
  have index := (num.2.2.1 i k j).mp hi
  have bound := (List.getElem?_eq_some_iff.mp index).1
  rw [num.1, ← kinds, List.length_map] at bound
  exact ⟨xs[i], (num.2.2.2 xs kinds _ (List.mem_of_getElem? index)).trans (List.getElem?_eq_getElem bound)⟩

/-- An argument projectable at a declaration has a substitution at every
argument list of that declaration's header. -/
theorem substitute_exists {sc : NameScope} {xs : List Argument}
    (kinds : xs.map Argument.kind = header sc) {a : Argument} (proj : Projectable sc a) :
    ∃ b, substitute xs a = some b := by
  refine @Argument.rec
    (fun x => Projectable sc x → ∃ b, substitute xs x = some b)
    (fun ys => (∀ x ∈ ys, Projectable sc x) → ∃ zs, substituteList xs ys = some zs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a proj
  · intro j h
    exact formal_exists kinds .ty j (h _ (.self _))
  · intro j h
    exact formal_exists kinds .fn j (h _ (.self _))
  · exact fun _ _ => ⟨_, rfl⟩
  · exact fun _ _ _ => ⟨_, rfl⟩
  · exact fun _ _ => ⟨_, rfl⟩
  · exact fun _ => ⟨_, rfl⟩
  · intro i ys ih full
    obtain ⟨zs, eq⟩ := ih fun x hx b hb => full b (.nominal _ _ _ _ hx hb)
    exact ⟨.nominal i zs, by simp [substitute, eq]⟩
  · intro r ys ih full
    obtain ⟨zs, eq⟩ := ih fun x hx b hb => full b (.function _ _ _ _ hx hb)
    exact ⟨.function r zs, by simp [substitute, eq]⟩
  · exact fun _ => ⟨[], rfl⟩
  · intro x ys head tail full
    rw [List.forall_mem_cons] at full
    obtain ⟨b, hb⟩ := head full.1
    obtain ⟨zs, hz⟩ := tail full.2
    exact ⟨b :: zs, by simp [substituteList, hb, hz]⟩

end RootArguments

end L3
open L3 L3.RootArguments

/-- Start from the empty root, extend along calls, and follow each request
through its four sources, reading the scope each one is written in. -/
theorem rootArgumentsLiteral_of (traced : ConstsTraced) (boundary : BoundaryConstsQuiet)
    (verdicts : ModuleVerdictSources) (once : InventoryConditionsGiveOnce) : RootArgumentsLiteral := by
  intro e checks evals
  obtain ⟨sel, u, passed⟩ := e.modules
  have args := (verdicts _ _ sel _ u passed).1.arguments
  have definedFacts := RootArguments.definition_facts e checks
  have step : ∀ i j, e.reaches i → LiteralArguments i.args → Calls e.pr e.l3 e.p i j →
      LiteralArguments j.args := by
    intro i j reach lits call
    have reachJ := GeneratedProof.joinWalk reach (.next i j j call (.refl j))
    obtain ⟨s, sc, a, defined, written, sub⟩ := call
    obtain ⟨scope, kinds, quiet⟩ := definedFacts i sc reach defined
    have cl := use_literal scope lits kinds quiet evals
      ((traced_at traced passed scope).1 a (.inl ⟨s, .inl written⟩)) sub
    exact callee_literal cl (e.view e.r e.entry j reachJ).1
  have along : ∀ i j, Walk (Calls e.pr e.l3 e.p) i j → e.reaches i → LiteralArguments i.args →
      LiteralArguments j.args := by
    intro i j path
    induction path with
    | refl => exact fun _ h => h
    | next i j _ call _ ih =>
      intro reach lits
      exact ih (GeneratedProof.joinWalk reach (.next i j j call (.refl j))) (step i j reach lits call)
  intro i reach
  have lits := along _ i reach (.refl _) (fun _ h => by cases h)
  refine ⟨lits, ?_⟩
  obtain ⟨_, _, _, full, _⟩ := e.view e.r e.entry i reach
  have boundaryFacts := RootArguments.boundary_facts boundary e checks reach lits
  intro d req
  induction req with
  | argument sb d hb hd site =>
    exact demand_literal (function_literal lits) hd.2.2 (full d (.argument sb d hb hd site))
  | inferred s a d inf hd site =>
    have whole := full d (.inferred s a d inf hd site)
    refine demand_literal ?_ hd.2.2 whole
    cases inf with
    | constant sc _ src a0 _ defined mem item sub =>
      obtain ⟨scope, _, _⟩ := definedFacts i sc reach defined
      have closedSrc := (traced_at traced passed scope).2 _ src mem a0 item
      exact constant_literal evals closedSrc sub
    | signature sb a0 _ hb item sub =>
      obtain ⟨scope, kinds, quiet⟩ := boundaryFacts sb hb
      exact use_literal scope lits kinds quiet evals
        ((traced_at traced passed scope).1 a0 (.inr item)) sub
  | written sc s a b d defined used sub hd site =>
    obtain ⟨scope, kinds, quiet⟩ := definedFacts i sc reach defined
    exact demand_literal (use_literal scope lits kinds quiet evals
      ((traced_at traced passed scope).1 a (.inl ⟨s, used⟩)) sub) hd.2.2
      (full d (.written sc s a b d defined used sub hd site))
  | nested parent s a b d preq used sub hd site ih =>
    obtain ⟨_, source⟩ := requested_source preq
    have scope := PartTypes.scope_of_demand source
    have kinds := requested_header once args source (full parent preq)
    obtain ⟨quiet, _⟩ := (checks i reach).2 parent preq
    exact demand_literal (use_literal scope ih kinds quiet evals
      ((traced_at traced passed scope).1 a (.inl ⟨s, used⟩)) sub) hd.2.2
      (full d (.nested parent s a b d preq used sub hd site))

/-- The successful-root composition with this part's proof. -/
example (instances : RootInstanceChecks) (written : WrittenConstsEvaluate) (traced : ConstsTraced)
    (boundary : BoundaryConstsQuiet) (verdicts : ModuleVerdictSources)
    (once : InventoryConditionsGiveOnce) (values : RootValuesConcrete) (fields : RootFieldsConcrete)
    (cycles : RootCycleTransfer) : SuccessfulRootsHold :=
  successfulRootsHold_of_parts instances written (rootArgumentsLiteral_of traced boundary verdicts once)
    values fields cycles

end Kernel
