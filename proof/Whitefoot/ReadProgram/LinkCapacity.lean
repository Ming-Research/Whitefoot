module

public import Whitefoot.TypeProof.Composition

/-! # Bounds on the constants carried by reachable instances -/

@[expose] public section

namespace Kernel.L3.LinkCapacity
open RootArguments
open Modules (Params DeclRef)

private theorem evaluated {n : Nat} {ty : Ty} {named : String → Option Int}
    (ok : evalConstArg (some ty) named (.lit n) = some (.ok n)) : n < 2^64 := by
  by_cases bad : n < 2^64
  · exact bad
  have large : ¬ (n : Int) < 2^64 := by exact_mod_cast bad
  have failed : inU64 (n : Int) = .error (.outside n Ty.u64) := by
    unfold inU64
    rw [decide_eq_false large, Bool.and_false] <;> rfl
  rw [evalConstArg, CArg.value, failed] at ok
  cases ok

private theorem operands {o : String} {x y : CArg} {ρ : List CArg} {n : Nat}
    (h : (CArg.op o x y).subst ρ = .lit n) :
    (∃ m, x.subst ρ = .lit m ∧ m < 2^64) ∧ ∃ m, y.subst ρ = .lit m ∧ m < 2^64 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := RootArguments.op_lit h
  rw [CArg.subst, ha, hb] at h
  by_cases small : a < 2^64 ∧ b < 2^64
  · exact ⟨⟨a, ha, small.1⟩, b, hb, small.2⟩
  · have failed : CArg.foldOp o a b = none := by
      unfold CArg.foldOp
      exact ite_eq_right small
    change (match CArg.foldOp o a b with
      | some v => CArg.lit v
      | none => CArg.op o (.lit a) (.lit b)) = .lit n at h
    rw [failed] at h
    cases h

variable {pr : Params} {l3 : L3Params} {p : Modules.Program}

private theorem closedBound (evals : WrittenEvaluation pr l3 p) {c : CArg} (h : ClosedConst pr l3 p c) :
    ∃ n, c.subst [] = .lit n ∧ n < 2^64 := by
  induction h with
  | written m f d slot ty c hm hd empty written elaborated =>
    have quiet := constQuestions_nil (NameScope.of pr l3 p m f d) empty
    have len : ([] : List CArg).length = (constBinders d.header.generics).length := by
      rw [empty]
      try rfl
    obtain ⟨a, n, _, _, ha, hn, ok, _⟩ := evals m hm f d hd [] len (fun _ h => by cases h) quiet _ _
      (.inl ⟨rfl, rfl⟩) slot ty written
    cases elaborated.symm.trans ha
    rw [hn] at ok
    exact ⟨n, hn, evaluated ok⟩
  | left o x y _ ih =>
    obtain ⟨n, hn, _⟩ := ih
    exact (operands hn).1
  | right o x y _ ih =>
    obtain ⟨n, hn, _⟩ := ih
    exact (operands hn).2

/-- At a literal vector at which the reading scope asks no failed const
question, a const of a traced source substitutes to a literal, unless it
is a parameter beyond the vector. -/
private theorem boundOfSource {r : DeclRef} {sc : NameScope} {ρ : List CArg} {c : CArg}
    (scope : ScopeOf pr l3 p r sc) (lits : ∀ x ∈ ρ, ∃ n, x = .lit n ∧ n < 2^64)
    (len : ρ.length = (constBinders sc.d.header.generics).length)
    (quiet : constQuestions sc ρ = []) (evals : WrittenEvaluation pr l3 p) (h : ConstFrom sc c) :
    (∃ n, c.subst ρ = .lit n ∧ n < 2^64) ∨ ∃ k, c = .param k ∧ ρ.length ≤ k := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  have plain : ∀ x ∈ ρ, ∃ n, x = .lit n := by
    intro x hx
    obtain ⟨n, hn, _⟩ := lits x hx
    exact ⟨n, hn⟩
  induction h with
  | param k =>
    by_cases hk : k < ρ.length
    · obtain ⟨n, hn, small⟩ := lits _ (List.getElem_mem hk)
      refine .inl ⟨n, ?_, small⟩
      rw [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hn]
    · exact .inr ⟨k, rfl, Nat.le_of_not_gt hk⟩
  | written slot ty c written elaborated =>
    obtain ⟨a, n, _, _, ha, hn, ok, _⟩ := evals m hm f d hd ρ len plain quiet _ _ (.inl ⟨rfl, rfl⟩)
      slot ty written
    cases elaborated.symm.trans ha
    rw [hn] at ok
    exact .inl ⟨n, hn, evaluated ok⟩
  | member gi g r' src slot ty c hg kind group written elaborated =>
    obtain ⟨a, n, _, _, ha, hn, ok, _⟩ := evals m hm f d hd ρ len plain quiet src _
      (.inr ⟨gi, g, r', hg, kind, group, rfl⟩) slot ty written
    cases elaborated.symm.trans ha
    rw [hn] at ok
    have inRange := scoped_of_lit hn
    rw [List.length_map] at inRange
    exact .inl ⟨n, (constSubst_comp ρ inRange).trans hn, evaluated ok⟩
  | memberClosed gi g r' src c hg kind group hc =>
    -- A closed const takes its value at the empty vector whatever the
    -- forwarding substitutes first.
    obtain ⟨n, hn, small⟩ := closedBound evals hc
    have noParams : c.closed = true := closed_of_scoped (scoped_of_lit hn)
    refine .inl ⟨n, ?_, small⟩
    rw [GeneratedProof.const_closed _ c noParams, hn] <;> rfl
  | closed c hc =>
    obtain ⟨n, hn, small⟩ := closedBound evals hc
    have noParams : c.closed = true := closed_of_scoped (scoped_of_lit hn)
    exact .inl ⟨n, (GeneratedProof.const_closed ρ c noParams).trans hn, small⟩
  | left o x y _ ih =>
    rcases ih with ⟨n, hn, _⟩ | ⟨k, hk, _⟩
    · exact .inl (operands hn).1
    · cases hk
  | right o x y _ ih =>
    rcases ih with ⟨n, hn, _⟩ | ⟨k, hk, _⟩
    · exact .inl (operands hn).2
    · cases hk

/-- The module checks alone bound a traced const, before any instance. -/
private theorem writtenPlain {sel u} (passed : ModulesPass pr l3 sel p u) {m f d}
    (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m) {src : NameScope} {σ : List CArg}
    (ctx : ConstContext (NameScope.of pr l3 p m f d) [] src σ) {slot ty c}
    (written : WrittenConst src slot ty)
    (elaborated : elabConst slot.source slot.point slot.sites.argument slot.value = .ok c) :
    PlainConst c := by
  obtain ⟨a, read, _, reports, _, noName⟩ :=
    written_facts constApplicationSources constNameValues passed hm hd ctx written
  cases elaborated.symm.trans read
  exact written_plain reports read noName

private theorem closedPlain {sel u} (passed : ModulesPass pr l3 sel p u) {c : CArg}
    (h : ClosedConst pr l3 p c) : PlainConst c := by
  induction h with
  | written m f d slot ty c hm hd _ written elaborated =>
    exact writtenPlain passed hm hd (.inl ⟨rfl, rfl⟩) written elaborated
  | left _ _ _ _ ih => exact ih.1
  | right _ _ _ _ ih => exact ih.2

private theorem forwardsPlain {sc : NameScope} {gi : Nat} {g : Modules.Generic}
    (kind : g.kind = "interface") : ∀ x ∈ constants (forwards sc gi g), PlainConst x := by
  rw [constants_forwards sc gi g kind]
  intro x hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact trivial

theorem sourcePlain {sel u} (passed : ModulesPass pr l3 sel p u) {r : DeclRef} {sc : NameScope}
    (scope : ScopeOf pr l3 p r sc) {c : CArg} (h : ConstFrom sc c) : PlainConst c := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  induction h with
  | param => exact trivial
  | written slot ty c written elaborated =>
    exact writtenPlain passed hm hd (.inl ⟨rfl, rfl⟩) written elaborated
  | member gi g r src slot ty c index kind group written elaborated =>
    exact (writtenPlain passed hm hd (.inr ⟨gi, g, r, index, kind, group, rfl⟩) written
      elaborated).subst (forwardsPlain kind)
  | memberClosed gi g r src c _ kind _ hc => exact (closedPlain passed hc).subst (forwardsPlain kind)
  | closed c hc => exact closedPlain passed hc
  | left _ _ _ _ ih => exact ih.1
  | right _ _ _ _ ih => exact ih.2

private theorem partPlain {a v : CArg} (part : Subterm (.constant a) (.constant v))
    (h : PlainConst a) : PlainConst v := by
  induction a with
  | lit | param | named => cases part; exact h
  | op o x y ihx ihy =>
    cases part with
    | self => exact h
    | left _ _ _ _ inner => exact ihx inner h.1
    | right _ _ _ _ inner => exact ihy inner h.2

def Plain (xs : List Argument) : Prop :=
  ∀ x ∈ xs, ∀ c, Subterm x (.constant c) → PlainConst c

/-- At any plain argument list, so also at an instance no entry reaches. A
failed operation may remain, and no named const does. -/
theorem substitutedPlain {sel u} (passed : ModulesPass pr l3 sel p u) {r : DeclRef}
    {sc : NameScope} (scope : ScopeOf pr l3 p r sc) {xs : List Argument} (plain : Plain xs)
    {a b : Argument} (used : (∃ s, Use sc s a) ∨ SignatureItem sc a)
    (sub : substitute xs a = some b) {v : CArg} (part : Subterm b (.constant v)) :
    PlainConst v := by
  rcases const_origin part rfl sub with ⟨y, hy, prev⟩ | ⟨c, hc, prev⟩
  · exact plain _ hy _ prev
  · exact partPlain prev ((sourcePlain passed scope
      ((traced_at constsTraced passed scope).1 a used c hc)).subst fun x hx =>
        plain _ (GeneratedProof.constant_mem hx) x (.self _))

/-- The type of a constant a body reads is written without parameters. -/
theorem constantPlain {sel u} (passed : ModulesPass pr l3 sel p u) {r : DeclRef}
    {sc : NameScope} (scope : ScopeOf pr l3 p r sc) {s : Modules.Site} {src : NameScope}
    (read : (s, src) ∈ constantSources sc) {a b : Argument}
    (item : ItemAt src none src.d.site src.d.constTy a)
    (sub : substitute [] a = some b) {v : CArg} (part : Subterm b (.constant v)) :
    PlainConst v := by
  rcases const_origin part rfl sub with ⟨_, hy, _⟩ | ⟨c, hc, prev⟩
  · exact (List.not_mem_nil hy).elim
  · exact partPlain prev ((closedPlain passed
      ((traced_at constsTraced passed scope).2 s src read a item c hc)).subst
        fun _ h => (List.not_mem_nil h).elim)

/-- An instance of the walk from the unit's functions without generic
parameters, selected as an entry or not. Its constants keep no name. -/
structure Settled (pr : Params) (l3 : L3Params) (p : Modules.Program) (i : Instance) : Prop where
  walked : ViewProof.Walked pr l3 p i
  plain : Plain i.args

theorem Settled.step {sel u} {i j : Instance} {s : Modules.Site} (h : Settled pr l3 p i)
    (passed : ModulesPass pr l3 sel p u) (request : Requests pr l3 p i j s) : Settled pr l3 p j := by
  refine ⟨h.walked.step passed request, ?_⟩
  obtain ⟨sc, a, defined, written, sub⟩ := request
  intro x hx v part
  exact substitutedPlain passed (h.walked.covered.scope defined) h.plain
    (.inl ⟨s, .inl written⟩) sub (.function _ _ _ _ hx part)

def Bounded (xs : List Argument) : Prop :=
  ∀ x ∈ xs, ∀ c, Subterm x (.constant c) → ∃ n, c = .lit n ∧ n < 2^64

/-- A use can contribute a type or capacity without generating a call edge. -/
theorem substituted (e : SuccessfulEntry) {i : Instance} (atI : e.reaches i)
    (bounded : Bounded i.args) {sc : NameScope} (defined : Defined e.pr e.l3 e.p i.fn sc)
    {a b : Argument} (used : (∃ s, Use sc s a) ∨ SignatureItem sc a)
    (sub : substitute i.args a = some b) {v : CArg} (part : Subterm b (.constant v))
    (closed : v.closed = true) : ∃ n, v = .lit n ∧ n < 2^64 := by
  obtain ⟨sel, u, passed⟩ := e.modules
  have evals := writtenConstsEvaluate _ _ sel _ u passed
  obtain ⟨scope, kinds, quiet⟩ := definition_facts e (rootInstanceChecks e).1 i sc atI defined
  have traced := (traced_at constsTraced passed scope).1 a used
  have lits : ∀ c ∈ constants i.args, ∃ n, c = .lit n ∧ n < 2^64 :=
    fun c hc => bounded _ (GeneratedProof.constant_mem hc) c (.self _)
  rcases const_origin part rfl sub with ⟨y, hy, prev⟩ | ⟨c, hc, prev⟩
  · exact bounded _ hy _ prev
  · rcases boundOfSource scope lits (const_length kinds) quiet evals (traced c hc) with
      ⟨n, hn, small⟩ | ⟨k, rfl, hk⟩
    · rw [hn] at prev
      exact ⟨n, lit_part prev, small⟩
    · rw [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none] at prev
      rw [param_part prev] at closed
      cases closed

/-- Follow the same call walk as rootArgumentsLiteral, retaining the
range check when a written argument is evaluated or forwarded. -/
theorem reached (e : SuccessfulEntry) (i : Instance) (reach : e.reaches i) : Bounded i.args := by
  have step : ∀ i j, e.reaches i → Bounded i.args → Calls e.pr e.l3 e.p i j → Bounded j.args := by
    intro i j atI bounded call
    have atJ := GeneratedProof.joinWalk atI (.next i j j call (.refl j))
    obtain ⟨s, sc, a, defined, written, sub⟩ := call
    intro x hx v hv
    have part : Subterm (.function j.fn j.args) (.constant v) := .function _ _ _ _ hx hv
    exact substituted e atI bounded defined (.inl ⟨s, .inl written⟩) sub part
      (const_closed_of hv (closedArgs_mem (e.view e.r e.entry j atJ).1 hx))
  have along : ∀ i j, Walk (Calls e.pr e.l3 e.p) i j → e.reaches i → Bounded i.args →
      Bounded j.args := by
    intro i j path
    induction path with
    | refl => exact fun _ h => h
    | next i j _ call _ ih =>
      intro atI bounded
      exact ih (GeneratedProof.joinWalk atI (.next i j j call (.refl j))) (step i j atI bounded call)
  exact along _ i reach (.refl _) (fun _ h => by cases h)

/-- An inferred argument can be taken from inside a type at the caller. -/
def Origin (e : SuccessfulEntry) (x : Argument) : Prop :=
  ∃ i : Instance, e.reaches i ∧
    ((∃ y ∈ i.args, Subterm y x) ∨
      ∃ (sc : NameScope) (a b : Argument), Defined e.pr e.l3 e.p i.fn sc ∧
        ((∃ s, Use sc s a) ∨ SignatureItem sc a) ∧ substitute i.args a = some b ∧
        Subterm b x ∧ x.closed = true)

theorem Origin.bound {e : SuccessfulEntry} {x : Argument} (source : Origin e x)
    {v : CArg} (part : Subterm x (.constant v)) : ∃ n, v = .lit n ∧ n < 2^64 := by
  obtain ⟨i, hi, fromArgs | fromUse⟩ := source
  · obtain ⟨y, hy, nested⟩ := fromArgs
    exact reached e i hi y hy v (nested.trans part)
  · obtain ⟨sc, a, b, defined, used, sub, nested, closed⟩ := fromUse
    exact substituted e hi (reached e i hi) defined used sub (nested.trans part)
      (const_closed_of part closed)

#print axioms substitutedPlain
#print axioms Origin.bound
#print axioms reached

end Kernel.L3.LinkCapacity
