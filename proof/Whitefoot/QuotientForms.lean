module

public import Whitefoot.QuotientRows
public import Whitefoot.SiteFactForms

/-!
# Every operation publishes its quotient family in one form [OP-17]

A site records an operation's facts with the operands and the result of the
application in place of the table's names. The shape of the table's facts says
which of them is a family (`OperationFacts.step_shape`): a quotient over terms of
those names. None of what is put there is the family's bound variable where the
state has no node of its name, so the clause keeps the variable's range and uses
it only where an instance may replace it (`published_row`). No operation is
singled out.
-/

@[expose] public section


namespace Kernel.QuotientProof

open OperationFacts

/-- A term an instance of a family may stand in, as a part of its clause and as an operand. -/
structure Admitted (t : Term) : Prop where
  subst : CertSubstOk ["%quotient bound"] t
  type : CertTyOk ["%quotient bound"] t

theorem admitted_name {x : String} (other : x ≠ "%quotient bound") : Admitted (.name x) :=
  ⟨trivial, fun mem => other (List.mem_singleton.1 mem)⟩

theorem admitted_argument {t : Term} (h : Argument t) : Admitted t := by
  induction h with
  | literal => exact ⟨trivial, trivial⟩
  | named other => exact admitted_name other
  | payload other => exact ⟨⟨trivial, fun mem => other (List.mem_singleton.1 mem)⟩, (admitted_name other).type⟩
  | binary _ _ left right =>
    exact ⟨⟨⟨left.subst, right.subst, trivial⟩, left.type, right.type, trivial⟩, left.type, right.type, trivial⟩

/-- So is each term of the table's facts once its names are replaced by such terms. -/
theorem admitted_operand {ns : List String} {m : List (String × Term)}
    (names : ∀ x ∈ ns, Admitted ((Term.name x).substMany m)) {t : Term} (h : OperationFacts.Operand ns t) :
    Admitted (t.substMany m) := by
  induction h with
  | literal => exact ⟨trivial, trivial⟩
  | named mem => exact names _ mem
  | add _ _ left right => exact ⟨⟨left.subst, right.subst⟩, left.type⟩
  | sub _ _ left right => exact ⟨⟨left.subst, right.subst⟩, left.type⟩
  | mul _ _ left right => exact ⟨⟨left.subst, right.subst⟩, left.type⟩
  | row _ _ _ left right =>
    exact ⟨⟨⟨left.subst, right.subst, trivial⟩, left.type, right.type, trivial⟩, left.type, right.type, trivial⟩

/-- A fact with no parameter is no family. -/
theorem plain_flag {ns : List String} {f : ResultFact} (h : OperationFacts.Plain ns f) : familyFlag f = false := by
  induction h with
  | plain _ => rfl
  | whenC _ _ ih => exact ih
  | whenG _ _ ih => exact ih

variable {occ : Occurrence} {v : String} {args : List Term} {c : RangeClause} {route : Option (String × String)}

/-- The one clause with a variable that a family of the table gives. -/
theorem body_family {ns : List String} {f : ResultFact} {ok : Bool} (h : OperationFacts.Body ns f)
    (flag : familyFlag f = true) (names : ∀ x ∈ ns, Admitted ((Term.name x).substMany (binding v args ok)))
    (mem : (Stated.range c, route) ∈ resultClauses occ v args [] ok f) :
    ∃ a b q, Admitted a ∧ Admitted b ∧ Admitted q ∧ c = clause a b q := by
  cases h with
  | simple shape => exact absurd flag (by rw [plain_flag shape]; decide)
  | @family x y q left right result =>
    change (Stated.range c, route) ∈ [(Stated.range (clause (x.substMany (binding v args ok))
      (y.substMany (binding v args ok)) (q.substMany (binding v args ok))), routed v ok)] at mem
    have eq := List.mem_singleton.1 mem
    exact ⟨_, _, _, admitted_operand names left, admitted_operand names right, admitted_operand names result,
      Stated.range.inj (congrArg Prod.fst eq)⟩

/-- A clause with a variable that an operation records is a quotient's over its operands and
its result. -/
theorem family_shape {src : Source} {st : SiteState src} {r : String} {args : List String} {occ : Occurrence}
    {row : ScalarRow} {rt : Ty} {v : String}
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt))
    (result : v ≠ "%quotient bound") (operands : ∀ t ∈ args.map st.termOf, Argument t)
    (mem : (Stated.range c, route) ∈ rowClauses st args occ row v) (bound : c.binders ≠ []) :
    ∃ a b q, Admitted a ∧ Admitted b ∧ Admitted q ∧ c = clause a b q := by
  obtain ⟨_, _, typed, _, context, targs, _⟩ := readOccurrence_spec read
  have count : (allIntervals st args occ).ctx.tys.length = (args.map st.termOf).length := by
    change occ.ctx.tys.length = _
    rw [context, List.length_map]
    exact DomainAtom.mapM_length typed
  obtain ⟨fact, given, clause_⟩ := List.mem_flatMap.1 mem
  have chosen : (allIntervals st args occ).op.select? (Inventory.of []) []
      (allIntervals st args occ).ctx.targs (allIntervals st args occ).ctx.tys = some (row, rt) := by
    change occ.op.select? (Inventory.of []) [] occ.ctx.targs occ.ctx.tys = some (row, rt)
    rw [context, targs]
    exact selected
  have shape := OperationFacts.step_shape chosen fact given
  rw [count] at shape
  obtain ⟨_, _, path, _⟩ := result_origin (allIntervals st args occ) v (args.map st.termOf) [] false fact clause_ bound
  have flag := flagged path
  have terms : ∀ ok, ∀ x ∈ OperationFacts.names (args.map st.termOf).length,
      Admitted ((Term.name x).substMany (binding v (args.map st.termOf) ok)) := fun ok =>
    SiteSteps.binding_terms (Q := Admitted) ok (by
      cases ok
      · exact admitted_name result
      · exact admitted_argument (.payload result)) fun t mem => admitted_argument (operands t mem)
  rcases shape with shape | ⟨_, rfl⟩
  · cases shape with
    | body body => exact body_family body flag (terms false) clause_
    | payload body => exact body_family (ok := true) body flag (terms true) clause_
  · exact absurd flag Bool.false_ne_true

/-- **An operation taken in a state keeps the families there in the form their rows publish.**
The family it adds has that form whatever the operation is. -/
theorem published_row {src : Source} {st : SiteState src} {name r : String} {args : List String}
    {ty : (siteStateSetting src).Ty} (wf : st.WellFormed = true) (free : st.has "%quotient bound" = false)
    (named : name ≠ "%quotient bound") (formed : (Act.row name r args ty).formedIn st = true)
    (prior : Published st.facts) : Published (siteAct st (.row name r args ty)).facts := by
  intro f hit c x q found
  by_cases old : f ∈ st.facts
  · exact prior f old c x q found
  obtain ⟨source, shape⟩ := recognized found
  have bound : c.binders ≠ [] := by
    intro empty
    simp [rowFamily, source, shape, empty] at found
  have parts : (st.fresh name && args.all st.readsVal && st.operandTypes r (args.map st.canon)) = true := formed
  simp only [Bool.and_eq_true] at parts
  obtain ⟨⟨fresh, reads⟩, _⟩ := parts
  have operands : ∀ t ∈ args.map st.termOf, Argument t := by
    intro t mem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
    have value : st.isVal (st.canon y) = true := List.all_eq_true.1 reads y hy
    obtain ⟨n, node, eq, _⟩ := StateProof.isVal_mem value
    exact term_argument st y fun same => StateProof.ValueActs.not_named free node (eq.trans same)
  obtain ⟨occ, row, result, read, selected, newRow, newOwn⟩ := row_introduced st name r args ty f c source shape hit old
  obtain ⟨_, entry, _⟩ := row_origin st name r args ty occ row result read selected f c shape hit newRow newOwn
  obtain ⟨a, b, t, ha, hb, ht, eq⟩ := family_shape (route := f.route) read selected
    (result_name st name r args ty wf free named fresh) operands (List.mem_of_getElem? entry) bound
  rw [eq] at shape
  unfold rowFamily at found
  rw [source, shape] at found
  change some (clause a b t, "%quotient bound", t) = some (c, x, q) at found
  cases found
  exact ⟨rfl, clause_positions ha.subst hb.subst ht.subst⟩

#print axioms published_row

end Kernel.QuotientProof
