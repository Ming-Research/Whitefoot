module

public import Whitefoot.SiteSteps
public import Whitefoot.OperationFacts
public import Whitefoot.StateProof.JudgedViews
public import Whitefoot.DescribeProof.Expressions.OperationRow

/-! # The facts recorded at an operation are formed [STATE-1, OP-17]

A fact of a state reads its values alone. Those a site records at an
operation read the operands, the result and the operands of applications
already in the facts, so the state after the step is well formed. This is
the form of the facts. Whether they are true is a separate matter. -/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof StateProof.Extend QuotientProof OperationFacts

/-! ## Terms over permitted names -/

/-- A term that follows no reference and reads only names in `P`. -/
structure Over (P : String → Prop) (t : Term) : Prop where
  stable : t.stable = true
  names : ∀ y ∈ t.names, P y

structure OverRel (P : String → Prop) (r : Rel) : Prop where
  stable : r.stable = true
  names : ∀ y ∈ r.names, P y

variable {P : String → Prop}

theorem Over.mono {Q : String → Prop} {t : Term} (h : Over P t) (into : ∀ y, P y → Q y) : Over Q t :=
  ⟨h.stable, fun y mem => into y (h.names y mem)⟩

theorem over_literal (w : Nat) (s : Bool) (z : Int) : Over P (.lit w s z) :=
  ⟨rfl, fun _ mem => absurd mem lit_names⟩

theorem over_name {x : String} (h : P x) : Over P (.name x) :=
  ⟨rfl, fun y mem => by rw [name_names mem]; exact h⟩

private theorem Over.reads {t s : Term} {y : String} (h : Over P t) (mem : s ∈ t.reads)
    (root : s.root? = some y) : P y := h.names y (mem_term_names.2 ⟨s, mem, root⟩)

private theorem over_two {t a b : Term} (ha : Over P a) (hb : Over P b)
    (stable : t.stable = (a.stable && b.stable)) (reads : t.reads = a.reads ++ b.reads) : Over P t := by
  refine ⟨?_, fun y hy => ?_⟩
  · rw [stable, ha.stable, hb.stable] <;> rfl
  · obtain ⟨s, hs, root⟩ := mem_term_names.1 hy
    rw [reads] at hs
    exact (List.mem_append.1 hs).elim (ha.reads · root) (hb.reads · root)

private theorem over_operands : ∀ (xs : List Term), (∀ x ∈ xs, Over P x) →
    (xs.foldr Terms.cons .nil).stable = true ∧
      ∀ s ∈ Terms.formedReads (Terms.normAt (xs.foldr Terms.cons .nil)), ∀ y, s.root? = some y → P y
  | [], _ => ⟨rfl, fun s hs => by
      have hs' : s ∈ ([] : List Term) := hs
      cases hs'⟩
  | a :: xs, h => by
    obtain ⟨stable, reads⟩ := over_operands xs fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    refine ⟨?_, fun s hs y hy => ?_⟩
    · show (a.stable && (xs.foldr Terms.cons .nil).stable) = true
      rw [ha.stable, stable] <;> rfl
    · have hs' : s ∈ a.reads ++ Terms.formedReads (Terms.normAt (xs.foldr Terms.cons .nil)) := hs
      exact (List.mem_append.1 hs').elim (ha.reads · hy) fun mem => reads s mem y hy

/-- An application of a row to such operands is one. -/
theorem over_row (op : String) (ts : List String) {xs : List Term} (h : ∀ x ∈ xs, Over P x) :
    Over P (.row op ts (xs.foldr Terms.cons .nil)) := by
  obtain ⟨stable, reads⟩ := over_operands xs h
  refine ⟨stable, fun y hy => ?_⟩
  obtain ⟨s, hs, root⟩ := mem_term_names.1 hy
  exact reads s hs y root

theorem over_payload {x variant_ field : String} (h : P x) : Over P (.payload (.name x) variant_ field) := by
  refine ⟨rfl, fun y hy => ?_⟩
  obtain ⟨s, hs, root⟩ := mem_term_names.1 hy
  have hs' : s ∈ [Term.name x, .payload (.name x) variant_ field] := hs
  have same : x = y := by
    rcases List.mem_cons.1 hs' with rfl | last
    · exact Option.some.inj root
    · obtain rfl := List.mem_singleton.1 last
      exact Option.some.inj root
  exact same ▸ h

private theorem pair_over {a b : Term} (ha : Over P a) (hb : Over P b) : ∀ x ∈ [a, b], Over P x := by
  intro x mem
  rcases List.mem_cons.1 mem with rfl | last
  · exact ha
  · obtain rfl := List.mem_singleton.1 last
    exact hb

private theorem rel_two {r : Rel} {a b : Term} (ha : Over P a) (hb : Over P b)
    (stable : r.stable = (a.stable && b.stable)) (reads : r.reads = a.reads ++ b.reads) : OverRel P r := by
  refine ⟨?_, fun y hy => ?_⟩
  · rw [stable, ha.stable, hb.stable] <;> rfl
  · obtain ⟨s, hs, root⟩ := mem_rel_names.1 hy
    rw [reads] at hs
    exact (List.mem_append.1 hs).elim (ha.reads · root) (hb.reads · root)

theorem over_compare (op : Cmp) {a b : Term} (ha : Over P a) (hb : Over P b) : OverRel P (.cmp op a b) :=
  rel_two ha hb rfl rfl

theorem over_defined (q : String) {a b : Term} (ha : Over P a) (hb : Over P b) :
    OverRel P (.defined q a b) := rel_two ha hb rfl rfl

theorem over_bare {t : Term} (h : Over P t) : OverRel P (.bare t) :=
  ⟨h.stable, fun y hy => h.names y (mem_term_names.2 (mem_rel_names.1 hy))⟩

theorem over_parts {p : Rel} (h : OverRel P p) : ∀ q ∈ resultParts p, OverRel P q := by
  induction p with
  | truth2 k a b left right =>
    cases k with
    | band =>
      have sides : a.stable = true ∧ b.stable = true := by
        have both : (a.stable && b.stable) = true := h.stable
        rwa [Bool.and_eq_true] at both
      intro q mem
      rcases List.mem_append.1 mem with mem | mem
      · refine left ⟨sides.1, fun y hy => ?_⟩ q mem
        obtain ⟨t, ht, root⟩ := mem_rel_names.1 hy
        exact h.names y (mem_rel_names.2 ⟨t, List.mem_append_left _ ht, root⟩)
      · refine right ⟨sides.2, fun y hy => ?_⟩ q mem
        obtain ⟨t, ht, root⟩ := mem_rel_names.1 hy
        exact h.names y (mem_rel_names.2 ⟨t, List.mem_append_right _ ht, root⟩)
    | _ =>
      intro q mem
      obtain rfl := List.mem_singleton.1 mem
      exact h
  | _ =>
    intro q mem
    obtain rfl := List.mem_singleton.1 mem
    exact h

variable {ns : List String} {m : List (String × Term)}

theorem operand_over {t : Term} (h : OperationFacts.Operand ns t) (names : ∀ x ∈ ns, Over P ((Term.name x).substMany m)) :
    Over P (t.substMany m) := by
  induction h with
  | literal w s z => exact over_literal w s z
  | named mem => exact names _ mem
  | add _ _ left right => exact over_two left right rfl rfl
  | sub _ _ left right => exact over_two left right rfl rfl
  | mul _ _ left right => exact over_two left right rfl rfl
  | row _ _ _ left right => exact over_row _ [] (pair_over left right)

theorem relation_over {r : Rel} (h : OperationFacts.Relation ns r) (names : ∀ x ∈ ns, Over P ((Term.name x).substMany m)) :
    OverRel P (r.substMany m) := by
  induction h with
  | compare op left right => exact over_compare op (operand_over left names) (operand_over right names)
  | @both p q _ _ left right =>
    refine ⟨?_, fun y hy => ?_⟩
    · show ((p.substMany m).stable && (q.substMany m).stable) = true
      rw [left.stable, right.stable] <;> rfl
    · obtain ⟨t, ht, root⟩ := mem_rel_names.1 hy
      have ht' : t ∈ (p.substMany m).reads ++ (q.substMany m).reads := ht
      exact (List.mem_append.1 ht').elim (fun mem => left.names y (mem_rel_names.2 ⟨t, mem, root⟩))
        fun mem => right.names y (mem_rel_names.2 ⟨t, mem, root⟩)
  | defined q left right => exact over_defined q (operand_over left names) (operand_over right names)

/-! ## Clauses over permitted names -/

/-- What a state asks of the clause of a fact. -/
structure Formed (P : String → Prop) (s : Stated) : Prop where
  names : ∀ y ∈ s.names, P y
  closed : s.scoped = true
  stable : s.stable = true

theorem formed_rel {r : Rel} (h : OverRel P r) : Formed P (.rel r) := ⟨h.names, rfl, h.stable⟩

/-- The one binder of the table ranges between two literals. -/
private theorem formed_range {bs : List Binder} {gs ps : List Rel}
    (binders : bs = [] ∨ bs = [⟨idx, tK 0, tK (2 ^ 64)⟩])
    (guards : ∀ g ∈ gs, OverRel (fun y => P y ∨ y ∈ bs.map (·.var)) g)
    (concl : ∀ p ∈ ps, OverRel (fun y => P y ∨ y ∈ bs.map (·.var)) p) :
    Formed P (.range { name := "", binders := bs, guards := gs, concl := ps }) := by
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · have hy' : y ∈ (((bs.flatMap fun b => b.lo.names ++ b.hi.names) ++ gs.flatMap Rel.names ++
        ps.flatMap Rel.names).eraseDups.filter fun z => !(bs.map (·.var)).contains z) := hy
    rw [List.mem_filter, List.mem_eraseDups, List.mem_append, List.mem_append] at hy'
    obtain ⟨inside, free⟩ := hy'
    have free : y ∉ bs.map (·.var) := by simpa using free
    rcases inside with (bound | guard) | part
    · obtain ⟨b, hb, read⟩ := List.mem_flatMap.1 bound
      rcases binders with rfl | rfl
      · cases hb
      · obtain rfl := List.mem_singleton.1 hb
        exact ((List.mem_append.1 read).elim lit_names lit_names).elim
    · obtain ⟨g, hg, read⟩ := List.mem_flatMap.1 guard
      exact ((guards g hg).names y read).resolve_right free
    · obtain ⟨p, hp, read⟩ := List.mem_flatMap.1 part
      exact ((concl p hp).names y read).resolve_right free
  · rcases binders with rfl | rfl
    · rfl
    · show (((tK 0).names ++ (tK (2 ^ 64)).names).all
        (fun y => ![idx].contains y || ([] : List String).contains y) && true) = true
      rw [Bool.and_true, List.all_eq_true]
      exact fun y hy => ((List.mem_append.1 hy).elim lit_names lit_names).elim
  · have left : gs.all Rel.stable = true := List.all_eq_true.2 fun g hg => (guards g hg).stable
    have right : ps.all Rel.stable = true := List.all_eq_true.2 fun p hp => (concl p hp).stable
    show (bs.all (fun b => b.lo.stable && b.hi.stable) && gs.all Rel.stable && ps.all Rel.stable) = true
    rw [left, right]
    rcases binders with rfl | rfl <;> rfl

theorem formed_guarded {gs ps : List Rel} (guards : ∀ g ∈ gs, OverRel P g) (concl : ∀ p ∈ ps, OverRel P p) :
    Formed P (.range { name := "", binders := [], guards := gs, concl := ps }) :=
  formed_range (.inl rfl) (fun g hg => ⟨(guards g hg).stable, fun y hy => .inl ((guards g hg).names y hy)⟩)
    fun p hp => ⟨(concl p hp).stable, fun y hy => .inl ((concl p hp).names y hy)⟩

theorem formed_family {a b q : Term} (ha : Over P a) (hb : Over P b) (hq : Over P q) :
    Formed P (.range (clause a b q)) := by
  have lift : ∀ {t}, Over P t → Over (fun y => P y ∨ y ∈ [idx]) t := fun h => h.mono fun _ => .inl
  have bound : Over (fun y => P y ∨ y ∈ [idx]) (.name idx) := over_name (.inr List.mem_cons_self)
  refine formed_range (.inr rfl) (fun g hg => ?_) fun p hp => ?_
  · obtain rfl := List.mem_singleton.1 hg
    have next : Over (fun y => P y ∨ y ∈ [idx]) (.add (.name idx) (tK 1)) :=
      over_two bound (over_literal _ _ _) rfl rfl
    have product : Over (fun y => P y ∨ y ∈ [idx]) (.mul (.add (.name idx) (tK 1)) b) :=
      over_two next (lift hb) rfl rfl
    have rest : Over (fun y => P y ∨ y ∈ [idx]) (.sub a (.mul (.add (.name idx) (tK 1)) b)) :=
      over_two (lift ha) product rfl rfl
    exact over_compare .le rest (over_literal _ _ _)
  · obtain rfl := List.mem_singleton.1 hp
    exact over_compare .le (lift hq) bound

variable {occ : Occurrence} {v : String} {args : List Term} {ok : Bool} {s : Stated}
    {route : Option (String × String)}

private theorem domain_over {row : ScalarRow} {o : Occurrence} (operands : ∀ t ∈ args, Over P t) {p : Rel}
    (h : domainAtom row o args = some p) : OverRel P p := by
  unfold domainAtom at h
  obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.1 h
  split
  · exact over_defined _ (operands _ List.mem_cons_self)
      (operands _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact over_bare (over_row _ _ operands)

private theorem result_over (operands : ∀ t ∈ args, Over P t) {p : Rel} (h : OverRel P p) :
    OverRel P (resultDomain occ args p) := by
  unfold resultDomain
  split
  · cases eq : domainAtom rowIneg { occ with op := .ineg } args with
    | none => exact h
    | some q => exact domain_over operands eq
  · cases eq : domainAtom rowIabs { occ with op := .iabs } args with
    | none => exact h
    | some q => exact domain_over operands eq
  · exact h

/-- The clauses of one relation, with the named domain in its place or not. -/
private theorem formed_plain (operands : ∀ t ∈ args, Over P t) {gs : List Rel} {q : Rel} {named : Bool}
    {way : Option (String × String)} (guards : ∀ g ∈ gs, OverRel P g) (concl : OverRel P q)
    (mem : (s, route) ∈
      if gs.isEmpty then
        (resultParts (if named = true then resultDomain occ args q else q)).map fun q => (Stated.rel q, way)
      else [(.range ⟨"", [], gs, resultParts (if named = true then resultDomain occ args q else q)⟩, way)]) :
    route = way ∧ Formed P s := by
  have chosen : OverRel P (if named = true then resultDomain occ args q else q) := by
    split
    · exact result_over operands concl
    · exact concl
  split at mem
  · obtain ⟨p, part, eq⟩ := List.mem_map.1 mem
    cases eq
    exact ⟨rfl, formed_rel (over_parts chosen p part)⟩
  · cases List.mem_singleton.1 mem
    exact ⟨rfl, formed_guarded guards (over_parts chosen)⟩

theorem plain_formed {f : ResultFact} (h : OperationFacts.Plain ns f) (operands : ∀ t ∈ args, Over P t)
    (names : ∀ x ∈ ns, Over P ((Term.name x).substMany (binding v args ok))) (guards : List Rel)
    (formed : ∀ g ∈ guards, OperationFacts.Relation ns g) (mem : (s, route) ∈ resultClauses occ v args guards ok f) :
    route = routed v ok ∧ Formed P s := by
  induction h generalizing guards with
  | plain shape =>
    refine formed_plain operands (fun g hg => ?_) (relation_over shape names) mem
    obtain ⟨d, old, rfl⟩ := List.mem_map.1 hg
    exact relation_over (formed d old) names
  | whenC c _ ih =>
    cases c with
    | false => exact absurd mem List.not_mem_nil
    | true => exact ih guards formed mem
  | whenG shape _ ih =>
    exact ih _ (fun d old => (List.mem_append.1 old).elim (formed d) (shape.parts d)) mem

theorem body_formed {f : ResultFact} (h : OperationFacts.Body ns f) (operands : ∀ t ∈ args, Over P t)
    (names : ∀ x ∈ ns, Over P ((Term.name x).substMany (binding v args ok)))
    (mem : (s, route) ∈ resultClauses occ v args [] ok f) : route = routed v ok ∧ Formed P s := by
  cases h with
  | simple shape => exact plain_formed shape operands names [] (fun _ h => absurd h List.not_mem_nil) mem
  | @family x y q left right result =>
    change (s, route) ∈ [(Stated.range (clause (x.substMany (binding v args ok))
      (y.substMany (binding v args ok)) (q.substMany (binding v args ok))), routed v ok)] at mem
    cases List.mem_singleton.1 mem
    exact ⟨rfl, formed_family (operand_over left names) (operand_over right names) (operand_over result names)⟩

/-- What holds of the operands and of the terms of the result holds of each term a site writes
for the names of the table. -/
theorem binding_terms {Q : Term → Prop} (ok : Bool)
    (value : Q (if ok then Term.payload (.name v) "Ok" "value" else .name v)) (operands : ∀ t ∈ args, Q t) :
    ∀ x ∈ OperationFacts.names args.length, Q ((Term.name x).substMany (binding v args ok)) := by
  have at_r : Q ((Term.name "r").substMany (binding v args ok)) := by
    have eq : (Term.name "r").substMany (binding v args ok) =
        if ok then Term.payload (.name v) "Ok" "value" else .name v := by
      simp [Term.substMany, binding]
    rw [eq]
    exact value
  intro x mem
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · obtain rfl := List.mem_singleton.1 mem
    exact at_r
  · have eq : (Term.name "a").substMany (binding v [a] ok) = a := by
      simp [Term.substMany, List.lookup, binding, opdName]
    have mem : x ∈ ["r", "a"] := mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact at_r
    · rw [eq]
      exact operands a List.mem_cons_self
  · have left : (Term.name "a").substMany (binding v (a :: b :: rest) ok) = a := by
      simp [Term.substMany, List.lookup, binding, opdName]
    have right : (Term.name "b").substMany (binding v (a :: b :: rest) ok) = b := by
      simp [Term.substMany, List.lookup, binding, opdName]
    have mem : x ∈ ["r", "a", "b"] := by simpa [OperationFacts.names] using mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact at_r
    · rw [left]
      exact operands a List.mem_cons_self
    · rw [right]
      exact operands b (List.mem_cons_of_mem _ List.mem_cons_self)

/-- What a site writes for the names of the table reads its operands and result. -/
theorem binding_over (value : P v) (operands : ∀ t ∈ args, Over P t) (ok : Bool) :
    ∀ x ∈ OperationFacts.names args.length, Over P ((Term.name x).substMany (binding v args ok)) := by
  refine binding_terms (Q := Over P) ok ?_ operands
  cases ok
  · exact over_name value
  · exact over_payload value

/-- Every clause of a row at its occurrence is formed over the operands and
the result, and its route is none or the variant of that result. -/
theorem clause_formed {op : Op} {f : ResultFact} (shape : OperationFacts.Shape (OperationFacts.names args.length) f ∨ UnaryDomain op f)
    (unary : UnaryDomain op f → args ≠ []) (value : P v) (operands : ∀ t ∈ args, Over P t)
    (mem : (s, route) ∈ resultClauses occ v args [] false f) :
    (route = none ∨ route = some (v, "Ok")) ∧ Formed P s := by
  rcases shape with shape | domain
  · cases shape with
    | body body =>
      obtain ⟨way, formed⟩ := body_formed body operands (binding_over value operands false) mem
      exact ⟨.inl way, formed⟩
    | payload body =>
      obtain ⟨way, formed⟩ := body_formed (ok := true) body operands (binding_over value operands true) mem
      exact ⟨.inr way, formed⟩
  · have some_ := unary domain
    obtain ⟨known, rfl⟩ := domain
    obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil some_
    have first : Over P ((tOpd 0).substMany (binding v (a :: rest) true)) := by
      have eq : (Term.name "a").substMany (binding v (a :: rest) true) = a := by
        simp [Term.substMany, List.lookup, binding, opdName]
      show Over P ((Term.name "a").substMany (binding v (a :: rest) true))
      rw [eq]
      exact operands a List.mem_cons_self
    have atom (q : String) : OverRel P
        ((Rel.bare (.row q [] (.cons (tOpd 0) .nil))).substMany (binding v (a :: rest) true)) :=
      over_bare (over_row q [] (xs := [(tOpd 0).substMany (binding v (a :: rest) true)]) fun x mem => by
        obtain rfl := List.mem_singleton.1 mem
        exact first)
    have done : route = routed v true ∧ Formed P s := by
      rcases known with rfl | rfl
      · exact formed_plain operands (gs := []) (fun _ h => absurd h List.not_mem_nil) (atom "ineg.defined") mem
      · exact formed_plain operands (gs := []) (fun _ h => absurd h List.not_mem_nil) (atom "iabs.defined") mem
    exact ⟨.inr done.1, done.2⟩

/-! ## The applications a fact names -/

private theorem application_form (r : String) (xs : List Term) :
    resultApplication r xs = .row (rowKeyParts r).1 (rowKeyParts r).2 (xs.foldr Terms.cons .nil) := rfl

private theorem operands_over {σ : StateSetting} {st : State σ}
    (facts : ∀ f ∈ st.facts, f.stated.stable = true ∧ ∀ y ∈ f.stated.names, P y) {x : Term} (hx : Over P x)
    (ops : List String) {c : Cond} {t : Term} (mem : (c, t) ∈ Kernel.rowOperands st x ops) : Over P t := by
  unfold Kernel.rowOperands at mem
  rcases List.mem_cons.1 mem with eq | mem
  · cases eq
    exact hx
  obtain ⟨f, hf, eq⟩ := List.mem_filterMap.1 mem
  split at eq
  · rename_i a op ts xs _ stated
    split at eq
    · cases eq
      obtain ⟨stable, names⟩ := facts f hf
      rw [stated] at stable names
      have both : (a.stable && (Term.row op ts xs).stable) = true := stable
      rw [Bool.and_eq_true] at both
      exact ⟨both.2, fun y hy => names y (Bounds.names_cmp.2 (.inr hy))⟩
    · cases eq
  · cases eq

theorem application_over {σ : StateSetting} {st : State σ}
    (facts : ∀ f ∈ st.facts, f.stated.stable = true ∧ ∀ y ∈ f.stated.names, P y) (r : String)
    {xs : List Term} (operands : ∀ x ∈ xs, Over P x) {c : Cond} {t : Term}
    (mem : (c, t) ∈ resultApplications st r xs) : Over P t := by
  unfold resultApplications at mem
  split at mem
  · cases List.mem_singleton.1 mem
    rw [application_form]
    exact over_row _ _ operands
  · rename_i x y _
    obtain ⟨⟨d, u⟩, hu, eq⟩ := List.mem_map.1 mem
    cases eq
    rw [application_form]
    exact over_row _ _ (pair_over (operands x List.mem_cons_self)
      (operands_over facts (operands y (List.mem_cons_of_mem _ List.mem_cons_self)) _ hu))
  · rename_i x y _
    obtain ⟨⟨d, u⟩, hu, inner⟩ := List.mem_flatMap.1 mem
    obtain ⟨⟨e, w⟩, hw, eq⟩ := List.mem_filterMap.1 inner
    dsimp only at eq
    split at eq
    · cases eq
    · cases eq
      rw [application_form]
      exact over_row _ _ (pair_over (operands_over facts (operands x List.mem_cons_self) _ hu)
        (operands_over facts (operands y (List.mem_cons_of_mem _ List.mem_cons_self)) _ hw))
  · cases mem

/-! ## The state after a step -/

variable {src : Source}

/-- The names a fact of a state may read. -/
def Readable {σ : StateSetting} (st : State σ) (y : String) : Prop :=
  (st.isVal y || ((σ.constant y).isSome && !st.has y)) = true

private theorem fact_formed {σ : StateSetting} {st : State σ} {v : String} (value : st.isVal v = true)
    {id : String} {c : Cond} {s : Stated} {route : Option (String × String)} (formed : Formed (Readable st) s)
    (way : route = none ∨ route = some (v, "Ok")) : FactOk st ⟨id, c, s, .row, route⟩ := by
  refine ⟨List.all_eq_true.2 formed.names, formed.closed, ?_, formed.stable, ?_⟩
  · rcases way with rfl | rfl
    · rfl
    · show (st.isVal v && st.readsValues (routeTest v "Ok")) = true
      rw [value, Bool.true_and]
      unfold State.readsValues
      rw [List.all_eq_true]
      intro y hy
      rw [routeTest_names hy, value]
      rfl
  · rcases way with rfl | rfl <;> rfl

/-- The clauses an operation records read its operands and its result alone. -/
theorem clauses_over {st : SiteState src} {r : String} {args : List String} {occ : Occurrence} {row : ScalarRow}
    {rt : Ty} {v : String} {s : Stated} {route : Option (String × String)}
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt))
    (result : P v) (operands : ∀ t ∈ args.map st.termOf, Over P t)
    (mem : (s, route) ∈ rowClauses st args occ row v) :
    (route = none ∨ route = some (v, "Ok")) ∧ Formed P s := by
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
  have unary : UnaryDomain (allIntervals st args occ).op fact → args.map st.termOf ≠ [] := by
    rintro ⟨known, _⟩ empty
    have none_ : occ.tys = [] := by
      have zero := count
      change occ.ctx.tys.length = _ at zero
      rw [context, empty] at zero
      exact List.length_eq_zero_iff.1 zero
    have known : occ.op = .inegChecked ∨ occ.op = .iabsChecked := known
    rw [none_] at selected
    rcases known with eq | eq <;> rw [eq] at selected <;> cases selected
  exact clause_formed shape unary result operands clause_

/-- The facts a site records at an operation keep its state well formed. -/
theorem records_formed (laws : StateLaws (siteStateSetting src)) {st : SiteState src}
    {act : Act (siteStateSetting src)} (wf : st.WellFormed = true) (formed : (taken st act).formedIn st = true) :
    ∀ f, Records st act f → FactOk (st.perform (taken st act)) f := by
  intro f record
  cases record with
  | @row name r args ty occ row rt _ read selected quiet open_ _ made =>
    have ordinary : taken st (.row name r args ty) = .row name r args ty := by
      simp only [taken, read, selected, quiet, open_, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [ordinary] at formed ⊢
    have parts : (st.fresh name && args.all st.readsVal && st.operandTypes r (args.map st.canon)) = true := formed
    simp only [Bool.and_eq_true] at parts
    obtain ⟨⟨fresh, reads⟩, types⟩ := parts
    have w := wellFormed_iff.1 wf
    have quietly : QuietWF st (st.perform (.row name r args ty)) :=
      applyRow_wf laws w (fresh_name fresh) (List.all_eq_true.1 reads) types
    have value : (st.perform (.row name r args ty)).isVal ((st.perform (.row name r args ty)).canon name) = true := by
      obtain ⟨n, ys, found⟩ := DescribeProof.applyRow_found laws wf fresh r args ty
      have called : n.name = (st.perform (.row name r args ty)).canon name := found.called
      rw [← called]
      exact isVal_of_node quietly.2.nodup found.mem found.kind
    generalize st.perform (.row name r args ty) = next at quietly value made ⊢
    have result : Readable next (next.canon name) := by
      unfold Readable
      rw [value]
      rfl
    have operands : ∀ t ∈ args.map st.termOf, Over (Readable next) t := by
      intro t mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
      have ready := (termOf_ok (List.all_eq_true.1 reads x hx)).mono quietly.1.adds.kept
      refine ⟨ready.stable, fun y hy => ?_⟩
      unfold Readable
      rw [ready.names y hy]
      rfl
    cases made with
    | result mem =>
      obtain ⟨way, good⟩ := clauses_over read selected result operands mem
      exact fact_formed value good way
    | application mem =>
      refine fact_formed value (formed_rel (over_compare .eq (over_name result) ?_)) (.inl rfl)
      refine application_over (fun f hf => ?_) r operands mem
      have old := (w.facts f hf).mono quietly.1.adds.kept quietly.2.noConst
      exact ⟨old.stable, List.all_eq_true.1 old.reads⟩

#print axioms records_formed

end Kernel.SiteSteps
