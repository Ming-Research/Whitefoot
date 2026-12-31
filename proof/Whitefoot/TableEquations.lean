module

public import Whitefoot.OperationFacts
public import Whitefoot.OpProof.Groups

/-! # The equations a row states with an application [OP-17]

A fact of the table that makes a value one with an application names a type
on both sides. One row alone states such a fact: `ishr` at an unsigned type,
where the result is the quotient by a power of two. Every other fact is an
order, or an equation with an affine expression or an operand. -/

@[expose] public section


namespace Kernel.TableEquations

open OperationFacts QuotientProof

/-! ## Facts without such an equation -/

/-- No equation has an application at its right. -/
def calmRel : Rel → Bool
  | .cmp .eq _ b => !b.isRow
  | .truth2 _ p q => calmRel p && calmRel q
  | _ => true

/-- There is no equation at all. -/
def orderRel : Rel → Bool
  | .cmp .eq _ _ => false
  | .truth2 _ p q => orderRel p && orderRel q
  | _ => true

/-- What a fact states of its result without a route. The parameter of the
family and the edge that selects `Ok` give other clauses. -/
def every (r : Rel → Bool) : ResultFact → Bool
  | .plain p => r p
  | .whenC _ f => every r f
  | .whenG _ f => every r f
  | .family _ => true
  | .onOk _ => true

abbrev Calm (f : ResultFact) : Prop := every calmRel f = true
abbrev Orders (f : ResultFact) : Prop := every orderRel f = true

theorem order_calm {p : Rel} (h : orderRel p = true) : calmRel p = true := by
  induction p with
  | cmp op a b => cases op <;> first | rfl | cases h
  | truth2 k p q left right =>
    have both : (orderRel p && orderRel q) = true := h
    rw [Bool.and_eq_true] at both
    show (calmRel p && calmRel q) = true
    rw [left both.1, right both.2]
    rfl
  | _ => rfl

theorem Orders.calm {f : ResultFact} (h : Orders f) : Calm f := by
  induction f with
  | plain p => exact order_calm (p := p) h
  | whenC c f ih => exact ih h
  | whenG g f ih => exact ih h
  | family f _ => rfl
  | onOk f _ => rfl

theorem order_subst (m : List (String × Term)) (p : Rel) : orderRel (p.substMany m) = orderRel p := by
  induction p with
  | cmp op a b => cases op <;> rfl
  | truth2 k p q left right =>
    show (orderRel (p.substMany m) && orderRel (q.substMany m)) = (orderRel p && orderRel q)
    rw [left, right]
  | _ => rfl

theorem Orders.subst {f : ResultFact} (h : Orders f) (m : List (String × Term)) : Orders (f.substMany m) := by
  induction f with
  | plain p => exact (order_subst m p).trans h
  | whenC c f ih => exact ih h
  | whenG g f ih => exact ih h
  | family f _ => rfl
  | onOk f _ => rfl

theorem calm_parts {p : Rel} (h : calmRel p = true) : ∀ q ∈ resultParts p, calmRel q = true := by
  induction p with
  | truth2 k a b left right =>
    cases k with
    | band =>
      have both : (calmRel a && calmRel b) = true := h
      rw [Bool.and_eq_true] at both
      intro q mem
      rcases List.mem_append.1 mem with mem | mem
      · exact left both.1 q mem
      · exact right both.2 q mem
    | _ =>
      intro q mem
      obtain rfl := List.mem_singleton.1 mem
      exact h
  | _ =>
    intro q mem
    obtain rfl := List.mem_singleton.1 mem
    exact h

/-! ## The facts of each row -/

section Cells

variable {r : Rel → Bool}

theorem interval (le : ∀ a b, r (rLe a b) = true) (t : IntTy) (lo hi : Int) :
    Shaped (every r · = true) (itvFacts t lo hi) := by
  unfold itvFacts
  split
  · exact .cons (le _ _) (.cons (le _ _) .nil)
  · exact .nil

theorem hull (le : ∀ a b, r (rLe a b) = true) (t : IntTy) (h : Option Itv) :
    Shaped (every r · = true) (hullFacts t h) := by
  cases h with
  | none => exact .nil
  | some i => exact interval le _ _ _

theorem clamped (le : ∀ a b, r (rLe a b) = true) (t : IntTy) (h : Option Itv) :
    Shaped (every r · = true) (clampFacts t h) := by
  cases h with
  | none => exact .nil
  | some i => exact interval le _ _ _

theorem conditional (c : Bool) {fs : List ResultFact} (h : Shaped (every r · = true) fs) :
    Shaped (every r · = true) (fs.map (ResultFact.whenC c)) := h.map fun _ g => g

theorem hulls (le : ∀ a b, r (rLe a b) = true) (t : IntTy) (c : Bool) (h : Option Itv) :
    Shaped (every r · = true) (hullWhen t c h) := conditional c (hull le t h)

theorem value (le : ∀ a b, r (rLe a b) = true) (v : Owned) : Shaped (every r · = true) (valueFacts v) := by
  unfold valueFacts
  split
  · split
    · split
      · exact interval le _ _ _
      · exact .nil
    · exact .nil
  · exact .nil

theorem routed (fs : List ResultFact) : Shaped (every r · = true) (fs.map ResultFact.onOk) := by
  intro f mem
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp mem
  rfl

theorem single (le : ∀ a b, r (rLe a b) = true) (row : ScalarRow) (op : Op) (c : FactCtx) :
    Shaped (every r · = true) (row.singleFacts op c) := by
  unfold ScalarRow.singleFacts
  split
  · rename_i vs _
    cases row.eval op c.targs vs with
    | none => exact .nil
    | some v =>
      change Shaped _ (resultFacts v)
      unfold resultFacts
      split
      · exact routed _
      · exact value le _
  · exact .nil

end Cells

/-- Take a list of facts apart by its writing in the table. -/
local macro "table_cell" : tactic => `(tactic| repeat' first
  | exact interval (fun _ _ => rfl) _ _ _
  | exact hull (fun _ _ => rfl) _ _
  | exact hulls (fun _ _ => rfl) _ _ _
  | exact clamped (fun _ _ => rfl) _ _
  | exact Shaped.nil
  | refine conditional _ ?_
  | refine Shaped.at_int fun _ => ?_
  | refine Shaped.append ?_ ?_
  | refine Shaped.cons rfl ?_
  | split)

theorem mul_cell (c : FactCtx) : Shaped Calm (mulFacts c) := by
  unfold mulFacts
  table_cell

theorem shl_cell (c : FactCtx) : Shaped Orders (shlFacts c) := by
  unfold shlFacts
  table_cell

theorem div_cell (c : FactCtx) : Shaped Orders (divFacts c) := by
  unfold divFacts
  table_cell

theorem rem_cell (c : FactCtx) : Shaped Calm (remFacts c) := by
  unfold remFacts
  refine .append (.cons rfl (.cons rfl (.cons rfl .nil))) (.at_int fun t => .append (interval (fun _ _ => rfl) _ _ _) ?_)
  split
  · exact .cons rfl ((div_cell c).map fun _ h => (h.subst _).calm)
  · exact .nil

/-- A right shift of an unsigned type states its quotient by a power of two. -/
def Quotient (row : ScalarRow) (c : FactCtx) (f : ResultFact) : Prop :=
  row = rowIshr ∧ ∃ t, c.intTy? = some t ∧ f = .plain (rEq tR (FactsExact.shrQ t))

theorem shr_cell (c : FactCtx) : ∀ f ∈ shrFacts c, Calm f ∨ Quotient rowIshr c f := by
  intro f mem
  unfold shrFacts at mem
  rcases List.mem_cons.1 mem with rfl | mem
  · exact .inl rfl
  unfold atIntTy at mem
  split at mem
  · rename_i t type
    rcases List.mem_append.1 mem with mem | mem
    · exact .inl (hull (r := calmRel) (fun _ _ => rfl) _ _ f mem)
    · split at mem
      · cases mem
      · rcases List.mem_cons.1 mem with rfl | mem
        · exact .inr ⟨rfl, t, type, rfl⟩
        · rcases List.mem_append.1 mem with mem | mem
          · obtain ⟨g, old, rfl⟩ := List.mem_map.1 mem
            exact .inl ((div_cell _ g old).subst _).calm
          · obtain ⟨g, old, rfl⟩ := List.mem_map.1 mem
            exact .inl ((shl_cell _ g old).subst _).calm
  · cases mem

/-- What one row's facts cell gives. -/
def Cell (row : ScalarRow) : Prop := ∀ op c, ∀ f ∈ row.facts op c, Calm f ∨ Quotient row c f

private theorem of_calm {row : ScalarRow} (h : ∀ op c, Shaped Calm (row.facts op c)) : Cell row :=
  fun op c f mem => .inl (h op c f mem)

private theorem of_checked {row : ScalarRow} (h : ∀ op c, row.facts op c = checkedFacts op c) : Cell row := by
  refine of_calm fun op c => ?_
  rw [h]
  exact .cons rfl (routed _)

private theorem exact_cells : ∀ row ∈ exactRows, Cell row := by
  intro row mem
  simp only [exactRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_calm fun _ _ => .cons rfl .nil
  · exact of_calm fun _ _ => .cons rfl .nil
  · exact of_calm fun _ c => mul_cell c
  · exact of_calm fun _ c => (div_cell c).mono fun _ => Orders.calm
  · exact of_calm fun _ c => rem_cell c
  · exact of_calm fun _ _ => .cons rfl .nil
  · exact of_calm fun _ _ => .append (.at_int fun _ => hull (fun _ _ => rfl) _ _) (.cons rfl .nil)
  · exact of_calm fun _ c => (shl_cell c).mono fun _ => Orders.calm
  · exact fun _ c => shr_cell c
  · exact of_calm fun _ _ => .nil
  · exact of_calm fun _ _ => .nil
  · exact of_calm fun _ _ => .nil
  · exact of_checked fun _ _ => rfl
  · exact of_checked fun _ _ => rfl
  · exact of_checked fun _ _ => rfl

private theorem addWrap_cell (c : FactCtx) : Shaped Calm (addWrapFacts c) := by
  unfold addWrapFacts
  table_cell

private theorem subWrap_cell (c : FactCtx) : Shaped Calm (subWrapFacts c) := by
  unfold subWrapFacts
  table_cell

private theorem other_cells : ∀ row ∈ intOtherRows, Cell row := by
  intro row mem
  simp only [intOtherRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_calm fun _ c => addWrap_cell c
  · exact of_calm fun _ c => subWrap_cell c
  · refine of_calm fun _ c => ?_
    dsimp only [rowMulWrap, int2Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowInegWrap, signed1Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowIabsWrap, signed1Total]
    table_cell
  · exact of_calm fun _ c => (shl_cell c).mono fun _ => Orders.calm
  · refine of_calm fun _ c => ?_
    dsimp only [rowIshrWrap, shiftTotal]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowAddSat, int2Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowSubSat, int2Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowMulSat, int2Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowImin, int2Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowImax, int2Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowImulhi, int2Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowIand, int2Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowIor, int2Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowIxor, int2Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowInot, int1Total]
    table_cell
  · exact of_calm fun _ _ => .nil
  · refine of_calm fun _ c => ?_
    dsimp only [rowIpopcount, int1Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowIclz, int1Total]
    table_cell
  · refine of_calm fun _ c => ?_
    dsimp only [rowIctz, int1Total]
    table_cell
  · exact of_calm fun _ _ => .nil
  · exact of_calm fun _ _ => .nil

private theorem same_cell : Shaped Calm factEqOperand := .cons rfl .nil

private theorem rest_cells : ∀ row ∈ restRows, Cell row := by
  intro row mem
  simp only [restRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact of_calm fun _ _ => .nil
    | exact of_calm fun _ _ => same_cell
    | (refine of_calm fun _ c => ?_
       change Shaped Calm (reinterpretFacts c)
       unfold reinterpretFacts
       table_cell
       done)
    | (refine of_calm fun _ c => ?_
       dsimp only [rowCvtSame, cvtRow]
       split
       · exact same_cell
       · exact .nil)
    | (refine of_calm fun _ c => ?_
       dsimp only [rowCvtChecked]
       split
       · exact .cons rfl .nil
       · exact .nil)

/-- Every fact a row states at a step, but the quotient of a right shift,
has no equation with an application. -/
theorem step_calm {row : ScalarRow} (mem : row ∈ scalarRows) (op : Op) (c : FactCtx) :
    ∀ f ∈ row.stepFacts op c, Calm f ∨ Quotient row c f := by
  intro f hit
  rcases List.mem_append.mp hit with cell | value
  · have at_row : Cell row := by
      rcases scalarRows_grouped row mem with h | h | h
      · exact exact_cells row h
      · exact other_cells row h
      · exact rest_cells row h
    exact at_row op c f cell
  · exact .inl (single (r := calmRel) (fun _ _ => rfl) row op c f value)

#print axioms step_calm

/-! ## The clauses a site writes of them -/

private theorem plain_term {m : List (String × Term)} (terms : ∀ x t, List.lookup x m = some t → t.isRow = false)
    {t : Term} (h : t.isRow = false) : (t.substMany m).isRow = false := by
  cases t with
  | name x =>
    simp only [Term.substMany]
    split
    · rename_i u found
      exact terms x u found
    · rfl
  | row => cases h
  | _ => rfl

theorem calm_subst {m : List (String × Term)} (terms : ∀ x t, List.lookup x m = some t → t.isRow = false)
    {p : Rel} (h : calmRel p = true) : calmRel (p.substMany m) = true := by
  induction p with
  | cmp op a b =>
    cases op with
    | eq =>
      have right : (!b.isRow) = true := h
      show (!(b.substMany m).isRow) = true
      rw [plain_term terms (by simpa using right)]
      rfl
    | _ => rfl
  | truth2 k p q left right =>
    have both : (calmRel p && calmRel q) = true := h
    rw [Bool.and_eq_true] at both
    show (calmRel (p.substMany m) && calmRel (q.substMany m)) = true
    rw [left both.1, right both.2]
    rfl
  | _ => rfl

private theorem listed {x : String} {t : Term} : ∀ {m : List (String × Term)}, List.lookup x m = some t → (x, t) ∈ m
  | [], h => by cases h
  | (y, u) :: m, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i same
      cases h
      rw [eq_of_beq same]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (listed h)

private theorem binding_terms {v : String} {args : List Term} (plain : ∀ t ∈ args, t.isRow = false) :
    ∀ x t, List.lookup x (binding v args false) = some t → t.isRow = false := by
  intro x t found
  rcases List.mem_cons.1 (listed found) with eq | mem
  · cases eq
    rfl
  · obtain ⟨⟨u, i⟩, hu, eq⟩ := List.mem_map.1 mem
    cases eq
    exact plain t (StateProof.mem_of_mem_zipIdx hu)

variable {occ : Occurrence} {v : String} {args : List Term}

/-- A clause of a fact on the edge that selects `Ok` has that route. -/
theorem clause_routed (f : ResultFact) (guards : List Rel) {s : Stated} {route : Option (String × String)}
    (mem : (s, route) ∈ resultClauses occ v args guards true f) : route = some (v, "Ok") := by
  have key : ∀ (gs : List Rel) (p : Rel), (s, route) ∈
      (if gs.isEmpty then (resultParts p).map fun q => (Stated.rel q, some (v, "Ok"))
        else [(.range ⟨"", [], gs, resultParts p⟩, some (v, "Ok"))]) → route = some (v, "Ok") := by
    intro gs p mem
    split at mem
    · obtain ⟨_, _, eq⟩ := List.mem_map.1 mem
      cases eq
      rfl
    · cases List.mem_singleton.1 mem
      rfl
  induction f generalizing guards with
  | plain p => exact key _ _ mem
  | whenC c f ih =>
    cases c with
    | false => exact absurd mem List.not_mem_nil
    | true => exact ih guards mem
  | whenG g f ih => exact ih _ mem
  | family f _ =>
    obtain ⟨_, _, eq⟩ := List.mem_map.1 mem
    cases eq
    rfl
  | onOk f ih => exact ih guards mem

/-- A calm fact gives no clause without a route that makes a value one with
an application. -/
theorem calm_clause (plain : ∀ t ∈ args, t.isRow = false) (f : ResultFact) (calm : Calm f) (guards : List Rel)
    {s : Stated} (mem : (s, none) ∈ resultClauses occ v args guards false f) (a : Term) (op : String)
    (ts : List String) (xs : Terms) : s ≠ .rel (.cmp .eq a (.row op ts xs)) := by
  have key : ∀ (gs : List Rel) (p : Rel), calmRel p = true → (s, none) ∈
      (if gs.isEmpty then (resultParts p).map fun q => (Stated.rel q, (none : Option (String × String)))
        else [(.range ⟨"", [], gs, resultParts p⟩, none)]) → s ≠ .rel (.cmp .eq a (.row op ts xs)) := by
    intro gs p calm mem
    split at mem
    · obtain ⟨q, part, eq⟩ := List.mem_map.1 mem
      cases eq
      intro same
      have quiet := calm_parts calm q part
      rw [Stated.rel.inj same] at quiet
      cases quiet
    · cases List.mem_singleton.1 mem
      intro same
      cases same
  induction f generalizing guards with
  | plain p => exact key _ _ (calm_subst (binding_terms plain) calm) mem
  | whenC c f ih =>
    cases c with
    | false => exact absurd mem List.not_mem_nil
    | true => exact ih calm guards mem
  | whenG g f ih => exact ih calm _ mem
  | family f _ =>
    obtain ⟨_, _, eq⟩ := List.mem_map.1 mem
    cases eq
    intro same
    cases same
  | onOk f _ => cases clause_routed f guards mem

/-- The clause of the quotient of a right shift. -/
theorem quotient_clause {t : IntTy} {x y : Term} {s : Stated} {route : Option (String × String)}
    (mem : (s, route) ∈ resultClauses occ v [x, y] [] false (.plain (rEq tR (FactsExact.shrQ t)))) :
    s = .rel (.cmp .eq (.name v) (.row "/" [] (.cons x (.cons (.row "ishl" [] (.cons (tOne t) (.cons y .nil))) .nil)))) := by
  have eq : (rEq tR (FactsExact.shrQ t)).substMany (binding v [x, y] false) =
      .cmp .eq (.name v) (.row "/" [] (.cons x (.cons (.row "ishl" [] (.cons (tOne t) (.cons y .nil))) .nil))) := by
    simp [rEq, tR, FactsExact.shrQ, FactsExact.shrP, tOpd, opdName, tOne, Rel.substMany, Term.substMany,
      Terms.substMany, List.lookup, binding]
  change (s, route) ∈ (resultParts ((rEq tR (FactsExact.shrQ t)).substMany (binding v [x, y] false))).map
    fun q => (Stated.rel q, none) at mem
  rw [eq] at mem
  cases List.mem_singleton.1 mem
  rfl

#print axioms calm_clause

end Kernel.TableEquations
