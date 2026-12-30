import Whitefoot.OpProof.FactsExact
import Whitefoot.StateProof.Growing
import Whitefoot.CertProofs
import Whitefoot.SiteStates

/-! # Products on the selected path through a site [PRF-1, STATE-3] -/

namespace Kernel.SiteProductProof

variable {src : Source} {states : List (SPt × SiteState src)}
  {available : List (SPt × HeldProducts)} {x y v : String}

private theorem all_paths {paths : List HeldProducts} {path : HeldProducts}
    (product : (x, y, v) ∈ (match paths with
      | [] => []
      | first :: rest => first.filter fun (a, b, _) => rest.all fun arm => HeldProducts.hasPair arm a b))
    (chosen : path ∈ paths) :
    ∃ w, (x, y, w) ∈ path ∨ (y, x, w) ∈ path := by
  cases paths with
  | nil => cases chosen
  | cons first rest =>
    obtain ⟨head, other⟩ := List.mem_filter.mp product
    rcases List.mem_cons.mp chosen with rfl | tail
    · exact ⟨v, Or.inl head⟩
    have pair : HeldProducts.hasPair path x y = true := List.all_eq_true.mp other path tail
    obtain ⟨⟨a, b, w⟩, mem, same⟩ := List.any_eq_true.mp pair
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at same
    rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w, Or.inl mem⟩
    · exact ⟨w, Or.inr mem⟩

/-- The first arm's result name may differ from the chosen arm's.
The ordered operands, up to commutation, must occur on the latter. -/
theorem join_input {j : String} {fork p : SPt} {inputs : List (SPt × List (Act (siteStateSetting src)))}
    {acts : List (Act (siteStateSetting src))}
    (product : (x, y, v) ∈ productsInto src states available (.join j fork inputs))
    (chosen : (p, acts) ∈ inputs) :
    ∃ st, states.lookup p = some st ∧ ∃ w,
      (x, y, w) ∈ productsAfter src st acts ((available.lookup p).getD []) ∨
      (y, x, w) ∈ productsAfter src st acts ((available.lookup p).getD []) := by
  let edge := fun (e : SPt × List (Act (siteStateSetting src))) =>
    match states.lookup e.1 with
    | none => ([] : HeldProducts)
    | some st => productsAfter src st e.2 ((available.lookup e.1).getD [])
  have h := all_paths (paths := inputs.map edge) (path := edge (p, acts)) product
    (List.mem_map.mpr ⟨_, chosen, rfl⟩)
  dsimp only [edge] at h
  cases eq : states.lookup p with
  | none => simp [eq] at h
  | some st => exact ⟨st, rfl, by simpa only [eq] using h⟩

/-- The row check uses the state immediately before the multiplication.
An earlier check on another version of either operand cannot replace it. -/
theorem after_origin {st : SiteState src} {acts : List (Act (siteStateSetting src))} {made : HeldProducts}
    (product : (x, y, v) ∈ productsAfter src st acts made) :
    (x, y, v) ∈ made ∨
    ∃ here name r a b ty,
      (here, Act.row name r [a, b] ty) ∈ siteInputsFor st acts (fun act => act matches .row ..) ∧
      (rowKeyParts r).1 = "*" ∧
      (siteRowFaults (siteStateParams src) rowDerives here r [a, b]).isEmpty = true ∧
      (x, y, v) = (here.canon a, here.canon b, (here.perform (.row name r [a, b] ty)).canon name) := by
  unfold productsAfter at product
  generalize siteInputsFor st acts (fun act => act matches .row ..) = inputs at product ⊢
  induction inputs generalizing made with
  | nil => exact Or.inl product
  | cons input rest ih =>
    obtain ⟨here, act⟩ := input
    rw [List.foldl_cons] at product
    rcases ih product with prev | ⟨u, n, r, a, b, ty, mem, facts⟩
    · dsimp only at prev
      split at prev
      · split at prev
        · rename_i ok
          rcases List.mem_cons.mp prev with eq | old
          · simp only [Bool.and_eq_true, beq_iff_eq] at ok
            exact Or.inr ⟨_, _, _, _, _, _, List.mem_cons_self, ok.1.1, ok.2, eq⟩
          · exact Or.inl old
        · exact Or.inl prev
      · exact Or.inl prev
    · exact Or.inr ⟨u, n, r, a, b, ty, List.mem_cons_of_mem _ mem, facts⟩

end Kernel.SiteProductProof

namespace Kernel.SiteProductProof

/-- The valuation is on symbolic nodes. Products may have names that
never appear as lexical bindings. -/
def ValidProducts (values : String → Option Int) (made : HeldProducts) : Prop :=
  ∀ x y r, (x, y, r) ∈ made → ∀ a b, values x = some a → values y = some b →
    values r = some (a * b)

def ReadsNode {src : Source} (st : SiteState src)
    (fr : RelFrame (siteStateSetting src).toRelSetting) (values : String → Option Int) (t : Term) : Prop :=
  ∀ x, valueNamed st t = some x → ∀ a, evalInt _ fr t = some a → values x = some a

variable {src : Source} {st : SiteState src} {made : HeldProducts}
    {fr : RelFrame (siteStateSetting src).toRelSetting} {values : String → Option Int}
    {m : String} {e : Term}

private theorem matched_node {x : String} {t : Term}
    (canonical : valueNamed st (.name x) = some x)
    (same : sameValue st (.name x) t = true) : valueNamed st t = some x := by
  rcases Bool.or_eq_true.mp same with literal | named
  · have eq : t = .name x := by
      cases t <;> simp [Term.beq] at literal
      exact congrArg Term.name literal.symm
    rw [eq]
    exact canonical
  · rw [canonical] at named
    cases h : valueNamed st t with
    | none => simp [h] at named
    | some y =>
      have eq : x = y := by simpa [h] using named
      rw [eq]

/-- Extract the particular returned result, then use the orientation
that succeeded in foldValue. No value is required for a failed lookup. -/
theorem fold_inputs (products : ValidProducts values made)
    (canonical : ∀ x y r, (x, y, r) ∈ made →
      valueNamed st (.name x) = some x ∧ valueNamed st (.name y) = some y)
    (scale : ReadsNode st fr values (.name m))
    (leaves : ∀ t, FoldLeaf (siteStateSetting src).toRelSetting e t → ReadsNode st fr values t)
    (result : ∀ t, FoldLeaf (siteStateSetting src).toRelSetting e t → ∀ r,
      foldValue (stepSetting src made) st m t = some (.name (heldName r)) →
      evalInt _ fr (.name (heldName r)) = values r) :
    FoldInputs (stepSetting src made) st fr m e := by
  intro t leaf term found a b left right
  have lookup := found
  unfold foldValue at lookup
  obtain ⟨entry, member, hit⟩ := List.exists_of_findSome?_eq_some lookup
  change entry ∈ made.map (fun (x, y, r) => (Term.name x, Term.name y, Term.name (heldName r))) at member
  obtain ⟨⟨x, y, r⟩, mem, rfl⟩ := List.mem_map.mp member
  dsimp only [stepSetting] at hit
  split at hit
  · rename_i matched
    cases hit
    rw [result t leaf r found]
    obtain ⟨cx, cy⟩ := canonical x y r mem
    simp only [Bool.or_eq_true, Bool.and_eq_true] at matched
    rcases matched with ⟨mx, my⟩ | ⟨mx, my⟩
    · exact products x y r mem a b (scale x (matched_node cx mx) a left)
        (leaves t leaf y (matched_node cy my) b right)
    · rw [Int.mul_comm a b]
      exact products x y r mem b a (leaves t leaf x (matched_node cx mx) b right)
        (scale y (matched_node cy my) a left)
  · cases hit

#print axioms fold_inputs

end Kernel.SiteProductProof

namespace Kernel.SiteProductProof

variable {src : Source} {values : String → Option Int} {st : SiteState src}
    {states : List (SPt × SiteState src)} {available : List (SPt × HeldProducts)}

/-- Evidence at the row prefix, read under the valuation in which
earlier nodes are kept. The checker tests the domain before the row. -/
def CheckedRows (values : String → Option Int) (st : SiteState src)
    (acts : List (Act (siteStateSetting src))) : Prop :=
  ∀ here name r x y ty,
    (here, Act.row name r [x, y] ty) ∈ siteInputsFor st acts (fun a => a matches .row ..) →
    (rowKeyParts r).1 = "*" →
    (siteRowFaults (siteStateParams src) rowDerives here r [x, y]).isEmpty = true →
    ∀ a b, values (here.canon x) = some a → values (here.canon y) = some b →
      ∃ (t : IntTy) (ts : List Ty) (z : Int), t.mem a = true ∧ t.mem b = true ∧
        rowMul.eval .mul ts [t.val a, t.val b] = some (t.val z) ∧
        values ((here.perform (.row name r [x, y] ty)).canon name) = some z

private theorem multiplication {t : IntTy} {ts : List Ty} {a b z : Int}
    (ha : t.mem a = true) (hb : t.mem b = true)
    (eval : rowMul.eval .mul ts [t.val a, t.val b] = some (t.val z)) :
    z = a * b := by
  unfold ScalarRow.eval at eval
  have decoded : rowMul.decode .mul ts [t.val a, t.val b] = some (t, a, b) := int2?_val ha hb
  rw [decoded] at eval
  split at eval
  · change some (t.val (a * b)) = some (t.val z) at eval
    simpa [IntTy.val] using eval.symm
  · cases eval

theorem after_valid {acts : List (Act (siteStateSetting src))} {made : HeldProducts}
    (old : ValidProducts values made) (checked : CheckedRows values st acts) :
    ValidProducts values (productsAfter src st acts made) := by
  intro x y v mem a b left right
  rcases after_origin mem with prior | ⟨here, name, r, u, w, ty, input, op, safe, eq⟩
  · exact old x y v prior a b left right
  · cases eq
    obtain ⟨_, _, _, ha, hb, eval, result⟩ := checked here name r u w ty input op safe a b left right
    rw [multiplication ha hb eval] at result
    exact result

theorem continuation_valid {p : SPt} {before after : List (Act (siteStateSetting src))}
    {info : CallInfo (siteStateSetting src)} (found : states.lookup p = some st)
    (old : ValidProducts values ((available.lookup p).getD []))
    (args : CheckedRows values st before)
    (results : CheckedRows values (callContinuation _ (siteActs st before) info) after) :
    ValidProducts values (productsInto src states available (.continuation p before info after)) := by
  have both := after_valid (after_valid old args) results
  intro x y v mem
  simp only [productsInto, Into.edges, List.map_cons, List.map_nil, found] at mem
  exact both x y v (List.mem_filter.mp mem).1

#print axioms after_valid
#print axioms continuation_valid

end Kernel.SiteProductProof

namespace Kernel.SiteProductProof

variable {src : Source} {st : SiteState src} {ty : (siteStateSetting src).Ty}
    {x y first taken r s : String} {ts : List String}

private theorem multiply (key : rowKeyParts r = ("*", ts)) (a b : Owned) :
    (siteStateSetting src).apply r [a, b] = (tableOperation "*" ts [a, b]).toOption := by
  change (let (op, args) := rowKeyParts r
          (secondCaseParams.operation op args [a, b]).toOption) = _
  rw [key]
  rfl

private theorem pair_eval (key : rowKeyParts r = ("*", ts)) (operand : String → Option Owned) :
    ([x, y].mapM operand).bind ((siteStateSetting src).apply r) =
      (operand x).bind fun a => (operand y).bind fun b => (tableOperation "*" ts [a, b]).toOption := by
  simp only [List.mapM_cons, List.mapM_nil]
  cases operand x <;> cases operand y <;> first | rfl | exact multiply (src := src) key _ _

/-- Both nodes are interpreted in the joined state, including the
operand filters and the result's type check. No interpretation of a
different arm's local store enters this equality. -/
theorem representative (wf : st.WellFormed = true) (sv : SValuation)
    (lhs : rowKeyParts r = ("*", ts)) (rhs : rowKeyParts s = ("*", ts))
    (rep : ⟨first, .val (.row r [x,y]), ty⟩ ∈ st.nodes)
    (actual : ⟨taken, .val (.row s [y,x]), ty⟩ ∈ st.nodes) :
    contentIndex (evalAll _ sv st) first = contentIndex (evalAll _ sv st) taken := by
  let operand := operandValue (siteStateSetting src) (evalAll _ sv st) st.tyOf
  have eq : ([x,y].mapM operand).bind ((siteStateSetting src).apply r) =
      ([y,x].mapM operand).bind ((siteStateSetting src).apply s) := by
    rw [pair_eval (src := src) lhs, pair_eval (src := src) rhs]
    cases operand x <;> cases operand y <;>
      first | rfl | exact (FactsExact.tableOperation_mul_comm ts _ _).symm
  have same : contentIn (evalAll _ sv st) first = contentIn (evalAll _ sv st) taken := by
    rw [StateProof.Growing.node_content wf sv rep, StateProof.Growing.node_content wf sv actual]
    simp only [evalNode, nodeContent]
    unfold operand at eq
    rw [eq]
  unfold contentIndex contentValue
  rw [same]

#print axioms representative

end Kernel.SiteProductProof
