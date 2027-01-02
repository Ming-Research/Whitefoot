module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.DescribeProof.Expressions.AtomShapes
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.KnownReferents.Typed
public import Whitefoot.DescribeProof.RootTypes.Proved
public import Whitefoot.DescribeProof.RootTypes.Rows

/-!
# A reference variable is of a reference's type (part L8, #2350)

`isReference` reads from the source alone whether a binding is a reference
variable [REF-1]: a parameter written as one, a `let` whose values are borrows
or other reference variables, an atomic statement's binding, or an arm's
binder of a match through a reference. The source gives each of them a type
with a referent (`reference_refers`), and a value of such a type owns nothing.
So where a state covers a store, the slot of a reference variable that has a
root holds a reference (`holds_reference`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open DeliveryProof (production_mem kid_ref)
open RootTypes (Each MapGiven found_prod node_of root_of stmt_derived whole_type)
open StateProof

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {r n : String} {pos : SPos} {s0 e : Tree}
  {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}

theorem expr_production : ∀ p ∈ grammar, "expr" ∈ DeliveryProof.refsE p.rhs → p.name ≠ "for_stmt" := by
  decide +kernel

section
variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (map : MapGiven prm sp src f rootTy pageTy)
include reads hf map

/-- The value a declaration takes is typed at its position, with the type of the
binding. -/
private theorem value_typed {b : SourceBinding} (h : sourceBindingAt f pos = some b)
    (declares : b.declaration.isSome = true) (value : b.value = some e) :
    (pos, e) ∈ typedExprs f ∧ e.prod = "expr" ∧ Each RootTypes.Derived e ∧
      ∃ ty, sp.exprTy f pos e = some ty ∧ rootTy b.name = some ty := by
  unfold sourceBindingAt at h
  obtain ⟨s0, hs, h⟩ := Option.bind_eq_some_iff.mp h
  have here := mem_bodyPositions hs
  have D := stmt_derived reads hf hs
  have R := root_of D
  dsimp only at h
  split at h
  · next is =>
    have is : s0.stmt.prod = "let_stmt" := eq_of_beq is
    split at h
    · next x e' names found =>
      cases h
      obtain rfl : e' = e := Option.some.inj value
      obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨k, x', o, shape, low⟩ := RootTypes.let_shape D.self is right
      have kids : s0.stmt.kids = [.leaf k, .leaf x', .leaf o, rhs] := by rw [shape] <;> rfl
      have shaped : x'.readable = true :=
        (D.kid (k := .leaf x') (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self)).self
      have same := names.symm.trans (RootTypes.let_binds shape low shaped)
      obtain rfl : x = x'.text := (List.cons.inj same).1
      obtain ⟨_, whole, own, isExpr, ty, typed, root⟩ := RootTypes.let_typed reads hf map here hs is kids right expr
      exact ⟨Listed.typed_at here hs (by rw [whole]; exact Listed.trees_expr own isExpr), isExpr,
        (D.kid (List.mem_of_find?_eq_some right)).kid (List.mem_of_find?_eq_some expr), ty, typed, root _ _ map⟩
    · cases h
  split at h
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      cases declares
    · cases h
  split at h
  · next is =>
    have is : s0.stmt.prod = "give_stmt" := eq_of_beq is
    obtain ⟨⟨q, x⟩, init, rfl⟩ := Option.map_eq_some_iff.mp h
    have found : s0.stmt.kids.find? (·.prod == "expr") = some e := value
    have mem := List.mem_of_find?_eq_some found
    have own := (RootTypes.Own.self (t := s0.stmt) (by rw [is]; decide)).kid R mem (by rw [found_prod found]; decide)
    obtain ⟨ty, typed, root⟩ := map.binding here hs (b := binderName x q) (ty := sp.exprTy f pos e) (by
      unfold introduced
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      simp [is, init, found])
    exact ⟨RootTypes.own_expr reads hf here hs (by rw [is]; decide) (by rw [is]; decide) own (found_prod found),
      found_prod found, D.kid mem, ty, typed, root _ _ map⟩
  · cases h

/-- A borrow, or a reference variable's name, is of a reference's type. -/
private theorem value_refers {k : Nat} (ih : ∀ n, isReference f k n = true → Refers σ rootTy n)
    (mem : (pos, e) ∈ typedExprs f) (is : e.prod = "expr") (D : Each RootTypes.Derived e) {ty : σ.Ty}
    (typed : sp.exprTy f pos e = some ty)
    (ref : (match e.kids with
      | [.node "atom" [.node "borrow_expr" _]] => true
      | [.node "atom" [.node "place" [.node "pbase" [.leaf y]]]] =>
        ((scopeAt f pos).lookup y.text).any fun n => isReference f k n
      | _ => false) = true) : (σ.referent ty).isSome = true := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  split at ref
  · next bk kids =>
    have kids : ks = [.node "atom" [.node "borrow_expr" bk]] := kids
    subst kids
    obtain ⟨amp, p, rfl⟩ := borrow_kids ((D.kid List.mem_cons_self).kid List.mem_cons_self).self
    cases ends : runBorrow? (.node "place" p) with
    | some run =>
      obtain ⟨u, _, refers, _⟩ := reads.types.runs f hf _ mem run ty ends typed
      rw [refers] <;> rfl
    | none =>
      have outright : borrowedOutright
          (.node "expr" [.node "atom" [.node "borrow_expr" [.leaf amp, .node "place" p]]]) =
            some (.node "place" p) := by
        show (if (runBorrow? (.node "place" p)).isSome = true then none else some (Tree.node "place" p)) = _
        rw [ends] <;> rfl
      obtain ⟨u, refers, _⟩ := reads.types.borrows f hf _ mem _ ty outright typed
      rw [refers] <;> rfl
  · next y kids =>
    have kids : ks = [.node "atom" [.node "place" [.node "pbase" [.leaf y]]]] := kids
    subst kids
    cases hb : (scopeAt f pos).lookup y.text with
    | none =>
      rw [hb] at ref
      cases ref
    | some b =>
      rw [hb] at ref
      have back := ih b ref
      obtain ⟨v, h1, h2⟩ :=
        whole_type (steps := []) (held := false) (pr := "place") map mem hb ⟨rfl, trivial⟩ rfl rfl
      have h1 : rootTy b = some v := h1
      have h2 : sp.exprTy f pos (.node "expr" [.node "atom" [.node "place" [.node "pbase" [.leaf y]]]]) = some v := h2
      cases h2.symm.trans typed
      unfold Refers at back
      rw [h1] at back
      exact back
  · cases ref

omit map in
/-- A match through a reference binds nothing but its arms' payloads. -/
private theorem not_counted (hs : stmtAt f.body pos = some s0)
    (found : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some e) :
    s0.stmt.prod ≠ "for_stmt" := by
  intro is
  have plain : valueForm? s0.stmt = none := by simp [valueForm?, is]
  rw [plain, Option.getD_none] at found
  obtain ⟨ks, kids⟩ := node_of (found_prod found) (by decide)
  have mem := List.mem_of_find?_eq_some found
  rw [kids] at mem
  have D := (stmt_derived reads hf hs).self
  obtain ⟨l, same⟩ := node_of is (by decide)
  rw [same] at D mem
  obtain ⟨pr, hp, shape⟩ := D
  have hm := production_mem hp
  exact expr_production pr hm.1 (kid_ref shape mem) hm.2

/-- A binding of a statement's block that the reading takes for a reference is of
a reference's type. -/
private theorem block_refers (hs : stmtAt f.body pos = some s0)
    (kind : (s0.stmt.prod == "atomic_stmt" ||
      ((((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr")).bind scrutineeThrough?).isSome) = true)
    {j : Nat} (lt : j < (blocksOf s0).length) {x : String} (hx : x ∈ bindsIn s0 j) :
    Refers σ rootTy (binderName x (pos ++ [j])) := by
  have bare := RootTypes.stmt_bare (StatementNodes.down_stmtAt (RootTypes.each_down RootTypes.Derived)
    (RootTypes.body_derived reads hf) hs)
  have idem : s0.stmt.stmt = s0.stmt := RootTypes.stmt_same bare
  by_cases atomic : s0.stmt.prod = "atomic_stmt"
  · have one : (blocksOf s0).length = 1 := by simp [blocksOf, valueForm?, formBlocks, atomic]
    obtain rfl : j = 0 := by omega
    have binds : bindsIn s0 0 = (atomicTargets s0).map (·.1) := by
      unfold bindsIn atomicTargets
      dsimp only
      rw [idem]
      simp [atomic]
    rw [binds] at hx
    obtain ⟨⟨y, t⟩, mem, rfl⟩ := List.mem_map.mp hx
    exact atomic_refers reads map ⟨s0, hs, atomic, y, t, mem, rfl⟩
  have through := (Bool.or_eq_true_iff.mp kind).resolve_left fun is => atomic (eq_of_beq is)
  obtain ⟨p, through⟩ := Option.isSome_iff_exists.mp through
  obtain ⟨e, found, through⟩ := Option.bind_eq_some_iff.mp through
  have plain := not_counted reads hf hs found
  have same : armsOf s0.stmt = armsOf s0 := RootTypes.arms_kids bare
  have binds : bindsIn s0 j = ((armsOf s0)[j]?.map fun a => (armBinders a).map (·.2)).getD [] := by
    rw [← same]
    unfold bindsIn
    dsimp only
    rw [ite_eq_right (by simpa using plain), ite_eq_right (by simpa using atomic)]
  rw [binds] at hx
  cases arm : (armsOf s0)[j]? with
  | none =>
    rw [arm] at hx
    cases hx
  | some a =>
    rw [arm] at hx
    obtain ⟨⟨field, y⟩, hb, rfl⟩ := List.mem_map.mp hx
    have ha : (a, j) ∈ (armsOf s0).zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 arm
    obtain ⟨u, typed, fixed⟩ := map.binding (mem_bodyPositions hs) hs (b := binderName y (pos ++ [j]))
      (ty := if (scrutineeThrough? e).isSome then
        ((sp.exprTy f pos (dispatchedExpr e)).bind fun t =>
          pathTy σ t [.payload (((firstLeaf? a.kids).map (·.text)).getD "") field]).bind sp.refOf
        else (sp.exprTy f pos (dispatchedExpr e)).bind fun t =>
          pathTy σ t [.payload (((firstLeaf? a.kids).map (·.text)).getD "") field]) (by
        unfold introduced
        refine List.mem_append_right _ ?_
        dsimp only
        rw [found]
        exact List.mem_flatMap.2 ⟨(a, j), ha, List.mem_map.2 ⟨(field, y), hb, rfl⟩⟩)
    rw [through, ite_eq_left (show (some p).isSome = true from rfl)] at typed
    obtain ⟨t, _, ref⟩ := Option.bind_eq_some_iff.1 typed
    unfold Refers
    rw [fixed _ _ map, Option.bind_some, reads.references t u ref] <;> rfl

/-- The source gives a reference variable a type with a referent. -/
theorem reference_refers (entered : ∀ sig, sp.entry f = some sig → sig.formed = true) :
    ∀ (k : Nat) (n : String), isReference f k n = true → Refers σ rootTy n
  | 0, _, is => by cases is
  | k + 1, n, is => by
    rw [isReference] at is
    rcases Bool.or_eq_true_iff.mp is with param | body
    · exact param_refers reads hf map entered (List.contains_iff_mem.mp param)
    obtain ⟨p, _, at_⟩ := List.any_eq_true.mp body
    split at at_
    · cases at_
    rename_i s stands
    rcases Bool.or_eq_true_iff.mp at_ with own | block
    · obtain ⟨some_, all⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp own).2
      cases vals : initialValues f n with
      | nil =>
        rw [vals] at some_
        cases some_
      | cons v rest =>
        have hv : v ∈ initialValues f n := by rw [vals]; exact List.mem_cons_self
        have one := List.all_eq_true.mp all v hv
        unfold initialValues at hv
        obtain ⟨q, _, h⟩ := List.mem_filterMap.mp hv
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨cond, h⟩ := RootTypes.guarded h
        obtain ⟨declares, name⟩ := Bool.and_eq_true_iff.mp cond
        cases h
        obtain ⟨e, value, ref⟩ := (Option.any_eq_true _ _).mp one
        have value : b.value = some e := value
        obtain ⟨mem, isExpr, D, ty, typed, root⟩ := value_typed reads hf map hb declares value
        unfold Refers
        rw [← eq_of_beq name, root, Option.bind_some]
        exact value_refers reads hf map (reference_refers entered k) mem isExpr D typed ref
    · obtain ⟨kind, any⟩ := Bool.and_eq_true_iff.mp block
      obtain ⟨j, hj, any⟩ := List.any_eq_true.mp any
      obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp any
      rw [← eq_of_beq eq]
      exact block_refers reads hf map stands kind (List.mem_range.mp hj) hx

end

/-! ## At a covered store -/

variable {R : Reader} {prog : SourceProgram}

/-- Where a state at a point of the code covers an arrival, the place of a
reference variable that has a root holds a reference. -/
theorem holds_reference (accepts : R.Accepts prog) (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    {fn : SourceFn} (hf : fn ∈ (R.source prog).fns) {pt : SourcePt} (named : pt.fn = fn.name)
    (caller : pt.caller = none) {st : State (R.setting prog)}
    (state : stateAt (R.symbolic prog) (R.derives prog) (SPt.of pt) = some st)
    {a : ArrivalAt (R.setting prog)} {v : SValuation} (cover : CoversUnder (R.setting prog) st a v)
    {k : Nat} (is : isReference fn k n = true) (root : n ∈ bindingRoots fn) {ver : String}
    (has : st.rootVer n = some ver) {p : Place} (place : a.place n = some p) {h : Held}
    (get : a.store.get? p = some h) : h.targets.isSome = true := by
  obtain ⟨_, sig, entry, _, placed, _⟩ := RootTypes.part_placed R prog accepts reads laws hf
  have formed := RootTypes.entry_formed placed entry
  have at_ : (SPt.of pt).fn = fn.name := by rw [SPt.of_plain caller]; exact named
  obtain ⟨wf, good⟩ := good_states (G := sourceFixes (R.params prog) (R.source prog) (R.stateParams prog)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R prog accepts reads laws) _ st state fn hf at_
  have plain : st.formal? n = none := by
    rw [formal_known wf, good.known]
    cases found : (sourceFixes (R.params prog) (R.source prog) (R.stateParams prog) fn).known.lookup n with
    | none => rfl
    | some d =>
      have same := (known_param reads hf entry formed _ (lookup_some_mem found)).2
      exact absurd same (RootTypes.binding_no_referent reads hf root _)
  obtain ⟨p', place', agree⟩ := cover.2.2.2.1 _ (mem_of_lookup _ has)
  cases place.symm.trans place'
  change RootAgreement st _ _ _ n ver p at agree
  unfold RootAgreement at agree
  rw [plain] at agree
  obtain ⟨_, types⟩ := (RootTypes.coded R prog accepts reads laws hf).rows pt named st state caller
  obtain ⟨ty, typed⟩ := Writes.version_typed wf has
  have fixed := (types n ty (RootTypes.rootTyOf_some has typed)).binding root
  have holds := agree.2.1 h ty get typed
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  have refers := reference_refers reads hf map.toMapGiven (fun sig' e => by
    cases entry.symm.trans e
    exact formed) k n is
  unfold Refers at refers
  rw [fixed _ _ map.toMapGiven, Option.bind_some] at refers
  obtain ⟨u, refers⟩ := Option.isSome_iff_exists.mp refers
  cases h with
  | owned w =>
    have bad := typed_of_typedHeld holds
    rw [laws.referent_no_value ty u w refers] at bad
    cases bad
  | ref => rfl
  | range => rfl

#print axioms reference_refers
#print axioms holds_reference

end Kernel.DescribeProof.KnownReferents
