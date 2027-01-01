module

public import Whitefoot.DescribeProof.KnownReferents.Places

/-!
# A reference whose place the code knows is of a reference's type (part L8, #2162)

`referentPlaceAt` follows a binding back to a parameter of reference type, the
binding of an atomic statement, a `let` that borrows, or an arm's binder of a
match through a reference. The source gives each of these a type of
references, and a `let` that copies a reference the type of the one it copies
(`known_typed`). Each is a binding of the function (`known_bound`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (FromLet FromArm MapGiven source_of guarded let_typed whole_type)
open StateProof

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {r : String} {pos : SPos} {s0 p : Tree}
  {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}

/-- The binding refers to a value of a type. -/
def Refers (σ : StateSetting) (rootTy : String → Option σ.Ty) (r : String) : Prop :=
  ((rootTy r).bind σ.referent).isSome = true

section
variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (map : MapGiven prm sp src f rootTy pageTy)
include reads hf map

theorem param_refers (entered : ∀ sig, sp.entry f = some sig → sig.formed = true) (h : r ∈ f.refParams) :
    Refers σ rootTy r := by
  obtain ⟨sig, entry, _, params, refs⟩ := reads.entry f hf
  have mem := ref_param reads hf h
  rw [← params] at mem
  obtain ⟨⟨x, ty, byRef⟩, hp, e⟩ := List.mem_map.1 mem
  obtain rfl : x = r := e
  have isRef : byRef = true := (refs _ hp).trans (List.contains_iff_mem.2 h)
  subst isRef
  have good := entered sig entry
  unfold EntrySig.formed at good
  dsimp only at good
  have all := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 good).1).1).2
  have one := eq_of_beq (Bool.and_eq_true_iff.1 (List.all_eq_true.1 all _ hp)).2
  unfold Refers
  rw [map.given.parameter entry hp]
  exact one

omit hf in
theorem atomic_refers {q : SPos} (h : AtomicAt f r q) : Refers σ rootTy r := by
  obtain ⟨s, hs, is, x, t, mem, rfl⟩ := h
  obtain ⟨u, typed, fixed⟩ := map.binding (mem_bodyPositions hs) hs (b := binderName x (q ++ [0]))
    (ty := ((sp.exprTy f q (placeExpr t)).bind sp.stateOf).bind sp.refOf) (by
      unfold introduced
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [is, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_map.2 ⟨(x, t), mem, rfl⟩)
  obtain ⟨v, _, ref⟩ := Option.bind_eq_some_iff.1 typed
  unfold Refers
  rw [fixed _ _ map, Option.bind_some, reads.references v u ref] <;> rfl

theorem arm_refers {payload : SPath} (hs : stmtAt f.body pos = some s0) (h : FromArm s0.stmt pos r p payload) :
    Refers σ rootTy r := by
  obtain ⟨e, k, a, v, field, b, found, through, ha, _, hb, rfl, _⟩ := h
  have bare := RootTypes.stmt_bare (StatementNodes.down_stmtAt (RootTypes.each_down RootTypes.Derived)
    (RootTypes.body_derived reads hf) hs)
  have same : armsOf s0.stmt = armsOf s0 := RootTypes.arms_kids bare
  rw [same] at ha
  obtain ⟨u, typed, fixed⟩ := map.binding (mem_bodyPositions hs) hs (b := binderName b (pos ++ [k]))
    (ty := if (scrutineeThrough? e).isSome then
      ((sp.exprTy f pos (dispatchedExpr e)).bind fun t =>
        pathTy σ t [.payload (((firstLeaf? a.kids).map (·.text)).getD "") field]).bind sp.refOf
      else (sp.exprTy f pos (dispatchedExpr e)).bind fun t =>
        pathTy σ t [.payload (((firstLeaf? a.kids).map (·.text)).getD "") field]) (by
      unfold introduced
      refine List.mem_append_right _ ?_
      dsimp only
      rw [found]
      exact List.mem_flatMap.2 ⟨(a, k), ha, List.mem_map.2 ⟨(field, b), hb, rfl⟩⟩)
  rw [through, ite_eq_left (show (some p).isSome = true from rfl)] at typed
  obtain ⟨t, _, ref⟩ := Option.bind_eq_some_iff.1 typed
  unfold Refers
  rw [fixed _ _ map, Option.bind_some, reads.references t u ref] <;> rfl

/-- A `let` that borrows binds a reference; one that copies a reference gives its
binding the type of the one it copies. -/
theorem let_refers (hs : stmtAt f.body pos = some s0) (from_ : FromLet s0.stmt pos r p) :
    Refers σ rootTy r ∨ ∃ base, p = .node "place" [base, .node "psuffix" [wordLeaf "^"]] ∧
      ∀ y b, base = .node "pbase" [.leaf y] → (scopeAt f pos).lookup y.text = some b → rootTy r = rootTy b := by
  obtain ⟨is, w, x, rest, rhs, e, ak, kids, same, right, expr, atom, refers⟩ := from_
  have here := mem_bodyPositions hs
  obtain ⟨_, whole, own, isExpr, ty, hty, hroot⟩ := let_typed reads hf map here hs is kids right expr
  have hroot := hroot _ _ map
  rw [same] at hroot
  have typed : (pos, e) ∈ typedExprs f := Listed.typed_at here hs (by rw [whole]; exact Listed.trees_expr own isExpr)
  obtain ⟨ek, rfl⟩ := RootTypes.node_of isExpr (by decide)
  have atom : ek = [.node "atom" ak] := atom
  subst atom
  unfold referredPlace? at refers
  split at refers
  · next amp p' hak =>
    cases refers
    have hak : ak = [.node "borrow_expr" [amp, p]] := hak
    subst hak
    left
    unfold Refers
    rw [hroot, Option.bind_some]
    cases ends : runBorrow? p with
    | some run =>
      obtain ⟨u, _, ref, _⟩ := reads.types.runs f hf _ typed run ty ends hty
      rw [ref] <;> rfl
    | none =>
      have outright : borrowedOutright (.node "expr" [.node "atom" [.node "borrow_expr" [amp, p]]]) = some p := by
        show (if (runBorrow? p).isSome = true then none else some p) = _
        rw [ends] <;> rfl
      obtain ⟨u, ref, _⟩ := reads.types.borrows f hf _ typed p ty outright hty
      rw [ref] <;> rfl
  · next base hak =>
    cases refers
    have hak : ak = [.node "place" [base]] := hak
    subst hak
    refine .inr ⟨base, rfl, fun y b eq hb => ?_⟩
    subst eq
    obtain ⟨v, h1, h2⟩ := whole_type (steps := []) (held := false) (pr := "place") map typed hb ⟨rfl, trivial⟩ rfl rfl
    have h1 : rootTy b = some v := h1
    have h2 : sp.exprTy f pos (.node "expr" [.node "atom" [.node "place" [.node "pbase" [.leaf y]]]]) = some v := h2
    rw [hty] at h2
    cases h2
    exact hroot.trans h1.symm
  · cases refers

theorem within_typed (entered : ∀ sig, sp.entry f = some sig → sig.formed = true) :
    ∀ (n : Nat) (at_ : SPos) (r : String) (rp : ReferentPlace),
      referentWithin f (fnPositions f) n at_ r = some rp → Refers σ rootTy r := by
  intro n
  induction n with
  | zero =>
    intro at_ r rp h
    unfold referentWithin at h
    cases h
  | succ n ih =>
    intro at_ r rp h
    unfold referentWithin at h
    obtain ⟨_, h⟩ := guarded h
    split at h
    · next root static =>
      rcases (static_from (mem_of_lookup _ static)).2 with param | ⟨q, a⟩
      · exact param_refers reads hf map entered param
      · exact atomic_refers reads map a
    · obtain ⟨⟨formed, p, payload⟩, source, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, s0, hs, from_⟩ := source_of source
      rcases from_ with ⟨from_, _⟩ | from_
      · rcases let_refers reads hf map hs from_ with done | ⟨base, eq, copies⟩
        · exact done
        · subst eq
          dsimp only at h
          split at h
          · next y steps hk =>
            obtain ⟨e1, e2⟩ := List.cons.inj (show [base, .node "psuffix" [wordLeaf "^"]] = _ from hk)
            subst e1 e2
            obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
            have same := copies y b rfl hb
            dsimp only at h
            split at h
            · obtain ⟨_, start, _⟩ := Option.bind_eq_some_iff.1 h
              obtain ⟨above, inner, _⟩ := Option.map_eq_some_iff.1 start
              have back := ih formed b above inner
              unfold Refers at back ⊢
              rw [same]
              exact back
            · next no => exact absurd rfl no
          · cases h
      · exact arm_refers reads hf map hs from_

/-- A binding of the place the code knows refers to a value of a type. -/
theorem known_typed (entered : ∀ sig, sp.entry f = some sig → sig.formed = true) {rp : ReferentPlace}
    (h : referentPlaceAt f pos r = some rp) : Refers σ rootTy r :=
  within_typed reads hf map entered _ _ _ _ h

end

section
variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

theorem arm_origin {payload : SPath} (hs : stmtAt f.body pos = some s0) (h : FromArm s0.stmt pos r p payload) :
    AtStmt f r pos ∧ s0.stmt.prod ≠ "atomic_stmt" := by
  obtain ⟨_, k, a, _, field, b, _, _, ha, _, hb, rfl, _⟩ := h
  have bare := RootTypes.stmt_bare (StatementNodes.down_stmtAt (RootTypes.each_down RootTypes.Derived)
    (RootTypes.body_derived reads hf) hs)
  have same : armsOf s0.stmt = armsOf s0 := RootTypes.arms_kids bare
  have D := RootTypes.stmt_derived reads hf hs
  have matched_ : RootTypes.Derived (RootTypes.matched s0.stmt) := by
    unfold RootTypes.matched
    cases v : valueForm? s0.stmt with
    | none => exact D.self
    | some t => exact (D.kid (RootTypes.value_right v).2.1).self
  rw [same] at ha
  have at_ := List.mk_mem_zipIdx_iff_getElem?.1 ha
  have arm : a ∈ (RootTypes.matched s0.stmt).kids.filter (·.prod == "arm") := List.mem_of_getElem? at_
  obtain ⟨kid, is⟩ := List.mem_filter.1 arm
  have kind := arm_parent matched_ kid (eq_of_beq is)
  refine ⟨⟨s0, b, hs, RootTypes.arm_binding (p := (field, b)) kind at_ hb⟩, ?_⟩
  intro atomic
  simp [RootTypes.matched, valueForm?, atomic] at kind

theorem arm_site {payload : SPath} (hs : stmtAt f.body pos = some s0) (h : FromArm s0.stmt pos r p payload) :
    r ∈ bindingRoots f :=
  (arm_origin reads hf hs h).1.bound

/-- A successful non-static lookup identifies the unique introducing statement,
including a payload binding inside an arm. -/
theorem declaration_site {payload : SPath}
    (source : referenceSource f (fnPositions f) r = some (pos, p, payload)) :
    AtStmt f r pos ∧ ∃ s, stmtAt f.body pos = some s ∧ s.stmt.prod ≠ "atomic_stmt" := by
  obtain ⟨_, s, hs, from_⟩ := source_of source
  rcases from_ with ⟨decl, _⟩ | arm
  · exact ⟨let_site reads hf hs decl, s, hs, by rw [decl.1]; decide⟩
  · have origin := arm_origin reads hf hs arm
    exact ⟨origin.1, s, hs, origin.2⟩

theorem static_no_source {y : String} (hit : (r, y) ∈ staticRefs f pos) :
    referenceSource f (fnPositions f) r = none := by
  cases source : referenceSource f (fnPositions f) r with
  | none => rfl
  | some result =>
    obtain ⟨q, place, payload⟩ := result
    obtain ⟨site, s, hs, ordinary⟩ := declaration_site reads hf source
    rcases (static_from hit).2 with param | ⟨a, atomic⟩
    · exact absurd (ref_param reads hf param) (site.localName reads hf)
    · have eq := AtStmt.unique (reads.keys f hf) site atomic.site
      subst a
      obtain ⟨t, ht, is, _⟩ := atomic
      cases hs.symm.trans ht
      exact absurd is ordinary

theorem fixed_unique {q : SPos} {a b : ReferentPlace}
    (h : referentPlaceAt f pos r = some a) (h' : referentPlaceAt f q r = some b) : a = b :=
  fixed_same h h' fun _ _ hit => static_no_source reads hf hit

/-- A name the code knows the place of is a binding of the function. -/
theorem known_bound {rp : ReferentPlace} (h : referentPlaceAt f pos r = some rp) : r ∈ bindingRoots f := by
  unfold referentPlaceAt referentWithin at h
  obtain ⟨_, h⟩ := guarded h
  split at h
  · next root static =>
    rcases (static_from (mem_of_lookup _ static)).2 with param | ⟨q, a⟩
    · exact List.mem_append_left _ (ref_param reads hf param)
    · exact a.site.bound
  · obtain ⟨⟨formed, p, payload⟩, source, _⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, s0, hs, from_⟩ := source_of source
    rcases from_ with ⟨from_, _⟩ | from_
    · exact (let_site reads hf hs from_).bound
    · exact arm_site reads hf hs from_

end

end Kernel.DescribeProof.KnownReferents
