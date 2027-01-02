module

public import Whitefoot.DescribeProof.KnownReferents.Source
public import Whitefoot.DescribeProof.RootTypes.Shapes
public import Whitefoot.DescribeProof.RootTypes.Taken

/-!
# The one declaration of a binding with a known referent (part L8, #2272)

The search for a binding's referent finds the statement that introduces it: a `let`,
or an arm that binds a payload. No parameter and no atomic binding has such a
statement, so two searches for one binding give one place.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (FromLet FromArm source_of guarded node_of)
open DeliveryProof (production_mem kid_ref)
open StateProof

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos : SPos} {r : String} {s s0 p : Tree}

/-- The two shapes that have an arm among their children. -/
theorem arm_production : ∀ pr ∈ grammar, "arm" ∈ DeliveryProof.refsE pr.rhs →
    pr.name = "match_stmt" ∨ pr.name = "value_match" := by decide +kernel

theorem arm_parent (d : RootTypes.Derived s) {a : Tree} (ha : a ∈ s.kids) (arm : a.prod = "arm") :
    s.prod = "match_stmt" ∨ s.prod = "value_match" := by
  cases s with
  | leaf _ => cases ha
  | node q ks =>
    obtain ⟨l, rfl⟩ := node_of arm (by decide)
    obtain ⟨pr, hp, shape⟩ := d
    have mem := production_mem hp
    have kind := arm_production pr mem.1 (kid_ref shape ha)
    rw [mem.2] at kind
    exact kind

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

theorem arm_kind {payload : SPath} (hs : stmtAt f.body pos = some s0) (h : FromArm s0.stmt pos r p payload) :
    (RootTypes.matched s0.stmt).prod = "match_stmt" ∨ (RootTypes.matched s0.stmt).prod = "value_match" := by
  obtain ⟨_, k, a, _, _, _, _, _, ha, _⟩ := h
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
  have arm : a ∈ (RootTypes.matched s0.stmt).kids.filter (·.prod == "arm") :=
    List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 ha)
  obtain ⟨kid, is⟩ := List.mem_filter.1 arm
  exact arm_parent matched_ kid (eq_of_beq is)

theorem arm_origin {payload : SPath} (hs : stmtAt f.body pos = some s0) (h : FromArm s0.stmt pos r p payload) :
    AtStmt f r pos ∧ s0.stmt.prod ≠ "atomic_stmt" := by
  have kind := arm_kind reads hf hs h
  obtain ⟨_, k, a, _, field, b, _, _, ha, _, hb, rfl, _⟩ := h
  have bare := RootTypes.stmt_bare (StatementNodes.down_stmtAt (RootTypes.each_down RootTypes.Derived)
    (RootTypes.body_derived reads hf) hs)
  have same : armsOf s0.stmt = armsOf s0 := RootTypes.arms_kids bare
  rw [same] at ha
  have at_ := List.mk_mem_zipIdx_iff_getElem?.1 ha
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

end Kernel.DescribeProof.KnownReferents
