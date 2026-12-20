import Whitefoot.TypeProof.Domains
import Whitefoot.LayoutSearch

/-! # Dependency paths of the layout guard

`fieldBlock` excludes a field through a path that `route` reads from
`saturate`. Each stored path is a chain of written dependencies back to
the vertex the search started from, the evidence `LayoutObstruction`
names. The recursion principle follows the steps of `saturate` with a
measure of its own. -/

namespace Kernel.L3
namespace LayoutSearch
namespace RouteProof

variable {inv : Inventory} {x y : DeclId}

/-- The vertices `saturate` can add to its routes. -/
def verts (inv : Inventory) : List DeclId :=
  inv.decls.flatMap fun row => row.2.allFields.flatMap targets

/-- Whether no stored route reaches a vertex yet. -/
def unrouted (rs : Routes) (z : DeclId) : Bool := !(rs.map Prod.fst).contains z

theorem vert_mem (h : y ∈ dependencies inv x) : y ∈ verts inv := by
  unfold dependencies at h
  cases get : inv.find? x with
  | none => rw [get] at h; cases h
  | some decl =>
    rw [get] at h
    exact List.mem_flatMap.mpr ⟨_, find_mem get, h⟩

theorem fewer {rs : Routes} {r : DeclId × List DeclId}
    (get : (frontier inv rs).find? (fun a => unrouted rs a.1) = some r) :
    (verts inv).countP (unrouted (r :: rs)) < (verts inv).countP (unrouted rs) := by
  obtain ⟨⟨v, prev⟩, _, hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some get)
  obtain ⟨w, hw, e⟩ := List.mem_map.mp hm
  have hit := List.find?_some get
  change unrouted rs r.1 = true at hit
  subst r
  refine GeneratedProof.count_strict (x := w) ?_ (vert_mem hw) ?_ hit
  · intro z hz
    simp [unrouted] at hz ⊢
    exact hz.2
  · simp [unrouted]

/-- One case for a closed frontier and one for each added route. -/
theorem saturate_rec (motive : Routes → Prop)
    (stop : ∀ rs, (frontier inv rs).find? (fun a => unrouted rs a.1) = none → motive rs)
    (more : ∀ rs r, (frontier inv rs).find? (fun a => unrouted rs a.1) = some r →
      motive (r :: rs) → motive rs)
    (rs : Routes) : motive rs := by
  cases get : (frontier inv rs).find? (fun a => unrouted rs a.1) with
  | none => exact stop rs get
  | some r => exact more rs r get (saturate_rec motive stop more (r :: rs))
termination_by (verts inv).countP (unrouted rs)
decreasing_by exact fewer get

theorem saturate_stop {rs : Routes}
    (get : (frontier inv rs).find? (fun a => unrouted rs a.1) = none) :
    (saturate inv rs).val = rs := by
  rw [saturate]
  split
  · rfl
  · rename_i r heq
    exact absurd (heq.symm.trans get) (by simp)

theorem saturate_more {rs : Routes} {r : DeclId × List DeclId}
    (get : (frontier inv rs).find? (fun a => unrouted rs a.1) = some r) :
    (saturate inv rs).val = (saturate inv (r :: rs)).val := by
  conv =>
    lhs
    rw [saturate]
  split
  · rename_i heq
    exact absurd (heq.symm.trans get) (by simp)
  · rename_i r' heq
    have e : r' = r := Option.some.inj (heq.symm.trans get)
    subst e
    rfl

theorem frontier_mem {rs : Routes} {r : DeclId × List DeclId} (h : r ∈ frontier inv rs) :
    ∃ v prev, (v, prev) ∈ rs ∧ r.1 ∈ dependencies inv v ∧ r.2 = v :: prev := by
  obtain ⟨⟨v, prev⟩, hv, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
  exact ⟨v, prev, hv, hw, rfl⟩

end RouteProof

open RouteProof in
/-- A stored route is a chain of written dependencies back to its start. -/
theorem route_dependencyBack {inv : Inventory} {x y : DeclId} {path : List DeclId}
    (h : route inv x y = some path) : DependencyBack inv x path y := by
  have all : ∀ rs : Routes, (∀ p ∈ rs, DependencyBack inv x p.2 p.1) →
      ∀ p ∈ (saturate inv rs).val, DependencyBack inv x p.2 p.1 := by
    intro rs
    refine saturate_rec (inv := inv)
      (motive := fun rs => (∀ p ∈ rs, DependencyBack inv x p.2 p.1) →
        ∀ p ∈ (saturate inv rs).val, DependencyBack inv x p.2 p.1) ?_ ?_ rs
    · intro rs get hold
      rw [saturate_stop get]
      exact hold
    · intro rs r get ih hold
      rw [saturate_more get]
      apply ih
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · obtain ⟨v, prev, hv, hw, e⟩ := frontier_mem (List.mem_of_find?_eq_some get)
        rw [e]
        exact ⟨hw, hold _ hv⟩
      · exact hold p hp
  unfold route at h
  obtain ⟨pair, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have same : pair.1 = y := by simpa using List.find?_some hp
  rw [← same]
  exact all [(x, [])] (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact rfl) pair
    (List.mem_of_find?_eq_some hp)

end LayoutSearch
end Kernel.L3
