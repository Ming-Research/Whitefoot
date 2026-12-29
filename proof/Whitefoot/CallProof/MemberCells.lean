import Whitefoot.CallProof.MemberRedirect
import Whitefoot.SiteViewsFormed
import Whitefoot.OwnProofs.CallWrites

/-! # The original binding of a cell on the actual path [PAR-4] -/

namespace Kernel.CallProof

private theorem cell_owner (inside : Option MemberAt) (act : ActId) {n : String}
    (source : machineName n = false) :
    ownerOf inside act n = (inside.map fun w => w.home act n).getD act := by
  cases inside with
  | none => rfl
  | some w =>
    have same : ∀ xs : List (String × ActId),
        (xs.find? fun e => e.1 == n || entryName e.1 == n).map Prod.snd = xs.lookup n := by
      intro xs
      induction xs with
      | nil => rfl
      | cons e xs ih =>
        obtain ⟨a, b⟩ := e
        have ne := (CallWrites.Ongoing.source_name source a).symm
        by_cases eq : a = n
        · subst a
          simp only [List.find?_cons, beq_self_eq_true, Bool.true_or, Option.map_some, List.lookup_cons]
        · rw [List.find?_cons_of_neg (by simp [eq, ne]), List.lookup_cons,
            beq_eq_false_iff_ne.mpr (Ne.symm eq)]
          exact ih
    simp only [ownerOf, MemberAt.home, MemberAt.owner, Option.map_some, Option.getD_some, same]

private theorem in_feet {v : SiteView SitePlace} {k : Nat} {u : FootAccess SitePlace}
    (h : u ∈ (v.member k).accesses) : v.member k ∈ v.footMembers := by
  cases v with
  | run ms =>
    simp only [SiteView.member, List.getD_eq_getElem?_getD, SiteView.footMembers] at h ⊢
    cases eq : ms[k]? with
    | none => simp [eq] at h
    | some x => exact List.mem_of_getElem? eq
  | loop _ => exact List.mem_singleton_self _
  | certified _ => exact List.mem_singleton_self _

/-- The reader only owes source names for the cells a site actually
lists. Even at a nested site a bare binding has no dependence on the
values of offsets, or on the path chosen to reach the endpoint. -/
theorem site_cellsAtLaunch {c : Started SiteCode} {env : Env}
    (derived : c.code = siteCodeOf c.code.base)
    (names : ∀ pt s, c.code.siteAt pt = some s →
      ∀ cl ∈ s.cells c.code.base.params c.code.base.source, machineName cl.root = false) :
    CellsAtLaunch c env (siteReading c env) := by
  intro m st g members cells next _ _ site _ i cl at_ k u hu cell q placed x seen
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s, here, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  rw [listed, SourceSite.launchCells, List.getElem?_map] at at_
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp at_
  have source := names _ _ here b (List.mem_of_getElem? hb)
  change u ∈ ((c.code.launchView g.point).member k).accesses at hu
  rw [derived] at here hu
  obtain ⟨n, q', named, place, whole, _, bare⟩ := siteCode_viewTold here _ (in_feet hu) u hu i cell
  rw [List.getElem?_map, hb, Option.map_some] at named
  obtain rfl := Option.some.inj named
  obtain rfl := Option.some.inj (place.symm.trans placed)
  obtain ⟨_, l, v, loc, _, _, sel, selected, z, hz, rfl⟩ := seen
  change some q'.loc = some l at loc
  simp only [SitePlace.loc, bare, whole] at loc
  obtain rfl := Option.some.inj loc
  change some (Sel.one (Place.binding g.act b.root)) = some sel at selected
  obtain rfl := Option.some.inj selected
  obtain rfl := List.mem_singleton.mp hz
  simp [siteReading, Place.renamed, Place.binding, swapOwner, cell_owner _ _ source]

end Kernel.CallProof
