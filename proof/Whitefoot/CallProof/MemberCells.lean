module

public import Whitefoot.CallProof.MemberRedirect
public import Whitefoot.SiteViewsFormed

/-! # The original binding of a cell on the actual path [PAR-4] -/

@[expose] public section


namespace Kernel.CallProof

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

/-- The launch and the reading name a cell's binding by the same activation
(`homeIn`). Even at a nested site a bare binding has no dependence on the
values of offsets, or on the path chosen to reach the endpoint. -/
theorem site_cellsAtLaunch {c : Started SiteCode} {env : Env}
    (derived : c.code = siteCodeOf c.code.base)
    (history : Machine SourcePt → Ledger := ledgerAt c env) :
    CellsAtLaunch c env (siteReading c env history) := by
  intro m st g members cells next _ _ site _ i cl at_ k u hu cell q placed x seen
  obtain ⟨_, _, _, _, _, _, row⟩ := site
  obtain ⟨s, here, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  rw [listed, SourceSite.launchCells, List.getElem?_map] at at_
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp at_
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
  simp [siteReading, Place.renamed, Place.binding, swapOwner, homeIn]

end Kernel.CallProof
