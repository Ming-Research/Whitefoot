import Whitefoot.Modules.Selection
import Whitefoot.Modules.Statements

/-! # Resolved declarations belong to the bound unit (PROG-1) -/

namespace Kernel.Modules

variable {p : Program} {pr : Params} {u : BoundUnit} {m : ModId} {f : FileId}
  {dom : Domain} {t : Target}

theorem alias_selected (hu : boundUnit p = .ok u) (hm : m ∈ u.modules) (hf : f ∈ p.recordsOf m)
    {a : AliasView} (ha : a ∈ (p.view f).aliases) (h : aliasTarget p m f a = .target t) :
    t.inUnit u.modules := by
  unfold aliasTarget at h
  split at h
  · split at h <;> contradiction
  next n slot home =>
    split at h
    · contradiction
    next hn =>
      have mem : n ∈ u.modules := by
        refine Selection.selected hu hm (by simpa using hn) (fun _ => ⟨f, hf, ?_⟩)
        exact List.mem_append.mpr (Or.inl (List.mem_filterMap.mpr ⟨a, ha, by simp [home]⟩))
      dsimp only at h
      split at h
      · cases h; exact mem
      · split at h
        · split at h
          · split at h
            · cases h; exact mem
            · contradiction
          · contradiction
        · split at h
          · cases h; exact mem
          · contradiction
      · split at h
        · split at h
          · contradiction
          · split at h
            · contradiction
            · cases h; exact mem
        · contradiction

theorem name_selected (hu : boundUnit p = .ok u) (hm : m ∈ u.modules) (hf : f ∈ p.recordsOf m)
    {name : String} (h : resolveName pr p m f dom name = some t) : t.inUnit u.modules := by
  unfold resolveName at h
  split at h
  next a ha =>
    split at h
    next x hx =>
      split at h
      · cases h; exact alias_selected hu hm hf (List.mem_of_find?_eq_some ha) hx
      · contradiction
    · contradiction
  · split at h
    · cases h; exact hm
    · split at h
      · cases h; trivial
      · contradiction

theorem path_selected (hu : boundUnit p = .ok u) (hm : m ∈ u.modules) (hf : f ∈ p.recordsOf m)
    {q : Path} (hq : q.root = Root.here ∨ q ∈ (p.view f).references m)
    (h : resolvePath pr p m f dom q = some t) : t.inUnit u.modules := by
  unfold resolvePath at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact name_selected hu hm hf h
  next ne =>
    have ref := hq.resolve_left (fun e => ne (by rw [e]; rfl))
    split at h
    next n hp =>
      split at h
      next allowed =>
        obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp h
        refine Selection.selected hu hm allowed (fun _ => ⟨f, hf, ?_⟩)
        exact List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨q, ref, by simp [hp]⟩))
      · contradiction
    · contradiction

theorem closedWorld : ClosedWorld := by
  intro pr p u m f hu hm hf
  exact ⟨fun _ ha _ h => alias_selected hu hm hf ha h, fun _ _ _ hq h => path_selected hu hm hf hq h⟩

theorem domain_eq {a b : Modules.Domain} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem visible_inventory {d : DeclView} (hf : f ∈ p.recordsOf m) (hd : d ∈ visibleDecls p m f) :
    ∃ g, (g, d) ∈ inventory p m := by
  unfold visibleDecls at hd
  split at hd
  · rename_i iface
    refine ⟨f, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, hf, List.mem_map.mpr ⟨d, hd, rfl⟩⟩, ?_⟩⟩
    simp only [Bool.and_eq_true] at iface
    simp [iface.1]
  · obtain ⟨⟨g, x⟩, hx, rfl⟩ := List.mem_map.mp hd
    exact ⟨g, hx⟩

end Kernel.Modules
