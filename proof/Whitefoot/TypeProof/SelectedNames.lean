import Whitefoot.Modules.ClosedWorld
import Whitefoot.TypeProof.SelectedArguments

/-! # The record and module of a successful lookup

A scope carries the declaration actually found in its record. In particular
an argument read through a binding uses that record's alias header. -/

namespace Kernel.L3.Selection

open Modules (ModId DeclRef DeclView Site FileId BoundUnit Target Program Params)

variable {u : BoundUnit} {sc : NameScope} {q : Modules.Path} {p : Program} {m : ModId}
  {d : DeclView} {r : DeclRef} {f : FileId} {pt : Point} {s : Site}

structure InUnit (u : BoundUnit) (sc : NameScope) : Prop where
  formed : Modules.boundUnit sc.p = .ok u
  home : sc.m ∈ u.modules
  file : sc.f ∈ sc.p.recordsOf sc.m
  decl : sc.d ∈ (sc.p.view sc.f).decls

theorem InUnit.reference (v : InUnit u sc) (h : q ∈ sc.d.paths) :
    q ∈ (sc.p.view sc.f).references sc.m :=
  List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨_, v.decl, List.mem_append_right _ h⟩))

theorem InUnit.path (v : InUnit u sc) {dom : Modules.Domain} {t : Target}
    (hq : q ∈ sc.d.paths) (h : Modules.resolvePath sc.pr sc.p sc.m sc.f dom q = some t) :
    t.inUnit u.modules :=
  Modules.path_selected v.formed v.home v.file (Or.inr (v.reference hq)) h

private theorem from_candidates {xs acc : List Found} {x : Found}
    (h : x ∈ xs.foldl (fun (l : List Found) y =>
      if l.any (·.key == y.key) then l else l ++ [y]) acc) :
    x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => exact Or.inl h
  | cons y ys ih =>
    rw [List.foldl_cons] at h
    rcases ih h with h | h
    · split at h
      · exact Or.inl h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem candidate (v : InUnit u sc) {dom : NameDomain} {name : String}
    {t : Target} {cls : DeclClass}
    (h : Found.target t cls ∈ moduleCandidates sc dom name) : t.inUnit u.modules := by
  unfold moduleCandidates at h
  rcases from_candidates h with h | h
  · contradiction
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨md, _, he⟩ := List.mem_filterMap.mp hx
    obtain ⟨c, _, eq⟩ := List.mem_map.mp hm
    cases eq
    exact Modules.name_selected v.formed v.home v.file he
  · cases dom with
    | constructor | builtinBound =>
      obtain ⟨a, _, eq⟩ := List.mem_map.mp h
      cases eq
      trivial
    | _ => exact (List.not_mem_nil h).elim

private theorem singleton_mem {α : Type} {l : List α} {x : α} (h : l = [x]) : x ∈ l := by
  rw [h]; simp

theorem InUnit.look (v : InUnit u sc) {use : NameUse} {t : Target} {cls : DeclClass}
    (hq : use.path.root = .here ∨ use.path ∈ sc.d.paths)
    (h : lookup sc use = .ok (.target t cls)) : t.inUnit u.modules := by
  unfold lookup at h
  split at h
  · dsimp only at h
    split at h
    next x he =>
      cases h
      have hm := List.mem_flatMap.mp (singleton_mem he)
      obtain ⟨a, ha, hmem⟩ := hm
      obtain ⟨md, _, hres⟩ := List.mem_filterMap.mp ha
      obtain ⟨c, _, eq⟩ := List.mem_map.mp hmem
      cases eq
      exact Modules.path_selected v.formed v.home v.file (hq.imp_right v.reference) hres
    · contradiction
  next name single =>
    dsimp only at h
    split at h
    · split at h
      · cases h
      · split at h <;> contradiction
    · try dsimp only at h
      split at h
      next x he =>
        cases h
        have hm : Found.target t cls ∈ sc.candidates use := by rw [he]; simp
        simp only [NameScope.candidates, single] at hm
        rcases List.mem_append.mp (List.mem_filter.mp hm).1 with hl | ht
        · obtain ⟨l, _, eq⟩ := List.mem_map.mp hl
          contradiction
        · exact candidate v ht
      · try dsimp only at h
        split at h <;> contradiction

theorem InUnit.declaration (v : InUnit u sc) {use : NameUse} {cls : DeclClass}
    (hq : use.path.root = .here ∨ use.path ∈ sc.d.paths)
    (h : lookup sc use = .ok (.target (.decl r d) cls)) : Home u r := by
  have ht := v.look hq h
  cases r <;> exact ht

theorem InUnit.fn (v : InUnit u sc) (hq : q ∈ sc.d.paths)
    (h : fnTarget sc q pt s = some r) : Home u r := by
  unfold fnTarget at h
  split at h
  next ref b cls he =>
    cases h
    exact v.declaration (use := fnArgUse q pt s) (Or.inr hq) he
  · cases h; trivial
  · contradiction

theorem source {n : ModId} (h : declSource p r d = some (n, f)) (hr : Home u r) :
    n ∈ u.modules ∧ f ∈ p.recordsOf n ∧ d ∈ (p.view f).decls := by
  cases r with
  | prel => contradiction
  | decl m name =>
    simp only [declSource] at h
    obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp h
    have mem := List.find?_some hg
    obtain ⟨d', hd', e⟩ := List.any_eq_true.mp mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    cases eq
    exact ⟨hr, List.mem_of_find?_eq_some hg, e.2 ▸ hd'⟩

theorem InUnit.scope (v : InUnit u sc) {src : NameScope} (hr : Home u r)
    (h : scopeOf sc r d = some src) : InUnit u src := by
  obtain ⟨⟨n, f⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hn, hf, hd⟩ := source hfind hr
  exact ⟨v.formed, hn, hf, hd⟩

theorem InUnit.binding (v : InUnit u sc) (hq : q ∈ sc.d.paths)
    (h : groupTarget sc pt s q = some (.binding r d)) : Home u r := by
  unfold groupTarget at h
  split at h
  next ref b cls he =>
    split at h
    · cases h; exact v.declaration (Or.inr hq) he
    · split at h <;> cases h
  · contradiction

theorem InUnit.member (v : InUnit u sc) {g : Modules.Generic} {src : NameScope}
    (hg : g ∈ sc.d.header.generics) (h : groupScope sc g = some (r, src)) : InUnit u src := by
  unfold groupScope at h
  split at h
  next path hp =>
    split at h
    next ref b hr =>
      split at h
      · obtain ⟨dst, he, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        have hq : path ∈ sc.d.paths := by
          simp only [Modules.DeclView.paths, List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_filterMap.mpr ⟨g, hg, hp⟩)))))
        have ht := v.path hq hr
        apply v.scope _ he
        cases r <;> exact ht
      · contradiction
    · contradiction
  · contradiction

private theorem inventory_member {name : String} {accept : Modules.DeclKind → Bool}
    {pr : Params} {l3 : L3Params} {src : NameScope}
    (hu : Modules.boundUnit p = .ok u) (hm : m ∈ u.modules)
    (h : inventoryScope pr l3 p m name accept = some src) :
    InUnit u src ∧ accept src.d.kind = true ∧
      src = NameScope.of pr l3 p src.m src.f src.d := by
  cases he : (Modules.inventory p m).find? (fun x => x.2.name == name && accept x.2.kind) with
  | none => simp [inventoryScope, he] at h
  | some pair =>
    rcases pair with ⟨file, decl⟩
    simp [inventoryScope, he] at h
    subst src
    have test := List.find?_some he
    have kind := (Bool.and_eq_true_iff.mp test).2
    have mem := List.mem_of_find?_eq_some he
    unfold Modules.inventory at mem
    obtain ⟨g, hg, hmap⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    obtain ⟨d', hd, eq⟩ := List.mem_map.mp hmap
    cases eq
    exact ⟨⟨hu, hm, hg, hd⟩, kind, rfl⟩

theorem InUnit.constant_decl (v : InUnit u sc) {src : NameScope}
    (h : (s, src) ∈ constantSources sc) :
    InUnit u src ∧ (src.d.kind == .constDecl) = true ∧
      src = NameScope.of sc.pr sc.l3 sc.p src.m src.f src.d := by
  obtain ⟨⟨i, st⟩, _, hr⟩ := List.mem_flatMap.mp h
  obtain ⟨pl, _, he⟩ := List.mem_filterMap.mp hr
  split at he
  next m name d hl =>
    obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.mp he
    cases eq
    exact inventory_member (accept := (· == .constDecl)) v.formed (v.look (Or.inl rfl) hl) ha
  · contradiction

theorem InUnit.constant (v : InUnit u sc) {src : NameScope}
    (h : (s, src) ∈ constantSources sc) : InUnit u src :=
  (v.constant_decl h).1

end Kernel.L3.Selection
