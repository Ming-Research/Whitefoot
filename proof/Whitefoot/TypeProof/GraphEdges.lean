module

import all Init.ShareCommon
public import Whitefoot.TypeProof.GraphSites

/-! # The written graph before instantiation

Only the final join requires a receiving template. In particular the
writer of a callback and the template that calls it need not coincide. -/

@[expose] public section


namespace Kernel.L3.WrittenGraph
open Modules (ModId Site DeclRef)
open ArgumentTable GeneratedProof

section Applications

variable {a b : Argument} {xs : List Argument}

private theorem children_ready (h : Ready xs) (ha : a ∈ xs) : a.children ⊆ xs := by
  induction h with
  | nil => cases ha
  | @cons x xs _ hc ih =>
    intro y hy
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc hy
    · exact ih ha hy

private theorem reaches (h : Ready xs) (sub : Subterm a b)
    (ha : a ∈ xs) (head : Head) (ys : List Argument) (eq : b = head.term ys) : b ∈ xs := by
  induction sub with
  | self => exact ha
  | nominal _ _ _ _ hx _ ih | function _ _ _ _ hx _ ih =>
    exact ih (children_ready h ha hx) eq
  | left _ _ _ z sub _ | right _ _ _ z sub _ =>
    subst z
    exact False.elim (no_const_app sub)

private theorem visitConst_source (c : CArg) (xs : List Argument) (h : b ∈ visitConst c xs) :
    b ∈ xs ∨ Subterm (.constant c) b := by
  induction c generalizing xs with
  | op o x y left right =>
    rw [visitConst] at h
    split at h
    · exact .inl h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr (.self _)
    rcases right _ h with h | sub
    · rcases left xs h with old | sub
      · exact .inl old
      · exact .inr (.left o x y b sub)
    · exact .inr (.right o x y b sub)
  | _ =>
    rw [visitConst] at h
    · split at h
      · exact .inl h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr (.self _)
      · exact .inl h
    all_goals simp

mutual
private theorem visit_source (a : Argument) (xs : List Argument) (h : b ∈ visit a xs) :
    b ∈ xs ∨ Subterm a b := by
  cases a with
  | constant c =>
    rw [visit_constant] at h
    exact visitConst_source c xs h
  | nominal d cs | function d cs =>
    rw [visit] at h
    split at h
    · exact .inl h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr (.self _)
    rcases visitList_source cs xs h with old | ⟨x, hx, sub⟩
    · exact .inl old
    · first
      | exact .inr (.nominal d cs x b hx sub)
      | exact .inr (.function d cs x b hx sub)
  | _ =>
    rw [visit] at h
    · split at h
      · exact .inl h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr (.self _)
      · exact .inl h
    all_goals simp

private theorem visitList_source (as xs : List Argument) (h : b ∈ visitList as xs) :
    b ∈ xs ∨ ∃ a ∈ as, Subterm a b := by
  cases as with
  | nil => exact .inl h
  | cons a as =>
    rw [visitList] at h
    rcases visitList_source as (visit a xs) h with first | ⟨x, hx, sub⟩
    · rcases visit_source a xs first with old | sub
      · exact .inl old
      · exact .inr ⟨a, List.mem_cons_self, sub⟩
    · exact .inr ⟨x, List.mem_cons_of_mem a hx, sub⟩
end

theorem mem_order (head : Head) (ys : List Argument) :
    head.term ys ∈ order xs ↔ ∃ a ∈ xs, Subterm a (head.term ys) := by
  constructor
  · intro h
    exact (visitList_source xs [] h).resolve_left (by simp)
  · rintro ⟨a, ha, sub⟩
    obtain ⟨ready, roots⟩ := order_ready xs
    exact reaches ready sub (roots ha) head ys rfl

private theorem application_eq {s t o u : Site} {r : DeclRef} {ys : List Argument} :
    application t u a = some ⟨r, ys, s, o⟩ ↔ t = s ∧ u = o ∧
      (a = .function r ys ∨ ∃ m n, r = .decl m n ∧ a = .nominal (.program m n) ys) := by
  cases a with
  | nominal id cs =>
    cases id <;> simp [application] <;> grind
  | _ => simp [application] <;> grind

private theorem mem_edgesAt {s : Site} {roots : List Argument} {rows : List (Argument × Site)}
    {e : Edge} : e ∈ edgesAt s roots rows ↔
      ∃ b ∈ order roots, ∃ u ∈ origins rows s b, application s u b = some e := by
  change e ∈ (order roots).flatMap (fun a => (origins rows s a).filterMap fun u =>
    application s u a) ↔ _
  rw [List.mem_flatMap]
  exact exists_congr fun _ => and_congr_right fun _ => List.mem_filterMap

theorem mem_edgesOf {sc : NameScope} {s o : Site} {r : DeclRef} {ys : List Argument} :
    ⟨r, ys, s, o⟩ ∈ edgesOf sc ↔ WrittenAt sc s o r ys := by
  let us := Discovery.uses FullArguments.read sc
  have useAt (a : Argument) : a ∈ atKey us s ↔ Use sc s a :=
    mem_atKey.trans (Discovery.mem_uses FullArguments.reads)
  constructor
  · intro edge
    obtain ⟨⟨t, roots⟩, hg, ha⟩ := List.mem_flatMap.mp edge
    obtain ⟨_, rfl⟩ := mem_groups.mp hg
    obtain ⟨b, hb, u, hu, eq⟩ := mem_edgesAt.mp ha
    obtain ⟨rfl, rfl, source⟩ := application_eq.mp eq
    rcases source with rfl | ⟨m, n, rfl, rfl⟩
    · obtain ⟨a, ha, sub⟩ := (mem_order (.function r) ys).mp hb
      exact ⟨a, (useAt a).mp ha, .inl ⟨sub, mem_origins.mp hu⟩⟩
    · obtain ⟨a, ha, sub⟩ := (mem_order (.nominal (.program m n)) ys).mp hb
      exact ⟨a, (useAt a).mp ha, .inr ⟨m, n, rfl, sub, mem_origins.mp hu⟩⟩
  · rintro ⟨a, ha, sub⟩
    have hx := (useAt a).mpr ha
    have key : s ∈ us.map Prod.fst := List.mem_map.mpr ⟨(s, a), mem_atKey.mp hx, rfl⟩
    refine List.mem_flatMap.mpr ⟨(s, atKey us s), mem_groups.mpr ⟨key, rfl⟩, mem_edgesAt.mpr ?_⟩
    rcases sub with ⟨h, ho⟩ | ⟨m, n, rfl, h, ho⟩
    · exact ⟨_, (mem_order (.function r) ys).mpr ⟨a, hx, h⟩, o, mem_origins.mpr ho, rfl⟩
    · exact ⟨_, (mem_order (.nominal (.program m n)) ys).mpr ⟨a, hx, h⟩, o, mem_origins.mpr ho, rfl⟩

end Applications

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {ms : List ModId}
  {r dst : DeclRef} {sc : NameScope} {s : Site} {xs : List Argument}

theorem mem_templates_of (hr : ScopeOf pr l3 p r sc) (hm : sc.m ∈ ms) :
    (r, sc) ∈ templates pr l3 p ms := by
  obtain ⟨m, _, f, d, hd, hk, rfl, rfl⟩ := hr
  simp only [templates, List.mem_flatMap, List.mem_filterMap]
  exact ⟨m, hm, (f, d), hd, by simp [hk]⟩

/-- Exact when the selected modules belong to the unit. -/
theorem mem_templates (sub : ∀ n ∈ ms, n ∈ p.unitModules) :
    (r, sc) ∈ templates pr l3 p ms ↔ ScopeOf pr l3 p r sc ∧ sc.m ∈ ms := by
  refine ⟨fun h => ?_, fun ⟨hr, hm⟩ => mem_templates_of hr hm⟩
  simp only [templates, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨m, hms, ⟨f, d⟩, hd, h⟩ := h
  try dsimp only at h
  split at h
  · rename_i hk
    cases h
    exact ⟨⟨m, sub m hms, f, d, hd, hk, rfl, rfl⟩, hms⟩
  · contradiction

theorem mem_writes_of {o : Site} (hr : ScopeOf pr l3 p r sc) (hm : sc.m ∈ ms)
    (hw : WrittenAt sc s o dst xs) :
    ((r, sc), ⟨dst, xs, s, o⟩) ∈ writes (templates pr l3 p ms) :=
  List.mem_flatMap.mpr ⟨(r, sc), mem_templates_of hr hm,
    List.mem_map.mpr ⟨_, mem_edgesOf.mpr hw, rfl⟩⟩

theorem mem_writes {o : Site} (sub : ∀ n ∈ ms, n ∈ p.unitModules) :
    ((r, sc), ⟨dst, xs, s, o⟩) ∈ writes (templates pr l3 p ms) ↔
    ScopeOf pr l3 p r sc ∧ sc.m ∈ ms ∧ WrittenAt sc s o dst xs := by
  constructor
  · intro h
    obtain ⟨t, ht, mapped⟩ := List.mem_flatMap.mp h
    obtain ⟨e, he, eq⟩ := List.mem_map.mp mapped
    cases eq
    exact ⟨((mem_templates sub).mp ht).1, ((mem_templates sub).mp ht).2, mem_edgesOf.mp he⟩
  · rintro ⟨hr, hm, hw⟩
    exact mem_writes_of hr hm hw

private theorem mem_slots {w : WrittenUse} {j : Nat} {a : Argument} {ws : List WrittenUse} :
    (w, j, a) ∈ slots ws ↔ w ∈ ws ∧ actual w.2.args .fn j = some a := by
  simp only [slots, List.mem_flatMap, Discovery.mem_positions, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hw, _, _, ha, rfl, rfl, rfl⟩
    exact ⟨hw, ha⟩
  · rintro ⟨hw, ha⟩
    exact ⟨w, hw, j, a, ha, rfl, rfl, rfl⟩

abbrev entries (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (ms : List ModId) :=
  slots (writes (templates pr l3 p ms))

def Link (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (ms : List ModId) (x y : Slot) : Prop :=
  (x, y) ∈ forwardsTo (entries pr l3 p ms)

private theorem propagate {owner : NameScope} {origin : Site} {a : Argument} {x y : Slot}
    (sub : ∀ n ∈ ms, n ∈ p.unitModules) (path : Walk (Link pr l3 p ms) x y)
    (hx : Supplies pr l3 p ms x.1 x.2 owner origin a) :
    Supplies pr l3 p ms y.1 y.2 owner origin a := by
  induction path with
  | refl => exact hx
  | next x y z edge _ ih =>
    obtain ⟨⟨⟨⟨r, sc⟩, ⟨dst, xs, s, o⟩⟩, j, b⟩, hs, eq⟩ := List.mem_filterMap.mp edge
    obtain ⟨hw, ha⟩ := mem_slots.mp hs
    obtain ⟨hr, hm, he⟩ := (mem_writes sub).mp hw
    cases b with
    | fnParam k =>
      cases eq
      exact ih (.forward r sc s dst xs j k owner origin a hr hm
        (written_iff_located.mpr ⟨o, he⟩) ha hx)
    | _ => cases eq

private theorem seed_supply {x : Slot} {f : DeclRef} {ys : List Argument}
    (sub : ∀ n ∈ ms, n ∈ p.unitModules) (h : (x, sc, s, f, ys) ∈ seeds (entries pr l3 p ms)) :
    Supplies pr l3 p ms x.1 x.2 sc s (.function f ys) := by
  obtain ⟨⟨⟨⟨r, owner⟩, ⟨dst, xs, parent, origin⟩⟩, j, b⟩, hs, eq⟩ := List.mem_filterMap.mp h
  obtain ⟨hw, ha⟩ := mem_slots.mp hs
  obtain ⟨hr, hm, he⟩ := (mem_writes sub).mp hw
  cases b with
  | function =>
    cases eq
    exact .binds _ _ _ _ _ _ _ _ hr hm ⟨parent, he⟩ ha
  | _ => cases eq

/-- Every derivation starts with a written function actual, then follows
zero or more forwarding steps. The origin is unchanged throughout. -/
theorem supply_origin {j : Nat} {a : Argument} (h : Supplies pr l3 p ms r j sc s a) :
    ∃ x f ys, a = .function f ys ∧
      (x, sc, s, f, ys) ∈ seeds (slots (writes (templates pr l3 p ms))) ∧
      Walk (fun u v => (u, v) ∈ forwardsTo (slots (writes (templates pr l3 p ms)))) x (r, j) := by
  induction h with
  | binds r sc s dst xs j f ys hr hm hw ha =>
    obtain ⟨parent, located⟩ := hw
    exact ⟨(dst, j), f, ys, rfl, List.mem_filterMap.mpr
      ⟨(((r, sc), ⟨dst, xs, parent, s⟩), j, .function f ys),
        mem_slots.mpr ⟨mem_writes_of hr hm located, ha⟩, rfl⟩, .refl _⟩
  | forward r sc s dst xs j k owner origin a hr hm hw ha _ ih =>
    obtain ⟨x, f, ys, eq, seed, path⟩ := ih
    obtain ⟨o, located⟩ := written_iff_located.mp hw
    refine ⟨x, f, ys, eq, seed, joinWalk path (.next _ _ _ ?_ (.refl _))⟩
    exact List.mem_filterMap.mpr ⟨(((r, sc), ⟨dst, xs, s, o⟩), j, .fnParam k),
      mem_slots.mpr ⟨mem_writes_of hr hm located, ha⟩, rfl⟩

theorem mem_supplies {qs : List Slot} {j : Nat} (sub : ∀ n ∈ ms, n ∈ p.unitModules) :
    ((r, j), sc, s, dst, xs) ∈ supplies (writes (templates pr l3 p ms)) qs ↔
      (r, j) ∈ qs ∧ Supplies pr l3 p ms r j sc s (.function dst xs) := by
  have spec (x : Slot) := paths_spec (q := (r, j)) (route := fun _ _ => True) qs
    (es := forwardsTo (entries pr l3 p ms)) (arc := Link pr l3 p ms)
    (fun _ _ => Iff.rfl) trivial (fun _ _ _ _ _ => trivial) x
  constructor
  · intro h
    obtain ⟨⟨⟨q, x⟩, path⟩, hp, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp hs
    cases eq
    obtain ⟨hq, walk, _⟩ := (spec x).1 path hp
    exact ⟨hq, propagate sub walk (seed_supply sub (mem_atKey.mp hb))⟩
  · rintro ⟨hq, h⟩
    obtain ⟨x, f, ys, eq, seed, walk⟩ := supply_origin h
    cases eq
    obtain ⟨path, hp⟩ := (spec x).2 hq walk
    exact List.mem_flatMap.mpr ⟨(((r, j), x), path), hp,
      List.mem_map.mpr ⟨_, mem_atKey.mpr seed, rfl⟩⟩

private theorem mem_calls {j : Nat} (sub : ∀ n ∈ ms, n ∈ p.unitModules) :
    ((r, j), s) ∈ calls (templates pr l3 p ms) ↔
      ∃ sc, ScopeOf pr l3 p r sc ∧ sc.m ∈ ms ∧ Call sc s (.fnParam j) := by
  constructor
  · intro h
    obtain ⟨⟨d, sc⟩, ht, hc⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨t, a⟩, written, eq⟩ := List.mem_filterMap.mp hc
    cases a with
    | fnParam =>
      cases eq
      exact ⟨sc, ((mem_templates sub).mp ht).1, ((mem_templates sub).mp ht).2,
        (Discovery.mem_calls FullArguments.reads).mp written⟩
    | _ => cases eq
  · rintro ⟨sc, hr, hm, hc⟩
    exact List.mem_flatMap.mpr ⟨(r, sc), mem_templates_of hr hm, List.mem_filterMap.mpr
      ⟨(s, .fnParam j), (Discovery.mem_calls FullArguments.reads).mpr hc, rfl⟩⟩

private theorem mem_requests {origin : Site} {owner : NameScope} (sub : ∀ n ∈ ms, n ∈ p.unitModules) :
    ⟨r, s, owner, origin, dst, xs⟩ ∈ requests (templates pr l3 p ms) ↔
    ∃ src, ScopeOf pr l3 p r src ∧ src.m ∈ ms ∧
      ((owner = src ∧ WrittenAt src s origin dst xs) ∨
        ∃ j, Call src s (.fnParam j) ∧ Supplies pr l3 p ms r j owner origin (.function dst xs)) := by
  constructor
  · intro h
    rcases List.mem_append.mp h with direct | via
    · obtain ⟨⟨⟨d, sc⟩, ⟨t, ys, o, u⟩⟩, hw, eq⟩ := List.mem_map.mp direct
      cases eq
      obtain ⟨hr, hm, he⟩ := (mem_writes sub).mp hw
      exact ⟨_, hr, hm, .inl ⟨rfl, he⟩⟩
    · obtain ⟨⟨⟨d, j⟩, t⟩, hc, hb⟩ := List.mem_flatMap.mp via
      obtain ⟨⟨sc, o, f, ys⟩, hs, eq⟩ := List.mem_map.mp hb
      cases eq
      obtain ⟨src, hr, hm, hcall⟩ := (mem_calls sub).mp hc
      exact ⟨src, hr, hm, .inr ⟨j, hcall, ((mem_supplies sub).mp (mem_atKey.mp hs)).2⟩⟩
  · rintro ⟨src, hr, hm, (⟨sameScope, hw⟩ | ⟨j, hc, hs⟩)⟩
    · subst owner
      exact List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨((r, src), ⟨dst, xs, s, origin⟩), mem_writes_of hr hm hw, rfl⟩))
    · have hcall := (mem_calls sub).mpr ⟨src, hr, hm, hc⟩
      refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨((r,j), s), hcall, ?_⟩))
      exact List.mem_map.mpr ⟨(owner, origin, dst, xs),
        mem_atKey.mpr ((mem_supplies sub).mpr ⟨List.mem_map.mpr ⟨_, hcall, rfl⟩, hs⟩), rfl⟩

/-- Exact for every selection of unit modules, without any formation premise. -/
theorem mem_build {e : Dependency} (sub : ∀ n ∈ ms, n ∈ p.unitModules) :
    e ∈ build pr l3 p ms ↔ DependencyIn pr l3 p ms e := by
  obtain ⟨r, dst, s, origin, xs, owner, receiver⟩ := e
  constructor
  · intro h
    obtain ⟨⟨d, t, sc, o, f, ys⟩, hreq, hrecv⟩ := List.mem_flatMap.mp h
    obtain ⟨recv, hr, eq⟩ := List.mem_map.mp hrecv
    cases eq
    obtain ⟨src, hsrc, hmod, he⟩ := (mem_requests sub).mp hreq
    obtain ⟨hd, hm⟩ := (mem_templates sub).mp (mem_atKey.mp hr)
    exact ⟨src, hsrc, hd, hmod, hm, he⟩
  · rintro ⟨src, hsrc, hd, hmod, hm, he⟩
    exact List.mem_flatMap.mpr ⟨⟨r, s, owner, origin, dst, xs⟩,
      (mem_requests sub).mpr ⟨src, hsrc, hmod, he⟩,
      List.mem_map.mpr ⟨receiver, mem_atKey.mpr (mem_templates_of hd hm), rfl⟩⟩

end Kernel.L3.WrittenGraph
