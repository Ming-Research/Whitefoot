module

import all Init.ShareCommon
public import Whitefoot.TypeProof.GraphPaths
public import Whitefoot.TypeProof.EntryRequests
public import Whitefoot.TypeProof.FullArguments
public import Whitefoot.TypeProof.ConstSources

/-! # Supplying occurrences in the written graph

The type argument reader supplies the semantic key. Root and token
indices select its source occurrence independently of that key. -/

@[expose] public section


namespace Kernel.L3.WrittenGraph

open Modules (Site TyW WTok)
open Discovery (mem_through mem_positions existsPair)
open ArgumentTable

variable {sc : NameScope} {s o : Site} {a : Argument} {root : Nat}

private theorem mem_rootPlaces :
    (s, a, o) ∈ rootPlaces sc root ↔ TypeAtRoot sc root s a o := by
  constructor
  · intro h
    obtain ⟨⟨pt, ts, parent⟩, hit, rows⟩ := mem_through.mp h
    obtain ⟨tok, range, row⟩ := List.mem_flatMap.mp rows
    have lt := List.mem_range.mp range
    change (s, a, o) ∈ tokenPlaces sc root pt parent tok (ts.drop tok) at row
    unfold tokenPlaces at row
    split at row
    · rename_i q n rest tail
      split at row
      · rename_i role
        split at row
        · rename_i items rem plain take
          try dsimp only at row
          split at row
          · rename_i id xs read
            obtain rfl := taken_count take
            simp only [List.mem_singleton, Prod.mk.injEq] at row
            obtain ⟨rfl, rfl, rfl⟩ := row
            refine ⟨pt, tok, q, items, id, xs, rfl, ?_, rfl⟩
            refine ⟨ts.take tok, rest, rem, ?_, ?_, role, plain, take, ?_⟩
            · rw [← tail, List.take_append_drop]
              exact hit
            · simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt lt)]
            · exact (FullArguments.reads.exactly _ _ _ _ _).mp read
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨pt, tok, q, items, id, xs, rfl, token, rfl⟩
    obtain ⟨pre, rest, rem, hit, size, role, plain, take, ex⟩ := token
    change pre.length = tok at size
    subst tok
    have read := (FullArguments.reads.exactly _ _ _ _ _).mpr ex
    apply mem_through.mpr
    refine ⟨(pt, pre ++ (.name q items.length :: rest), s), hit, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨pre.length, List.mem_range.mpr ?_, ?_⟩
    · simp
    · simp only [ArgumentPosition.site] at read
      simp only [List.drop_left, tokenPlaces, ite_eq_left role, plain, take, read,
        List.mem_singleton, ArgumentPosition.site]

private theorem type_root_lt (h : TypeAtRoot sc root s a o) : root < sc.d.constRoots.length := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, hit, _⟩, _⟩ := h
  exact (List.getElem?_eq_some_iff.mp hit).1

private theorem mem_renamePlaces {t : Site} {env : List Argument} {rows : List Place} :
    (s, a, o) ∈ renamePlaces t env rows ↔
      s = t ∧ ∃ parent b, (parent, b, o) ∈ rows ∧ substitute env b = some a := by
  let inputs := rows.map fun row => row.2.1
  let lookup := get none (compute none (Discovery.renameStep env) (order inputs))
  have atRow (p : Site) (b : Argument) (u : Site) (h : (p, b, u) ∈ rows) :
      lookup b = substitute env b :=
    Discovery.rename_lookup env inputs b (List.mem_map.mpr ⟨(p,b,u), h, rfl⟩)
  change (s, a, o) ∈ rows.filterMap (fun row =>
    (lookup row.2.1).map fun b => (t, b, row.2.2)) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, b, u⟩, h, eq⟩
    obtain ⟨c, hc, eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    exact ⟨rfl, p, b, h, (atRow p b u h).symm.trans hc⟩
  · rintro ⟨rfl, p, b, h, eq⟩
    exact ⟨(p, b, o), h, Option.map_eq_some_iff.mpr ⟨a, (atRow p b o h).trans eq, rfl⟩⟩

private theorem mem_memberPlaces :
    (s, a, o) ∈ memberPlaces sc ↔ MemberTypeAt sc s a o := by
  simp only [memberPlaces, mem_positions, mem_through, existsPair, mem_renamePlaces,
    mem_rootPlaces, MemberTypeAt]
  constructor
  · rintro ⟨gi, g, hg, r, src, hs, eq, parent, b, ⟨mi, mem, hm, pi, w, hw, atRoot⟩, sub⟩
    exact ⟨eq, gi, g, hg, r, src, hs, mi, mem, hm, pi, w, hw, parent, b, atRoot, sub⟩
  · rintro ⟨eq, gi, g, hg, r, src, hs, mi, mem, hm, pi, w, hw, parent, b, atRoot, sub⟩
    exact ⟨gi, g, hg, r, src, hs, eq, parent, b, ⟨mi, mem, hm, pi, w, hw, atRoot⟩, sub⟩

private theorem mem_places : (s, a, o) ∈ places sc ↔ ApplicationSite sc s a o := by
  have roots : (s, a, o) ∈ (List.range sc.d.constRoots.length).flatMap (rootPlaces sc) ↔
      ∃ i, TypeAtRoot sc i s a o := by
    simp only [List.mem_flatMap, List.mem_range, mem_rootPlaces]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, type_root_lt h, h⟩⟩
  simp only [places, List.mem_append, roots, mem_memberPlaces, ApplicationSite]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨t, b⟩, h, eq⟩
    cases eq
    rw [List.mem_append, Discovery.mem_calls FullArguments.reads,
      Discovery.mem_constructions FullArguments.reads] at h
    exact ⟨rfl, h⟩
  · rintro ⟨eq, h⟩
    refine ⟨(s, a), ?_, ?_⟩
    · rw [List.mem_append, Discovery.mem_calls FullArguments.reads,
        Discovery.mem_constructions FullArguments.reads]
      exact h
    · subst eq
      rfl

private theorem get_supplies (wanted : Argument) (xs : List Argument) (top : Argument)
    (h : top ∈ xs) :
    get false (compute false (suppliesStep wanted) (visitList xs [])) top = true ↔
      Walk (fun x y : Argument => y ∈ x.children ∧ y.kind = .fn) top wanted := by
  classical
  let reaches := fun a => Walk (fun x y : Argument => y ∈ x.children ∧ y.kind = .fn) a wanted
  let spec := fun a => decide (reaches a)
  have step : ∀ (a : Argument) (f : Argument → Bool), (∀ b ∈ a.children, f b = spec b) → suppliesStep wanted a f = spec a := by
    intro a f hf
    apply Bool.eq_iff_iff.mpr
    simp only [suppliesStep, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq, spec, reaches]
    constructor
    · rintro (rfl | ⟨b, hb, kind, yes⟩)
      · exact .refl _
      · rw [hf b hb] at yes
        exact .next _ _ _ ⟨hb, kind⟩ (of_decide_eq_true yes)
    · intro walk
      cases walk with
      | refl => exact .inl rfl
      | next _ b _ link rest =>
        exact .inr ⟨b, link.1, link.2, (hf b link.1).trans (decide_eq_true rest)⟩
  obtain ⟨ext, roots⟩ := visitList_ready xs [] .nil
  rw [get_compute false (suppliesStep wanted) spec step ext.ready top (roots h)]
  exact decide_eq_true_iff

private theorem mem_pick {hits : List Site} {P : Site → Prop} (h : ∀ u, u ∈ hits ↔ P u) :
    o ∈ (if hits.isEmpty then [s] else distinct hits) ↔ P o ∨ (o = s ∧ ¬ ∃ t, P t) := by
  cases hits with
  | nil =>
    have none (u : Site) : ¬ P u := fun pu => nomatch (h u).mpr pu
    rw [ite_eq_left (show ([] : List Site).isEmpty = true from rfl), List.mem_singleton]
    exact ⟨fun eq => .inr ⟨eq, fun ⟨t, pt⟩ => none t pt⟩,
      fun | .inl po => absurd po (none o) | .inr ⟨eq, _⟩ => eq⟩
  | cons t ts =>
    have pt : P t := (h t).mp List.mem_cons_self
    rw [ite_eq_right (show ¬ (t :: ts).isEmpty = true by simp), mem_distinct, h]
    exact ⟨.inl, fun | .inl po => po | .inr ⟨_, no⟩ => absurd ⟨t, pt⟩ no⟩

/-- Stated for any source list, so that the case analysis never
unfolds the source records the list was read from. -/
private theorem mem_origins_of {sources : List (Argument × Site)} {P : Site → Prop}
    (hit : ∀ u, (∃ top, (top, u) ∈ sources ∧
      Walk (fun x y : Argument => y ∈ x.children ∧ y.kind = .fn) top a) ↔ P u) :
    o ∈ origins sources s a ↔ P o ∨ (o = s ∧ ¬ ∃ t, P t) := by
  apply mem_pick
  intro u
  rw [← hit u, List.mem_filterMap]
  constructor
  · rintro ⟨⟨top, t⟩, h, yes⟩
    have inXs : top ∈ sources.map Prod.fst := List.mem_map.mpr ⟨(top, t), h, rfl⟩
    change (if get false (compute false (suppliesStep a) (visitList (sources.map Prod.fst) [])) top
      then some t else none) = some u at yes
    split at yes
    · rename_i ok
      cases yes
      exact ⟨top, h, (get_supplies a _ top inXs).mp ok⟩
    · cases yes
  · rintro ⟨top, h, walk⟩
    have inXs : top ∈ sources.map Prod.fst := List.mem_map.mpr ⟨(top, u), h, rfl⟩
    have ok := (get_supplies a (sources.map Prod.fst) top inXs).mpr walk
    refine ⟨(top, u), h, ?_⟩
    change (if get false (compute false (suppliesStep a) (visitList (sources.map Prod.fst) [])) top
      then some u else none) = some u
    rw [ite_eq_left ok]

theorem mem_origins :
    o ∈ origins (atKey (places sc) s) s a ↔ OriginFor sc s a o := by
  apply mem_origins_of
  intro u
  constructor
  · rintro ⟨top, h, walk⟩
    exact ⟨top, mem_places.mp (mem_atKey.mp h), walk⟩
  · rintro ⟨top, atTop, walk⟩
    exact ⟨top, mem_atKey.mpr (mem_places.mpr atTop), walk⟩

end Kernel.L3.WrittenGraph
