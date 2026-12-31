module

public import Whitefoot.TypeProof.ArgumentRoots

/-! # The judgment of each written argument row

Recover each row from the declaration that contains it. The same tokens
can be subject to different placement rules as a parameter, a group
qualifier and a trailing argument. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (DeclView Site TyW WTok)
open SourceRecord

variable {d : DeclView} {pt : Point} {w : TyW} {s : Site}

inductive WrittenRow (d : DeclView) : Point → TyW → Site → Prop where
  | header {w : TyW} {s : Site} : (none, w, s) ∈ headerTypes d → WrittenRow d none w s
  | generic (g : Modules.Generic) : g ∈ d.header.generics.filter (·.kind == "const") →
      WrittenRow d none g.ty d.site
  | actual {pt : Point} {w : TyW} {s : Site} {ws : List TyW} :
      Actuals d pt s ws → w ∈ ws → WrittenRow d pt w s
  | qualifier (e : Modules.BindEntry) {w : TyW} : e ∈ d.entries → w ∈ e.qualifier →
      WrittenRow d none w e.site
  | keyword {pt : Point} {kw : String} {s : Site} : Slice d pt s [.prim kw] → (primTy kw).isSome = true →
      WrittenRow d pt [.prim kw] s
  | identity {pt : Point} {q : Modules.Path} {s : Site} : Slice d pt s [.name q 0] →
      WrittenRow d pt [.name q 0] s

private theorem signature_row {sig : Modules.FnSigW}
    (mem : w ∈ signatureTypes sig)
    (sub : (s = d.site ∧ sig ∈ d.header.generics.filterMap (·.fnSig)) ∨
      ∃ m ∈ d.members, s = m.site ∧ sig = m.sig) : WrittenRow d none w s := by
  obtain ⟨p, pos, rfl⟩ := List.mem_map.mp mem
  obtain ⟨result, hit⟩ : ∃ result, (s, p, result) ∈
      (sig.params.map fun x => (s, x, false)) ++ (sig.results.map fun x => (s, x, true)) := by
    rcases List.mem_append.mp pos with hp | hp
    · exact ⟨false, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
    · exact ⟨true, List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
  apply WrittenRow.header
  simp only [headerTypes, List.mem_append]
  refine .inl (.inl (.inr (List.mem_map.mpr ⟨(s, p, result), ?_, rfl⟩)))
  rw [DeclView.signatureTypeRoots, List.mem_append]
  rcases sub with ⟨rfl, hs⟩ | ⟨m, hm, rfl, rfl⟩
  · exact .inl (List.mem_flatMap.mpr ⟨sig, hs, hit⟩)
  · exact .inr (List.mem_flatMap.mpr ⟨m, hm, hit⟩)

private theorem type_row (hd : shape d = true)
    (row : (pt, w, s) ∈ d.writtenTypes) : WrittenRow d pt w s := by
  have written := type_written row
  simp only [DeclView.writtenTypes, List.mem_append] at row
  rcases row with (((((params | generic) | field) | constant) | stmt) | call)
  · obtain ⟨p, hp, eq⟩ := List.mem_map.mp params
    cases eq
    apply WrittenRow.header
    simp only [headerTypes, List.mem_append]
    exact .inl (.inl (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  · obtain ⟨g, hg, eq⟩ := List.mem_map.mp generic
    cases eq
    exact .generic g hg
  · obtain ⟨f, hf, eq⟩ := List.mem_map.mp field
    cases eq
    apply WrittenRow.header
    simp only [headerTypes, List.mem_append]
    exact .inl (.inr (List.mem_map.mpr ⟨f, hf, rfl⟩))
  · have hit := constant
    split at hit <;> try contradiction
    cases List.mem_singleton.mp hit
    apply WrittenRow.header
    exact List.mem_append_right _ constant
  · obtain ⟨⟨i, st⟩, hi, inside⟩ := List.mem_flatMap.mp stmt
    simp only [shape, Bool.and_eq_true, and_assoc] at hd
    obtain ⟨_, _, _, _, _, _, _, _, _, stmts⟩ := hd
    have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts st (List.of_mem_zip hi).2)
    rcases List.mem_append.mp inside with suffix | destr
    · have src := Slice.literal written rfl (List.mem_flatMap.mpr ⟨(i, st), hi, suffix⟩)
      obtain ⟨atom, ha, found⟩ := List.mem_filterMap.mp suffix
      have valid := List.all_eq_true.mp ok.1 atom ha
      cases atom <;> try contradiction
      dsimp only at found
      split at found <;> cases found
      rename_i nonempty
      change literal _ _ = true at valid
      unfold literal at valid
      split at valid
      · exact (nonempty rfl).elim
      · rename_i kw
        apply WrittenRow.keyword src
        cases hit : primTy kw with
        | none => rw [hit] at valid; cases valid
        | some => rfl
      · exact .identity src
      · contradiction
    · dsimp only at destr
      split at destr <;> try contradiction
      rename_i q args _ _ _ _ kind
      have empty := ok.2
      simp only [kind, Bool.and_eq_true, List.isEmpty_iff] at empty
      simp [empty.2] at destr
  · obtain ⟨⟨i, c⟩, hc, args⟩ := List.mem_flatMap.mp call
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp args
    cases eq
    rcases List.mem_append.mp hv with h | h
    · exact .actual (.call i c hc (.inl rfl)) h
    · exact .actual (.call i c hc (.inr rfl)) h

theorem written_row (hd : shape d = true)
    (row : (pt, w, s) ∈ expansionItems d) : WrittenRow d pt w s := by
  simp only [expansionItems, nonInitializerItems, List.mem_append] at row
  rcases row with (((((ty | formal) | member) | entry) | binding) | init)
  · exact type_row hd ty
  · obtain ⟨v, hv, eq⟩ := List.mem_map.mp formal
    cases eq
    obtain ⟨sig, hs, pos⟩ := List.mem_flatMap.mp hv
    exact signature_row pos (.inl ⟨rfl, hs⟩)
  · obtain ⟨m, hm, types⟩ := List.mem_flatMap.mp member
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp types
    cases eq
    exact signature_row hv (.inr ⟨m, hm, rfl, rfl⟩)
  · obtain ⟨e, he, args⟩ := List.mem_flatMap.mp entry
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp args
    cases eq
    rcases List.mem_append.mp hv with h | h
    · exact .qualifier e he h
    · exact .actual (.binding (.inr ⟨e, he, rfl, rfl⟩)) h
  · obtain ⟨v, hv, eq⟩ := List.mem_map.mp binding
    cases eq
    cases app : d.bindsTo with
    | none => simp [app] at hv
    | some pair =>
      obtain ⟨q, ws⟩ := pair
      exact .actual (.binding (.inl ⟨rfl, q, app⟩)) (by simpa [app] using hv)
  · obtain ⟨c, hc, args⟩ := List.mem_flatMap.mp init
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp args
    cases eq
    exact .actual (.initializer c hc) hv

end Kernel.L3.ArgumentExpansion
