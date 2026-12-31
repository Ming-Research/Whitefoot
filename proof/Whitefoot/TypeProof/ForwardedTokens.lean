module

public import Whitefoot.TypeProof.ModuleResolution
public import Whitefoot.TypeProof.SelectedItems

/-! # The written kinds of forwarded arguments

An introduction compares spellings. The source format also distinguishes
a type token from a constant expression of the same spelling. The first
token of a reconstructed root may be synthetic, so inspect its tail. -/

@[expose] public section


namespace Kernel.L3.ForwardedTokens

open Modules (DeclView WTok TyW Param)
open SourceRecord

def Tagged (w : TyW) : Prop := ∀ t ∈ w, SourceToken t

variable {w : TyW} {d : DeclView}

theorem Tagged.tail (h : Tagged w) : Tagged w.tail := by
  cases w with
  | nil => exact h
  | cons _ _ => exact fun t m => h t (List.mem_cons_of_mem _ m)

private theorem item_tags {xs : List TyW} (h : items xs = true) : Tagged xs.flatten := by
  intro t mem
  obtain ⟨x, hx, ht⟩ := List.mem_flatten.mp mem
  exact arguments_tokens (List.all_eq_true.mp h x hx) t ht

private theorem header_tags {r : ConstRoot} (hd : shape d = true) (mem : r ∈ d.constHeader) :
    Tagged r.2.1.tail := by
  simp only [shape, Bool.and_eq_true, and_assoc] at hd
  obtain ⟨gens, sig, members, fields, con, _, bind, _⟩ := hd
  simp only [DeclView.constHeader, DeclView.constHeaderPrefix, List.mem_append] at mem
  rcases mem with ((((b | ps) | sigs) | fs) | ct)
  · obtain ⟨⟨q, xs⟩, hx, rfl⟩ := List.mem_map.mp b
    have eq : d.bindsTo = some (q, xs) := by simpa using hx
    simp only [eq, Option.all_some, Bool.and_eq_true] at bind
    exact item_tags bind.2
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ps
    exact Tagged.tail (signature_tokens sig hp)
  · obtain ⟨⟨site, p, flag⟩, hp, rfl⟩ := List.mem_map.mp sigs
    simp only [DeclView.signatureTypeRoots, List.mem_append] at hp
    rcases hp with formal | member
    · obtain ⟨sub, hs, h⟩ := List.mem_flatMap.mp formal
      obtain ⟨g, hg, found⟩ := List.mem_filterMap.mp hs
      apply Tagged.tail
      refine signature_tokens (p := p) (Resolution.formal_ok (generic_ok gens hg) found) ?_
      simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at h ⊢
      grind
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp member
      apply Tagged.tail
      refine signature_tokens (p := p) (List.all_eq_true.mp members a ha) ?_
      simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at h ⊢
      grind
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp fs
    exact Tagged.tail (typeTokens_tokens (List.all_eq_true.mp fields f hf))
  · split at ct <;> try contradiction
    rename_i nonempty
    cases List.mem_singleton.mp ct
    split at con
    · exact Tagged.tail (typeTokens_tokens (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp con).1).2)
    · exact (nonempty (Bool.and_eq_true_iff.mp con).1).elim

private theorem application_tags {r : ConstRoot} (hd : shape d = true) (mem : r ∈ d.applicationRoots) :
    Tagged r.2.1.tail := by
  have raw := hd
  simp only [shape, Bool.and_eq_true, and_assoc] at hd
  obtain ⟨_, _, _, _, _, _, _, entries, calls, stmts⟩ := hd
  simp only [DeclView.applicationRoots, List.mem_append] at mem
  rcases mem with (((init | call) | destr) | entry)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp init
    exact item_tags (Resolution.call_shape raw hc).2
  · obtain ⟨⟨i, c⟩, hc, hm⟩ := List.mem_flatMap.mp call
    have ok := List.all_eq_true.mp calls (i, c) hc
    simp only [Bool.and_eq_true] at ok
    try dsimp only at hm
    rcases List.mem_append.mp hm with h | h
    · split at h <;> try contradiction
      obtain rfl := List.mem_singleton.mp h
      exact item_tags ok.2
    · split at h <;> try contradiction
      obtain rfl := List.mem_singleton.mp h
      exact item_tags ok.1.2
  · obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp destr
    have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts st (List.of_mem_zip hi).2)).2
    try dsimp only at hr
    split at hr <;> try contradiction
    rename_i q args _ _ _ _ eq
    obtain rfl := List.mem_singleton.mp hr
    simp only [eq, Bool.and_eq_true, List.isEmpty_iff] at ok
    change Tagged args.flatten
    simp [ok.2, Tagged]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp entry
    exact item_tags (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries e he)).2

private theorem root_tags {r : ConstRoot} (hd : shape d = true) (mem : r ∈ d.constRoots) :
    Tagged r.2.1.tail := by
  simp only [DeclView.constRoots, List.mem_append] at mem
  rcases mem with ((header | app) | generic) | suffix
  · exact header_tags hd header
  · exact application_tags hd app
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp generic
    obtain ⟨hm, hc⟩ := List.mem_filter.mp hg
    simp only [shape, Bool.and_eq_true, and_assoc] at hd
    exact Tagged.tail (typeTokens_tokens (Resolution.generic_const_ok (generic_ok hd.1 hm) (eq_of_beq hc)))
  · obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp suffix
    obtain ⟨atom, ha, eq⟩ := List.mem_filterMap.mp hr
    simp only [shape, Bool.and_eq_true, and_assoc] at hd
    obtain ⟨_, _, _, _, _, _, _, _, _, stmts⟩ := hd
    have ok := List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts st (List.of_mem_zip hi).2)).1 atom ha
    cases atom <;> try contradiction
    dsimp only at eq
    split at eq <;> cases eq
    change literal _ _ = true at ok
    unfold literal at ok
    split at ok <;> first | contradiction | simp [Tagged]

/-! ## Recovering each binder from its spelling -/

private theorem upper_start {b : Nat} (h : 65 ≤ b ∧ b ≤ 90) (rest : Bytes) :
    formAt 0 (b :: rest) = .token .upper (spanWhile isUpperCont rest + 1) := by
  have ascii : b < 128 := by omega
  have ctrl : isControl b = false := by simp [isControl]; omega
  have low : isLowerByte b = false := by simp [isLowerByte]; omega
  have up : isUpperByte b = true := by simp [isUpperByte]; omega
  simp [formAt, utf8Length, ascii, ctrl, low, up, show b ≠ 47 by omega,
    show b ≠ 32 by omega, show b ≠ 10 by omega]

/-- An IDENT is no TYPEID. -/
theorem ident_kind {n : String} (h : token [.ident] n = true) :
    Modules.isTypeId n = false := by
  cases chars : n.toList with
  | nil => simp [Modules.isTypeId, chars]
  | cons c cs =>
    simp only [Modules.isTypeId, chars, List.head?_cons]
    cases hc : c.isUpper with
    | false => rfl
    | true =>
      have range : 65 ≤ c.toNat ∧ c.toNat ≤ 90 := by
        simp only [Char.isUpper, decide_eq_true_eq] at hc
        exact hc
      simp only [token, formSegment, bytesOf, chars, List.map_cons, List.length_cons, formTokens,
        upper_start range] at h
      split at h <;> try contradiction
      rename_i t e
      split at e <;> try contradiction
      cases e
      exact (Bool.false_ne_true (Bool.and_eq_true_iff.mp h).2).elim

private theorem binder {n : String} (h : Tagged w) (name : itemName w = some n) :
    w = binderItem n := by
  unfold itemName at name
  split at name <;> try contradiction
  · rename_i q
    have valid : typePath q = true := h _ List.mem_cons_self
    have single : q = ⟨.here, [n]⟩ := by
      rcases q with ⟨root, comps⟩
      unfold Modules.Path.single? at name
      split at name <;> cases name
      rename_i hr hc
      change root = .here at hr
      change comps = [n] at hc
      rw [hr, hc]
    subst q
    have upper : Modules.isTypeId n = true := (Bool.and_eq_true_iff.mp valid).2
    simp [binderItem, upper]
  · cases name
    have valid : constArgument { left := .name n } = true := h _ List.mem_cons_self
    have lower := ident_kind (n := n) (Bool.and_eq_true_iff.mp valid).1
    simp [binderItem, lower]

theorem ordered {r : ConstRoot} {args : List TyW} {names : List String}
    (hd : shape d = true) (mem : r ∈ d.constRoots)
    (sub : args.flatten ⊆ r.2.1.tail) (eq : names.map some = args.map itemName) :
    args = names.map binderItem := by
  have tags := root_tags hd mem
  induction names generalizing args with
  | nil => simpa using eq.symm
  | cons n ns ih =>
    cases args with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨head, tail⟩ := List.cons.inj eq
      rw [List.map_cons]
      congr 1
      · exact binder (fun t ht => tags t (sub (List.mem_append_left ws.flatten ht))) head.symm
      · exact ih (fun _ ht => sub (List.mem_append_right w ht)) tail

end Kernel.L3.ForwardedTokens
