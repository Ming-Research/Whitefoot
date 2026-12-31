module

public import Whitefoot.TypeProof.ArgumentPositions

/-! # Written rows for the roots of the application walk

A binding header precedes the declaration's type roots. A const
parameter type follows the applications. Both offsets matter when a
record has a binding and a type at the same site. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (DeclView Site TyW WTok Param)
open SourceRecord

variable {d : DeclView} {pt : Point} {s : Site} {w : TyW} {row : ConstRoot}

def bindingHeader (d : DeclView) :=
  d.bindsTo.toList.map fun (q, args) => appRoot none d.site (WTok.name q) args

def headerTypes (d : DeclView) : List ConstRoot :=
  ((d.header.params ++ d.header.results).map fun p => (none, p.ty, d.site)) ++
  (d.signatureTypeRoots.map fun (site, p, _) => (none, p.ty, site)) ++
  d.fields.map (fun f => (none, f.ty, f.site)) ++
  (if d.constTy.isEmpty then [] else [(none, d.constTy, d.site)])

theorem header_eq (d : DeclView) : d.constHeader = bindingHeader d ++ headerTypes d := by
  simp only [DeclView.constHeader, DeclView.constHeaderPrefix, headerTypes, bindingHeader,
    List.append_assoc]

private theorem nonbinding (d : DeclView) {i : Nat} (h : (bindingHeader d).length ≤ i) :
    i ≠ 0 ∨ d.bindsTo = none := by
  cases eq : d.bindsTo with
  | none => exact .inr rfl
  | some pair =>
    simp only [bindingHeader, eq, Option.toList_some, List.length_map, List.length_cons,
      List.length_nil] at h
    exact .inl (by omega)

theorem header_at (mem : row ∈ headerTypes d) :
    ∃ i, d.constRoots[i]? = some row ∧ d.isTypeRoot i = true ∧ (i ≠ 0 ∨ d.bindsTo = none) := by
  obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp mem
  let i := (bindingHeader d).length + j
  have here : d.constHeader[i]? = some row := by
    rw [header_eq, List.getElem?_append_right (by unfold i; omega)]
    simpa [i] using get
  have bound := (List.getElem?_eq_some_iff.mp here).1
  refine ⟨i, ?_, DeclView.isTypeRoot_of_header bound, nonbinding d (by unfold i; omega)⟩
  rw [DeclView.constRoots, List.append_assoc, List.append_assoc d.constHeader,
    List.getElem?_append_left bound]
  exact here

theorem generic_at (mem : row ∈ (d.header.generics.filter (·.kind == "const")).map
    fun g => ((none : Point), g.ty, d.site)) :
    ∃ i, d.constRoots[i]? = some row ∧ d.isTypeRoot i = true ∧ (i ≠ 0 ∨ d.bindsTo = none) := by
  obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp mem
  let i := (d.constHeader ++ d.applicationRoots).length + j
  have lt : d.constHeader.length + d.applicationRoots.length ≤ i := by
    simp only [i, List.length_append]; omega
  refine ⟨i, ?_, ?_, nonbinding d ?_⟩
  · unfold i
    rw [DeclView.constRoots, List.append_assoc (d.constHeader ++ d.applicationRoots),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]
    exact get
  · simp [DeclView.isTypeRoot, lt]
  · rw [header_eq, List.length_append] at lt
    omega

/-- A type row is either a complete argument or the contiguous
reference spelling followed by a complete argument. -/
def TypeRowShape (w : TyW) : Prop :=
  arguments 1 w = true ∨ ∃ ts, w = .run :: ts ∧ arguments 1 ts = true

theorem argument_of_type (ok : typeTokens w = true) : arguments 1 w = true := by
  cases w with
  | nil => contradiction
  | cons tok rest =>
    cases tok <;> simp only [typeTokens, arguments, Nat.zero_add] at ok ⊢ <;>
      first | contradiction | exact ok

theorem signature_shape {ps rs : List Param} {p : Param}
    (ok : signature ps rs = true) (mem : p ∈ ps ++ rs) : TypeRowShape p.ty := by
  obtain ⟨pars, results⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  rcases List.mem_append.mp mem with hp | hr
  · have good := List.all_eq_true.mp pars p hp
    unfold parameter at good
    split at good
    · rename_i ts eq
      exact .inr ⟨ts, eq, argument_of_type (Bool.and_eq_true_iff.mp good).2⟩
    · exact .inl (argument_of_type (Bool.and_eq_true_iff.mp good).2)
  · exact .inl (argument_of_type (Bool.and_eq_true_iff.mp (List.all_eq_true.mp results p hr)).2)

theorem type_written (mem : row ∈ d.writtenTypes) : row ∈ expansionItems d :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ mem))))

theorem header_row (hd : shape d = true) (mem : row ∈ headerTypes d) :
    row ∈ expansionItems d ∧ TypeRowShape row.2.1 := by
  simp only [shape, Bool.and_eq_true, and_assoc] at hd
  obtain ⟨gens, sig, members, fields, con, _⟩ := hd
  simp only [headerTypes, List.mem_append] at mem
  rcases mem with (((params | sigs) | field) | ct)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp params
    refine ⟨type_written ?_, signature_shape sig hp⟩
    simp only [DeclView.writtenTypes, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)))))
  · obtain ⟨⟨site, p, flag⟩, hp, rfl⟩ := List.mem_map.mp sigs
    simp only [DeclView.signatureTypeRoots, List.mem_append] at hp
    simp only [expansionItems, nonInitializerItems, List.mem_append]
    rcases hp with formal | member
    · obtain ⟨sub, hs, h⟩ := List.mem_flatMap.mp formal
      obtain ⟨g, hg, found⟩ := List.mem_filterMap.mp hs
      have ok := Resolution.formal_ok (generic_ok gens hg) found
      have info : site = d.site ∧ p ∈ sub.params ++ sub.results := by
        simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at h ⊢
        grind
      obtain ⟨rfl, pos⟩ := info
      refine ⟨.inl (.inl (.inl (.inl (.inr ?_)))), signature_shape ok pos⟩
      exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr
        ⟨sub, hs, List.mem_map.mpr ⟨p, pos, rfl⟩⟩, rfl⟩
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp member
      have info : site = a.site ∧ p ∈ a.sig.params ++ a.sig.results := by
        simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at h ⊢
        grind
      obtain ⟨rfl, pos⟩ := info
      refine ⟨.inl (.inl (.inl (.inr ?_))), signature_shape (List.all_eq_true.mp members a ha) pos⟩
      exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr
        ⟨_, List.mem_map.mpr ⟨p, pos, rfl⟩, rfl⟩⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp field
    refine ⟨type_written ?_, .inl (argument_of_type (List.all_eq_true.mp fields f hf))⟩
    simp only [DeclView.writtenTypes, List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨f, hf, rfl⟩))))
  · split at ct <;> try contradiction
    rename_i nonempty
    cases List.mem_singleton.mp ct
    split at con
    · refine ⟨type_written ?_, .inl (argument_of_type (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp con).1).2)⟩
      simp [DeclView.writtenTypes, nonempty]
    · exact (nonempty (Bool.and_eq_true_iff.mp con).1).elim

theorem Slice.of_type (written : (pt, w, s) ∈ expansionItems d)
    (checked : ∃ i, d.constRoots[i]? = some (pt, w, s) ∧ d.isTypeRoot i = true ∧
      (i ≠ 0 ∨ d.bindsTo = none)) : Slice d pt s w := by
  obtain ⟨i, get, role⟩ := checked
  exact ⟨expansion_row written, i, [], [], by simpa using get, .inr role⟩

theorem Slice.contiguous (src : Slice d pt s (.run :: w)) : Slice d pt s w := by
  apply Slice.sub (before := [.run]) (after := [])
  simpa using src

theorem Slice.literal {gs suffixes : List ConstRoot}
    (written : (pt, w, s) ∈ expansionItems d)
    (eq : d.constRoots = d.constHeader ++ d.applicationRoots ++ gs ++ suffixes)
    (mem : (pt, w, s) ∈ suffixes) : Slice d pt s w := by
  obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp mem
  let i := (d.constHeader ++ d.applicationRoots ++ gs).length + j
  have lt : d.constHeader.length + d.applicationRoots.length ≤ i := by
    simp only [i, List.length_append]; omega
  refine Slice.of_type written ⟨i, ?_, ?_, nonbinding d ?_⟩
  · unfold i
    rw [eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact get
  · simp [DeclView.isTypeRoot, lt]
  · rw [header_eq, List.length_append] at lt
    omega

theorem located_header (hd : shape d = true) (mem : (pt, w, s) ∈ headerTypes d) :
    LocatedIn d pt s w := by
  obtain ⟨written, full⟩ := header_row hd mem
  have src := Slice.of_type written (header_at mem)
  change TypeRowShape w at full
  rcases full with ok | ⟨ts, rfl, ok⟩
  · exact src.located ok
  · exact (src.contiguous.located ok).skip (by simp)

private theorem located_application (hd : shape d = true) (mem : row ∈ d.applicationRoots) :
    LocatedIn d row.1 row.2.2 row.2.1 := by
  simp only [DeclView.applicationRoots, List.mem_append] at mem
  rcases mem with (((init | call) | destr) | entry)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp init
    exact Actuals.located hd (.initializer c hc) c.callee
  · obtain ⟨⟨i, c⟩, hc, inside⟩ := List.mem_flatMap.mp call
    try dsimp only at inside
    rcases List.mem_append.mp inside with args | bare
    · split at args <;> try contradiction
      obtain rfl := List.mem_singleton.mp args
      have role : Actuals d (some i) c.site c.targs := .call i c hc (.inr rfl)
      have xs := LocatedIn.list (role.complete hd) (fun _ h => role.slice h)
      exact xs.skip (t := .fnArg c.callee c.targs.length) (by simp)
    · split at bare <;> try contradiction
      obtain rfl := List.mem_singleton.mp bare
      exact Actuals.located hd (.call i c hc (.inl rfl)) c.callee
  · obtain ⟨⟨i, st⟩, hi, hr⟩ := List.mem_flatMap.mp destr
    simp only [shape, Bool.and_eq_true, and_assoc] at hd
    obtain ⟨_, _, _, _, _, _, _, _, _, stmts⟩ := hd
    have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp stmts st (List.of_mem_zip hi).2)).2
    try dsimp only at hr
    split at hr <;> try contradiction
    rename_i q args _ _ _ _ eq
    obtain rfl := List.mem_singleton.mp hr
    simp only [eq, Bool.and_eq_true, List.isEmpty_iff] at ok
    rw [ok.2]
    exact LocatedIn.single (t := .name q 0) (by simp)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp entry
    simp only [shape, Bool.and_eq_true, and_assoc] at hd
    obtain ⟨_, _, _, _, _, _, _, entries, _⟩ := hd
    have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries e he)).2
    have xs := LocatedIn.list (ws := e.qualifier ++ e.targs)
      (List.all_eq_true.mp ok) (fun _ h => entry_slice he h)
    exact xs.skip (t := .fnArg e.fn e.targs.length e.qualifier.length) (by simp)

theorem located_root (hd : shape d = true) (mem : row ∈ d.constRoots) :
    LocatedIn d row.1 row.2.2 row.2.1 := by
  simp only [DeclView.constRoots, List.mem_append] at mem
  rcases mem with ((header | app) | generic) | suffix
  · rw [header_eq, List.mem_append] at header
    rcases header with binding | ordinary
    · obtain ⟨⟨q, xs⟩, hx, rfl⟩ := List.mem_map.mp binding
      have eq : d.bindsTo = some (q, xs) := by simpa using hx
      exact Actuals.located hd (.binding (.inl ⟨rfl, q, eq⟩)) q
    · exact located_header hd ordinary
  · exact located_application hd app
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp generic
    have written : ((none : Point), g.ty, d.site) ∈ expansionItems d := by
      apply type_written
      simp only [DeclView.writtenTypes, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨g, hg, rfl⟩)))))
    have pos := generic_at (d := d) (row := (none, g.ty, d.site)) (List.mem_map.mpr ⟨g, hg, rfl⟩)
    obtain ⟨hm, kind⟩ := List.mem_filter.mp hg
    simp only [shape, Bool.and_eq_true, and_assoc] at hd
    exact (Slice.of_type written pos).located (argument_of_type
      (Resolution.generic_const_ok (generic_ok hd.1 hm) (eq_of_beq kind)))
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
    split at ok
    · intro pre path items rest h; simp at h
    · apply LocatedIn.single; simp
    · apply LocatedIn.single; simp
    · contradiction

theorem locate_type_application {sc : NameScope} {root head : Nat}
    {q : Modules.Path} {items : List TyW} (hd : shape sc.d = true)
    (app : ConstApplication sc root head pt s .typeName q items) :
    Located sc.d pt s q items := by
  obtain ⟨w, pre, rest, tail, get, _, cut, (⟨bad, _⟩ | ⟨_, eq, _⟩)⟩ := app
  · contradiction
  have all := located_root hd (List.mem_of_getElem? get)
  exact all pre q items rest eq [] tail (by simpa using cut)

end Kernel.L3.ArgumentExpansion
