module

public import Whitefoot.ReadProgram.Aggregates

/-! # Several results use the one declaration of a list of their number -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
open L3

variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I

private theorem listId_same {p : Parts} {m n : Nat} (h : listId p m = listId p n) : m = n := by
  have names : listName m = listName n := (DeclId.program.inj h).2
  have chars := congrArg String.toList names
  simp only [listName, String.toList_ofList, List.cons.injEq, true_and] at chars
  simpa using congrArg List.length chars

private theorem listEntry (parts : Parts) (ns : List Nat) {n : Nat} (mem : n ∈ ns) (many : n ≠ 1) :
    (listDecls parts ns).find? (·.1 == listId parts n) = some (listId parts n, listDecl n) := by
  cases found : (listDecls parts ns).find? (·.1 == listId parts n) with
  | none =>
    have here : (listId parts n, listDecl n) ∈ listDecls parts ns :=
      List.mem_filterMap.2 ⟨n, mem, by simp [many]⟩
    have no := List.find?_eq_none.1 found _ here
    simp at no
  | some e =>
    obtain ⟨m, _, made⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some found)
    split at made
    · cases made
    · cases made
      have same : listId parts m = listId parts n := by simpa using List.find?_some found
      rw [listId_same same]

theorem listLookup {c : Callable} {fn : String} (call : b.callable? fn = some c)
    (many : c.results.length ≠ 1) (fresh : b.parts.inv.find? (listId b.parts c.results.length) = none) :
    b.inv.find? (listId b.parts c.results.length) = some (listDecl c.results.length) := by
  have no := Option.map_eq_none_iff.mp fresh
  have listed : c.results.length ∈ b.listLengths :=
    List.mem_append_left _ (List.mem_map.2 ⟨c, List.mem_of_find?_eq_some call, rfl⟩)
  unfold Built.inv Inventory.find?
  simp only [List.find?_append,no,listEntry b.parts _ listed many]
  rfl

private theorem ownedLength (xs : List (String × MT))
    (owned : ∀ x ∈ xs, (MT.ownedTy? x.2).isSome = true) :
    (xs.filterMap fun x => MT.ownedTy? x.2).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp (owned x List.mem_cons_self)
    simp [h,ih (fun y hy => owned y (List.mem_cons_of_mem _ hy))]

/-- The struct of a list at its types has a field of each. -/
private theorem listFilled (ts : List Ty) :
    (listDecl ts.length).fields.map (fun a => a.ty.subst ts [] []) = ts := by
  refine List.ext_getElem (by simp [listDecl]) fun i here there => ?_
  simp only [listDecl, List.getElem_map, List.getElem_range]
  rw [Ty.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem there, Option.getD_some]

private theorem listSlots {rs : List String} (many : rs.length ≠ 1) :
    slotNames rs = (listDecl rs.length).fields.map Field.name := by
  unfold slotNames
  split
  · exact absurd rfl many
  · change _ = ((List.range rs.length).map fun i => ({ name := toString i, ty := .param i } : Field)).map Field.name
    rw [List.map_map] <;> rfl

/-- The correspondence with the signature reader needed for lists.
The declaration has a field for each result of the callable and TYPE-8 rules out
storing a run as a field. -/
def ListSignatures : Prop :=
  ∀ f ∈ b.source.fns, f.results.length ≠ 1 →
    ∃ c, b.callable? f.name = some c ∧ f.results = slotNames (c.results.map Prod.fst) ∧
      (∀ x ∈ c.results, (MT.ownedTy? x.2).isSome = true) ∧
      b.parts.inv.find? (listId b.parts c.results.length) = none ∧
      ∀ t ∈ c.listed, (partMode t).isSome = true

theorem listDeclarations (same : I.inv = b.inv) (sigs : ListSignatures b) : ListDeclarations b o p I := by
  intro f hf many d decl
  obtain ⟨c,call,names,owned,fresh,modes⟩ := sigs f hf many
  have len : c.results.length ≠ 1 := by simpa [names, slotNames_length] using many
  have count : c.listed.length = c.results.length := ownedLength c.results owned
  have fields : f.results = (listDecl c.results.length).fields.map Field.name := by
    rw [names, listSlots (by simpa using len), List.length_map]
  have found : I.inv.find? (listId b.parts c.results.length) = some (listDecl c.results.length) := by
    rw [same]; exact listLookup b call len fresh
  let t := Ty.named (listId b.parts c.results.length) c.listed [] []
  have res : (c.result b.parts).2 = MT.owned t := by
    unfold Callable.result
    split
    · rename_i r eq; simp [eq] at len
    · rfl
  have type : d.resultTy = MT.owned t := by
    change (match b.callable? f.name with
      | some a => declaredOf b o I.chapterSetting some a
      | none => (o.app? f.name).bind fun (a,s) => suppliedOf I.chapterSetting some a s) = some d at decl
    rw [call] at decl
    unfold declaredOf at decl
    obtain ⟨_,_,decl⟩ := Option.bind_eq_some_iff.mp decl
    obtain ⟨_,_,decl⟩ := Option.bind_eq_some_iff.mp decl
    obtain ⟨_,result,decl⟩ := Option.bind_eq_some_iff.mp decl
    cases result
    cases decl
    exact res
  have row : rowOf I.inv t = Rows.struct_ := by
    change (match namedRow (listId b.parts c.results.length) c.listed with
      | some r => r
      | none => match I.inv.find? (listId b.parts c.results.length) with
        | some d => classRow d
        | none => Rows.struct_) = _
    rw [found]
    rfl
  have cells : I.cells.fields t = c.listed := by
    change L3.fieldTypes I.inv t = _
    unfold L3.fieldTypes
    rw [row, show I.inv.declOf t = some (listDecl c.results.length) from found]
    have all := listFilled c.listed
    rw [count] at all
    exact all
  refine ⟨t,type,⟨⟨_,found,fields⟩,by rw [row]; decide,
    by rw [cells, names, slotNames_length, List.length_map, count],?_⟩,?_,?_⟩
  · rw [cells]
    intro u hu
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (modes u hu)
    rw [(ChapterInput.partMode_some hm).1] at hm
    exact hm
  · have empty : I.cells.variants t = [] := by
      change payloadTypes I.inv t = []
      unfold payloadTypes
      rw [row, show I.inv.declOf t = some (listDecl c.results.length) from found]
      rfl
    have prim : I.cells.primitive t = false := by
      change ((rowOf I.inv t).parts == .payloadFieldsOwned && (I.cells.variants t).isEmpty) = false
      rw [row]; rfl
    simp only [Kernel.fieldTypes,empty,prim]
    simp only [ChapterInput.cells,actualCells,rowHandle,slotType,
      elementType,row]
    rfl
  · simp only [flagsFit,ChapterInput.cells,actualCells,rowNoValue,isCell,slotType,elementType,row]
    rfl

end Kernel.ReadProgram.Laws
