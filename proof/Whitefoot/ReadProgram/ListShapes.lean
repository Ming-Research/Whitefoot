module

public import Whitefoot.ReadProgram.Aggregates

/-! # Several results use the synthetic declaration of the callable -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
open L3

variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I

def resultFields (c : Callable) : List Field :=
  c.results.filterMap fun (name, t) => (MT.ownedTy? t).map fun ty => { name, ty }

private theorem listEntry (parts : Parts) (cs : List Callable) {c : Callable} {fn : String}
    (call : cs.find? (·.name == fn) = some c) (many : c.results.length ≠ 1) :
    (listDecls parts cs).find? (·.1 == listId parts c.name) =
      some (listId parts c.name, { fields := resultFields c }) := by
  induction cs with
  | nil => cases call
  | cons a cs ih =>
    rw [List.find?_cons] at call
    unfold listDecls
    rw [List.filterMap_cons]
    split at call
    · cases call
      simp [many,resultFields]
    · rename_i miss
      have apart : listId parts a.name ≠ listId parts c.name := by
        intro eq
        have suffix : listName a.name = listName c.name := (DeclId.program.inj eq).2
        have same := String.toList_injective (List.append_cancel_right
          (by simpa only [listName,String.toList_append] using congrArg String.toList suffix :
            a.name.toList ++ " results".toList = c.name.toList ++ " results".toList))
        have h : c.name = fn := by simpa using List.find?_some call
        simp [same,h] at miss
      by_cases one : a.results.length = 1
      · simp only [one]
        exact ih call
      · simp only [show (a.results.length == 1) = false by simpa using one, Bool.false_eq_true, ite_false]
        rw [List.find?_cons,show (listId parts a.name == listId parts c.name) = false by
          simpa using apart]
        exact ih call

theorem listLookup {c : Callable} {fn : String} (call : b.callable? fn = some c)
    (many : c.results.length ≠ 1) (fresh : b.parts.inv.find? (listId b.parts c.name) = none) :
    b.inv.find? (listId b.parts c.name) = some { fields := resultFields c } := by
  have no := Option.map_eq_none_iff.mp fresh
  unfold Built.inv Inventory.find?
  simp only [List.find?_append,no,listEntry b.parts b.callables call many]
  rfl

private theorem namesOfOwned (xs : List (String × MT))
    (owned : ∀ x ∈ xs, (MT.ownedTy? x.2).isSome = true) :
    xs.map Prod.fst = (xs.filterMap fun (name,t) =>
      (MT.ownedTy? t).map fun ty => ({ name, ty } : Field)).map Field.name := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp (owned x List.mem_cons_self)
    simp [h,ih (fun y hy => owned y (List.mem_cons_of_mem _ hy))]

/-- The correspondence with the signature reader needed for lists.
The declaration has the fields of the same callable and TYPE-8 rules out
storing a run as a field. -/
def ListSignatures : Prop :=
  ∀ f ∈ b.source.fns, f.results.length ≠ 1 →
    ∃ c, b.callable? f.name = some c ∧ f.results = c.results.map Prod.fst ∧
      (∀ x ∈ c.results, (MT.ownedTy? x.2).isSome = true) ∧
      b.parts.inv.find? (listId b.parts c.name) = none ∧
      ∀ a ∈ resultFields c, (partMode (a.ty.subst [] [] [])).isSome = true

theorem listDeclarations (same : I.inv = b.inv) (sigs : ListSignatures b) : ListDeclarations b o p I := by
  intro f hf many d decl
  obtain ⟨c,call,names,owned,fresh,modes⟩ := sigs f hf many
  have len : c.results.length ≠ 1 := by simpa [names] using many
  have fields : f.results = (resultFields c).map Field.name := names.trans (namesOfOwned c.results owned)
  have found : I.inv.find? (listId b.parts c.name) = some { fields := resultFields c } := by
    rw [same]; exact listLookup b call len fresh
  let t := Ty.named (listId b.parts c.name) [] [] []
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
    change (match namedRow (listId b.parts c.name) [] with
      | some r => r
      | none => match I.inv.find? (listId b.parts c.name) with
        | some d => classRow d
        | none => Rows.struct_) = _
    rw [found]
    rfl
  have cells : I.cells.fields t = (resultFields c).map (fun a => a.ty.subst [] [] []) := by
    change L3.fieldTypes I.inv t = _
    unfold L3.fieldTypes
    rw [row, show I.inv.declOf t = some { fields := resultFields c } from found]
    rfl
  refine ⟨t,type,⟨⟨_,found,fields⟩,by rw [row]; decide,by simp [cells,fields],?_⟩,?_,?_⟩
  · rw [cells]
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (modes a ha)
    rw [(ChapterInput.partMode_some hm).1] at hm
    exact hm
  · have empty : I.cells.variants t = [] := by
      change payloadTypes I.inv t = []
      unfold payloadTypes
      rw [row, show I.inv.declOf t = some { fields := resultFields c } from found]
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
