module

public import Whitefoot.TypeProof.Interfaces
public import Whitefoot.TypeProof.ReportModules

/-!
# What chapter 5's judgments read of typing (part L13)

A record keeps its typing results by module. MOD-5, MOD-10, MOD-14 and PROG-5 read
those of the module they judge, and no other judgment of chapter 5 reads
any. So each of the others gives the rejections it gives after erasure, and
these four depend on a record only through its projection to that module.
-/

@[expose] public section


namespace Kernel.Modules

open EntryChange (flatMap_agree)

/-! ## Judgments that read no typing result -/

namespace Erased
open ReportModules (view decls aliases target collision path resolvedPath eraseTarget eraseAlias)

variable (p : Program) (m : ModId)

private theorem items (f : FileId) :
    (p.untyped.view f).items = (p.view f).items.map ItemView.untyped := by
  rw [view] <;> rfl

private theorem indexed_map {α β : Type} (g : α → β) (xs : List α) :
    indexed (xs.map g) = (indexed xs).map fun x => (x.1, g x.2) := by
  simp only [indexed, List.length_map, List.zip_map_right] <;> rfl

private theorem items_decls (xs : List ItemView) :
    itemDecls (xs.map ItemView.untyped) = (itemDecls xs).map DeclView.untyped := by
  simp only [itemDecls, List.filterMap_map, List.map_filterMap]
  congr 1
  funext i
  cases i <;> rfl

theorem heapItemsEq : heapItems p.untyped m = heapItems p m := by
  unfold heapItems
  refine flatMap_agree fun rf _ => ?_
  rw [items, indexed_map, List.filterMap_map]
  congr 1
  funext x
  obtain ⟨_, x⟩ := x
  cases x <;> rfl

theorem heapFreeEq : p.untyped.heapFree m = p.heapFree m := by
  unfold Program.heapFree
  rw [heapItemsEq] <;> rfl

theorem prog4BundleEq : prog4Bundle p.untyped m = prog4Bundle p m := by
  unfold prog4Bundle
  rw [heapItemsEq] <;> rfl

theorem prog4ModulesEq : prog4Modules p.untyped m = prog4Modules p m := by
  unfold prog4Modules
  rw [heapItemsEq] <;> rfl

theorem mod12Eq : mod12 p.untyped m = mod12 p m := by
  unfold mod12
  refine flatMap_agree fun f _ => ?_
  dsimp only
  rw [items, indexed_map, List.filterMap_map]
  congr 1
  funext x
  obtain ⟨i, x⟩ := x
  cases x with
  | aliasItem a =>
    change Option.map _ (itemDecls (((p.view f).items.map ItemView.untyped).take i)).head? =
      Option.map _ (itemDecls ((p.view f).items.take i)).head?
    rw [← List.map_take, items_decls, List.head?_map, Option.map_map] <;> rfl
  | decl | heap => rfl

theorem mod6Eq : mod6 p.untyped m = mod6 p m := by
  unfold mod6
  refine flatMap_agree fun f _ => ?_
  dsimp only
  rw [view, decls, List.flatMap_map] <;> rfl

theorem mod3Eq : mod3 p.untyped m = mod3 p m := by
  unfold mod3
  rw [ReportModules.inventory, List.filterMap_map] <;> rfl

theorem mod4Eq (pr : Params) : mod4 pr p.untyped m = mod4 pr p m := by
  unfold mod4
  refine flatMap_agree fun f _ => ?_
  simp only [view, aliases]
  congr 1
  funext ia
  rw [target]
  cases aliasTarget p m f ia.2 <;> simp only [eraseAlias, collision]

theorem mod13Eq (complete : Bool) : mod13 complete p.untyped m = mod13 complete p m := by
  unfold mod13
  refine flatMap_agree fun f _ => ?_
  rw [view] <;> rfl

private theorem clientTargetEq (t : Target) : clientTarget p.untyped m (eraseTarget t) = clientTarget p m t := by
  cases t with
  | decl r _ => cases r <;> rfl
  | variant r _ _ => cases r <;> rfl
  | _ => rfl

private theorem declOfEq (r : DeclRef) : p.untyped.declOf m r = (p.declOf m r).map DeclView.untyped := by
  cases r with
  | prel _ => rfl
  | decl n name =>
    simp only [Program.declOf]
    split
    · have all : (inventory p.untyped m).map (·.2) = ((inventory p m).map (·.2)).map DeclView.untyped := by
        rw [ReportModules.inventory]
        simp only [List.map_map, Function.comp_def]
      rw [all, List.find?_map] <;> rfl
    · rw [view, decls, List.find?_map]
      rfl

theorem clientUseEq (pr : Params) (f : FileId) (u : Use) :
    clientUse pr p.untyped m f u = clientUse pr p m f u := by
  unfold clientUse
  cases u.kind with
  | path dom q =>
    dsimp only
    rw [resolvedPath, Option.map_map]
    congr 2
    funext t
    exact clientTargetEq p m t
  | field owner _ name =>
    cases owner with
    | prel _ => rfl
    | decl n s =>
      simp only [clientField, declOfEq, Option.map_map] <;> rfl
  | construct | destructure => rfl

theorem writtenMod14Eq (pr : Params) : writtenMod14 pr p.untyped m = writtenMod14 pr p m := by
  unfold writtenMod14
  change (if p.isBundleModule m then _ else _) = _
  cases p.isBundleModule m
  · simp only [Bool.false_eq_true, ↓reduceIte, view, decls, List.flatMap_map, clientUseEq] <;> rfl
  · rfl

private theorem publishedEq (n : ModId) (s : String) : p.untyped.publishedFields n s = p.publishedFields n s := by
  unfold Program.publishedFields
  rw [view, decls, List.find?_map, Option.map_map] <;> rfl

theorem mod5UseEq (f : FileId) (u : Use) : mod5Use p.untyped m f u = mod5Use p m f u := by
  unfold mod5Use
  cases u.kind with
  | path dom q => exact path p m f dom q u.site
  | field owner _ name =>
    cases owner with
    | prel _ => rfl
    | decl n s =>
      simp only [mod5Field, publishedEq] <;> rfl
  | construct owner _ _ | destructure owner _ _ _ =>
    cases owner with
    | prel _ => rfl
    | decl n s =>
      simp only [mod5Fields, publishedEq] <;> rfl

end Erased

/-! ## Judgments that read one module's results -/

private theorem lookup_own {β : Type} (m : ModId) (xs : List (ModId × β)) :
    (xs.filter (·.1 == m)).lookup m = xs.lookup m := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, y⟩ := x
    by_cases e : k = m
    · subst e
      simp
    · have l : (k == m) = false := by simp [e]
      have r : (m == k) = false := by simp [Ne.symm e]
      rw [List.filter_cons]
      simp only [l, Bool.false_eq_true, ↓reduceIte]
      rw [List.lookup_cons, r]
      exact ih

/-- A declaration with the results of one module only. -/
def own (m : ModId) (d : DeclView) : DeclView := { d with typing := d.typing.filter (·.1 == m) }

theorem typing_own (m : ModId) (d : DeclView) : (own m d).typingIn m = d.typingIn m := by
  unfold DeclView.typingIn own
  rw [lookup_own]

private theorem decls_own (m : ModId) (r : RecordView) : (r.forModule m).decls = r.decls.map (own m) := by
  simp only [RecordView.decls, RecordView.forModule, RecordView.mapDecls, itemDecls, List.filterMap_map,
    List.map_filterMap]
  congr 1
  funext i
  cases i <;> rfl

section projection
variable {m : ModId} {a b : RecordView} (same : a.forModule m = b.forModule m)
include same

/-- A reading of the declarations that takes only this module's results. -/
theorem decls_agree {β : Type} {G : DeclView → List β} (reads : ∀ d, G (own m d) = G d) :
    a.decls.flatMap G = b.decls.flatMap G := by
  have h := congrArg (fun r => r.decls.flatMap G) same
  simp only [decls_own, List.flatMap_map, reads] at h
  exact h

theorem uses_agree : a.usesIn m = b.usesIn m := by
  have written : (a.forModule m).uses = (b.forModule m).uses := congrArg RecordView.uses same
  change a.uses = b.uses at written
  unfold RecordView.usesIn
  have typed : (a.decls.flatMap fun d => (d.typingIn m).uses) = b.decls.flatMap fun d => (d.typingIn m).uses :=
    decls_agree same fun d => by rw [typing_own]
  rw [written, typed]

theorem sites_agree : a.pathSites m = b.pathSites m := by
  have project (r : RecordView) : (r.forModule m).pathSites m = r.pathSites m := by
    unfold RecordView.pathSites
    simp only [RecordView.forModule, RecordView.mapDecls, List.flatMap_map]
    congr 1
    refine flatMap_agree fun i _ => ?_
    cases i with
    | decl d =>
      change (own m d).pathSites m _ = d.pathSites m _
      unfold DeclView.pathSites
      rw [typing_own] <;> rfl
    | aliasItem | heap => rfl
  rw [← project a, ← project b, same]

end projection

/-! ## Records with one projection -/

/-- A record's projection from the first record its file names. -/
theorem view_forModule (p : Program) (f : FileId) (m : ModId) :
    (p.view f).forModule m = ((p.records.lookup f).map (·.forModule m)).getD {} := by
  unfold Program.view
  cases p.records.lookup f <;> rfl

/-- Records with one projection to a module agree after erasure. -/
theorem erased_view {q p : Program} {f : FileId} {m : ModId}
    (h : (q.view f).forModule m = (p.view f).forModule m) : q.untyped.view f = p.untyped.view f := by
  have e := congrArg RecordView.untyped h
  rw [L3.ModuleInput.untyped_forModule, L3.ModuleInput.untyped_forModule] at e
  rw [ReportModules.view, ReportModules.view, e]

end Kernel.Modules
