module

public import Whitefoot.ReadProgram.ParameterExits

/-! # What an accepted program's source says of its references [REF-1, OWN-1] -/

@[expose] public section

namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem function_fit (ok : (reader g std).Accepts p) {f : SourceFn}
    (mem : f ∈ ((reader g std).source p).fns) :
    (referencesCopied f = true ∧
      ∀ x ∈ typedExprs f, borrowsStorage ((reader g std).params p) ((reader g std).source p) f x.1 x.2 = true) ∧
      (project g p).ownersApart f = true := by
  have fit := references_fit ok
  unfold Parallel.referencesFit at fit
  dsimp only at fit
  have one := List.all_eq_true.mp fit f mem
  obtain ⟨one,owners⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨copied,borrows⟩ := Bool.and_eq_true_iff.mp one
  exact ⟨⟨copied,List.all_eq_true.mp borrows⟩,owners⟩

/-- No borrow of an accepted program starts at a reference variable without
going through its referent. -/
theorem borrows_storage (ok : (reader g std).Accepts p) :
    BorrowsStorage ((reader g std).source p) ((reader g std).params p) :=
  fun _ mem => (function_fit ok mem).1.2

/-- A binding whose referent the source fixes is only copied or gone through,
and no edge releases it. -/
theorem references_read (ok : (reader g std).Accepts p) :
    ReferencesRead ((reader g std).source p) ((reader g std).params p) := by
  refine ⟨fun _ mem => (function_fit ok mem).1.1, fun f mem pt gone same x hx => ?_, borrows_storage ok⟩
  obtain ⟨i,b,t,get,name,decl⟩ := released_body ok hx
  have owners := (function_fit ok mem).2
  unfold Parallel.ownersApart at owners
  dsimp only at owners
  have one := List.all_eq_true.mp owners i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp get).choose)
  have at_ : ((project g p).calls.points.bodies.parts[i]?.map Prod.fst).getD "" = f.name := name.trans same
  rw [at_,get] at one
  simp only [bne_self_eq_false,Bool.false_or,Option.all_some] at one
  unfold Body.decl? at decl
  obtain ⟨q,found,mode⟩ := Option.map_eq_some_iff.mp decl
  have key : q.1 = x := by simpa using List.find?_some found
  have free := List.all_eq_true.mp one q (List.mem_of_find?_eq_some found)
  rw [mode,key] at free
  simpa using free

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.borrows_storage
#print axioms Kernel.ReadProgram.references_read
