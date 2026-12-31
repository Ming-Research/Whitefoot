module

public import Whitefoot.Realizes
public import Whitefoot.TypeProof.Composition
public import Whitefoot.TypeProof.Values

/-! # A copied value has nothing to release

Copying a value duplicates each part it holds. Every row of the type
property table whose release has an action of its own is one of a prelude
struct declared `nocopy`, so no part of a type with copy has such an action,
and a value of the type owns no heap object, object handle or key set. -/

@[expose] public section


namespace Kernel
namespace CopiedValues

variable {inv : Inventory}

/-- Whether a row's release has an action of its own [TYPE-12]. -/
def Acts (r : TypeRow) : Bool :=
  match r.release with
  | .partsThenCell | .partsThenPages | .partsThenStorage | .storage | .handle => true
  | _ => false

/-- The prelude structs whose rows' releases have one. -/
def owning : List DeclId :=
  [.prelude "Paged", .prelude "Box", .prelude "Shared", .prelude "SharedRead", .prelude "Frozen",
    .prelude "ConcurrentHashMap", .prelude "KeySet", .prelude "DecisionCell"]

private theorem named_acts {id : DeclId} {cs : List CArg} {r : TypeRow} (h : namedRow id cs = some r) :
    Acts r = false ∨ id ∈ owning := by
  unfold namedRow at h
  split at h <;> (try split at h) <;> cases h <;>
    first | exact .inl rfl | exact .inr (by simp [owning])

private theorem row_acts (inv : Inventory) (id : DeclId) (ts : List Ty) (cs : List CArg) (fs : List FnTy) :
    Acts (rowOf inv (.named id ts cs fs)) = false ∨ id ∈ owning := by
  rw [rowOf]
  cases named : namedRow id cs with
  | some r => exact named_acts named
  | none =>
    cases inv.find? id with
    | none => exact .inl rfl
    | some d =>
      refine .inl ?_
      show Acts (classRow d) = false
      unfold classRow
      split
      · rfl
      · split
        · rfl
        · split <;> rfl

private theorem no_action (program : L3.ProgramInventory inv) {t : Ty} (copy : copyLocal inv [] t = true) :
    releaseAction inv [] t = false := by
  cases t with
  | int b s =>
    have row : (rowOf inv (.int b s)).release = .no := by
      unfold rowOf
      split <;> first | contradiction | rfl
    simp [releaseAction, row]
  | float b =>
    have row : (rowOf inv (.float b)).release = .no := by
      unfold rowOf
      split <;> first | contradiction | rfl
    simp [releaseAction, row]
  | unit => rfl
  | run paged e => cases paged <;> rfl
  | param k =>
    have grants : (boundOf [] k).grantsCopy = true := copy
    show (!(boundOf [] k).grantsCopy) = false
    rw [grants]
    rfl
  | named id ts cs fs =>
    rcases row_acts inv id ts cs fs with quiet | own
    · unfold Acts at quiet
      unfold releaseAction
      cases row : (rowOf inv (.named id ts cs fs)).release <;> simp [row] at quiet ⊢
    · obtain ⟨_, decls⟩ := program
      simp only [owning, List.mem_cons, List.not_mem_nil, or_false] at own
      rcases own with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        change (inv.modifierOf _ == Modifier.none) = true at copy
        unfold Inventory.modifierOf at copy
        rw [Inventory.declOf, Inventory.find?, decls] at copy
        exact absurd (show false = true from copy) Bool.false_ne_true

private theorem holding_owned {t u : Ty} (path : Reach (holdingStepTys inv) t u) : OwnedPart inv t u := by
  induction path with
  | refl t => exact Reach.refl t
  | step t u w held _ rest =>
    refine Reach.step t u w ?_ rest
    unfold holdingStepTys at held
    split at held
    · simp at held
    · exact held

end CopiedValues
open CopiedValues

/-- A value of a type with copy, by the cells the machine is given, has no
release work [TYPE-12, OWN-1]: what `pendingFit` checks of a copied update
target, and what `ReturnedCopiesOwnNothing` asks of a binding live at a
return, hold of every value of the type. -/
theorem copiedValuesOwnNothing {inv : Inventory} {lengths : Owned → Option (List Nat)} {nc : Nat} {t : Ty}
    {v : Owned} (decls : L3.Declarations inv) (applied : L3.ArgumentType inv [] nc t) (typed : HasType inv t v) :
    copyOwnsNothing (L3.actualCells inv lengths) t v = true := by
  unfold copyOwnsNothing
  cases copy : (L3.actualCells inv lengths).copy t with
  | false => rfl
  | true =>
    have parts : HasCopy inv [] t := ((copyDecides inv decls).2 [] nc t applied).mp copy
    have quiet : ¬ ReleaseWorks inv [] t := by
      rintro ⟨u, path, work⟩
      rw [no_action decls.1 (parts u (holding_owned path))] at work
      cases work
    rw [releaseCellCovers inv t v decls typed quiet]
    rfl

end Kernel
