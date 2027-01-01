module

import all Init.Data.String.Search
import all Init.Data.Int.Repr
import all Init.ShareCommon
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Defs
public import Whitefoot.ThirdCaseProof.Source

@[expose] public section

namespace Kernel.Modules

private theorem findNone {α : Type} {f g : α → Option Rejection}
    (same : ∀ a, f a = none → g a = none) (xs : List α)
    (h : xs.findSome? f = none) : xs.findSome? g = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x with
    | some r => simp [List.findSome?, hx] at h
    | none =>
      simp only [List.findSome?, hx, same x hx] at h ⊢
      exact ih h

private theorem unitNone {s t : Select} (same : ∀ xs, s xs = none → t xs = none)
    {pr : Params} {others : List ModuleJudgment} {p : Program} {ms : List ModId}
    {front : List (Stage × Rejection)} (h : unitVerdicts pr s others p ms front = none) :
    unitVerdicts pr t others p ms front = none := by
  unfold unitVerdicts at h ⊢
  dsimp only at h ⊢
  split at h
  · contradiction
  rename_i quiet
  rw [same _ quiet]
  exact findNone (fun _ => same _) _ h

private theorem transfer {α : Type} {s t : Select} (same : ∀ xs, s xs = none → t xs = none)
    {pr : Params} {fuel : Nat} {others : List ModuleJudgment} {ic : InstanceChecks α}
    {supplied : DeclRef → Bool} {p : Program} (h : check pr fuel s others ic supplied p = .accept) :
    check pr fuel t others ic supplied p = .accept := by
  unfold check at h ⊢
  cases hu : boundUnit p <;> rw [hu] at h <;> try contradiction
  dsimp only at h ⊢
  split at h <;> try contradiction
  rename_i own
  rw [unitNone same own]
  cases he : namedEntries p with
  | nil => rfl
  | cons e es =>
    rw [he] at h
    simp only [composeEntries] at h ⊢
    split at h <;> try contradiction
    rename_i allQuiet
    rw [unitNone same allQuiet]
    dsimp only at h ⊢
    split at h
    · rename_i ended
      split at h <;> try contradiction
      rename_i doneQuiet
      simp only [ended, if_true, same _ doneQuiet]
    · contradiction

/-- The choice of which rejection to report cannot affect acceptance. -/
theorem check_accept_iff {α : Type} {s t : Select} (same : ∀ xs, s xs = none ↔ t xs = none)
    (pr : Params) (fuel : Nat) (others : List ModuleJudgment) (ic : InstanceChecks α)
    (supplied : DeclRef → Bool) (p : Program) :
    check pr fuel s others ic supplied p = .accept ↔ check pr fuel t others ic supplied p = .accept :=
  ⟨transfer (fun xs => (same xs).mp), transfer (fun xs => (same xs).mpr)⟩

end Kernel.Modules

namespace Kernel.HeapCase
open Modules

/-- Reuse the derivation from the bytes when projecting the module records. -/
theorem sourceTrees : ReadRecords.treesOf bundle .source = [(file, thirdCaseTree)] := by
  obtain ⟨tokens, derived⟩ := parses
  have tree : ReadRecords.treeOf .source thirdCaseBytes = some thirdCaseTree := by
    unfold ReadRecords.treeOf
    rw [derived]
  simp [ReadRecords.treesOf, bundle, tree]

private def first : Select := fun xs => xs.head?.map (·.2)

set_option maxHeartbeats 4000000

private def projected : Program :=
  let frame := ReadRecords.frameOf bundle
  let own := L3.SourceRecord.projectRecords ReadRecords.readItem
    ([(file, thirdCaseTree)].filter fun a => ReadRecords.belongs bundle frame a.1)
  { frame with graphs := [(std, { rows := [{ path := ⟨.pkg, ["process"]⟩, deps := [], site := default }] })],
               records := own ++ [(process, processRecord)] }

private theorem projected_eq : program = projected := by
  simp only [program, ReadRecords.readProgram, sourceTrees, projected]

private def typed := projected.typed moduleParams types

private def formed : Formed BoundUnit → Option BoundUnit
  | .ok u => some u
  | _ => none

private def unit : BoundUnit := (formed (boundUnit typed)).get (by decide +kernel)

private theorem bound : boundUnit typed = .ok unit := by
  have h : formed (boundUnit typed) = some unit := (Option.some_get _).symm
  cases he : boundUnit typed <;> rw [he] at h
  · exact congrArg Formed.ok (Option.some.inj h)
  · contradiction
  · contradiction

private def entry : EntryDecl := { name := "main", path := ⟨.pkg, ["main"]⟩, site := default }
def entryWalk := walkEntry moduleParams 64 instances typed entry

/-- Operations are checked at their sites. The closure visits only the
entry, the helper and the supplied process declaration. -/
theorem reachable :
    entryWalk.functions.map (fun x => x.1.fn) =
      [.decl ⟨[], []⟩ "main", .decl ⟨[], []⟩ "total", .decl ⟨std, ["process"]⟩ "exit_status"] ∧
    entryWalk.ended = true := by
  decide +kernel

private def reports := unitVerdicts moduleParams first (chapter6Judgments moduleParams types) typed

private theorem own : reports unit.own [] = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

private theorem allModules : reports unit.modules [] = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

private theorem inspected : finishEntry moduleParams instances supplied typed unit entryWalk = [] := by
  apply List.isEmpty_iff.mp
  decide +kernel

private theorem concrete : verdict 64 first = .accept := by
  unfold verdict
  rw [projected_eq]
  change check moduleParams 64 first (chapter6Judgments moduleParams types) instances supplied typed = _
  unfold check
  rw [bound]
  have front : ((namedEntries typed).filterMap (entryFunctionFailure typed)).map
      (fun r => (Stage.resolution, r)) = [] := rfl
  have names : namedEntries typed = [entry] := rfl
  have initial := own
  unfold reports at initial
  simp only [front, initial]
  rw [names]
  change composeEntries moduleParams 64 first (chapter6Judgments moduleParams types)
    instances supplied typed unit [entry] = _
  unfold composeEntries
  have quiet := allModules
  unfold reports at quiet
  rw [quiet]
  have ended := reachable.2
  have empty := inspected
  unfold entryWalk at ended empty
  simp [ended, empty, first]

theorem modules : ThirdCaseModules := by
  refine ⟨64, fun sel valid => ?_⟩
  have same : ∀ xs, first xs = none ↔ sel xs = none := by
    intro xs
    rw [valid xs]
    cases xs <;> simp [first]
  exact (check_accept_iff same moduleParams 64 (chapter6Judgments moduleParams types)
    instances supplied (program.typed moduleParams types)).mp concrete

/-- There is no generic declaration in either record requiring an
additional instance visit. The polymorphic operations belong to the prelude. -/
theorem recordDeclarations :
    program.records.map (fun r => (r.2.decls.map fun d => (d.name, d.generic))) =
      [[("total", false), ("main", false)], [("ExitStatus", false), ("exit_status", false)]] := by
  rw [projected_eq]
  decide +kernel

end Kernel.HeapCase
