module

public import Whitefoot.OwnProofs.RowFormedStep

/-!
# A frame with one of its bindings exempt (#1811, #1899)

A join lands a strand's result in a binding, and the end of life a close owes
delivers the object's state to one. Each write replaces a value whose release
does no work, so the frame agrees before it with that binding exempt
(`opened`), as `Creation.Installed.agrees` asks.
-/

@[expose] public section


namespace Kernel
namespace OpenedBinding

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {store : Store} {trace : History}
  {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {a out : AState Ty} {name : String} {t : Ty}

omit [DecidableEq Ty] in
private theorem selFits_more {holes : List Place} {sel : Option Sel} (h : selFitsExcept tc store [] t sel = true) :
    selFitsExcept tc store holes t sel = true := by
  cases sel with
  | none => simp [selFitsExcept] at h
  | some sel =>
    obtain ⟨v, eq, each⟩ := RowFormedStep.selFits_iff.mp h
    exact RowFormedStep.selFits_iff.mpr ⟨v, eq, fun q hq => holdsFit_mono (fun _ no => by cases no) (each q hq)⟩

/-- A frame that agrees with a state agrees, but at a binding that holds
nothing whose release does work, with a state that holds the same references
valid and may hold that binding live as well. -/
theorem opened {lent : ObjId → Bool} (old : frameAgrees lent tc val store trace rt b act [] [] a = true)
    (quiet : ∀ held, store.root? (.binding act name) = some held → held.releaseWork = false)
    (keep : ∀ y ∈ a.live, y ∈ out.live) (more : ∀ y ∈ out.live, y ∈ a.live ∨ y = name)
    (kept : ∀ z ∈ out.holders, z.invalid = none → z ∈ a.holders) :
    frameAgrees lent tc val store trace rt b act [Place.binding act name] [] out = true := by
  have fewer : ∀ d ∈ ([] : List Place), d ∈ [Place.binding act name] := fun _ no => by cases no
  unfold frameAgrees fitsIn ownersLive at old ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, refsTyped] at old ⊢
  obtain ⟨⟨⟨⟨live, entry⟩, ⟨owners, _⟩⟩, ⟨⟨apart, entries, typed⟩, formed⟩⟩, holders⟩ := old
  refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨apart, entries, fun z hz => ?_⟩, formed⟩⟩, fun z hz => ?_⟩
  · unfold liveFit at live ⊢
    refine List.all_eq_true.mpr fun y hy => ?_
    cases declared : b.decl? y with
    | none => rfl
    | some pair =>
      obtain ⟨u, mode⟩ := pair
      cases mode with
      | ref => rfl
      | own =>
        rcases more y hy with before | rfl
        · have fit := List.all_eq_true.mp live y before
          simp only [declared] at fit
          exact holdsFit_mono fewer fit
        · refine holdsFit_of_exempt ?_
          simp [exemptUnder, Place.covers, Place.binding]
  · unfold entryTargetsFit at entry ⊢
    refine List.all_eq_true.mpr fun ⟨y, u, mode⟩ hp => ?_
    have fit := List.all_eq_true.mp entry _ hp
    simp only [Bool.or_eq_true] at fit ⊢
    exact fit.imp_right selFits_more
  · intro r hr
    have owned := owners r hr
    cases r with
    | binding c y =>
      cases root : store.root? (.binding c y) with
      | none => rfl
      | some held =>
        simp only [root, Bool.or_eq_true] at owned ⊢
        rcases owned with (free | lives) | owed
        · exact .inl (.inl free)
        · refine .inl (.inr ?_)
          revert lives
          cases b.decl? y with
          | none => exact id
          | some pair =>
            obtain ⟨u, mode⟩ := pair
            cases mode with
            | own => exact fun lives => List.contains_iff_mem.mpr (keep y (List.contains_iff_mem.mp lives))
            | ref => exact id
        · exact .inr owed
    | _ => rfl
  · intro q hq
    rw [List.mem_singleton.mp hq]
    show (act != act || match store.root? (.binding act name) with
      | some h => !h.releaseWork
      | none => true) = true
    cases root : store.root? (.binding act name) with
    | none => simp
    | some held => simp [quiet held root]
  · cases valid : z.invalid with
    | some _ => rfl
    | none =>
      have fit := typed z (kept z hz valid)
      rw [valid] at fit
      exact fit
  · cases valid : z.invalid with
    | some _ => rfl
    | none =>
      have fit := holders z (kept z hz valid)
      simp only [valid, Option.isSome_none, Bool.false_or] at fit ⊢
      cases root : store.root? (.binding act z.name) with
      | none => simp [root] at fit
      | some held =>
        cases targets : held.targets with
        | none => simp [root, targets] at fit
        | some ts =>
          simp only [root, targets, Bool.and_eq_true] at fit ⊢
          exact ⟨fit.1, RowFormedStep.heldFits_mono (K := []) (L := [Place.binding act name]) fewer fit.2⟩

end OpenedBinding
end Kernel
