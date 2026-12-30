import Whitefoot.ChapterSettingProof.Parts
import Whitefoot.OwnProofs.CallWaits
import Whitefoot.StateProof.Selections

/-! # Occupied arguments from the entry's captured values -/

namespace Kernel.EntryBindings

local instance : DecidableEq Ty := Ty.decEq

theorem bound_start {C P : Type} [Code C P] (c : C) :
    FrameStep.Bound (Machine.start c : Machine P).store := by
  intro act name present
  obtain ⟨v, get⟩ := Option.isSome_iff_exists.mp present
  rcases Machine.start_root?_some get with held | ⟨_, _, _, eq, _⟩
  · generalize eq : Root.binding act name = r at held
    cases held with
    | arg => cases eq; exact EntryStart.act_mem _
    | caller mem =>
      cases eq
      exact EntryStart.caller_mem_acts (List.mem_map.mpr ⟨_, mem, rfl⟩)
    | object => exact (ObjKind.root_ne_binding _ _ _ _ eq.symm).elim
  · cases eq

variable {I : ChapterInput} {s : Store} {rt : Root → Option Ty} {p : Place}
  {mode : Option RangeMode} {t : Ty}

private theorem occupied {q : Place}
    (check : (ownedAt s q).any (fun w => typedHeld I.chapterSetting (.owned w) (.owned t)) = true) :
    holdsFitExcept I.cells s t q [] = true := by
  obtain ⟨w, found, typed⟩ := (Option.any_eq_true _ _).mp check
  have fit : fitsTy I.cells t w = true := (Bool.and_eq_true_iff.mp typed).2
  simpa [holdsFitExcept, exemptUnder, StateProof.ownedAt_get found, fitsTyExcept, fitsTy] using fit

private theorem one {T : Type} [DecidableEq T] {tc : TypeCells T} {roots : Root → Option T}
    {q : Place} {u : T} {ks : List Place} (bound : FrameStep.Bound s)
    (placed : RowEdit.selectionPlaced tc s roots u (.one q) = true)
    (fit : holdsFitExcept tc s u q [] = true) : ReferenceAt tc s roots u (.ref q ks) := by
  rcases Bool.or_eq_true_iff.mp placed with typed | word
  · exact Or.inl (TargetAt.of_fit bound (beq_iff_eq.mp typed) fit)
  obtain ⟨wt, pos⟩ := Bool.and_eq_true_iff.mp word
  have same : u = tc.word := beq_iff_eq.mp wt
  subst u
  obtain ⟨_, get⟩ := FirstEvent.owned_fit fit
  have there : s.placeExists q = true := by
    refine (rel_placeExists_of_get ?_ get).1
    intro r hr
    cases r with
    | binding a x => exact List.contains_iff_mem.mpr (bound a x hr)
    | _ => rfl
  rcases PlacedAt.of_word (tc := tc) (rt := roots) (q := q) pos there fit with target | ⟨_, eq, descriptor⟩
  · exact Or.inl target
  · cases eq
    exact Or.inr descriptor

/-- The address check supplies the shape, including the range base.
Capture supplies occupancy only at the actual selected places. -/
theorem reference {h : Held} {z : Sel}
    (bound : FrameStep.Bound s) (sel : h.sel? = some z)
    (placed : RowEdit.selectionPlaced I.cells s rt t z = true)
    (read : captureTyped I.chapterSetting (.owned t) mode s p h = true) :
    ReferenceAt I.cells s rt t h := by
  cases h with
  | owned => cases sel
  | ref q ks =>
    cases sel
    obtain ⟨head, value⟩ := Bool.and_eq_true_iff.mp read
    have eq : p = q := beq_iff_eq.mp (Bool.and_eq_true_iff.mp head).2
    subst p
    have fit := occupied (I := I) (t := t) value
    exact one bound placed fit
  | range base es ks =>
    cases sel
    have typed : RowEdit.selectionTyped I.cells s rt t (.elems base es) = true := by
      simpa [RowEdit.selectionPlaced] using placed
    obtain ⟨_, e, _, _, he, _, addrs⟩ := RowEdit.range_types typed
    have elem := rangeElem_eq he
    obtain ⟨el, get, all⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp read).2
    change I.element (.owned t) = some el at get
    change (if I.cells.keyed t then none else (I.cells.elem t).bind partMode) = some el at get
    split at get
    · cases get
    rw [elem, Option.bind_some] at get
    obtain rfl := (ChapterInput.partMode_some get).1
    refine ⟨(Bool.and_eq_true_iff.mp typed).2, e, elem, fun q mem => ?_⟩
    exact TargetAt.of_fit bound (addrs q mem)
      (occupied (I := I) (t := e) (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all q mem)).2)

end Kernel.EntryBindings
