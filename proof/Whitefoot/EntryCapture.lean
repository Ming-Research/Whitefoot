module

public import Whitefoot.Safety
public import Whitefoot.OwnProofs.SharesKept
public import Whitefoot.ChapterSettingProof.Parts
public import Whitefoot.OwnProofs.CallWaits
public import Whitefoot.StateProof.Selections

/-! # Occupied arguments from the entry's captured values -/

@[expose] public section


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

namespace Kernel.EntryBindings

local instance : DecidableEq Ty := Ty.decEq

variable {I : ChapterInput} {C P : Type} [Code C P] {c : C} {b : Body Ty}
  {rt : Root → Option Ty} {ct : String → Ty} {ot : Nat → Ty}

/-- At the first arrival, the entry store and the current store coincide.
Use the captured argument at its own binding. Selector occupancy has to
come from formation, since capture reads only the selected elements. -/
theorem values {sig : EntrySig I.chapterSetting} {a : ArrivalAt I.chapterSetting}
    {constants : List (String × Ty × Owned)}
    (typed : StartTyped I.cells (some b) constants (Code.entryStart (P := P) c) ct ot)
    (meets : EntryMeets I.chapterSetting sig a)
    (now : a.store = (Machine.start c : Machine P).store)
    (first : a.entry = a.store)
    (params : ∀ x t, (x, t, BindMode.ref) ∈ b.params →
      a.place x = some (Place.binding (Code.entryStart c).act x) ∧
        ∃ u, (x, u, true) ∈ sig.params ∧ I.chapterSetting.referent u = some (.owned t))
    (selections : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ h, (x, h) ∈ (Code.entryStart c).args →
      ∃ z, h.sel? = some z ∧ argPlaced I.cells (Machine.start c : Machine P).store rt b x t z = true)
    (keys : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ h, (x, h) ∈ (Code.entryStart c).args →
      selectorRootsLive (Machine.start c : Machine P).store h = true) :
    ArgumentValues I.cells (Machine.start c : Machine P).store rt b (Code.entryStart c).args := by
  have ref (x : String) (t : Ty) (hp : (x, t, BindMode.ref) ∈ b.params)
      (h : Held) (ha : (x, h) ∈ (Code.entryStart c).args) :
      ReferenceAt I.cells (Machine.start c : Machine P).store rt t h := by
    obtain ⟨place, u, param, referent⟩ := params x t hp
    obtain ⟨p, v, found, get, _, _, isRef⟩ := meets.1 x u true param
    obtain ⟨_, q, ty, _, tyEq, capture⟩ := isRef rfl
    rw [place] at found
    cases found
    rw [now, Place.binding, Store.get?_root, Machine.start_arg ha] at get
    cases get
    rw [referent] at tyEq
    cases tyEq
    rw [first, now] at capture
    obtain ⟨z, sel, ok⟩ := selections x t hp h ha
    exact reference (I := I) (bound_start c) sel (SharesKept.arg_placed ok) capture
  refine ⟨?_, ?_, keys, ?_⟩
  · intro x t hp
    obtain ⟨v, arg, check⟩ := typed.args b rfl x t hp
    exact ⟨v, arg, startValue_fits check⟩
  · intro x t hp h ha
    refine ⟨ref x t hp h ha, ?_⟩
    obtain ⟨z, sel, ok⟩ := selections x t hp h ha
    cases h with
    | owned | ref => rfl
    | range base es ks =>
      cases sel
      have check := SharesKept.arg_placed ok
      simp only [RowEdit.selectionPlaced, Bool.or_false] at check
      obtain ⟨_, _, _, _, elem, _⟩ := RowEdit.range_types check
      simp [Held.base, elem]
  · intro x t hp writes q ks ha
    obtain ⟨z, sel, ok⟩ := selections x t hp _ ha
    cases sel
    have addr : RowEdit.selectionTyped I.cells (Machine.start c : Machine P).store rt t (.one q) = true := by
      simpa [argPlaced, writes] using ok
    rcases ref x t hp _ ha with target | word
    · exact target
    · exact TargetAt.of_fit (bound_start c) (by
        have equal : ∀ {U : Type} [DecidableEq U] {tc : TypeCells U} {s : Store} {roots : Root → Option U}
            {u : U}, RowEdit.selectionTyped tc s roots u (.one q) = true →
              RowEdit.addressTy tc s roots q = some u := fun h => beq_iff_eq.mp h
        exact equal addr) word.fits

end Kernel.EntryBindings
