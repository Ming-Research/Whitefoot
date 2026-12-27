import Whitefoot.OwnProofs.CallCover
import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowEditShares
import Whitefoot.OwnProofs.RowEstablished
import Whitefoot.OwnProofs.RowPrefixes
import Whitefoot.OwnProofs.StackOrder

/-!
# Part L4, block D, part 4d: selections at a self-call

The arguments of a self-call may use references rebound earlier in
the node. Its comparison needs one map at the boundary before the
call. Use only the boundary clause of the sharing induction. Neither
the row's output agreement nor the agreement of the next frame is
available here.
-/

namespace Kernel

/-- At a cut of the stack, no older frame has this activation. -/
theorem framesDistinct : FramesDistinct := by
  intro C P Ty _ _ R _ m sid st f reached running g mem same
  obtain ⟨rest, head⟩ := running.2.2.2.2.2
  have order := (waitingStackOrder C P Ty R m reached).1 st
    (List.mem_of_find?_eq_some running.2.2.1) [] f rest head
  rw [head] at mem
  rcases List.mem_cons.mp mem with eq | older
  · exact eq
  have outside := List.all_eq_true.mp (Bool.and_eq_true_iff.mp order).2 g older
  simp [same] at outside

/-- Project the boundary witnesses using stack order and the comparison,
prefix, binding and single-edit lemmas. The end take needs its own argument
because the slot consumption and length write belong to one operation. -/
theorem rowBoundaries_of_induction (induct : RowSharingInduction) (pop : RowPopShares) :
    RowBoundaryWitnesses :=
  RowEdit.boundaries induct framesDistinct rowComparisonSound rowPrefixCorrespondence
    RowBinding.rowBindingShares RowEditAccess.rowEditShares pop

/-- Repack the individual witnesses for one boundary under the original
map, including the known and relative selections of the same location. -/
theorem RowDone.sharedAtBoundary {C P Ty : Type} [Code C P] [DecidableEq Ty]
    (d : RowDone C P Ty) (boundaries : RowBoundaryWitnesses)
    {G : TargetMap} (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store
      (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G d.input = true)
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior) :
    targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true := by
  have atCut := boundaries C P Ty d G entry pre s prior cut
  apply List.all_eq_true.mpr
  intro h member
  cases hv : h.invalid with
  | some _ => simp
  | none =>
    rcases atCut h member hv with ⟨held, stored, inside, ref⟩ | ⟨w, ⟨root, places, loc, holds, qual, typed⟩, below⟩
    · cases held with
      | owned => cases inside
      | ref q ks => simp only [stored, Held.targets, inside, ref, Bool.and_self, Bool.true_or, Bool.or_true]
      | range q es ks => simp only [stored, Held.targets, inside, ref, Bool.and_self, Bool.true_or, Bool.or_true]
    simp only [Option.isSome_none, Bool.false_or, root, places, qual, Bool.true_and]
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    exact List.any_eq_true.mpr ⟨w.loc, loc, by simp only [holds, typed, below, Bool.true_and]⟩

/-- A write below a selected write cannot replace a parent used by the
other target's type walk. This also covers a projected range with no
selected storage. A write to the slot itself is harmless for this walk. -/
theorem rowApartFrom_protected {w edit z : Place} {v : Held} {path : RowPath}
    (apart : rowApartFrom w (some v) path = true) (below : w.covers edit = true)
    (nf : edit.root.isFrozen = false)
    (target : z ∈ v.targets.getD []) : RowKept.Protected edit z := by
  have wnf : w.root.isFrozen = false := by
    rw [← ov_frozen_covers below]
    exact nf
  apply RowKept.protect
  intro cover
  have wz := ov_covers_trans below cover
  have miss (q : Place) (hz : z.covers q = true) (sep : (!w.overlaps q) = true) : False := by
    simp [Place.overlaps, ov_covers_trans wz hz] at sep
  cases v with
  | owned => simp [Held.targets] at target
  | ref q =>
    have eq : z = q := by simpa [Held.targets] using target
    subst q
    apply False.elim
    apply miss _ (ov_covers_below z path.below)
    simpa [rowApartFrom, heldRowPlaces_ref, wnf] using apart
  | range b es =>
    have mem : z ∈ es := by simpa [Held.targets] using target
    cases path with
    | mk name steps =>
      cases steps with
      | nil =>
        apply False.elim
        apply miss _ (ov_covers_refl z)
        have apart : (w.root.isFrozen || es.all fun q => !w.overlaps q) = true := apart
        rw [wnf, Bool.false_or] at apart
        exact List.all_eq_true.mp apart z mem
      | cons step rest =>
        have apart : (w.root.isFrozen || es.all fun q => !machineRel.properPrefix w q) = true := apart
        rw [wnf, Bool.false_or] at apart
        have safe := List.all_eq_true.mp apart z mem
        obtain ⟨root, pref⟩ := ov_covers_iff.mp wz
        have len : z.path.length ≤ w.path.length := by
          apply Nat.le_of_not_lt
          intro lt
          have above := RowEditClass.proper_of_prefix root.symm lt pref
          simp [above] at safe
        exact Nat.le_trans len (ov_covers_iff.mp below).2.length_le

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
    {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)} {writes : List (RPlace Ty)}
    {dest : Option String} {s : Store} {prior : List RowEvent}

/-- The address type and shape refer to the same final store. The fit
checks every temporary with no hole for a pending destination. -/
theorem RowDone.tailTypingInput (tails : RowTailSelections)
    (call : d.node.evs = pre ++ .call fn args writes dest true :: post)
    (cut : d.boundary pre s prior) :
    temporariesFit d.R.tc d.store d.b d.f.act [] = true ∧
    ∀ (i : Nat) name t, d.b.params[i]? = some (name, t, .ref) →
      ∃ (v : Held) (x : Sel), d.store.root? (.binding d.f.act (tempName "arg" i)) = some v ∧
        v.sel? = some x ∧ (x.inFrozen = true ∨
        RowEdit.selectionPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) t x = true) := by
  obtain ⟨empty, selected⟩ := tails C P Ty d pre fn args writes dest post s prior call cut
  refine ⟨by simpa only [empty] using rowTemporariesFit C P Ty d, ?_⟩
  intro i name t param
  obtain ⟨_, v, x, _, stored, held, _, _, _, typed, _⟩ := selected i name t param
  exact ⟨v, x, stored, held, typed⟩

/-- Pick the map before picking either argument. Keep the resolved suffix
of the same path used for substitution, even for a projected range. -/
theorem RowDone.tailComparisonInput (tails : RowTailSelections) (boundaries : RowBoundaryWitnesses)
    (call : d.node.evs = pre ++ .call fn args writes dest true :: post)
    (cut : d.boundary pre s prior) :
    ∃ G : TargetMap, ∀ (i : Nat) (e : RowEntry) t, e ∈ d.b.row →
      d.b.params[i]? = some (e.path.param, t, .ref) →
      ∃ (p : RPlace Ty) (v : Held) (x : Sel), args[i]? = some (.ref p) ∧
        d.store.root? (.binding d.f.act (tempName "arg" i)) = some v ∧ v.sel? = some x ∧
        (i, e.cat, e.path.subst p) ∈ substRow d.b args 0 ∧
        .deref ∉ (writtenSteps d.context p).2 ∧ SibsO (some x) ∧
        (x.inFrozen = false → ∃ l ∈ resolve (d.captures pre).input p,
          RowComparison.Selected d.R.tc (d.R.val d.m d.f) s d.f.act G l x) := by
  obtain ⟨G, entry⟩ := d.shares
  have shared := d.sharedAtBoundary boundaries entry cut
  have good := RowEdit.prefix_good (d := d.toRowRun) cut.1
  refine ⟨G, ?_⟩
  intro i e t mem param
  obtain ⟨_, selected⟩ := tails C P Ty d pre fn args writes dest post s prior call cut
  obtain ⟨p, v, x, actual, stored, held, formed, nd, valid, _⟩ := selected i _ t param
  refine ⟨p, v, x, actual, stored, held, substRow_mem (off := 0) actual param mem rfl, nd, ?_⟩
  exact RowComparison.operand (c := d.context) (p := p) good shared (RowBinding.boundary_ranges cut) nd valid formed

end
end Kernel
