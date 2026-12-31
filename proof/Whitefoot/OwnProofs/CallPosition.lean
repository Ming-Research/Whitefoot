module

public import Whitefoot.OwnProofs.CallAccess
public import Whitefoot.OwnProofs.SlotFilled

/-!
# Slot membership at an update (L4, block F, part 3)

The access checks a new subscript against the descriptor at that access.
A subscript of an existing range instead keeps one of its saved slots.
`SlotFilled.fresh` states that split at a resolution; here it is read at
the access of an update's destination, independently of the fit of the value
being taken or returned.
-/

@[expose] public section


namespace Kernel.CallPosition

variable {Ty : Type} {s : Store} {d : Place} [DecidableEq Ty]

/-- The position comes from the access immediately following target
resolution. A later move can change other bindings before the call. -/
theorem update {C P : Type} [Code C P] {r : RowDone C P Ty}
    {prior : List RowEvent} {G : TargetMap} {p : RPlace Ty}
    {fn : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {old : Owned}
    (last : r.node.evs = r.node.evs.dropLast ++ [.update p fn args ws])
    (cut : r.boundary r.node.evs.dropLast s prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast r.context r.input r.node.evs))
    (shared : targetsShared r.R.tc (r.R.val r.m r.f) s (r.R.rootTy r.st.frames s) r.b r.f.act G
      (stateBeforeLast r.context r.input r.node.evs) = true)
    (ok : (evStep r.context (stateBeforeLast r.context r.input r.node.evs)
      (.update p fn args ws)).2 = [])
    (pending : r.ctl.pendingDest = [d]) (nf : d.root.isFrozen = false)
    (selected : resolvePlace r.R.tc r.b (r.R.val r.m r.f) r.store r.f.act p = some (.one d))
    (matched : updateMatches r.context (r.R.val r.m r.f) r.store r.f.act r.input
      (stateBeforeLast r.context r.input r.node.evs) r.node.evs r.events p [d] old = true) :
    let a := stateBeforeLast r.context r.input r.node.evs
    slotFilled r.R.tc s (r.R.rootTy r.st.frames s) d = true ∨
    (∃ name x, p.root = .refParam name ∧ rootSel s r.f.act (.refParam name) = some x ∧ d ∈ x.places) ∨
    (∃ g ∈ a.holders, g.invalid = none ∧ holderOf r.context p = some g.name ∧
      ∃ x, (s.root? (.binding r.f.act g.name)).bind Held.sel? = some x ∧ d ∈ x.places) := by
  have access : accessRejection r.context (stateBeforeLast r.context r.input r.node.evs) p = none := by
    cases check : accessRejection r.context (stateBeforeLast r.context r.input r.node.evs) p with
    | none => rfl
    | some why => simp [evStep, check] at ok
  have noPart : namesPart p = false := by
    cases h : namesPart p with
    | false => rfl
    | true => simp [accessRejection, placeRejection, h] at access
  obtain ⟨_, _, checked, mem, _⟩ := CallAccess.target (r := r.toRowRun) last cut pending selected matched
  obtain ⟨x, _, _, before, _⟩ := CallAccess.targetAt (r := r.toRowRun) last cut
  have roots := ((rowPrefixReferences C P Ty r (rowPrefixBindings C P Ty r).1).1 x).1
  rw [before] at roots
  have held : ∀ g ∈ (stateBeforeLast r.context r.input r.node.evs).holders, g.invalid = none →
      ∃ x, (s.root? (.binding r.f.act g.name)).bind Held.sel? = some x := by
    intro g live valid
    obtain ⟨x, read, _⟩ := RowComparison.holder good shared live valid
    exact ⟨x, read⟩
  have ready := FirstEvent.access access
  have closed := (RowBinding.boundary_fresh (d := r.toRowContext.toInput) cut (fun _ => r.toRowRun.typesAfter_of)
    (RowBinding.held_sel shared (RowBinding.boundary_ranges (d := r.toRowContext.toInput) cut) ready.1)
    (fun name _ => (roots name).symm) checked mem nf).2
  exact SlotFilled.fresh (r := r.toRowContext.toInput) cut held ready (fun name _ => roots name) noPart closed mem

end Kernel.CallPosition
