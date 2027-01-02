module

public import Whitefoot.OwnProofs.CallWaits
public import Whitefoot.OwnProofs.StateLanding

/-!
# What a self-tail transfer passes

A self-tail transfer binds the arguments of its node's call in the activation
that replaces the running one [FN-10], and checks them as a call's
(`RowDone.checkedTail`). Each reference argument selects only through reference
parameters (`tailArgsFromParams`), so what it selects, and the key sets it
depends on, lie outside the activation. The accesses from the call on move
bindings of the activation alone, so both are at the end of the row what they
were at the call.
-/

@[expose] public section


namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The call event of a node whose step ends in a self-tail transfer, the exits
after it, and what the step checks of the values it passes, read from the row
itself with the node's own reading of its call. The activation the values are bound in is any the store does not
use. -/
theorem RowDone.checkedTail (d : RowDone C P Ty) {entry : P} {bindings : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry bindings rel) :
    ∃ pre post ws dest eargs, d.node.evs = pre ++ .call d.fn eargs ws dest true :: post ∧
      (∀ y ∈ post, y.isScopeExit = true) ∧ (∃ fresh, EntryBindings d.b d.store fresh bindings) ∧
      CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act (d.captures pre).input d.b bindings
        eargs 0 ∧ tailCallArgs d.context d.input d.node.evs = some ((d.captures pre).input, eargs) := by
  have res := d.ran
  rw [ctl] at res
  obtain ⟨_, names, nodup, copies, a, st, eargs, state, first, matched⟩ :=
    tail_binds d.reached.1 d.running d.point d.body d.atNode res
  obtain rfl : a = d.input := Option.some.inj (state.symm.trans d.state)
  obtain ⟨pre, ws, dest, post, events, same, exits⟩ := StateLanding.tail_split d.toRowWhole first
  have events : d.node.evs = pre ++ .call d.fn eargs ws dest true :: post := events
  have same : st = (d.captures pre).input := same
  subst same
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode)
    (show Ev.call d.fn eargs ws dest true ∈ d.node.evs by rw [events]; simp)).1
  simp only [evTyped, d.body, Bool.and_eq_true] at typed
  have clean : (callStep d.context (d.captures pre).input eargs ws dest).2 = [] := by
    rw [(d.capturePositions pre).2.2.1]
    exact event_not_rejected d.reached.1.1 d.nodeAtRow pre _ _ (d.whole_split events)
  obtain ⟨fresh, free⟩ := unused_act d.store
  exact ⟨pre, post, ws, dest, eargs, events, exits,
    ⟨fresh, free, by rw [← names]; exact nodup, names, copies⟩,
    ⟨typed.1.1, call_actuals (ws := ws) (dest := dest) clean, fun _ hk => absurd hk (Nat.not_lt_zero _), matched⟩,
    first⟩

/-- From the boundary before a self-tail call's event to the end of the row,
the stores agree but at the activation's own-mode bindings. -/
theorem RowDone.tailAgree (d : RowDone C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {eargs : List (Arg Ty)}
    {ws : List (RPlace Ty)} {dest : List String}
    (events : d.node.evs = pre ++ .call fn eargs ws dest true :: post)
    (exits : ∀ y ∈ post, y.isScopeExit = true) {before : Store} {prior : List RowEvent}
    (cut : d.boundary pre before prior) : RowOperands.Agree d.b d.f.act before d.store := by
  have total := RowOperands.tail_total d.toRowContext.toInput events exits
  have le : (d.captures pre).accesses ≤ (RowEvent.accesses d.events).length := by rw [total]; exact Nat.le_add_right _ _
  obtain ⟨n, count⟩ := Nat.exists_eq_add_of_le le
  exact RowOperands.agree_chain d.toRowContext.toInput events total (Nat.le_refl _)
    (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1 n d.store (Nat.le_of_eq count.symm)
    (by rw [← count]; exact RowPrefixReferencesProof.final_snapshot d.toRowContext.toInput)

/-- Each value a self-tail transfer passes has its key sets live after the
row, where each valid reference's were at every boundary of it. -/
theorem RowDone.tailKeys (d : RowDone C P Ty) {entry : P} {bindings : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry bindings rel)
    (backed : ∀ pre before prior, pre <+: d.node.evs → d.boundary pre before prior →
      ∀ g ∈ (d.captures pre).input.holders, g.invalid = none →
        ∃ w, RowSelected d.toRowRun g before prior w ∧ selectorRootsLive before w.held = true) :
    ∀ n v, (n, v) ∈ bindings → selectorRootsLive d.store v = true := by
  obtain ⟨pre, post, ws, dest, eargs, events, exits, ⟨fresh, bind⟩, call, _⟩ := d.checkedTail ctl
  have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
  obtain ⟨before, prior, cut⟩ := d.toRowRun.boundary_exists pre hp
  have agree := d.tailAgree events exits cut
  refine call.passed bind (Q := fun v => selectorRootsLive d.store v = true) (fun _ => rfl) ?_
  intro i x p v t mem actual _ typed arg
  have origin := call.origin actual typed arg
  have keys := arg.keys
  have quiet (empty : pathSelectors d.store d.f.act (fun _ => none) p = []) :
      selectorRootsLive d.store v = true := by
    unfold selectorRootsLive
    rw [keys, empty]
    rfl
  cases origin with
  | own x _ xs _ _ nd =>
    apply quiet
    cases xs with
    | nil => rfl
    | cons a _ =>
      cases a with
      | deref => exact absurd List.mem_cons_self nd
      | _ => rfl
  | constant _ _ xs => exact quiet (by cases xs <;> rfl)
  | holder g _ xs hd hg hv _ _ =>
    change v.selectors = ((d.store.root? (.binding d.f.act g.name)).map Held.selectors).getD [] at keys
    cases stored : d.store.root? (.binding d.f.act g.name) with
    | none =>
      unfold selectorRootsLive
      rw [keys, stored]
      rfl
    | some held =>
    rw [stored] at keys
    change v.selectors = held.selectors at keys
    obtain ⟨w, sel, live⟩ := backed pre before prior hp cut g hg hv
    have same : before.root? (.binding d.f.act g.name) = d.store.root? (.binding d.f.act g.name) := by
      apply agree
      rintro y ⟨u, own⟩ eq
      have name := (Root.binding.inj eq).2
      rw [← name] at own
      cases hd.symm.trans own
    obtain rfl : held = w.held := Option.some.inj (stored.symm.trans (same.symm.trans sel.root))
    obtain ⟨ts, _, targets, _⟩ := arg.location
    have outside := (StackOrder.tail_outside d.toRowWhole ctl (x, v) mem ts targets).2
    apply List.all_eq_true.mpr
    intro q hq
    have away := outside_root (List.all_eq_true.mp outside q (List.mem_append_right _ hq))
    rw [keys] at hq
    have kept : before.get? q = d.store.get? q := by
      unfold Store.get?
      rw [agree q.root fun y _ => away y]
    rw [← kept]
    exact List.all_eq_true.mp live q hq

/-- Each range a self-tail transfer passes keeps its base and its elements. -/
theorem RowDone.tailRanges (d : RowDone C P Ty) {entry : P} {bindings : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry bindings rel) :
    ∀ z ∈ bindings, ∀ r : Root, rangeHeldOk (r, z.2) = true := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, bind⟩, call, _⟩ := d.checkedTail ctl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  have ranges := (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d.toRowContext)).2
  rintro ⟨n, v⟩ mem
  exact call.passed bind (Q := fun v => ∀ r : Root, rangeHeldOk (r, v) = true) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ actual _ _ arg r => call.argumentRange law ranges actual arg r) n v mem

end Kernel
