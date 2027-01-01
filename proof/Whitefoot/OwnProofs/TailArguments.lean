module

public import Whitefoot.OwnProofs.CallWaits
public import Whitefoot.OwnProofs.LentKept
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
        ∃ w, RowHolds d.toRowRun g before prior w ∧ selectorRootsLive d.R.lent before w.held = true) :
    ∀ n v, (n, v) ∈ bindings → selectorRootsLive d.R.lent d.store v = true := by
  obtain ⟨pre, post, ws, dest, eargs, events, exits, ⟨fresh, bind⟩, call, _⟩ := d.checkedTail ctl
  have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
  obtain ⟨before, prior, cut⟩ := d.toRowRun.boundary_exists pre hp
  have agree := d.tailAgree events exits cut
  refine call.passed bind (Q := fun v => selectorRootsLive d.R.lent d.store v = true) (fun _ => rfl) ?_
  intro i x p v t mem actual _ typed arg
  have origin := call.origin actual typed arg
  obtain ⟨nd, _⟩ := origin.ready (c := d.context) (RowEdit.prefix_good (d := d.toRowRun) hp)
  obtain ⟨ts, _, targets, _⟩ := arg.location
  have outside := (StackOrder.tail_outside d.toRowWhole ctl (x, v) mem ts targets).2
  have away := fun q (hq : q ∈ v.selectors) =>
    outside_root (List.all_eq_true.mp outside q (List.mem_append_right _ hq))
  -- a holder's reference is the one it held at the boundary, and so is each place it depends on
  have holderSame : ∀ g : Holder Ty, ∀ t, d.b.decl? g.name = some (t, .ref) →
      before.root? (.binding d.f.act g.name) = d.store.root? (.binding d.f.act g.name) := by
    intro g t hd
    apply agree
    rintro y ⟨u, own⟩ eq
    have name := (Root.binding.inj eq).2
    rw [← name] at own
    cases hd.symm.trans own
  have placeSame : ∀ q ∈ v.selectors, d.store.get? q = before.get? q := by
    intro q hq
    unfold Store.get?
    rw [agree q.root fun y _ => away q hq y]
  refine Anchors.live_iff.mpr ⟨fun q hq => ?_, ?_⟩
  rotate_left
  · obtain ⟨sel, picked, _⟩ := arg.walk.concrete
    refine FrozenBindings.formed_anchored (d.toRowContext.lentKept d.finalBoundary).lentIn.closed (c := d.context)
      (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d.toRowContext)).2 nd (arg.formed.trans picked) picked
      arg.keys fun held starts => ?_
    cases origin with
    | own _ _ _ _ _ plain =>
      rcases starts with ⟨r, hr, _⟩ | ⟨_, root, _⟩
      · obtain ⟨_, eq, _⟩ := RowBinding.holder_shape hr
        cases eq
        exact absurd List.mem_cons_self plain
      · cases root
    | constant _ _ _ _ plain =>
      rcases starts with ⟨r, hr, _⟩ | ⟨_, root, _⟩
      · obtain ⟨_, eq, _⟩ := RowBinding.holder_shape hr
        cases eq
      · cases root
    | holder g _ xs hd hg hv _ _ =>
      have inherits := fun q hq => FrozenBindings.start_inherited (q := q) starts hq
      rcases starts with ⟨r, hr, stored⟩ | ⟨_, root, _⟩
      · obtain ⟨_, eq, _⟩ := RowBinding.holder_shape hr
        cases eq
        obtain ⟨w, sel, live⟩ := backed pre before prior hp cut g hg hv
        obtain rfl : held = w.held := Option.some.inj (stored.symm.trans ((holderSame g _ hd).symm.trans sel.root))
        refine Anchors.anchored_moved (fun q hq _ o get => ?_) (.of_all fun o => ?_) (Anchors.live_iff.mp live).2
        · exact (placeSame q (by rw [arg.keys]; exact List.mem_append_left _ (inherits q hq))).trans get
        · exact (agree (.frozen o) fun y _ eq => by cases eq).symm
      · cases root
  have key := hq
  rw [arg.keys] at key
  rcases List.mem_append.mp key with own | crossed
  rotate_left
  · obtain ⟨sel, picked⟩ : ∃ sel, v.sel? = some sel := by
      cases v with
      | owned => cases targets
      | ref => exact ⟨_, rfl⟩
      | range => exact ⟨_, rfl⟩
    have formed := arg.formed
    rw [picked] at formed
    refine FrozenBindings.crossed_backed (c := d.context) (val := d.R.val d.m d.f) nd (sel := sel) ?_ crossed
    rw [RowOperands.resolve_split]
    unfold resolveFormation at formed
    rw [RowOperands.resolve_split] at formed
    exact RowBinding.formation_raw _ _ formed
  cases origin with
  | own _ _ _ _ _ plain | constant _ _ _ _ plain =>
    rw [direct_selectors plain (fun _ eq => by cases eq)] at own
    cases own
  | holder g _ xs hd hg hv _ _ =>
    change q ∈ ((d.store.root? (.binding d.f.act g.name)).map Held.selectors).getD [] at own
    obtain ⟨w, sel, live⟩ := backed pre before prior hp cut g hg hv
    rw [← holderSame g _ hd, sel.root] at own
    rw [placeSame q hq]
    exact Anchors.backed_of live own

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
