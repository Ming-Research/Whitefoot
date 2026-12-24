import Whitefoot.OwnProofs.CallWaits
import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.OpenBelow
import Whitefoot.OwnProofs.WaitingKept

/-!
# The target an update saved, seen from its caller at the return (#1674)

A row that ends with an update saves the place its target resolved to. The
analysis accepts the update only where the caller's row covers that place for
a write, or the place is in a binding of the caller that is still live after
the node, or in the state of an atomic statement the caller has open
(`row_source`). The entry references of the caller and the node it resumes at
carry these facts from the row to the return (`site_source`): no other
machine's agreement is read.
-/

namespace Kernel
namespace UpdateReturn

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Where the place `q` an update of activation `act` writes comes from, in the
store `s`: under what a `writes` entry of the body's row selects, in a binding
of the activation that is live if it owns its value, or in a state while the
activation has a statement open (`opened`). -/
def Source (b : Body Ty) (act : ActId) (live : List String) (opened : Prop) (s : Store) (q : Place) : Prop :=
  (∃ e ∈ b.row, e.cat = .writes ∧
    ∃ z ∈ heldRowPlaces e.path (s.root? (.binding act (entryName e.path.param))), z.covers q = true) ∨
  (∃ y, q.root = .binding act y ∧ (b.isOwn y = true → y ∈ live)) ∨ ∃ o, q.root = .state o ∧ opened

/-- The place a row's control writes for an update, seen from the store the row
started from and the state after its node, where the row leaves the entry
references of its activation as they were. Where it is in a state, the
statement open there holds that object (`held`): the frame names no state its
statement's binding selects. -/
theorem target_source (d : RowRun C P Ty) {p : RPlace Ty} {fa : Nat} {args : List (Arg Ty)}
    {ws : List (RPlace Ty)} (last : d.node.evs.getLast? = some (.update p fa args ws)) {q : Place}
    (pending : q ∈ d.ctl.pendingDest) (kept : CallScope.EntriesFrom d.m.store d.store d.f.act) {opened : Prop}
    (held : ∀ o, q.root = .state o → opened ∨ StateHeld.Names d.m.trace d.f o) :
    Source d.b d.f.act (evStep d.context (stateBeforeLast d.context d.input d.node.evs) (.update p fa args ws)).1.live
      opened d.m.store q := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  rcases RowOwners.pending_shape acts.2 (q := q) pending with
    ⟨e, y, last', res, _⟩ | ⟨p', f', args', ws', last', _, hit⟩
  · rw [last] at last'
    obtain rfl := Option.some.inj last'
    rcases res with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ <;> cases h
  rw [last] at last'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Ev.update.inj (Option.some.inj last')
  obtain ⟨l, hl, here⟩ := List.any_eq_true.mp hit
  obtain ⟨accepted, _, _, _, _, covered, _⟩ := d.reached.1
  have all := RowOwners.evs_check _ (Bool.and_eq_true_iff.mp covered).2 d.body d.atNode
    (Realized.ins_of_stateAt d.body d.state) (StructuralRow.split_last last)
  have under : underRow d.context.tc d.context.proves d.context.body.row true l = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 l hl
  have nd : l.known.hasDeref = false := by
    have h := under
    unfold underRow at h
    simpa using (Bool.and_eq_true_iff.mp h).1
  have entries : ∀ name, l.known.root = .refParam name →
      rootSel d.store d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
    intro name root
    obtain ⟨r, hr, _⟩ := rootCovers nd here
    rw [root] at hr
    cases held : d.store.root? (.binding d.f.act (entryName name)) with
    | none =>
      simp only [rootSel, held] at hr
      exact absurd hr ov_mem_none
    | some v =>
      cases v with
      | owned v =>
        simp only [rootSel, held] at hr
        exact absurd hr ov_mem_none
      | ref x => simp only [rootSel, held, kept name _ _ held rfl]
      | range x es => simp only [rootSel, held, kept name _ _ held rfl]
  rcases WriteSource.location_source d under here entries with
    ⟨e, mem, writes, z, hz, cover⟩ | ⟨y, known, root⟩ | ⟨y, o, known, root, ks, bound⟩
  · exact .inl ⟨e, mem, writes, z, hz, cover⟩
  · refine .inr (.inl ⟨y, root, fun own => ?_⟩)
    refine updateTargetLive (accepted_last_event accepted d.nodeAtRow last)
      (d.reached.targetsBeforeLast d.body d.atNode d.state) (fun g mem => ?_) hl nd
      ((Joins.known_root l).symm.trans known) own
    refine d.prefix_ref (List.dropLast_prefix _) ?_
    rw [(d.capturePositions d.node.evs.dropLast).2.2.1]
    exact mem
  · have mem : Ev.update p fa args ws ∈ d.node.evs := Ev.mem_of_getLast? last
    have good := RowBinding.state_good (d := d) (pre := d.node.evs.dropLast) (List.dropLast_prefix _)
    rw [(d.capturePositions d.node.evs.dropLast).2.2.1] at good
    have state : RowBinding.StateRoot d.b l.root := good.resolve_root (p := p)
      (fun name eq => (RowTail.place_not_state d mem (p := p) (by simp [Ev.places]) name eq).elim) hl
    have binder : y ∈ d.b.atomicBinders := state y ((Joins.known_root l).symm.trans known)
    have start := WriteSource.binder_start d binder (fun z g begins => by
      rw [d.atomic_only begins] at last
      simp at last) d.finalBoundary bound
    rcases held o root with opened | named
    · exact .inr (.inr ⟨o, root, opened⟩)
    · exact (OpenBelow.binder_unnamed d.reached d.running d.point d.body binder
        ⟨_, [⟨.state o, []⟩], start, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ named).elim

/-- The place a row saves for its update's result, for the frame that waits
where the call resumes. -/
theorem row_source (d : RowRun C P Ty) {p : RPlace Ty} {fa : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (last : d.node.evs.getLast? = some (.update p fa args ws)) {entry resume : P} {actual : List (String × Held)}
    {q : Place} (ctl : d.ctl = .call entry actual [q] resume) :
    Source d.b d.f.act (evStep d.context (stateBeforeLast d.context d.input d.node.evs) (.update p fa args ws)).1.live
      (StateHeld.Opened d.R { d.f with point := resume }) d.m.store q := by
  obtain ⟨_, stack⟩ := d.running.2.2.2.2.2
  refine target_source d last (by rw [ctl]; exact List.mem_singleton_self _)
    (CallScope.EntriesFrom.calls d.reached d.running (by rw [← ctl]; exact d.result)) fun o root => ?_
  exact ((StateHeld.row_leaves atomicStackHolds d.reached d.running stack d.result).calls entry actual [q] resume
    ctl o (.inr ⟨q, List.mem_singleton_self _, root⟩)).imp_left And.right

/-! ## The entry references of a frame that agrees -/

/-- A parameter the function's row reaches was passed a reference, which its
entry binding holds. -/
theorem entry_reference {tc : TypeCells Ty} {val : Valuation} {s : Store} {tr : History} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {L : List Place} {a : AState Ty}
    (agree : frameAgrees tc val s tr rt b act L [] a = true) {x : String} {t : Ty}
    (param : (x, t, BindMode.ref) ∈ b.params) (row : b.inRow x = true) :
    ∃ v ts, s.root? (.binding act (entryName x)) = some v ∧ v.targets = some ts := by
  unfold frameAgrees fitsIn at agree
  simp only [Bool.and_eq_true] at agree
  have one := List.all_eq_true.mp agree.1.1.1.1.2 _ param
  cases held : s.root? (.binding act (entryName x)) with
  | none => simp [row, rootSel, held, selFitsExcept] at one
  | some v =>
    cases v with
    | owned v => simp [row, rootSel, held, selFitsExcept] at one
    | ref q => exact ⟨_, _, rfl, rfl⟩
    | range q es => exact ⟨_, _, rfl, rfl⟩

/-! ## The place at the return -/

variable {R : Realized C P Ty} {m : Machine P}

/-- The place an update of the frame `g` saved, seen from the store at the
return and from the state at the node the frame resumes at. -/
theorem site_source (reach : R.Reached m) {g site : Frame P} {prev : Machine P} {sid : StrandId}
    {caller : Strand P} {fi k next fa : Nat} {b : Body Ty} {node : Node Ty} {post : Store} {events : List RowEvent}
    {entry : P} {actual : List (String × Held)} {q : Place} {p : RPlace Ty} {args : List (Arg Ty)}
    {ws : List (RPlace Ty)} {a : AState Ty} (run : RunningFrame R.code R.env prev sid caller site)
    (point : R.nodeOf site.point = some (fi, k)) (body : R.prog[fi]? = some b) (atNode : b.nodes[k]? = some node)
    (edge : next ∈ node.succ ∨ node.back = some next) (act : site.act = g.act)
    (res : R.result prev caller site = .ok post events (.call entry actual [q] g.point))
    (kept : CallScope.EntriesFrom prev.store m.store g.act)
    (last : node.evs.getLast? = some (.update p fa args ws)) (state : R.stateAt fi next = some a)
    (entries : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true →
      ∃ v ts, m.store.root? (.binding g.act (entryName x)) = some v ∧ v.targets = some ts) :
    Source b g.act a.live (StateHeld.Opened R g) m.store q := by
  have before : R.Reached prev := ⟨reach.1, reach.2.1, run.1, reach.2.2.2⟩
  obtain ⟨node', input, output, atNode', ordinary, start, out⟩ :=
    ExitOthers.row_node before run res (fun _ h => by cases h) point body
  rw [atNode] at atNode'
  obtain rfl := Option.some.inj atNode'
  let d : RowRun C P Ty :=
    { R, m := prev, strand := sid, st := caller, f := site, fn := fi, j := k, b, node, input, output
      store := post, events, ctl := .call entry actual [q] g.point, reached := before, running := run, point, body
      atNode, ordinary, state := start, out, result := res }
  have source := row_source d last (resume := g.point) rfl
  change Source b site.act _ (StateHeld.Opened R g) prev.store q at source
  rw [act] at source
  obtain ⟨u, _, state', transfer⟩ := before.edgeStates body atNode start last edge
  rw [state] at state'
  obtain rfl := Option.some.inj state'
  rcases source with ⟨e, mem, writes, z, hz, cover⟩ | ⟨y, root, live⟩ | st
  · have rows : rowsOnRefParams R.prog = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reach.1.2.1).2).1
    obtain ⟨t, param⟩ := rowParameter rows (List.mem_of_getElem? body) mem
    obtain ⟨v, ts, held, targets⟩ :=
      entries _ t param (List.any_eq_true.mpr ⟨e, mem, by simp⟩)
    rw [kept _ v ts held targets, ← held] at hz
    exact .inl ⟨e, mem, writes, z, hz, cover⟩
  · exact .inr (.inl ⟨y, root, fun own => (transfer.live y).mp (live own)⟩)
  · exact .inr (.inr st)

end UpdateReturn
end Kernel
