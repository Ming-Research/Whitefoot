module

public import Whitefoot.OwnProofs.HostSites
public import Whitefoot.OwnProofs.HostWrites
public import Whitefoot.OwnProofs.OtherStrands
public import Whitefoot.OwnProofs.RowControl
public import Whitefoot.OwnProofs.SavedKeys
public import Whitefoot.OwnProofs.StepSharesReturns
public import Whitefoot.OwnProofs.UpdateReturn
public import Whitefoot.OwnProofs.OtherStrandsAgree

/-!
# A return keeps the invariant (#1797)

`returnAgrees` proves `ReturnAgrees` of every program. A return ends the
running activation, writes the results, if places receive them, where the
caller's call saved them, and goes on with the caller on top.

The pop is taken in two parts. First only the declared types change, from
those of the whole stack to those of the callers: every root a caller names has
the same type in both (`UpdateReturn.callers_type`), so each frame still agrees
with the store and the trace the row left (`below_retyped`). Then the
activation is dropped, which changes nothing the callers name (`popped`,
through `BelowView`). A return that writes no result ends here.

A result goes to a binding of the caller, live where the caller resumes, or to
the place an update of the caller resolved. In both the place has a source in
the caller (`dest_source`), so every caller bears a write there
(`ended_lands`). The places have distinct roots, so the results are written
one after the other as a host's are (`HostWrites.write_one`), each leaving the
others' places as they were (`write_results`).

The frames of the other strands keep their agreement by `otherStrandsAgree`.
-/

@[expose] public section


namespace Kernel
namespace ReturnStep

open RowKept WaitingWrites WaitingKept UpdateReturn

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## The callers' types after the row -/

section Pop
variable {d : RowDone C P Ty} {callers rest : List (Frame P)} {above g : Frame P} {fn r : Nat} {b : Body Ty}
  {a : AState Ty} {L : List Place}

/-- The node of a return begins no atomic statement. -/
theorem return_quiet (d : RowDone C P Ty) {results : List Owned} (ctl : d.ctl = .ret results) :
    d.node.beginsAtomic = false := by
  have acts := d.toRowWhole.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  rw [ctl] at control
  obtain ⟨z, q, last⟩ := StepShares.ret_last (c := d.context) control
  refine Bool.eq_false_iff.mpr fun begins => ?_
  unfold Node.beginsAtomic at begins
  obtain ⟨e, he, is⟩ := List.any_eq_true.mp begins
  cases e with
  | atomicBegin x p guard =>
    rw [d.toRowRun.atomic_only he] at last
    simp at last
  | _ => simp at is

/-- The callers give a root they name the type the whole stack gave it. -/
private theorem same_type (h : Here d callers above g rest fn r b a) {x : Root} (foot : Foot d.R (g :: rest) x) :
    d.R.rootTy callers d.store x = startTy d.toRowContext.toInput x := by
  rw [row_types h.stack fun _ hx => hx]
  exact callers_type h.stack (h.outside foot)

/-- The limits of no edit. -/
def unedited : StoreEdits.Limits where
  kept _ := True
  apart _ := True
  under := []

/-- A caller that agrees with the store the row left under the types of the
whole stack agrees with it under those of the callers. -/
private theorem frame_retyped (h : Here d callers above g rest fn r b a) (quiet : d.node.beginsAtomic = false)
    (share : ∃ G, frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext.toInput) b g.act G a)
    (nd : (d.store.roots.map (·.1)).Nodup) {tr : History}
    (old : frameAgrees d.R.tc (d.R.val d.m g) d.store tr (d.R.rootTy d.st.frames d.store) b g.act L [] a = true) :
    frameAgrees d.R.tc (d.R.val d.m g) d.store tr (d.R.rootTy callers d.store) b g.act L [] a = true := by
  rw [RowShares.boundary_types d.toRowContext.toInput quiet d.finalBoundary] at old
  have carries : WaitingKept.Carries unedited d.R.tc (d.R.val d.m g) (startTy d.toRowContext.toInput) (d.R.rootTy callers d.store) d.store d.store
      tr tr b g.act a L L :=
    { law := RowEdits.lawful d.toRowWhole
      chain := .refl
      nd
      ranges := (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2
      own := fun _ live => h.live_own live
      machine := fun _ special => h.machine_dead special
      declared := fun _ _ decl => h.own_type decl
      still := fun _ _ => .inl trivial
      live := fun _ _ => trivial
      entries := fun _ _ _ _ _ _ => trivial
      entryTypes := by
        intro i x u _ v root z hz
        obtain ⟨ts, ht, mem⟩ := targets_mem hz
        exact same_type h (entry_foot d.reached d.running h.suf
          ((h.machine _ (Creation.entry_machine x)).symm.trans root) ht mem)
      resolved := h.resolved
      named := by
        intro x q ks held
        rcases CallScope.row_reference d.reached d.running d.ran held rfl with prior | ⟨⟨n, eq⟩, _⟩
        · exact (reference_name d.reached d.running h.suf h.waits.point h.waits.body (ts := [q]) prior rfl).read
        · exact ((h.outside (Foot.own x)).own n eq).elim
      holders := by
        intro z mem valid
        obtain ⟨v, ts, u, before, after, targets, decl, _, _, holds⟩ := h.holds_after share mem valid
        exact ⟨v, ts, u, after, targets, decl, fun q hq => ⟨trivial, same_type h (holder_foot d.reached d.running h.suf
          h.waits.point h.waits.body h.waits.state mem valid before targets (.inl (.inl ⟨q, hq, rfl⟩)))⟩, holds⟩
      keys := fun _ _ _ _ _ _ _ => trivial
      valid := fun _ _ _ ref => ref
      fit := fun _ _ _ _ fits => fits
      word := fun _ _ _ _ fits => fits
      quiet := fun _ mem _ root _ value => hole_owned old mem root value }
  exact carries.agrees old

/-- So for every frame that waits below the running one. -/
theorem below_retyped (stack : d.st.frames = d.f :: callers)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (quiet : d.node.beginsAtomic = false)
    (nd : (d.store.roots.map (·.1)).Nodup) {N : Machine P} (store : N.store = d.store) :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), (above :: rest) <:+ d.st.frames →
      (d.R.valuedAt d.m).SuspendedAgree N d.st.frames holes above rest →
      (d.R.valuedAt d.m).SuspendedAgree N callers holes above rest
  | [], _, _, _, _ => by simp [SeqRun.SuspendedAgree]
  | g :: rest, holes, above, suffix, old => by
    obtain ⟨fn, r, b, a, h, share, _⟩ := callers_here stack before suffix
    simp only [SeqRun.SuspendedAgree] at old ⊢
    obtain ⟨⟨fn', r', b', a', point, body, state, held⟩, waiting, pending, older⟩ := old
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node h point body state
    refine ⟨⟨fn', r', b', a', point, body, state, ?_⟩, waiting, pending,
      below_retyped stack before quiet nd store rest _ g ((List.suffix_cons above _).trans suffix) older⟩
    rw [store] at held ⊢
    exact frame_retyped h quiet share nd held

end Pop

/-! ## The end of the activation -/

section Trace
variable {m : Machine P} {act : ActId}

omit [Code C P] [DecidableEq Ty] in
/-- The end of an activation binds no reference. -/
private theorem end_last (record : m.record = true) (s : StrandId) (r : Root) :
    lastBind (m.emit s (activationEnd m act)).trace r = lastBind m.trace r := by
  unfold activationEnd
  simp only [Machine.emit, record, ↓reduceIte]
  generalize (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) = ends
  cases ends with
  | nil => simp
  | cons x roots =>
    have one (t : History) (e : Event) : t ++ [e].toArray = t.push e := by
      rw [history_cons]
      simp
    rw [List.map_cons, List.map_nil, one]
    simp [Creation.last_push]

end Trace

/-- The machine once the running activation has ended, before a result is
written. -/
abbrev ended (d : RowDone C P Ty) : Machine P :=
  (RowControl.rowMachine d).emit d.strand (activationEnd (RowControl.rowMachine d) d.f.act)

abbrev dropped (d : RowDone C P Ty) : Machine P :=
  { ended d with store := d.store.dropActivation d.f.act }

variable {d : RowDone C P Ty} {g : Frame P} {fs : List (Frame P)} {m' : Machine P} {results : List Owned}

private theorem row_record (d : RowDone C P Ty) : (RowControl.rowMachine d).record = true :=
  afterRow_record (ExitHistory.recording d.reached) _ _ _

/-- The trace after the activation ends records what each binding left
selects. -/
private theorem dropped_logged (d : RowDone C P Ty) : ∀ r w ts, (dropped d).store.root? r = some w →
    w.targets = some ts → ∃ i, lastBind (dropped d).trace r = some (i, ts, w.support) := by
  intro r w ts held targets
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAfter d.reached d.running d.ran r w ts
    (Store.root?_of_dropActivation held) targets
  exact ⟨i, (end_last (row_record d) d.strand r).trans last⟩

/-- The callers agree once the activation has ended, but at the places its
results go to. -/
theorem popped (stack : d.st.frames = d.f :: g :: fs) (ctl : d.ctl = .ret results)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f (g :: fs)) (nd : (d.store.roots.map (·.1)).Nodup) :
    (d.R.valuedAt d.m).FrameAgreesAt (dropped d) (g :: fs) g d.f.dests [] ∧
      (d.R.valuedAt d.m).PendingHeld (dropped d) g fs d.f.dests d.f ∧
      (d.R.valuedAt d.m).SuspendedAgree (dropped d) (g :: fs) d.f.dests g fs := by
  have store : (RowControl.rowMachine d).store = d.store := Machine.afterRow_store _ _ _ _
  have waits := RowControl.waits_after_row d stack before
  rw [ctl] at waits
  have old := below_retyped stack before (return_quiet d ctl) nd store (g :: fs) [] d.f
    (by rw [stack]; exact List.suffix_refl _) waits
  have lower := callers_lower stack
  have closed : EarlierRefs d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store := by
    rw [store]
    exact earlierAfterRow d.reached d.running d.ran _
  have keys : KeysBelow d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store := by
    rw [store]
    exact keysAfterRow d.reached d.running d.ran _
  have valid : KeepsHeldValid d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store
    (RowControl.rowMachine d).trace
      (dropped d).trace := by
    refine closed.endValid (act := d.f.act) keys (row_record d) (fun r w ts held targets => ?_) d.strand
    rw [store] at held
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAfter d.reached d.running d.ran r w ts held targets
    exact ⟨i, last⟩
  have view : BelowView d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store (dropped d).store := by
    rw [store]
    exact BelowView.drop (rank := d.R.order.rank) d.store d.f.act
  have types : ∀ q, RootBelow d.R.order.rank (d.R.order.rank d.f.act) q → d.R.rootTy (g :: fs) (dropped d).store q =
      d.R.rootTy (g :: fs) (RowControl.rowMachine d).store q := by
    intro q _
    rw [store]
    exact congrFun (drop_types stack fun _ hx => hx) q
  have ranges : rangesWellFormed (dropped d).store = true :=
    RootKept.dropActivation_ranges d.f.act (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2
  simp only [SeqRun.SuspendedAgree, List.nil_append] at old
  obtain ⟨⟨fn, j, b, a, point, body, state, agree⟩, _, pending, older⟩ := old
  have middle := lower g List.mem_cons_self
  refine ⟨⟨fn, j, b, a, point, body, state,
      view.frame middle closed types keys (BelowView.noChange _) valid ranges agree⟩,
    view.pendingHeld (R := d.R.valuedAt d.m) lower pending, ?_⟩
  exact view.suspended (R := d.R) (above := g) (next := g) closed keys types valid ranges (BelowView.noChange _)
    (view.writes middle) (fun z hz => lower z (List.mem_cons_of_mem _ hz)) rfl rfl rfl older

/-! ## The places of the results -/

/-- Each place the running frame saved has a source in its caller. -/
theorem dest_source (stack : d.st.frames = d.f :: g :: fs) {fi next : Nat} {b : Body Ty} {a : AState Ty}
    (point : d.R.nodeOf g.point = some (fi, next)) (body : d.R.prog[fi]? = some b)
    (state : d.R.stateAt fi next = some a)
    (entries : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true →
      ∃ v ts, d.m.store.root? (.binding g.act (entryName x)) = some v ∧ v.targets = some ts) {q : Place}
    (hq : q ∈ d.f.dests) : UpdateReturn.Source b g.act a.live (StateHeld.Opened d.R g) d.m.store q := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
  obtain ⟨_, _, fi', k, next', bg, nodeg, prev, sid, caller, site, post, events, entry, args, saved, pointg, edge, bodyg,
    atNodeg, called, runs, pointSite, act, res, kept, kind⟩ :=
    (d.reached.savedResults d.running.2.1 d.running.2.2.1 stack d.point d.body).2 i q hi
  rw [point] at pointg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pointg)
  rw [body] at bodyg
  obtain rfl := Option.some.inj bodyg
  rcases kind with ⟨as, ws, names, name, last, mem, _, rfl⟩ | ⟨p, as, ws, last, rfl, _⟩
  · exact .inr (.inl ⟨name, rfl, fun _ => d.reached.result_live body atNodeg edge last mem state⟩)
  · exact site_source called runs pointSite body atNodeg edge act res kept last state entries

/-- A result going to the entry caller's storage goes through an actual
write of the waiting frame. A result local to that frame cannot be in the
reserved caller activation. -/
theorem destination_write (stack : d.st.frames = d.f :: g :: fs)
    {b : Body Ty} (entry : d.R.prog[0]? = some b) {q : Place} (dest : q ∈ d.f.dests) :
    EntryKeys.CallerWrites b (Code.entryStart d.R.code) q := by
  have mem := List.mem_of_find?_eq_some d.running.2.2.1
  have below := d.reached.stack d.running.2.1 d.running.2.2.1
  rw [stack, StackBelow] at below
  have waits := (SharesKept.agrees_top d.history.agree d.running stack d.point d.body d.state).2
  simp only [SeqRun.SuspendedAgree, List.nil_append] at waits
  obtain ⟨⟨fn, j, caller, a, point, body, state, agree⟩, _, _, older⟩ := waits
  have src := dest_source stack point body state (fun _ _ param row => entry_reference agree param row) dest
  intro y v arg root
  rcases src with ⟨e, he, writes, z, hz, cover⟩ | ⟨x, localRoot, _⟩ | ⟨o, sharedRoot, _⟩
  · have attributed := EntryKeys.caller_write entry d.reached mem fs g _ _
      (fun k hk => by rw [stack]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
      older below.2.2.2 z ⟨fn, j, caller, point, body, WriteSource.entry_place he writes hz⟩
    obtain ⟨w, written, over⟩ := attributed y v arg ((ov_covers_iff.mp cover).1.symm.trans root)
    exact ⟨w, written, ov_covers_trans over cover⟩
  · have hg : g ∈ d.st.frames := by rw [stack]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact (StackOrder.callerAct_apart d.reached mem hg
      ⟨(Root.binding.inj (localRoot.symm.trans root)).1, fun empty => by rw [empty] at arg; cases arg⟩).elim
  · rw [root] at sharedRoot
    cases sharedRoot

/-- Replay the same external route through the returning row, removal of
the activation, and the concrete result writes in their execution order. -/
theorem inherited_return (stack : d.st.frames = d.f :: g :: fs)
    {b : Body Ty} {name : String} {ty : Ty} {z : Sel}
    (entry : d.R.prog[0]? = some b) (read : b.inRow name = true)
    (old : EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name d.m.store
      (d.R.rootTy d.st.frames d.m.store) ty z)
    {out : Store} (writes : HostPlaces.Written d.f.dests (dropped d).store out) :
    EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name out
      (d.R.rootTy (g :: fs) out) ty z := by
  have mem := List.mem_of_find?_eq_some d.running.2.2.1
  have row := EntryKeys.inherited_at_boundary d.toRowContext entry read old d.toRowContext.finalBoundary
  have caller {y : String} {v : Owned} (arg : (y, v) ∈ (Code.entryStart d.R.code).caller) :
      CallerAct d.R ([], 0) := ⟨rfl, fun empty => by rw [empty] at arg; cases arg⟩
  have sub : ∀ k ∈ g :: fs, k ∈ d.st.frames :=
    fun _ hk => by rw [stack]; exact List.mem_cons_of_mem _ hk
  have popped : EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name (dropped d).store
      (d.R.rootTy (g :: fs) (dropped d).store) ty z := by
    refine row.moved (.of_roots (RowEdit.frozen_drop d.f.act)) ?_
    intro q k a src _ head
    obtain ⟨y, v, arg, root, _⟩ := src.caller
    have top : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
    have same : (dropped d).store.root? q.root = d.store.root? q.root := by
      refine RootKept.dropActivation_same d.store d.f.act (r := q.root) ?_
      intro x eq
      have act := (Root.binding.inj (eq.symm.trans root)).1
      exact StackOrder.callerAct_apart d.reached mem top (by rw [act]; exact caller arg)
    have decl : d.R.rootTy (g :: fs) (dropped d).store q.root = d.R.rootTy d.st.frames d.store q.root := by
      rw [root]
      exact (ReturnPlaces.caller_type d.reached mem sub (caller arg) _ y).trans
        (EntryKeys.caller_type d.reached mem arg d.store).symm
    exact ⟨RowOperands.get_congr same, (RowEdit.handleHead_root same decl).trans head⟩
  exact EntryKeys.written_selection_at popped read writes
    (FrozenSteps.dests_unfrozen d.history d.running stack)
    (fun _ hp => destination_write stack entry hp) (fun _ _ _ => rfl)

/-- A place with a source in the caller is no constant. -/
theorem source_fixed (stack : d.st.frames = d.f :: g :: fs)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f (g :: fs)) {fi next : Nat} {b : Body Ty} {a : AState Ty}
    (point : d.R.nodeOf g.point = some (fi, next)) (body : d.R.prog[fi]? = some b) {q : Place}
    (src : UpdateReturn.Source b g.act a.live (StateHeld.Opened d.R g) d.m.store q) :
    ∀ c, q.root ≠ .constant c := by
  intro c eq
  rcases src with ⟨e, he, writes, z, hz, cover⟩ | ⟨x, root, _⟩ | ⟨o, root, _⟩
  · have below := d.reached.stack d.running.2.1 d.running.2.2.1
    rw [stack, StackBelow] at below
    simp only [SeqRun.SuspendedAgree] at before
    exact writesNotConstant fs _ g _ before.2.2.2 below.2.2.2 fi next b point body
      z (WriteSource.entry_place he writes hz) c ((ov_covers_iff.mp cover).1.symm.trans eq)
  · rw [root] at eq
    cases eq
  · rw [root] at eq
    cases eq

/-- The callers, the first at the state `a` of its body `b`. Of the storage of
the entry's caller they say nothing. -/
abbrev callerFrames (d : RowDone C P Ty) (g : Frame P) (fs : List (Frame P)) (b : Body Ty) (a : AState Ty) :
    HostWrites.Frames P Ty where
  f := g
  callers := fs
  b := b
  a := a
  v := d.R.val d.m
  objects := []
  types := d.R.StateNamed d.m
  top := False

section Level
variable (stack : d.st.frames = d.f :: g :: fs) (ctl : d.ctl = .ret results)
  (before : d.R.SuspendedAgree d.m d.st.frames [] d.f (g :: fs)) (nd : (d.store.roots.map (·.1)).Nodup)
  (dropNd : ((dropped d).store.roots.map (·.1)).Nodup) {fi next : Nat} {bg : Body Ty} {ag : AState Ty}
  (point : d.R.nodeOf g.point = some (fi, next)) (body : d.R.prog[fi]? = some bg)
  (state : d.R.stateAt fi next = some ag)

include stack before point body state in
/-- What a frame of the callers is and rests on where the row starts. -/
theorem caller_at {k : Frame P} {b : Body Ty} {a : AState Ty} (here : (callerFrames d g fs bg ag).At d.R k b a) :
    ∃ above rest fn r, (above :: k :: rest) <:+ (d.f :: g :: fs) ∧ Here d (g :: fs) above k rest fn r b a ∧
      (∃ G, frameShared d.R.tc (d.R.val d.m k) d.m.store (startTy d.toRowContext.toInput) b k.act G a) ∧
      ∃ L, frameAgrees d.R.tc (d.R.val d.m k) d.m.store d.m.trace (startTy d.toRowContext.toInput) b k.act L [] a = true := by
  obtain ⟨mem, fn, r, point', body', state'⟩ : k ∈ g :: fs ∧ ∃ fn r, d.R.nodeOf k.point = some (fn, r) ∧
      d.R.prog[fn]? = some b ∧ d.R.stateAt fn r = some a := by
    rcases here with ⟨rfl, rfl, rfl⟩ | ⟨mem, fn, r, point', body', state'⟩
    · exact ⟨List.mem_cons_self, fi, next, point, body, state⟩
    · exact ⟨List.mem_cons_of_mem _ mem, fn, r, point', body', state'⟩
  obtain ⟨above, rest, suf⟩ := HostSites.suffix_of (x := d.f) mem
  obtain ⟨_, _, _, _, h, share, agree⟩ := callers_here stack before (by rw [stack]; exact suf)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node h point' body' state'
  exact ⟨above, rest, _, _, suf, h, share, agree⟩

include stack ctl before nd in
/-- A place a caller saved for its own return has its type once the activation
has ended. -/
theorem saved_typed {above k : Frame P} {rest : List (Frame P)} (suf : (above :: k :: rest) <:+ (g :: fs))
    {p : Place} (hp : p ∈ above.dests) :
    p.root.isFrozen = false ∧
      ∃ t, typedAt d.R.tc (dropped d).store (d.R.rootTy (k :: rest) (dropped d).store) t p = true := by
  obtain ⟨_, _, older⟩ := popped stack ctl before nd
  obtain ⟨younger, eq⟩ := suf
  obtain ⟨_, _, t, _, _, _, position⟩ := OpenStates.pending_of_suspended (R := d.R.valuedAt d.m) fs d.f.dests g
    older younger above k rest eq.symm p hp
  exact ⟨pending_unfrozen position, t, (Bool.and_eq_true_iff.mp position).1⟩

include stack ctl before nd dropNd point body state in
/-- Every caller agrees and rests on what it needs once the activation has
ended, but at the places the results go to. -/
theorem ended_level
    (keeps : ∀ h ∈ g :: fs, SharesKept.Keeps d.R (d.R.val d.m h) (dropped d).store (g :: fs) h) :
    HostWrites.Level d.R (callerFrames d g fs bg ag) (dropped d) d.f.dests := by
  obtain ⟨⟨_, _, _, _, point₁, body₁, state₁, head⟩, _, older⟩ := popped stack ctl before nd
  have point₁ : d.R.nodeOf g.point = some _ := point₁
  rw [point] at point₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point₁)
  have body₁ : d.R.prog[fi]? = some _ := body₁
  rw [body] at body₁
  obtain rfl := Option.some.inj body₁
  have state₁ : d.R.stateAt fi next = some _ := state₁
  rw [state] at state₁
  obtain rfl := Option.some.inj state₁
  have k : Ended d (g :: fs) (dropped d) := { stack, before, store := rfl, nd := dropNd }
  refine { record := (Machine.emit_record _ _ _).trans (row_record d), recorded := dropped_logged d
           rests :=
             { ranges := RootKept.dropActivation_ranges d.f.act (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2
               nd := dropNd, facts := fun h b a here => ?_, names := fun h b a here => ?_, shares := ?_
               keeps := fun h hh => keeps h (List.mem_cons_of_mem _ hh), roots := fun above h rest suf p hp => ?_
               opened := fun _ _ _ _ ho => absurd ho List.not_mem_nil
               lent := fun x t typed => ?_, bottom := fun h last => ?_ }
           top := head, low := older, fits := fun _ _ _ _ _ _ ho => absurd ho List.not_mem_nil
           lent := fun (no : False) => no.elim }
  · obtain ⟨_, _, _, _, _, h', share, _⟩ := caller_at stack before point body state here
    exact k.facts h' share
  · obtain ⟨_, _, _, _, _, h', _⟩ := caller_at stack before point body state here
    exact k.names h'
  · obtain ⟨_, _, _, _, G, point₂, body₂, state₂, held⟩ := keeps g List.mem_cons_self
    rw [point] at point₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point₂)
    rw [body] at body₂
    obtain rfl := Option.some.inj body₂
    rw [state] at state₂
    obtain rfl := Option.some.inj state₂
    exact ⟨G, held⟩
  · obtain ⟨nf, t, typed⟩ := saved_typed stack ctl before nd suf hp
    obtain ⟨_, _, _, _, h', _⟩ := callers_here stack before (by rw [stack]; exact suf.trans (List.suffix_cons _ _))
    exact k.saved_root h' hp nf typed
  · exact (ReturnPlaces.caller_type d.reached (List.mem_of_find?_eq_some d.running.2.2.1)
      (fun z hz => by rw [stack]; exact List.mem_cons_of_mem _ hz)
      (StackOrder.callerAct_of_typed d.reached typed) _ x).trans typed
  · refine (ReturnPlaces.callerFit d.reached d.history d.st (List.mem_of_find?_eq_some d.running.2.2.1)).bottom h ?_
    rw [stack, List.getLast?_cons_cons]
    exact last

include stack ctl before nd dropNd point body state in
/-- Every caller bears a write of a result at a place the running frame saved. -/
theorem ended_lands {q : Place} (hq : q ∈ d.f.dests) {t : Ty}
    (position : pendingPosition d.R.tc (dropped d).store (d.R.rootTy (g :: fs) (dropped d).store) t q = true) :
    HostWrites.Lands d.R (callerFrames d g fs bg ag) (dropped d).store q t := by
  obtain ⟨_, pending, older⟩ := popped stack ctl before nd
  have k : Ended d (g :: fs) (dropped d) := { stack, before, store := rfl, nd := dropNd }
  have typed := (Bool.and_eq_true_iff.mp position).1
  have lower := callers_lower stack
  have first : (d.f :: g :: fs) <:+ d.st.frames := by rw [stack]; exact List.suffix_refl _
  obtain ⟨_, _, _, _, here, _, L, agree⟩ := callers_here stack before first
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node here point body state
  have parts : ∀ {h : Frame P} {b : Body Ty} {a : AState Ty} {L : List Place},
      frameAgrees d.R.tc (d.R.val d.m h) d.m.store d.m.trace (startTy d.toRowContext.toInput) b h.act L [] a = true →
      rowsApartHeld d.m.store b h.act = true ∧ heldWellFormed d.m.store h.act = true := by
    intro h b a L agree
    unfold frameAgrees at agree
    simp only [Bool.and_eq_true] at agree
    exact ⟨agree.1.2.1.1, agree.1.2.2⟩
  have src := dest_source stack point body state (fun _ _ param row => entry_reference agree param row) hq
  have fixed := source_fixed stack before (a := ag) point body src
  have place : ∀ {above h : Frame P} {rest : List (Frame P)}, (above :: h :: rest) <:+ (g :: fs) →
      WaitingWrites.Apart d.R d.m id above (h :: rest) q := fun suf =>
    apart_below stack before (fun waits w hw => (waits.allows w hw).1) fs g
      (by rw [stack]; exact List.suffix_cons _ _) (source_apart here src) suf
  have keys : ∀ h ∈ g :: fs, ∀ {fn r : Nat} {b : Body Ty} {a : AState Ty}, d.R.nodeOf h.point = some (fn, r) →
      d.R.prog[fn]? = some b → d.R.stateAt fn r = some a → ∀ z ∈ a.holders, z.invalid = none →
        ∀ w, (dropped d).store.root? (.binding h.act z.name) = some w → ∀ o ∈ w.selectors, q.covers o = false := by
    intro h hh fn r b a point body state z mem valid w root o ho
    have ne : h.act ≠ d.f.act := fun same => by
      have lt := lower h hh
      rw [same] at lt
      exact Nat.lt_irrefl _ lt
    obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector ho
    exact SavedKeys.callers_clear d.reached d.history d.running.2.1 d.running.2.2.1 stack h hh o
      ⟨fn, r, b, a, z, w, point, body, state, mem, valid,
        SavedKeys.RefsFrom.row d.reached d.running d.ran ne _ w ts (Store.root?_of_dropActivation root) targets, ho⟩
      q hq
  refine { fixed, position, site := ?_, aside := fun above h rest suf p hp => ?_ }
  · rintro h b a (⟨rfl, rfl, rfl⟩ | ⟨mem, fn, r, point', body', state'⟩)
    · obtain ⟨⟨_, _, _, _, point₁, body₁, state₁, clear⟩, _⟩ := pending
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node here point₁ body₁ state₁
      obtain ⟨apart, wf⟩ := parts agree
      exact k.site here (fun _ out => source_live here src typed wf out)
        (fun _ row _ root _ hz => source_entries here src apart wf row root hz (pending_unfrozen position))
        (fun z mem valid w root => by
          have all := List.all_eq_true.mp (clear z mem valid w root) q hq
          simpa using all)
        (keys _ List.mem_cons_self point body state)
    · obtain ⟨above, rest, suf⟩ := HostSites.suffix_of (x := g) mem
      obtain ⟨_, _, _, _, h', _, L', agree'⟩ := callers_here stack before
        (by rw [stack]; exact suf.trans (List.suffix_cons _ _))
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node h' point' body' state'
      obtain ⟨apart, wf⟩ := parts agree'
      obtain ⟨_, _, _, _, point₁, body₁, state₁, clear⟩ :=
        pending_clear (d := q) fs d.f.dests g (List.mem_append_left _ hq) older _ mem
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node h' point₁ body₁ state₁
      exact k.site h' (fun _ out => dead_apart h'.waits (place suf) out)
        (fun _ row _ root _ hz => entry_protects d.reached d.running h'.suf h'.order h'.waits (place suf)
          (pending_unfrozen position) apart wf row root hz)
        clear (keys _ (List.mem_cons_of_mem _ mem) point' body' state')
  · obtain ⟨nf, u, typedP⟩ := saved_typed stack ctl before nd suf hp
    obtain ⟨_, _, _, _, h', _⟩ := callers_here stack before (by rw [stack]; exact suf.trans (List.suffix_cons _ _))
    exact k.saved h' (place suf) hp nf typedP fixed typed

end Level

/-! ## The writes -/

/-- Results of the types their places have, each written at a root of its own,
leave every frame in agreement. -/
theorem write_results {R : SeqRun C P Ty} {T : HostWrites.Frames P Ty} {m₀ : Machine P} {s : StrandId}
    {held : List ObjId} (reach : R.Reached m₀) (S : T.Static R) :
    ∀ (xs : List (Place × Held)) {N N' : Machine P}, HostWrites.Level R T N (xs.map Prod.fst) →
      (∀ p ∈ xs, ∃ ty v, p.2 = .owned v ∧ HostWrites.Lands R T N.store p.1 ty ∧ fitsTy R.tc ty v = true) →
      xs.Pairwise (fun p q => p.1.root ≠ q.1.root) → writePairs N s held xs = .ok N' → HostWrites.Level R T N' []
  | [], _, _, at', _, _, ok => by
    simp only [writePairs, Except.ok.injEq] at ok
    rw [← ok]
    exact at'
  | (q, x) :: xs, _, _, at', lands, distinct, ok => by
    obtain ⟨first, later⟩ := List.pairwise_cons.mp distinct
    obtain ⟨ty, v, eq, place, fit⟩ := lands _ List.mem_cons_self
    have eq : x = .owned v := eq
    rw [eq] at ok
    simp only [writePairs] at ok
    split at ok
    · rename_i one
      obtain ⟨at₁, next⟩ := HostWrites.write_one (L := xs.map Prod.fst) reach S at' place fit one (fun _ hp => hp)
        (fun _ hp => List.mem_cons_of_mem _ hp) fun p hp => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
          exact .inl (ov_overlaps_of_root (first w hw))
      refine write_results reach S xs at₁ (fun p hp => ?_) later ok
      obtain ⟨ty', v', eq', place', fit'⟩ := lands p (List.mem_cons_of_mem _ hp)
      exact ⟨ty', v', eq', next p.1 ty' place' (.inl (ov_overlaps_of_root (first p hp))), fit'⟩
    · cases ok

/-! ## The step -/

section Step
variable {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st X : Strand P} {f g : Frame P}
  {fs : List (Frame P)} {store : Store} {evs : List RowEvent}

/-- A return to an older frame drops the returning activation, writes its
results to the places its frame saved, if any, and leaves the callers in the
strand's record. It starts no strand. -/
theorem returned {results : List Owned} (h : R.StepFrom m s st m') (hp : st.pending = [])
    (hm : st.mode = .run) (hs : st.frames = f :: g :: fs) (hr : R.result m st f = .ok store evs (.ret results)) :
    let row := m.afterRow st.id store evs
    let ended := row.emit st.id (activationEnd row f.act)
    (m'.strand? s = some { st with steps := st.steps + 1, frames := g :: fs } ∧
      ∀ t x, m.strand? t = none → m'.strand? t = some x → False) ∧
    ∃ y held, writePairs (ended.dropActivation f.act) st.id held (f.dests.zip (results.map Held.owned)) = .ok y ∧
      m'.store = y.store ∧ m'.trace = y.trace := by
  let row := m.afterRow st.id store evs
  let ended := row.emit st.id (activationEnd row f.act)
  have straight : st.redirect = [] := (exitStackOrigins C P Ty R m s st h.1 h.live h.2.2.1).1
  obtain ⟨n, eff, hc, left⟩ := h.control hp hm hs hr
  obtain ⟨y, hw, rfl, _, _⟩ := applyControl_ret_cons hc
  rw [StepShares.return_pairs (st := { st with steps := st.steps + 1 }) straight] at hw
  have strands : y.strands = m.strands := by
    rw [writePairs_strands hw, Machine.dropActivation_strands, Machine.emit_strands, Machine.afterRow_strands]
  refine ⟨⟨RowControl.acting_found h left strands rfl, fun t x old new =>
    RowControl.none_started h left strands rfl t x old new⟩, y, _, hw, ?_, ?_⟩
  · rw [left]
    rfl
  · rw [left]
    rfl

/-- A step that leaves the callers in its strand keeps the invariant where they
agree under the valuations they had: the caller goes on at a node it kept its
symbols for, and the older frames go on waiting. -/
private theorem resumed (h : R.StepFrom m s st m') (hs : st.frames = f :: g :: fs)
    (found : m'.strand? s = some X) (frames : X.frames = g :: fs) (pending : X.pending = [])
    (mode : X.mode = .run) (none : ∀ t x, m.strand? t = none → m'.strand? t = some x → False)
    (head : (R.valuedAt m).FrameAgreesAt m' (g :: fs) g [] [])
    (older : (R.valuedAt m).SuspendedAgree m' (g :: fs) [] g fs) : R.AllAgree m' := by
  refine RowControl.allAgree_of_others otherStrandsAgree h found (fun _ => ?_)
    fun _ t x old new => (none t x old new).elim
  rw [Strand.awaited_run mode, pending, frames]
  change R.FrameAgreesAt m' (g :: fs) g [] [] ∧ R.SuspendedAgree m' (g :: fs) [] g fs
  constructor
  · obtain ⟨fn, j, b, a, hn, hb, hu, agree⟩ := head
    have mem : g ∈ st.frames := by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact ⟨fn, j, b, a, hn, hb, hu, frameAgrees_of_capturesKept (R := R) h.carries h.1.2.2.1 h.goes h.2.2.1 mem found
      frames rfl hn hb hu agree⟩
  · refine (SeqRun.suspendedAgree_valuedAt (R := R) (x := m') (y := m') rfl rfl [] g fs fun x hx => ?_).mp older
    have mem : x ∈ g :: fs := List.mem_cons_of_mem _ hx
    exact (capturesKept_step m m' s h.carries s s st X x x h.1.2.2.1 h.goes h.2.2.1
      (by rw [hs]; exact List.mem_cons_of_mem _ mem) found rfl).2.2 f (g :: fs) g fs hs mem frames hx

/-- A return to a waiting caller preserves the typed selection in the
successor's actual store and the stack found there. -/
theorem inherited_after_return {d : RowDone C P Ty} {out : Machine P} {results : List Owned}
    (step : d.R.StepFrom d.m d.strand d.st out) (ctl : d.ctl = .ret results)
    (stack : d.st.frames = d.f :: g :: fs) {b : Body Ty} {name : String} {ty : Ty} {z : Sel}
    (entry : d.R.prog[0]? = some b) (read : b.inRow name = true)
    (old : EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name d.m.store
      (d.R.rootTy d.st.frames d.m.store) ty z) :
    ∃ next, out.strand? d.strand = some next ∧ next.frames = g :: fs ∧
      EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name out.store
        (d.R.rootTy next.frames out.store) ty z := by
  have ran := d.ran
  rw [ctl] at ran
  obtain ⟨⟨found, _⟩, y, held, wrote, stored, _⟩ :=
    returned step d.running.2.2.2.1 d.running.2.2.2.2.1 stack ran
  refine ⟨_, found, rfl, inherited_return stack entry read old ?_⟩
  have writes := HostPlaces.pairs_written (ps := d.f.dests) _ wrote
    (fun _ hp => (List.of_mem_zip hp).1)
  rw [Machine.dropActivation_store, Machine.emit_store, Machine.afterRow_store] at writes
  rw [stored]
  exact writes

/-- The last return of a strand leaves it no frame. -/
private theorem last_agrees {results : List Owned} (h : R.StepFrom m s st m') (hp : st.pending = [])
    (hm : st.mode = .run) (hs : st.frames = [f]) (hr : R.result m st f = .ok store evs (.ret results)) :
    R.AllAgree m' := by
  refine ⟨ExitHistory.recording h.next_reached, fun live => ?_⟩
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom h hp hm hs hr
  obtain ⟨X, strands, id, stack, _⟩ := StepShares.last_return step live
  rw [Machine.afterRow_strands] at strands
  have strands : (commit m1 e).strands = Strands.setL m.strands X := strands
  have id : X.id = s := (show X.id = st.id from id).trans (ExitOthers.strand_id h.2.2.1)
  refine (RowControl.allAgree_of_others otherStrandsAgree h (SharesKept.own_strand h strands id) (fun _ => ?_)
    fun _ t x old new => ?_).2 live
  · rw [stack]
    exact trivial
  · rcases SharesKept.strand_after strands id new with ⟨same, _⟩ | ⟨_, before⟩
    · rw [same, h.2.2.1] at old
      cases old
    · rw [before] at old
      cases old

end Step
end ReturnStep

open ReturnStep UpdateReturn in
/-- Block F, part 3 (#1797): a return keeps the invariant in every program. The
last frame of a strand leaves none behind, and a caller resumes with each
result in its binding or at the place its update resolved, if it saved any. -/
theorem returnAgrees : ReturnAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs results h hp hm hs hr
  cases callers with
  | nil => exact last_agrees h hp hm hs hr
  | cons g fs =>
    obtain rfl := h.strandId
    have reach := h.1
    have run := h.running hp hm hs
    obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, before⟩ := h.beforeRow hp hm hs
    obtain ⟨node, input, output, atNode, state', out⟩ :=
      ExitOthers.row_node reach run hr point body
    rw [state] at state'
    obtain rfl := Option.some.inj state'
    let d : RowDone C P Ty := StepRowContext.done
      { R, m, strand := st.id, st, f, fn, j, b, node, input := a, output, store, events := evs, ctl := .ret results
        reached := reach, running := run, point, body, atNode, state, out, result := hr, agrees
        shared := SeqRun.shares_of_running h.2.2.2.2.1 run point body state, history := h.2.2.2.2.2.1 }
    have wf := reach.2.2.1.wellFormed
    have clean : Reachability.Clean store := by
      have exec := hr
      unfold Realized.result at exec
      exact Reachability.Clean.row _ ⟨wf.2.1, reach.2.2.1.activationIds_nodup⟩ exec
    obtain ⟨⟨found, none⟩, y, held, wrote, stored, trace⟩ := returned h hp hm hs hr
    obtain ⟨⟨fi, next, bg, ag, pointg, bodyg, stateg, _⟩, pending, _⟩ := popped (d := d) hs rfl before clean.1
    have pointg : R.nodeOf g.point = some (fi, next) := pointg
    have bodyg : R.prog[fi]? = some bg := bodyg
    have stateg : R.stateAt fi next = some ag := stateg
    have low := (StepShares.ended_low reach h.2.2.2.2.2.1 h.2.2.2.2.1 run hs hr).1
    have level := ended_level (d := d) hs rfl before clean.1 (clean.drop f.act).1 pointg bodyg stateg low.keeps
    have static : (callerFrames d g fs bg ag).Static R := by
      have order := (WaitingWrites.order_of reach run.2.1 run.2.2.1).acts
      rw [hs] at order
      exact ⟨(List.pairwise_cons.mp order).2.imp And.right, ⟨fi, next, pointg, bodyg⟩,
        WaitingKept.state_paths reach bodyg stateg⟩
    have same : (((m.afterRow st.id store evs).emit st.id
        (activationEnd (m.afterRow st.id store evs) f.act)).dropActivation f.act).store =
          store.dropActivation f.act := by
      rw [Machine.dropActivation_store, Machine.emit_store, Machine.afterRow_store]
    have start : HostWrites.Level R (callerFrames d g fs bg ag)
        (((m.afterRow st.id store evs).emit st.id (activationEnd (m.afterRow st.id store evs) f.act)).dropActivation
          f.act) d.f.dests := by
      exact level.still same level.record (fun _ => rfl) fun _ ref => ref
    have length : f.dests ≠ [] → results.length = f.dests.length := fun some_ => by
      obtain ⟨one, two, _⟩ := h.received hp hm hs hr point body some_
      exact one.trans two.symm
    have places : (f.dests.zip (results.map Held.owned)).map Prod.fst = f.dests := by
      by_cases none_ : f.dests = []
      · rw [none_]
        rfl
      · exact List.map_fst_zip (by rw [List.length_map, length none_]; exact Nat.le_refl _)
    have final := write_results (N := _) reach static (f.dests.zip (results.map Held.owned)) (by
        rw [places]
        exact start) (fun p hx => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      obtain ⟨hd, hv⟩ := List.getElem?_zip_eq_some.mp hi
      rw [List.getElem?_map] at hv
      obtain ⟨v, hv, eq⟩ := Option.map_eq_some_iff.mp hv
      have mem : p.1 ∈ f.dests := List.mem_of_getElem? hd
      obtain ⟨fa, ba, t, pointA, bodyA, result, position⟩ := pending.2.1 i p.1 hd
      have pointA : R.nodeOf.functionAt f.point = some fa := pointA
      simp only [NodeMap.functionAt, point] at pointA
      obtain rfl := Option.some.inj pointA
      have bodyA : R.prog[fn]? = some ba := bodyA
      rw [body] at bodyA
      obtain rfl := Option.some.inj bodyA
      have some_ : f.dests ≠ [] := List.ne_nil_of_mem mem
      have fit := (h.received hp hm hs hr point body some_).2.2 (v, t)
        (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hv, result⟩))
      have lands := ended_lands (d := d) hs rfl before clean.1 (clean.drop f.act).1 pointg bodyg stateg mem position
      exact ⟨t, v, eq.symm, by rw [same]; exact lands, fit⟩) (pairwise_zip _ _ pending.2.2) wrote
    refine resumed h hs found rfl hp hm none ?_ ?_
    · refine ⟨fi, next, bg, ag, pointg, bodyg, stateg, ?_⟩
      rw [stored, trace]
      exact final.top
    · exact (SeqRun.suspendedAgree_valuedAt (R := R.valuedAt m) (m := m) (x := y) (y := m')
        stored trace [] g fs fun _ _ => rfl).mp final.low

end Kernel
