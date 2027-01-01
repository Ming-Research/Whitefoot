module

public import Whitefoot.OwnProofs.ExitFrames
public import Whitefoot.OwnProofs.ExitQueue
public import Whitefoot.OwnProofs.ShareStep
public import Whitefoot.OwnProofs.SharesKept

/-!
# Part L4: the step that closes a handle (#1899)

`CloseStepAgrees`, for every program, from `RowEventsAgreeShared` and
`OtherStrandsAgree`. After its row a close consumes the binding of its handle
and records that, the close and the end of the handle. The node's last event
moves that binding, so the analysis holds it dead after the node, and with it
every reference to it or that depends on it (`close_away`). No waiting frame
reaches a binding of the closing one. The step is a release of that binding
(`ConsumeKeeps.lean`) from the machine the row leaves.

What the close owes, the end of the object's life, is `OwedDelivery.lean`'s.
-/

@[expose] public section


namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

omit [Code C P] in
/-- A binding the analysis lets a moved operand consume is not live after it. -/
theorem Creation.moved_dead {c : Ctx Ty} {a : AState Ty} {y : String} (own : c.body.isOwn y = true)
    (nodup : a.live.Nodup) (clean : (useLeaves c a [.use (wholeOf y) .move]).2 = []) :
    y ∉ (useLeaves c a [.use (wholeOf y) .move]).1.live := by
  have root : ownRoot c (wholeOf y) = some y := by simp [ownRoot, wholeOf, own]
  have one : useLeaves c a [.use (wholeOf y) .move] =
      ((useLeaf c a (.use (wholeOf y) .move)).1, [] ++ (useLeaf c a (.use (wholeOf y) .move)).2) := rfl
  rw [one] at clean ⊢
  simp only [List.nil_append] at clean ⊢
  have state : (useLeaf c a (.use (wholeOf y) .move)).1 = consumeEffect c a (wholeOf y) := by
    cases accept : accessRejection c a (wholeOf y) with
    | some r => simp [useLeaf, accept] at clean
    | none =>
      cases consume : consumeRejection c (wholeOf y) with
      | some r => simp [useLeaf, accept, consume] at clean
      | none =>
        cases counted : countedRejection c c.counted ((resolve a (wholeOf y)).map Loc.root) with
        | some r => simp [useLeaf, accept, consume, counted] at clean
        | none => simp [useLeaf, accept, consume, counted]
  have live : (consumeEffect c a (wholeOf y)).live = a.live.erase y := by
    unfold consumeEffect
    rw [root]
    rfl
  rw [state, live]
  exact nodup.not_mem_erase

namespace RowControl

variable (d : RowDone C P Ty) {callers : List (Frame P)} {m' : Machine P}

/-- What a node that ends with a close says of the bindings its last event
names, and that the handle's binding is dead after it. -/
theorem close_event {handle dest : Place} {n : P} (ctl : d.ctl = .close handle dest n) :
    ∃ x y, d.node.evs.getLast? = some (.close x y) ∧ handle = Place.binding d.f.act y ∧
      dest = Place.binding d.f.act x ∧ (∀ z, y ≠ entryName z) ∧
      d.b.isOwn y = true ∧ y ∉ d.output.live ∧ x ≠ y := by
  have res := d.ran
  rw [ctl] at res
  obtain ⟨fn, j, b, node, x, y, t, point, body, atNode, last, from_, to, decl, _, entry, _⟩ :=
    ExitHistory.close_handle d.reached d.running res
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans d.point))
  obtain rfl := Option.some.inj (body.symm.trans d.body)
  obtain rfl := Option.some.inj (atNode.symm.trans d.atNode)
  have own : d.b.isOwn y = true := by simp [Body.isOwn, decl]
  have typed := typed_last_event d.reached.1.2.2.2.1 d.body d.atNode last
  have ne : x ≠ y := by
    simp only [evTyped] at typed
    split at typed
    · simp only [Bool.and_eq_true, bne_iff_ne] at typed
      exact typed.1.2
    · cases typed
  refine ⟨x, y, last, from_, to, entry, own, ?_, ne⟩
  obtain ⟨_, _, _, _, _, good, _⟩ := d.sharedBeforeLast last
  have clean := accepted_last_event d.reached.1.1 d.toRowWhole.nodeAtNode last
  have dead := Creation.moved_dead (c := d.context) own good.liveNodup clean
  rw [d.output_after, Creation.last_event last, List.foldl_append]
  intro live
  have live : y ∈ ((writeEffect d.context (useLeaves d.context (stateBeforeLast d.context d.input d.node.evs)
      [.use (wholeOf y) .move]).1 (wholeOf x)).bind x).live := live
  simp only [AState.bind, ExitPlaces.writes_live] at live
  split at live
  · exact dead live
  · rcases List.mem_append.mp live with old | new
    · exact dead old
    · exact ne (List.mem_singleton.mp new).symm

/-- After a node, a valid reference selects no binding that is not live there,
and depends on no key set in one. -/
theorem dead_away {y : String} (dead : y ∉ d.output.live) :
    ∀ g ∈ d.output.holders, g.invalid = none →
      ConsumeKeeps.NamedAvoids (.binding d.f.act y) d.store d.f.act g.name := by
  obtain ⟨acc, form, _, typed, _⟩ := d.reached.1
  have lt := (List.getElem?_eq_some_iff.mp d.atNode).1
  obtain ⟨_, pass⟩ := Joins.final_pass acc form d.body
  have nodes : LiveTargets.NodesFormed d.R.tc (d.R.pr d.fn) d.R.prog d.fn d.b := by
    intro i hi e he
    obtain ⟨n, hat⟩ : ∃ n, d.b.nodes[i]? = some n := ⟨_, List.getElem?_eq_getElem hi⟩
    rw [hat, Option.getD_some] at he
    have formed := Creation.formed_at form d.body (pass.atNode hi).before hat
    have et := callsTyped_at typed d.body (List.mem_of_getElem? hat) he
    simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at formed
    exact ⟨formed.1.2 e he, formed.1.1.1.1.1.2 e he, et.1⟩
  have live := (LiveTargets.pass_live pass form d.body nodes d.j lt).2
  have keys := (LiveSelectors.pass_selectors_live pass form d.body nodes d.j lt).2
  have same := Option.some.inj (d.out.symm.trans (SeqRun.outAt_of (R := d.R) d.body (pass.atNode lt).after))
  rw [← same] at live keys
  intro g hg valid held hheld
  exact ConsumeKeeps.heldAvoids_of_rootsOf (Q := (· ≠ Root.binding d.f.act y)) (fun _ h => h) fun ts hts =>
    (ExitHistory.tracked_row d.toRowWhole).away hg valid
      (fun l hl eq => dead (live g hg valid l hl y eq)) (fun k hk eq => dead (keys g hg valid k hk y eq)) hheld hts

/-- What the trace recorded of a reference the row's store holds is what the
reference selects. -/
theorem recorded_away {r : Root} {act : ActId} {x : String}
    (away : ConsumeKeeps.NamedAvoids r d.store act x) {held : Held} {ts : List Place}
    (hheld : d.store.root? (.binding act x) = some held) (hts : held.targets = some ts) {i : Nat} {ts0 : List Place}
    {base0 : RefSupport} (last : lastBind (rowMachine d).trace (.binding act x) = some (i, ts0, base0)) :
    ConsumeKeeps.RootsAvoid r ts0 base0 := by
  obtain ⟨_, _, found, _⟩ := ExitHistory.recordedAfter d.reached d.running d.ran _ _ _ hheld hts
  rw [found] at last
  simp only [Option.some.injEq, Prod.mk.injEq] at last
  obtain ⟨-, rfl, rfl⟩ := last
  exact ConsumeKeeps.heldAvoids_roots (away held hheld) hts

/-- After the row, a frame that waits reads nothing of a binding of the
running frame. -/
theorem caller_unread (frames : d.st.frames = d.f :: callers) {g : Frame P} (hg : g ∈ callers) (y : String) :
    ConsumeKeeps.FrameUnread (d.R.valuedAt d.m) (rowMachine d) (.binding d.f.act y) g := by
  have order := StackOrder.activationOrder d.reached (List.mem_of_find?_eq_some d.running.2.2.1)
  rw [frames] at order
  have older : d.R.order.rank g.act < d.R.order.rank d.f.act := ((List.pairwise_cons.mp order).1 g hg).2
  have off : ∀ n, Root.binding g.act n ≠ .binding d.f.act y := fun n eq => by
    rw [(Root.binding.inj eq).1] at older
    exact Nat.lt_irrefl _ older
  have away : ∀ n, ConsumeKeeps.NamedAvoids (.binding d.f.act y) d.store g.act n := fun n held hheld =>
    ConsumeKeeps.heldAvoids_of_rootsOf (Q := ExitFacts.accessible d.R.order g.act)
      (fun r hr eq => by
        rw [eq] at hr
        have le := ExitFacts.accessible.le hr
        exact Nat.not_le_of_lt older le)
      (fun ts hts => StackOrder.targetsAfterRow d.reached d.running d.ran hheld hts)
  have store : (rowMachine d).store = d.store := Machine.afterRow_store d.m d.strand d.store d.events
  refine ⟨fun _ => off _, fun fn j b a _ _ _ => ⟨fun _ _ => off _, ?_, ?_, ?_⟩⟩
  · rw [store]
    exact fun _ _ _ _ => away _
  · rw [store]
    exact fun _ _ _ => away _
  · rw [store]
    exact fun g' _ _ held ts hheld hts i ts0 base0 last => recorded_away d (away g'.name) hheld hts last

/-- The consumption of a dead binding of the running frame, after the row, and
events that end no reference keep the running frame's agreement and that of
the frames that wait. -/
theorem consumed_agrees (row : RowEventsAgreeShared) (h : d.R.StepFrom d.m d.strand d.st m')
    (ends : ∀ o hd n, d.ctl ≠ .atomicBegin o hd n) (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {y : String}
    (pending : d.ctl.pendingDest = []) (released : d.ctl.releasedPlaces = [Place.binding d.f.act y])
    (binder : d.ctl.waitingBinder d.node = []) (entry : ∀ z, y ≠ entryName z)
    (dead : y ∉ d.output.live) (noRef : ConsumeKeeps.NoRef (.binding d.f.act y) d.store)
    (put : d.store.put (Place.binding d.f.act y) none = some m'.store)
    (events : ∃ evs : List Event, m'.trace = (rowMachine d).trace ++ evs.toArray ∧
      ∀ e ∈ evs, ConsumeKeeps.Harmless (.binding d.f.act y) e) :
    frameAgrees d.R.lent d.R.tc (d.R.val d.m d.f) m'.store m'.trace (d.R.rootTy d.st.frames m'.store) d.b d.f.act [] []
        d.output = true ∧
      (d.R.valuedAt d.m).SuspendedAgree m' d.st.frames [] d.f callers := by
  have after := after_row d row
  have below := waits_after_row d frames waits
  rw [pending, released, binder] at after
  rw [pending] at below
  have store : (rowMachine d).store = d.store := Machine.afterRow_store d.m d.strand d.store d.events
  have release : ConsumeKeeps.Released (.binding d.f.act y) d.store m'.store := ConsumeKeeps.Released.of_put put
  have gone : m'.store.root? (.binding d.f.act y) = none := by
    obtain ⟨v, eq, empty, _⟩ := ConsumeKeeps.put_shape put
    show m'.store.root? (Place.binding d.f.act y).root = none
    rw [eq, Store.root?_setRoot_self, empty rfl]
  have params : ExitFacts.parameterRoots d.R.order d.store d.f.act d.b :=
    StackOrder.parameterRootsAfterRow d.reached d.running d.ran _ _
  have avoid : ConsumeKeeps.ParamAvoid (.binding d.f.act y) d.store d.f.act d.b :=
    ConsumeKeeps.paramAvoid_of_parameterRoots params fun _ hr eq => hr.2 y eq
  have away := dead_away d dead
  -- the handle's end leaves each frozen value the frames name
  have keptOf : ∀ g ∈ d.st.frames, FrozenBindings.FrozenKept d.store m'.store g.act := fun g hg =>
    FrozenFrames.control_kept h d.running frames d.ran hg
  have refs : ∀ r v ts, d.store.root? r = some v → v.targets = some ts → ∃ a n, r = .binding a n := by
    intro r v ts root targets
    obtain ⟨a, n, eq, _⟩ := StackOrder.refsAfterRow d.reached d.running d.ran (StrandLocal.mem_of_root? root) targets
    exact ⟨a, n, eq⟩
  obtain ⟨fn', j', b', node', a', out', at'⟩ := SharesKept.at_of d.reached d.running d.ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at'.point.symm.trans d.point))
  obtain rfl := Option.some.inj (at'.body.symm.trans d.body)
  obtain rfl := Option.some.inj (at'.left.symm.trans d.out)
  have done := SharesKept.after_row d.reached d.history d.running frames d.ran at' (at'.unbegun ends)
  have top : d.f ∈ d.st.frames := by rw [frames]; exact List.mem_cons_self
  constructor
  · have types : d.R.rootTy d.st.frames m'.store = d.R.rootTy d.st.frames d.store :=
      StrandLocal.stackRootTy_congr release.sameOn d.st.frames fun g _ => release.bindRead noRef g.act
    rw [types]
    refine ConsumeKeeps.frameAgrees_release release noRef refs (keptOf _ top).1 ?_ ?_ ?_ avoid away
      (fun _ h => nomatch h) ?_ ?_ ?_ events after
    · intro g hg valid held root inside
      obtain ⟨G, shared⟩ := done.frame (at'.no_begin ends)
      have paths := SharesKept.output_paths
        (SharesKept.contextOf d.reached d.history d.running frames d.ran at') at'.output
      have moved := (SharesKept.holder_of_frame shared hg valid).kept (rt' := d.R.rootTy d.st.frames d.store)
        (fun _ => rfl) (paths g hg) done.ranges (release.refs noRef d.f.act) (keptOf _ top)
        (fun r _ points => release.root r ?_) fun _ _ _ => rfl
      · refine moved.lands (fun _ => rfl) ((release.root _ fun same => ?_).trans root) inside
        rw [same] at root
        have plain := noRef held root
        cases held with
        | owned => cases inside
        | ref | range => cases plain
      · obtain ⟨held, ts, root, targets, sel⟩ := points
        obtain ⟨one, base⟩ := ConsumeKeeps.heldAvoids_roots (away g hg valid held root) targets
        exact SharesKept.of_points (Z := fun r => r ≠ .binding d.f.act y) ⟨one, base⟩ sel
    · intro x live eq
      rw [(Root.binding.inj eq).2] at live
      exact dead live
    · exact fun z eq => entry z (Root.binding.inj eq).2.symm
    · intro q hq
      rw [List.mem_singleton.mp hq]
      exact .inl rfl
    · intro _ _ some
      rw [gone] at some
      cases some
    · exact fun g hg valid held ts hheld hts i ts0 base0 last => recorded_away d (away g hg valid) hheld hts last
  · have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
    have order := StackOrder.activationOrder d.reached mem
    rw [frames] at order
    have older : ∀ g ∈ callers, d.R.order.rank g.act < d.R.order.rank d.f.act := fun g hg => ((List.pairwise_cons.mp order).1 g hg).2
    have off : ∀ g ∈ callers, ∀ n, Root.binding g.act n ≠ .binding d.f.act y := fun g hg n eq => by
      have lt := older g hg
      rw [(Root.binding.inj eq).1] at lt
      exact Nat.lt_irrefl _ lt
    refine ConsumeKeeps.suspendedAgree_release (R := d.R.valuedAt d.m) (m := rowMachine d) (d := .binding d.f.act y)
      (by rw [store]; exact release) (by rw [store]; exact noRef) (all := callers) ?_ events ?_ ?_ callers [] d.f ?_
      (fun _ hg => hg) ?_ off
      (fun _ h => nomatch h) (by rw [frames]; exact List.mem_cons_self) below
    · have under : ∀ g ∈ callers, g ∈ d.st.frames := fun g hg => by rw [frames]; exact List.mem_cons_of_mem _ hg
      refine ⟨by rw [store]; exact refs, fun g hg => by rw [store]; exact keptOf g (under g hg), fun g hg => ?_⟩
      exact ConsumeKeeps.lands_release (R := d.R) (m := rowMachine d) (frames := d.st.frames) d.reached
        (by rw [store]; exact release) (by rw [store]; exact noRef) (by rw [store]; exact done.ranges)
        (caller_unread d frames hg y) (by rw [store]; exact keptOf g (under g hg))
        (by rw [store]; exact done.keeps g hg)
    · intro g hg
      rw [frames] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact fun z eq => entry z (Root.binding.inj eq).2.symm
      · exact fun _ => off g hg _
    · intro g hg q hq eq
      obtain ⟨reaches, foreign⟩ := StackOrder.destsBelow d.reached mem g hg q hq
      rw [eq] at reaches foreign
      rw [frames] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Nat.lt_irrefl _ (foreign d.f.act y rfl)
      · have le := ExitFacts.accessible.le reaches
        exact Nat.not_le_of_lt (older g hg) le
    · exact fun g hg => by rw [frames]; exact List.mem_cons_of_mem _ hg
    · exact fun g hg => caller_unread d frames hg y

/-- `close_event`, in the terms of the machine the row ran on. -/
theorem close_names {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {store : Store} {evs : List RowEvent} {handle dest : Place} {n : P} (reach : R.Reached m)
    (history : R.AgreedRun m) (run : R.Running m s st f) (hfr : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs (.close handle dest n)) {fn j : Nat} {b : Body Ty} {node : Node Ty}
    {a out : AState Ty} (at' : SharesKept.At R m st f store evs (.close handle dest n) fn j b node a out) :
    ∃ x y, node.evs.getLast? = some (.close x y) ∧ handle = Place.binding f.act y ∧
      dest = Place.binding f.act x ∧ y ∉ out.live ∧ x ≠ y := by
  obtain ⟨x, y, last, from_, to, _, _, dead, ne⟩ :=
    close_event (SharesKept.contextOf reach history run hfr res at') rfl
  exact ⟨x, y, last, from_, to, dead, ne⟩

/-- What the step of a close leaves: its handle's binding is empty, the events
it adds end only references into that binding, its strand goes on at the
control's node and owes at most the end of an object's life. -/
theorem close_step (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    {y : String} {dest : Place} {n : P} (ctl : d.ctl = .close (Place.binding d.f.act y) dest n) :
    ∃ (o : ObjId) (mc : Machine P) (pend : List Pending) (e : List Effect),
      d.store.get? (Place.binding d.f.act y) = some (.owned (.handle o)) ∧
      d.store.put (Place.binding d.f.act y) none = some m'.store ∧ mc.strands = d.m.strands ∧
      pendingPlaces pend = [] ∧
      m' = commit (mc.setStrand { d.st with
        steps := d.st.steps + 1, frames := { d.f with point := n } :: callers, pending := pend }) e ∧
      ∃ evs : List Event, m'.trace = (rowMachine d).trace ++ evs.toArray ∧
        ∀ e ∈ evs, ConsumeKeeps.Harmless (.binding d.f.act y) e := by
  have pend := d.running.2.2.2.1
  have res := d.ran
  rw [ctl] at res
  have straight : d.st.redirect = [] := (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
    d.running.2.2.1).1
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h pend d.running.2.2.2.2.1 frames res
  have still : ∀ q, ({ d.st with steps := d.st.steps + 1, frames := d.f :: callers } : Strand P).reached q = q :=
    fun q => Strand.reached_nil straight q
  simp only [applyControl, still] at control
  split at control
  case h_2 => cases control
  rename_i mc ps closed
  cases control
  obtain ⟨o, store, get, put, grows, life⟩ := ConsumeKeeps.close_shape closed
  rw [Machine.afterRow_store] at get put
  obtain ⟨evs, traced, harmless⟩ := grows.trace ((Machine.afterRow_record _ _ _ _).trans h.2.1.1)
  rw [pend, List.append_nil] at eq
  refine ⟨o, mc, ps, _, get, ?_, grows.strands.trans (Machine.afterRow_strands d.m d.strand d.store d.events),
    ConsumeKeeps.pendingPlaces_of_ends life, eq, evs, ?_, harmless⟩
  · rw [eq]
    exact put.trans (congrArg some grows.store.symm)
  · rw [eq]
    exact traced

theorem close_agrees (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {handle dest : Place} {n : P}
    (ctl : d.ctl = .close handle dest n) : d.R.AllAgree m' ∧ d.R.LeftWith m' d.f := by
  obtain ⟨x, y, _, rfl, _, entry, _, dead, _⟩ := close_event d ctl
  obtain ⟨o, mc, pend, e, get, put, strands, places, eq, events⟩ := close_step d h frames ctl
  have goes := control_edge d
  rw [ctl] at goes
  have noRef : ConsumeKeeps.NoRef (.binding d.f.act y) d.store := by
    intro v hv
    have same : d.store.root? (.binding d.f.act y) = some (.owned (.handle o)) := get
    rw [hv] at same
    cases same
    rfl
  obtain ⟨running, below⟩ := consumed_agrees d row h (fun _ _ _ eq => by rw [ctl] at eq; cases eq)
    frames waits (by rw [ctl]; rfl) (by rw [ctl]; rfl) (by rw [ctl]; rfl)
    entry dead noRef put events
  refine ⟨allAgree_of_others others h (acting_found h eq strands rfl) (fun _ => ?_)
    (fun _ t x old new => none_started h eq strands rfl t x old new), left_with d running⟩
  refine stack_quiet (Strand.awaited_run d.running.2.2.2.2.1) ?_
  show d.R.StackAgrees m' [] (pendingPlaces pend) _
  rw [places]
  exact advance d h frames (cs := d.f.children) goes.2 (acting_found h eq strands rfl) rfl running below

end RowControl

open RowControl

/-- `CloseStepAgrees`, from what #1514 proves. -/
theorem closeStepAgrees_of_obligations (row : RowEventsAgreeShared) (others : OtherStrandsAgree) :
    CloseStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs handle dest n h hp hm hfr hres
  exact ofRow (Q := fun R _ => R.AllAgree m') h hp hm hfr hres fun d h frames waits ctl =>
    (close_agrees d row others h frames waits ctl).1

end Kernel
