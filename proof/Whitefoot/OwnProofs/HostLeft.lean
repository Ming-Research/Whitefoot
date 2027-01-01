module

public import Whitefoot.OwnProofs.HostSteps

/-!
# A strand that waits for the host after it left a node (part L8, #2028)

A host call that waits puts its strand's frame at the node the call goes on at
at once [HOST-2]. So while the strand waits, the invariant judges the frame by
the state on entry to that node, which may say less than the state the call's
node left, where another edge comes to the next node.

`SeqRun.LeftAtHost` says that the frame agrees with the state the call's node
left, but at the place of the outcome. The row of the call gives it (`called`),
a step of another source keeps it (`LeftAtHost.others`), and so does the host's
production (`LeftAtHost.supplied`). When the strand takes the outcome, its frame
agrees with that state everywhere (`LeftAtHost.resumed`).

The writes are those of `HostWrites.lean`. `Level` there leaves the state of the
top frame open, so what is proved of a write for the state on entry to the next
node (`HostWaits.lean`) holds for the state the call's node left as well.
-/

@[expose] public section


namespace Kernel
namespace HostLeft

open HostSites HostWrites SharesKept StrandLocal

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' N : Machine P} {s : StrandId}
  {x : Strand P} {f g : Frame P} {callers : List (Frame P)} {b : Body Ty} {o : AState Ty} {v : Valuation}
  {objects : List ObjId} {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}

/-! ## The strand's frames, the first at the state its node left -/

/-- The first frame `g` under the valuation `v` its node had, and the frames
below it under those they have at `m`. -/
def valued (R : SeqRun C P Ty) (m : Machine P) (g : Frame P) (v : Valuation) : Frame P → Valuation :=
  fun h => if h.act = g.act then v else R.val m h

omit [Code C P] [DecidableEq Ty] in
theorem valued_top : valued R m g v g = v := by simp [valued]

omit [Code C P] [DecidableEq Ty] in
theorem valued_low {h : Frame P} (ne : h.act ≠ g.act) : valued R m g v h = R.val m h := by simp [valued, ne]

/-- The frames `g :: callers`, the first at state `o` of body `b`. Of the storage
of the entry's caller they say nothing. -/
abbrev leftFrames (R : SeqRun C P Ty) (m : Machine P) (objects : List ObjId) (g : Frame P) (callers : List (Frame P))
    (b : Body Ty) (o : AState Ty) (v : Valuation) : Frames P Ty where
  f := g
  callers := callers
  b := b
  a := o
  v := valued R m g v
  objects := objects
  types := R.StateNamed m
  top := False

/-- State `o` of body `b` is what the events of frame `f`'s node leave. -/
structure Leaves (R : SeqRun C P Ty) (f : Frame P) (b : Body Ty) (o : AState Ty) : Prop where
  node : ∃ fn j, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.outAt fn j = some o
  own : ∀ n ∈ o.live, ∃ t, b.decl? n = some (t, .own)
  paths : ∀ z ∈ o.holders, ∀ l ∈ z.targets, Joins.Resolved l ∧ l.suffixResolved

/-- Frame `g` agrees with state `o` but at the place `dest`, and shares its
targets as the state says. Of the states of shared objects its references reach
only those of the objects its strand holds. -/
structure Holds (R : SeqRun C P Ty) (m : Machine P) (objects : List ObjId) (g : Frame P) (callers : List (Frame P))
    (b : Body Ty) (o : AState Ty) (v : Valuation) (dest : Place) : Prop where
  top : frameAgrees R.lent R.tc v m.store m.trace (R.rootTy (g :: callers) m.store) b g.act [dest] [] o = true
  shares : ∃ G, frameShared R.tc v m.store (R.rootTy (g :: callers) m.store) b g.act G o
  states : ∀ z ∈ o.holders, z.invalid = none → ∀ i ts base,
    lastBind m.trace (.binding g.act z.name) = some (i, ts, base) →
      ExitFacts.rootsOf ts base (ExitFacts.stateHeld objects)

/-- The place of the outcome of call `k` of the strand that starts at `origin`
takes it, and until the host has produced it each place the host writes takes
its value. -/
structure Takes (R : SeqRun C P Ty) (T : Frames P Ty) (u : Store) (origin : StrandId) (k : Nat) (dest : Place)
    (writes : List Place) (produced : Option Held) : Prop where
  outcome : ∃ td w, R.env.inputs.hostOutcome origin k = .owned w ∧ fitsTy R.tc td w = true ∧ Lands R T u dest td
  ready : produced = none →
    HostSites.Ready R T u dest writes (R.env.inputs.hostWrites origin k) (R.env.inputs.hostOutcome origin k)

omit [Code C P] in
theorem Takes.map {T T' : Frames P Ty} {u u' : Store} {origin : StrandId}
    (old : Takes R T u origin k dest writes produced)
    (move : ∀ q ∈ dest :: writes, ∀ ty, Lands R T u q ty → Lands R T' u' q ty) :
    Takes R T' u' origin k dest writes produced := by
  obtain ⟨td, w, out, fit, lands⟩ := old.outcome
  exact ⟨⟨td, w, out, fit, move _ List.mem_cons_self _ lands⟩, fun fresh => (old.ready fresh).map move⟩

end HostLeft

open HostLeft in
/-- At `m` strand `s` waits in the activation of frame `f` for the host's
outcome, and its frame agrees with the state the events of the node at `f`'s
point leave, but at the place of the outcome. -/
def SeqRun.LeftAtHost {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P)
    (s : StrandId) (f : Frame P) : Prop :=
  ∃ x g callers k dest writes next produced b o v, m.strand? s = some x ∧
    x.mode = .host k dest writes next produced ∧ x.frames = g :: callers ∧ g.act = f.act ∧
    (∃ fn r, R.nodeOf g.point = some (fn, r) ∧ R.prog[fn]? = some b) ∧ HostLeft.Leaves R f b o ∧
    HostLeft.Holds R m x.holding g callers b o v dest ∧
    HostLeft.Takes R (leftFrames R m x.holding g callers b o v) m.store x.origin k dest writes produced

namespace HostLeft

open HostSites HostWrites SharesKept StrandLocal

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' N : Machine P} {s : StrandId}
  {x : Strand P} {f g : Frame P} {callers : List (Frame P)} {b : Body Ty} {o : AState Ty} {v : Valuation}
  {objects : List ObjId} {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}

/-- The frames that wait agree under valuations that are the same for each. -/
theorem low_vals {V W : Frame P → Valuation} {frames : List (Frame P)} :
    ∀ (gs : List (Frame P)) (holes : List Place) (above : Frame P), (∀ h ∈ gs, W h = V h) →
      ({ R with val := fun _ h => V h } : SeqRun C P Ty).SuspendedAgree m frames holes above gs →
      ({ R with val := fun _ h => W h } : SeqRun C P Ty).SuspendedAgree m frames holes above gs
  | [], _, _, _, _ => trivial
  | h :: gs, holes, above, same, old => by
    simp only [SeqRun.SuspendedAgree] at old ⊢
    obtain ⟨⟨fn, j, c, a, point, body, state, agree⟩, waits, pending, older⟩ := old
    refine ⟨⟨fn, j, c, a, point, body, state, ?_⟩, waits, pending,
      low_vals gs _ h (fun y hy => same y (List.mem_cons_of_mem _ hy)) older⟩
    have agree : frameAgrees R.lent R.tc (V h) m.store m.trace (R.rootTy frames m.store) c h.act (holes ++ above.dests) [] a =
        true := agree
    show frameAgrees R.lent R.tc (W h) m.store m.trace (R.rootTy frames m.store) c h.act (holes ++ above.dests) [] a = true
    rw [same h List.mem_cons_self]
    exact agree

/-- What the strand's frames rest on, in the form a write keeps it in, with the
first frame at the state its node left. -/
theorem level (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (mem : x ∈ m.strands)
    (mode : x.mode = .host k dest writes next produced) (frames : x.frames = g :: callers)
    (body : ∃ fn r, R.nodeOf g.point = some (fn, r) ∧ R.prog[fn]? = some b) (leaves : Leaves R f b o)
    (holds : Holds R m x.holding g callers b o v dest) :
    Level R (leftFrames R m x.holding g callers b o v) m [dest] ∧
      (leftFrames R m x.holding g callers b o v).Static R := by
  obtain ⟨g', callers', b', a, stands, _⟩ := stands_waiting reach run live mem mode
  obtain ⟨rfl, rfl⟩ := List.cons.inj (frames.symm.trans stands.frames)
  obtain ⟨fn, r, point, prog⟩ := body
  have same : b = b' := by
    obtain ⟨fn', r', point', prog', _⟩ := stands.node
    rw [point] at point'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
    exact Option.some.inj (prog.symm.trans prog')
  subst same
  have old := level_waiting reach run live mem mode stands
  have order : (g :: callers).Pairwise fun f g => R.order.rank g.act < R.order.rank f.act := (stands.static reach mem).order
  have below : ∀ h ∈ callers, h.act ≠ g.act := fun h hh eq => by
    have lt := (List.pairwise_cons.mp order).1 h hh
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  have names : ReferenceNames.Names m.store g.act b := old.rests.names g b a (.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨G, shared⟩ := holds.shares
  refine ⟨{ record := old.record, recorded := old.recorded
            rests :=
              { ranges := old.rests.ranges, nd := old.rests.nd, facts := ?_, names := ?_, shares := ⟨G, ?_⟩
                keeps := fun h hh => ?_, roots := old.rests.roots, opened := old.rests.opened
                lent := old.rests.lent, bottom := old.rests.bottom }
            top := ?_, low := ?_, fits := old.fits
            lent := fun (no : False) => no.elim }, order, ⟨fn, r, point, prog⟩, leaves.paths⟩
  · rintro h c e (⟨eh, ec, ee⟩ | ⟨hh, rest⟩)
    · rw [eh, ec, ee]
      show UpdateReturn.Facts R.tc (valued R m g v g) m.store (R.rootTy (g :: callers) m.store) b g.act o
      rw [valued_top]
      exact facts_of reach order List.mem_cons_self point prog leaves.own leaves.paths names shared.1 shared.2.1
    · have facts := old.rests.facts h c e (.inr ⟨hh, rest⟩)
      show UpdateReturn.Facts R.tc (valued R m g v h) m.store (R.rootTy (g :: callers) m.store) c h.act e
      rw [valued_low (below h hh)]
      exact facts
  · rintro h c e (⟨eh, ec, _⟩ | ⟨hh, rest⟩)
    · rw [eh, ec]
      exact names
    · exact old.rests.names h c e (.inr ⟨hh, rest⟩)
  · show frameShared R.tc (valued R m g v g) m.store (R.rootTy (g :: callers) m.store) b g.act G o
    rw [valued_top]
    exact shared
  · have keeps := old.rests.keeps h hh
    show Keeps R (valued R m g v h) m.store (g :: callers) h
    rw [valued_low (below h hh)]
    exact keeps
  · show frameAgrees R.lent R.tc (valued R m g v g) m.store m.trace (R.rootTy (g :: callers) m.store) b g.act [dest] [] o = true
    rw [valued_top]
    exact holds.top
  · exact low_vals (V := R.val m) callers [dest] g (fun h hh => valued_low (below h hh)) old.low

/-- The first frame of the stack agrees and shares its targets after writes. -/
theorem holds_of (after : Level R (leftFrames R m objects g callers b o v) N [dest]) (store : m'.store = N.store)
    (trace : m'.trace = N.trace)
    (states : ∀ z ∈ o.holders, z.invalid = none → ∀ i ts base,
      lastBind m'.trace (.binding g.act z.name) = some (i, ts, base) →
        ExitFacts.rootsOf ts base (ExitFacts.stateHeld objects)) : Holds R m' objects g callers b o v dest := by
  have top : frameAgrees R.lent R.tc (valued R m g v g) N.store N.trace (R.rootTy (g :: callers) N.store) b g.act [dest] [] o =
      true := after.top
  obtain ⟨G, shared⟩ := after.rests.shares
  have shared : frameShared R.tc (valued R m g v g) N.store (R.rootTy (g :: callers) N.store) b g.act G o := shared
  rw [valued_top] at top shared
  exact ⟨by rw [store, trace]; exact top, ⟨G, by rw [store]; exact shared⟩, states⟩

/-! ## The row of the call -/

/-- After the row of a host call that waits, its frame agrees with the state its
node left, and the places the call names take their values. -/
theorem called (d : RowDone C P Ty) (h : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {name : String} {args : List Owned} {n : P}
    (ctl : d.ctl = .host name args true dest writes n) : d.R.LeftAtHost m' d.strand d.f := by
  obtain ⟨call⟩ := HostPlaces.host_call d ctl
  obtain ⟨_, stored, found, top⟩ := HostSteps.waiting_agrees d h stack below ctl
  obtain ⟨j, _, point, _⟩ := onward d (goes call ctl)
  have ready := ready_row stack below call (open_strand h)
  have types : ∀ u, d.R.rootTy ({ d.f with point := n } :: callers) u = d.R.rootTy (d.f :: callers) u :=
    congrFun (stackRootTy_point (prog := d.R.prog) d.point point)
  obtain ⟨G, shared⟩ := (rests_row stack below call).shares
  have lone : ∀ e ∈ d.node.evs, e.standsAlone = true → e = call.e := by
    intro e he is
    have only : d.node.evs = [e] := StateLanding.alone d.toRowWhole he is
    have last := call.last
    rw [only] at last
    simpa using last
  have states := output_states_held d.toRowWhole stack
    (fun y p guard he => by
      have callee := call.callee
      rw [← lone _ he rfl] at callee
      simp [Ev.callee] at callee)
    fun y he => by
      have callee := call.callee
      rw [← lone _ he rfl] at callee
      simp [Ev.callee] at callee
  refine ⟨_, { d.f with point := n }, callers, (d.m.counts d.f.origin).hostCalls, dest, writes, n, none, d.b, d.output,
    d.R.val d.m d.f, found, rfl, rfl, rfl, ⟨d.fn, j, point, d.body⟩,
    ⟨⟨d.fn, d.j, d.point, d.body, d.out⟩, fun _ live => live_own call live,
      SharesKept.output_paths d (d.output_after.trans (Joins.passEvents_fst _ _ _).symm)⟩,
    ⟨?_, ⟨G, ?_⟩, fun z hz valid i ts base last => ?_⟩, ?_⟩
  · rw [types]
    rw [stack] at top
    exact top
  · rw [types, stored]
    exact shared
  · obtain ⟨held, us, root, targets, _⟩ := holder_of_frameAgrees top hz valid
    obtain ⟨_, _, last', _⟩ := ExitHistory.recordedAt h.next_reached _ held us root targets
    cases last'.symm.trans last
    rw [stored] at root
    exact states.1 z hz valid held _ root targets
  · obtain ⟨td, w, out, fit, lands, _⟩ := ready.last
    refine Takes.map (T := rowFrames d callers) (u := d.store) ⟨⟨td, w, out, fit, lands⟩, fun _ => ready⟩
      fun q _ ty lands => lands.move ?_ (by rw [stored]) ?_ (fun _ _ _ _ _ => by rw [stored]) ?_
    · rw [stored]
      exact types d.store
    · rintro h c e (⟨rfl, rfl, rfl⟩ | ⟨mem, rest⟩)
      · exact ⟨d.f, d.output, .inl ⟨rfl, rfl, rfl⟩, rfl, fun _ h => h, fun z hz good => ⟨z, hz, good, rfl⟩⟩
      · exact ⟨h, e, .inr ⟨mem, rest⟩, rfl, fun _ h => h, fun z hz good => ⟨z, hz, good, rfl⟩⟩
    · intro above g rest suf
      have suf : (above :: g :: rest) <:+ ({ d.f with point := n } :: callers) := suf
      rcases List.suffix_cons_iff.mp suf with eq | suf
      · obtain ⟨rfl, tail⟩ := List.cons.inj eq
        exact ⟨d.f, g, rest, by rw [tail]; exact List.suffix_refl _, rfl⟩
      · exact ⟨above, g, rest, suf.trans (List.suffix_cons _ _), rfl⟩

/-- After the row of a host call that does not wait, the strand has left its
node. -/
theorem answered (d : RowDone C P Ty) (h : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {name : String} {args : List Owned} {n : P}
    (ctl : d.ctl = .host name args false dest writes n) : d.R.LeftWith m' d.f := by
  obtain ⟨N, e, after, _, eq⟩ := now_level h stack below ctl
  have top : frameAgrees d.R.lent d.R.tc (d.R.val d.m d.f) N.store N.trace (d.R.rootTy (d.f :: callers) N.store) d.b d.f.act
      [] [] d.output = true := after.top
  refine RowControl.left_with d (val := d.R.val d.m d.f) (rt := d.R.rootTy (d.f :: callers) N.store) (releasing := []) ?_
  rw [eq]
  exact top

/-! ## While the strand waits -/

private theorem last_apart {Z : Root → Prop} {r : Root} (hr : Z r) :
    ∀ (new : List Event) (t : History), (∀ e ∈ new, EvApart Z e) →
      lastBind (t ++ new.toArray) r = lastBind t r
  | [], _, _ => by simp
  | e :: es, t, apart => by
    rw [ConsumeKeeps.append_cons_toArray, last_apart hr es _ fun x hx => apart x (List.mem_cons_of_mem _ hx),
      Creation.last_push]
    split
    · rename_i q ts b hk
      have ne : (q == r) = false := beq_false_of_ne fun eq =>
        (apart e List.mem_cons_self).1 q ts b hk (eq.symm ▸ hr)
      simp [ne]
    · rfl

/-- A step that leaves the strand's record, the roots it reads and the
references into them leaves its frame in agreement with the state its node
left. -/
theorem _root_.Kernel.SeqRun.LeftAtHost.others (left : R.LeftAtHost m s f) (reach : R.Reached m)
    (run : R.AgreedRun m) (after : R.At m') (run' : R.AgreedRun m') (live : m.ended = none)
    (live' : m'.ended = none) (kept : m'.strand? s = m.strand? s)
    (same : ∀ x, m.strand? s = some x → x.frames ≠ [] → SameOn (Readable R.order.home s x.holding) m.store m'.store)
    (events : ∀ x, m.strand? s = some x → x.frames ≠ [] →
      ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable R.order.home s x.holding) e)
    (calm : HandlesKept m.store m'.store ∧
      ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Handled m.store) e) :
    R.LeftAtHost m' s f := by
  obtain ⟨x, g, callers, k, dest, writes, resume, produced, b, o, v, found, mode, frames, act, body, leaves, holds, takes⟩ :=
    left
  have busy : x.frames ≠ [] := by
    rw [frames]
    exact List.cons_ne_nil _ _
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some found
  have sid : x.id = s := ExitOthers.strand_id found
  have found' : m'.strand? s = some x := kept.trans found
  have same := same x found busy
  obtain ⟨new, trace, apart⟩ := events x found busy
  have first : g ∈ x.frames := by
    rw [frames]
    exact List.mem_cons_self
  have ids : ∀ h ∈ g :: callers, R.order.home h.act.1 = s := fun h hh =>
    (ExitHistory.frame_ids reach live mem h (by rw [frames]; exact hh)).trans sid
  have own : ∀ h ∈ g :: callers, ∀ n, m'.store.root? (.binding h.act n) = m.store.root? (.binding h.act n) :=
    fun h hh n => same.root (.binding h.act n) (ids h hh)
  have mine : ∀ n, Readable R.order.home s x.holding (.binding g.act n) := fun _ => ids g List.mem_cons_self
  have types : R.rootTy (g :: callers) m'.store = R.rootTy (g :: callers) m.store := rootTy_same own
  have ranges : rangesWellFormed m.store = true := ranges_at live run.agree found first
  have ranges' : rangesWellFormed m'.store = true := ranges_at live' run'.agree found' first
  have near := readable_of_accessible (holding := x.holding) (ids g List.mem_cons_self)
  have frozen := FrozenFrames.kept_of reach run live calm.1 s x found g first
  -- what the frame's references select outside frozen values is among the roots the strand reads
  have held : ∀ z ∈ o.holders, z.invalid = none → ExitFacts.selectionHeld m.store x.holding g.act z.name :=
    fun z hz valid w ts root targets => by
      obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt reach _ w ts root targets
      exact holds.states z hz valid i ts _ last
  have reads : ∀ {n : String}, ExitFacts.selectionHeld m.store x.holding g.act n → ∀ w ts,
      m.store.root? (.binding g.act n) = some w → w.targets = some ts →
        ExitFacts.rootsOf ts w.support (fun r => r.isFrozen = false → Readable R.order.home s x.holding r) :=
    fun inside w ts root targets => rootsOf_and (StackOrder.targetsAt reach root targets) (inside w ts root targets)
      fun r reached ok nf => near r nf reached ok
  have named : ∀ {n : String}, ExitFacts.selectionHeld m.store x.holding g.act n →
      NamedIn (fun r => r.isFrozen = false → Readable R.order.home s x.holding r) m.store g.act n := fun inside w root =>
    heldIn_of_rootsOf fun ts targets => reads inside w ts root targets
  obtain ⟨g', callers', _, a, stands, _⟩ := stands_waiting reach run live mem mode
  obtain ⟨rfl, rfl⟩ := List.cons.inj (frames.symm.trans stands.frames)
  obtain ⟨fn, r, point, prog⟩ := body
  obtain ⟨fn', r', b', a', point', prog', state⟩ : ∃ fn' r' b' a', R.nodeOf g.point = some (fn', r') ∧
      R.prog[fn']? = some b' ∧ R.stateAt fn' r' = some a' := by
    obtain ⟨fn', r', point', prog', state⟩ := stands.node
    exact ⟨fn', r', _, a, point', prog', state⟩
  have params := ((stateRootsHeld C P Ty R m s x reach live found g first).2 fn' r' b' a' point' prog' state).2
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  obtain rfl := Option.some.inj (prog.symm.trans prog')
  have nd := reach.2.2.1.wellFormed.2.1
  have nd' := after.wellFormed.2.1
  have refs : RefsKept m.store m'.store g.act := .of_same (own g List.mem_cons_self)
  obtain ⟨G, shared⟩ := holds.shares
  have shared' : frameShared R.tc v m'.store (R.rootTy (g :: callers) m'.store) b g.act G o := by
    rw [types]
    refine frame_of_holders (fun z hz valid => ?_) (apart_kept refs shared.2.2)
    refine (holder_of_frame shared hz valid).kept (fun _ => rfl) (leaves.paths z hz) ranges refs frozen
      (fun r nf points => ?_) fun _ _ _ => rfl
    obtain ⟨w, ts, root, targets, sel⟩ := points
    exact same.root r (of_points (reads (held z hz valid) w ts root targets) sel nf)
  refine ⟨x, g, callers, k, dest, writes, resume, produced, b, o, v, found', mode, frames, act, ⟨fn, r, point, prog⟩,
    leaves, ⟨?_, ⟨G, shared'⟩, fun z hz valid i ts base last => ?_⟩, takes.map fun q hq ty lands => ?_⟩
  · rw [types]
    refine frameAgrees_named (lentKept reach run).lentIn same frozen (fun z hz valid w root inside => ?_) calm.2 nd nd'
      (walkFacts_readable reach s x.holding ranges) mine (ranges'.trans ranges.symm)
      (fun y t param inRow => named (params y t param inRow))
      (fun z hz valid => ⟨named (held z hz valid), fun w ts root targets => ExitHistory.recordedAt reach _ w ts root targets⟩)
      ⟨new, [], by rw [trace]; simp, apart, fun _ no => by cases no⟩ (.inl rfl) holds.top
    obtain ⟨ts, targets⟩ : ∃ ts, w.targets = some ts := by
      cases w with
      | owned => cases inside
      | ref | range => exact ⟨_, rfl⟩
    exact (holder_of_frame shared' hz valid).lands (fun _ => rfl) (refs.keep _ _ ts root targets) inside
  · rw [trace, last_apart (mine z.name) new m.trace apart] at last
    exact holds.states z hz valid i ts base last
  · refine lands.move types (same.root q.root (by rw [← sid]; exact OtherRoots.host_readable reach mem mode q hq (pending_unfrozen lands.position)))
      (fun h c e at' => ⟨h, e, at', rfl, fun _ h => h, fun z hz good => ⟨z, hz, good, rfl⟩⟩) (fun h c e at' y => ?_)
      fun above h rest suf => ⟨above, h, rest, suf, rfl⟩
    rcases at' with ⟨eq, _⟩ | ⟨hh, _⟩
    · rw [eq]
      exact own g List.mem_cons_self y
    · exact own h (List.mem_cons_of_mem _ hh) y

/-- The host's production writes the values of the call, each at a place that
takes it, and puts no reference into a root. -/
theorem _root_.Kernel.SeqRun.LeftAtHost.supplied (left : R.LeftAtHost m s f) (reach : R.Reached m)
    (run : R.AgreedRun m) (step : stepAt R.code R.env m (.host s) = some m')
    (events : ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, OtherSteps.Unbinding e) :
    R.LeftAtHost m' s f := by
  obtain ⟨x, g, callers, k, dest, writes, resume, produced, b, o, v, found, mode, frames, act, body, leaves, holds, takes⟩ :=
    left
  obtain ⟨y, k', dest', writes', resume', live, before, mem, sid, _, mode', strands⟩ := HostCalls.produced_strands step
  obtain rfl := Option.some.inj (found.symm.trans before)
  cases mode.symm.trans mode'
  subst sid
  obtain ⟨here, static⟩ := level reach run live mem mode frames body leaves holds
  obtain ⟨_, u, wrote, eq⟩ := OtherRoots.produced_event reach mem mode step
  obtain ⟨td, w, out, fit, after, lands⟩ := (takes.ready rfl).produced reach static wrote (Machine.emit_store _ _ _)
    (Level.emit here _ trivial)
  have found' := Strands.strandAt_setL_self (xs := m.strands)
    (st := HostSites.answered R x k dest writes resume) before rfl
  rw [← strands] at found'
  have store : m'.store = u.store := by
    rw [eq]
    rfl
  refine ⟨HostSites.answered R x k dest writes resume, g, callers, k, dest, writes, resume, _, b, o, v, found', rfl, frames,
    act, body, leaves, holds_of (after.mark m.trace.size) (by rw [eq]; rfl) (by rw [eq]; rfl)
      fun z hz valid i ts base last => ?_, ⟨⟨td, w, out, fit, ?_⟩, fun no => nomatch no⟩⟩
  · obtain ⟨new, trace, quiet⟩ := events
    rw [trace, OtherSteps.last_quiet new m.trace quiet] at last
    exact holds.states z hz valid i ts base last
  · rw [store]
    exact Lands.valued lands

/-- When the strand has taken the outcome it has left the node. -/
theorem _root_.Kernel.SeqRun.LeftAtHost.resumed (left : R.LeftAtHost m s f) (from_ : R.StepFrom m s x m') :
    R.LeftOrWaits m' s f := by
  obtain ⟨y, g, callers, k, dest, writes, resume, produced, b, o, v, found, mode, frames, act, body, leaves, holds, takes⟩ :=
    left
  obtain ⟨reach, _, found', step, _, run, _⟩ := id from_
  obtain rfl := Option.some.inj (found'.symm.trans found)
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some found
  have owes := HostCalls.idle reach.1 reach.2.2.1 mem ⟨_, _, _, _, _, mode⟩
  obtain ⟨m₂, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨y, again, going⟩, more⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (found.symm.trans again)
  obtain ⟨here, static⟩ := level reach run live mem mode frames body leaves holds
  obtain ⟨g', callers', _, _, stands, rfl⟩ := stands_waiting reach run live mem mode
  obtain ⟨rfl, rfl⟩ := List.cons.inj (frames.symm.trans stands.frames)
  have strands := Strands.resumed_strands live found going more owes frames mode taken
  obtain ⟨w, m₁, given', wrote, rfl⟩ := HostCalls.resume_step live found going more owes mode taken
  rw [Strand.reached_nil ((reached_strands reach.1 reach.2.2.1).2.2 x mem).redirect] at wrote
  obtain ⟨td, value, out, fit, lands⟩ := takes.outcome
  have same : w = .owned value := by
    rcases (HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode).2 with none' | some'
    · cases none'.symm.trans given'
    · rw [Option.some.inj (given'.symm.trans some')]
      exact out
  rw [same] at wrote
  have after := write_outcome reach static (Level.emit here s (k := .hostResume k) trivial)
    (by rw [Machine.emit_store]; exact lands) fit wrote
  have top : frameAgrees R.lent R.tc (valued R m g v g) m₁.store m₁.trace (R.rootTy (g :: callers) m₁.store) b g.act [] [] o =
      true := after.top
  obtain ⟨fn, j, point, prog, state⟩ := leaves.node
  have strands : m'.strands = Strands.setL m.strands { x with steps := x.steps + 1, mode := .run } := by
    rw [eq]
    exact strands
  have sid : x.id = s := ExitOthers.strand_id found
  refine ⟨{ x with steps := x.steps + 1, mode := .run }, g, callers, own_strand from_ strands sid, frames, act,
    .inl ⟨rfl, fn, j, b, o, valued R m g v g, R.rootTy (g :: callers) m₁.store, [], point, prog, state, ?_⟩⟩
  rw [← act, eq]
  exact top

end HostLeft
end Kernel
