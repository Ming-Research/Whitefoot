import Whitefoot.OwnProofs.HostNow
import Whitefoot.OwnProofs.OtherRoots

/-!
# A strand that waits for the host (#1876)

From the host call that waits to the step that takes its outcome, the store at
the roots the strand reads is what the call's row left there but for the values
the host writes (`OtherRoots.waiting`). So the places the host writes and the
place of the outcome take their values at every machine between the two
(`awaits`), as they do where the row ends (`HostSites.ready_row`).

`level_waiting` gives both invariants of the strand's frames in the form
`HostWrites.lean` writes values in, and `Level.arrives` takes them back to the
invariants of the next machine under its own valuations. The host's production
(`produced`) and the resume (`resumed`) are writes between the two.
-/

namespace Kernel
namespace HostSites

open HostPlaces HostWrites RowKept WaitingWrites WaitingKept Strands SharesKept
open Realized (StackStatesFit HeaderFit OpenFit CallerKept CallerFit)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' m₀ : Machine P} {x X : Strand P}
  {f : Frame P} {callers : List (Frame P)} {b : Body Ty} {a : AState Ty} {k : Nat} {dest : Place}
  {writes : List Place} {next : P} {produced : Option Held}

/-- The frames of strand `x`, the first at state `a` of body `b`, valued as at
machine `m`. -/
abbrev framesAt (R : Realized C P Ty) (m : Machine P) (x : Strand P) (f : Frame P) (callers : List (Frame P))
    (b : Body Ty) (a : AState Ty) : Frames P Ty where
  f := f
  callers := callers
  b := b
  a := a
  v := R.val m
  objects := x.holding
  types := R.StateNamed m
  top := x.id = []

/-- The first frame of strand `x` is `f`, above `callers`, on entry to a node
of body `b` with state `a`. -/
structure Stands (R : Realized C P Ty) (x : Strand P) (f : Frame P) (callers : List (Frame P)) (b : Body Ty)
    (a : AState Ty) : Prop where
  frames : x.frames = f :: callers
  node : ∃ fn j, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a

/-! ## Places that take a value, in another store -/

omit [Code C P] in
/-- A place that takes a value takes it in a store that agrees at the place's
root and at the frames' bindings, for frames of the same types that hold no
more valid. -/
theorem _root_.Kernel.HostWrites.Lands.move {T T' : Frames P Ty} {u u' : Store} {q : Place} {ty : Ty} (old : Lands R T u q ty)
    (types : R.rootTy T'.all u' = R.rootTy T.all u) (root : u'.root? q.root = u.root? q.root)
    (sites : ∀ g' c e', T'.At R g' c e' → ∃ g e, T.At R g c e ∧ g.act = g'.act ∧ (∀ n ∈ e.live, n ∈ e'.live) ∧
      ∀ z' ∈ e'.holders, z'.invalid = none → ∃ z ∈ e.holders, z.invalid = none ∧ z.name = z'.name)
    (bindings : ∀ g' c e', T'.At R g' c e' → ∀ n, u'.root? (.binding g'.act n) = u.root? (.binding g'.act n))
    (dests : ∀ above' g' rest', (above' :: g' :: rest') <:+ T'.all →
      ∃ above g rest, (above :: g :: rest) <:+ T.all ∧ above.dests = above'.dests) : Lands R T' u' q ty where
  fixed := old.fixed
  position := by
    rw [types, (CallFill.position_root root).2]
    exact old.position
  site g' c e' here := by
    obtain ⟨g, e, before, act, live, held⟩ := sites g' c e' here
    have site := old.site g c e before
    rw [act] at site
    have same := bindings g' c e' here
    refine { dead := fun n out => site.dead n fun mem => out (live n mem), entries := fun n row w at' => ?_
             clear := fun z' mem valid w at' => ?_, keys := fun z' mem valid w at' => ?_ }
    · rw [same] at at'
      exact site.entries n row w at'
    · rw [same] at at'
      obtain ⟨z, hz, good, name⟩ := held z' mem valid
      rw [← name] at at'
      exact site.clear z hz good w at'
    · rw [same] at at'
      obtain ⟨z, hz, good, name⟩ := held z' mem valid
      rw [← name] at at'
      exact site.keys z hz good w at'
  aside above' g' rest' suf p hp := by
    obtain ⟨above, g, rest, before, eq⟩ := dests above' g' rest' suf
    exact old.aside above g rest before p (by rw [eq]; exact hp)

omit [Code C P] in
/-- The valuations and the objects of the frames say nothing of the places. -/
theorem _root_.Kernel.HostWrites.Lands.valued {u : Store} {q : Place} {ty : Ty} {v v' : Frame P → Valuation} {o o' : List ObjId}
    {types types' : ObjId → Ty → Prop} {p p' : Prop}
    (old : Lands R { f, callers, b, a, v := v, objects := o, types, top := p } u q ty) :
    Lands R { f, callers, b, a, v := v', objects := o', types := types', top := p' } u q ty :=
  old.move rfl rfl (fun g _ e here => ⟨g, e, here, rfl, fun _ h => h, fun z hz good => ⟨z, hz, good, rfl⟩⟩)
    (fun _ _ _ _ _ => rfl) fun above g rest suf => ⟨above, g, rest, suf, rfl⟩

omit [Code C P] in
theorem Ready.map {T T' : Frames P Ty} {u u' : Store} {gives : List Held} {outcome : Held}
    (ready : Ready R T u dest writes gives outcome)
    (move : ∀ q ∈ dest :: writes, ∀ ty, Lands R T u q ty → Lands R T' u' q ty) :
    Ready R T' u' dest writes gives outcome := by
  obtain ⟨td, v, out, fit, lands, ps, eq, given, each, apart, aside⟩ := ready.last
  refine ⟨td, v, out, fit, move _ List.mem_cons_self _ lands, ps, eq, given, fun p hp => ?_, apart, aside⟩
  refine move _ (List.mem_cons_of_mem _ ?_) _ (each p hp)
  rw [eq]
  exact List.mem_map_of_mem hp

/-! ## The frames of a strand that waits -/

omit [Code C P] in
theorem same_state {c : P} {fn j fn' j' : Nat} {b' : Body Ty} {a' : AState Ty} (point : R.nodeOf c = some (fn, j))
    (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a) (point' : R.nodeOf c = some (fn', j'))
    (body' : R.prog[fn']? = some b') (state' : R.stateAt fn' j' = some a') :
    fn' = fn ∧ j' = j ∧ b' = b ∧ a' = a := by
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [body] at body'
  rw [state] at state'
  exact ⟨rfl, rfl, (Option.some.inj body').symm, (Option.some.inj state').symm⟩

/-- Each frame that waits on a call holds no prepared reference. -/
theorem suspended_unprepared (reach : R.Reached m) {frames : List (Frame P)} :
    ∀ (gs : List (Frame P)) (holes : List Place) (top : Frame P), R.SuspendedAgree m frames holes top gs →
      ∀ g ∈ gs, noPreparedRefs m.store g.act = true
  | [], _, _, _, g, mem => by cases mem
  | y :: ys, holes, top, agree, g, mem => by
    simp only [Realized.SuspendedAgree] at agree
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨_, _, _, _, waits⟩ := waits_of reach agree.2.1
      exact waits.unprepared
    · exact suspended_unprepared reach ys _ y agree.2.2.2 g mem

/-- The names under which the frames of a strand that waits for the host hold
references. -/
theorem waiting_names (reach : R.Reached m) (live : m.ended = none) (mem : x ∈ m.strands)
    (mode : x.mode = .host k dest writes next produced) {g : Frame P} (hg : g ∈ x.frames) {fn j : Nat}
    (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b) :
    ReferenceNames.Names m.store g.act b := by
  have ready := FrameSteps.ready (ReferenceNames.nameTracking R) reach live mem
  simp only [FrameSteps.Ready, mode] at ready
  obtain ⟨_, names⟩ := FrameSteps.Stack.mem ready.2 g hg
  exact (show ReferenceNames.NamesAt R m.store g from names) fn j b point body

/-- What the invariant says of a strand that waits for the host: its frames
agree but at the place the outcome goes to. -/
theorem waiting_agrees (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (mem : x ∈ m.strands)
    (mode : x.mode = .host k dest writes next produced) (frames : x.frames = f :: callers) :
    R.FrameAgreesAt m (f :: callers) f [dest] [] ∧ R.SuspendedAgree m (f :: callers) [dest] f callers := by
  have all := run.agree.2 live x.id x (OtherRoots.strand_of reach mem)
  have awaited : x.awaited = [dest] := by
    unfold Strand.awaited
    rw [mode]
  rw [awaited, HostCalls.idle reach.1 reach.2.2.1 mem ⟨_, _, _, _, _, mode⟩, frames] at all
  exact all

theorem stands_waiting (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (mem : x ∈ m.strands)
    (mode : x.mode = .host k dest writes next produced) :
    ∃ f callers b a, Stands R x f callers b a ∧ next = f.point := by
  have shape := ((reached_strands reach.1 reach.2.2.1).2.2 x mem).mode
  rcases shape with h | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨f, callers, _, _, _, _, frames, h⟩
  · rw [mode] at h
    cases h
  · rw [mode] at h
    cases h
  · rw [mode] at h
    cases h
  · have same := mode.symm.trans h
    cases same
    obtain ⟨⟨fn, j, b, a, point, body, state, _⟩, _⟩ := waiting_agrees reach run live mem mode frames
    exact ⟨f, callers, b, a, ⟨frames, fn, j, point, body, state⟩, rfl⟩

theorem Stands.static (stands : Stands R x f callers b a) (reach : R.Reached m) (mem : x ∈ m.strands) :
    (framesAt R m x f callers b a).Static R := by
  obtain ⟨fn, j, point, body, state⟩ := stands.node
  have order := StackOrder.activationOrder reach mem
  rw [stands.frames] at order
  exact ⟨order.imp And.right, ⟨fn, j, point, body⟩, state_paths reach body state⟩

/-- Both invariants of the frames of a strand that waits for the host, and
what they rest on, in the form a write keeps them in. -/
theorem level_waiting (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (mem : x ∈ m.strands)
    (mode : x.mode = .host k dest writes next produced) (stands : Stands R x f callers b a)
    (bare : noPreparedRefs m.store f.act = true) : Level R (framesAt R m x f callers b a) m [dest] := by
  have frames := stands.frames
  obtain ⟨fn, j, point, body, state⟩ := stands.node
  obtain ⟨⟨fn', j', b', a', point', body', state', agree⟩, low⟩ := waiting_agrees reach run live mem mode frames
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_state point body state point' body' state'
  have found := OtherRoots.strand_of reach mem
  have order : (f :: callers).Pairwise fun f g => g.act.2 < f.act.2 := (stands.static reach mem).order
  have shares : ∀ g ∈ f :: callers, Keeps R (R.val m g) m.store (f :: callers) g := fun g hg => by
    have each := run.share live x.id x found g (by rw [frames]; exact hg)
    rw [frames] at each
    exact each
  have names : ∀ g ∈ f :: callers, ∀ {fn j : Nat} {b : Body Ty}, R.nodeOf g.point = some (fn, j) →
      R.prog[fn]? = some b → ReferenceNames.Names m.store g.act b := fun g hg _ _ _ point body =>
    waiting_names reach live mem mode (by rw [frames]; exact hg) point body
  have facts : ∀ g ∈ f :: callers, noPreparedRefs m.store g.act = true → ∀ {fn j : Nat} {b : Body Ty} {a : AState Ty},
      R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
        UpdateReturn.Facts R.tc (R.val m g) m.store (R.rootTy (f :: callers) m.store) b g.act a := by
    intro g hg empty fn j b a point body state
    obtain ⟨⟨fn', j', b', a', G, point', body', state', shared⟩, _⟩ := shares g hg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_state point body state point' body' state'
    exact facts_of reach order hg point body empty (fun _ live => state_own reach body state live)
      (state_paths reach body state) (names g hg point body) shared.1
  have awaited : x.awaited = [dest] := by
    unfold Strand.awaited
    rw [mode]
  have kept := ReturnPlaces.callerFit reach run x mem
  have typed : ∀ y t, R.nodeOf.callerTy (callerRoot y) = some t →
      R.rootTy (f :: callers) m.store (callerRoot y) = some t := fun y t typed =>
    (ReturnPlaces.caller_type reach mem (gs := f :: callers) (fun k hk => by rw [frames]; exact hk)
      (StackOrder.callerAct_of_typed reach typed) m.store y).trans typed
  refine
    { record := ExitHistory.recording reach
      recorded := fun r w ts root targets => ?_
      rests :=
        { ranges := ExitOthers.rangesWellFormed_of_frameAgrees agree
          nd := (reachableWellFormed C P R.code R.env m reach.2.2.1).2.1
          facts := ?_, names := ?_, shares := ?_
          keeps := fun g hg => shares g (List.mem_cons_of_mem _ hg)
          roots := fun above g rest suf p hp => ?_, opened := fun g hg opened o ho t named => ?_
          lent := typed, bottom := fun k last => kept.bottom k (by rw [frames]; exact last) }
      top := agree
      low := (Realized.suspendedAgree_valuedAt (R := R) (m := m) (x := m) (y := m) rfl rfl [dest] f callers
        fun _ _ => rfl).mpr low
      fits := ?_, lent := fun top y t given => ?_ }
  · obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt reach r w ts root targets
    exact ⟨i, last⟩
  · rintro g c e (⟨rfl, rfl, rfl⟩ | ⟨hg, fn, r, point, body, state⟩)
    · exact facts _ List.mem_cons_self bare point body state
    · exact facts g (List.mem_cons_of_mem _ hg) (suspended_unprepared reach callers _ _ low g hg) point body state
  · rintro g c e (⟨rfl, rfl, rfl⟩ | ⟨hg, fn, r, point, body, _⟩)
    · exact names _ List.mem_cons_self point body
    · exact names g (List.mem_cons_of_mem _ hg) point body
  · obtain ⟨⟨fn', j', b', a', G, point', body', state', shared⟩, _⟩ := shares f List.mem_cons_self
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_state point body state point' body' state'
    exact ⟨G, shared⟩
  · obtain ⟨younger, eq⟩ := suf
    obtain ⟨_, _, _, t, _, _, _, position⟩ := OpenStates.pending_of_suspended callers [dest] f low younger above g
      rest eq.symm p hp
    have typed := (Bool.and_eq_true_iff.mp position).1
    have whole := suffix_root reach mem (gs := g :: rest)
      (by rw [frames]; exact (List.suffix_cons above _).trans ⟨younger, eq⟩) typed
    rw [frames] at whole
    exact whole
  · show R.rootTy (f :: callers) m.store (.state o) = some t
    have hg : g ∈ x.frames := by rw [frames]; exact hg
    obtain ⟨younger, older, split⟩ := List.append_of_mem hg
    rw [← frames]
    exact OpenStates.state_type reach mem ((Hold.hold_inv reach).sh x mem) (fun _ h => h) hg split opened ho named
  · have fits := (run.fits x mem).1
    rw [awaited, frames] at fits
    exact fits
  · have fits := kept.fit (by rw [frames]; exact List.cons_ne_nil _ _) top y t given
    rw [awaited, frames] at fits
    exact fits

/-- Frames that agree with a machine under the valuations of the machine a step
starts from hold both invariants of the machine it leaves, under that
machine's valuations. -/
theorem _root_.Kernel.HostWrites.Level.arrives {N : Machine P} {L : List Place} (level : Level R (framesAt R m x f callers b a) N L)
    (stands : Stands R x f callers b a) (reach : R.Reached m) {src : StepSource} (goes : src ≠ .terminate)
    (step : stepAt R.code R.env m src = some m') {s : StrandId} (found : m.strand? s = some x)
    (found' : m'.strand? s = some X) (stack : X.frames = x.frames) (store : m'.store = N.store)
    (trace : ∀ r, refValid N.trace r = true → refValid m'.trace r = true) :
    R.StackAgrees m' L [] X.frames ∧
      ∀ g ∈ X.frames, R.SharesAt m' X.frames g ∧ R.PreparedAt m'.store X.frames g := by
  have before := stands.frames
  have after : X.frames = f :: callers := stack.trans before
  obtain ⟨fn, j, point, body, state⟩ := stands.node
  have kept := fun g (hg : g ∈ x.frames) =>
    capturesKept_of_realizes reach.1 m m' src s s x X g g reach.2.2.1 goes step found hg found' rfl
  constructor
  · rw [after]
    refine ⟨⟨fn, j, b, a, point, body, state, frameAgrees_of_carried
      ((kept f (by rw [before]; exact List.mem_cons_self)).1 callers after fn j b a point body
        (Realized.ins_of_stateAt body state)).1 ?_⟩, ?_⟩
    · rw [store]
      exact ConsumeKeeps.frameAgrees_valid (fun _ h => h) trace level.top
    · refine (Realized.suspendedAgree_valuedAt (R := R) (m := m) (x := m') (y := m') rfl rfl L f callers
        fun g hg => ?_).mp ?_
      · exact (kept g (by rw [before]; exact List.mem_cons_of_mem _ hg)).2.2 f callers f callers before hg after hg
      · have low : (R.valuedAt m).SuspendedAgree N (f :: callers) L f callers := level.low
        exact ConsumeKeeps.suspendedAgree_valid (m := m) (x := N) store trace callers L f low
  · have wf : rangesWellFormed m'.store = true := by
      rw [store]
      exact level.rests.ranges
    intro g hg
    rw [after] at hg
    have keeps : Keeps R (R.val m g) m'.store X.frames g := by
      rw [after, store]
      rcases List.mem_cons.mp hg with rfl | hg
      · obtain ⟨G, shared⟩ := level.rests.shares
        have here : (framesAt R m x g callers b a).At R g b a := .inl ⟨rfl, rfl, rfl⟩
        exact ⟨⟨fn, j, b, a, G, point, body, state, shared⟩,
          (SharesKept.Idle.of_empty (level.rests.facts g b a here).unprepared).prepared⟩
      · exact level.rests.keeps g hg
    refine keeps.land reach wf (carried_at reach goes step found found' before after rfl ?_)
    rcases List.mem_cons.mp hg with rfl | hg
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨hg, hg⟩

/-! ## The places a waiting call writes -/

/-- What a strand's waiting host call `k` rests on at machine `m`: its first
frame holds no prepared reference, the place of the outcome takes it and, until
the host has produced it, each place the host writes takes its value. -/
def Awaits (R : Realized C P Ty) (m : Machine P) (x : Strand P) (k : Nat) (dest : Place) (writes : List Place)
    (produced : Option Held) : Prop :=
  ∀ f callers b a, Stands R x f callers b a →
    ((m.store.roots.map (·.1)).Nodup → noPreparedRefs m.store f.act = true) ∧
    (∃ td v, R.env.inputs.hostOutcome x.origin k = .owned v ∧ fitsTy R.tc td v = true ∧
      Lands R (framesAt R m x f callers b a) m.store dest td) ∧
    (produced = none → Ready R (framesAt R m x f callers b a) m.store dest writes
      (R.env.inputs.hostWrites x.origin k) (R.env.inputs.hostOutcome x.origin k))

/-- Where the row of a call that waits ends, its frame already stands where the
call goes on, and the places it names take their values there. -/
theorem call_awaits {d : RowDone C P Ty} (stack : d.st.frames = d.f :: callers) (live : d.st.completed = false)
    {name : String} {args : List Owned} (ctl : d.ctl = .host name args true dest writes next)
    (store : m'.store = d.store) :
    Awaits d.R m' (HostCalls.waiting d.st d.f callers (d.m.counts d.f.origin).hostCalls dest writes next none)
      (d.m.counts d.f.origin).hostCalls dest writes none := by
  obtain ⟨h⟩ := host_call d ctl
  have below := (OpenStates.running_agrees d.history d.running stack).2
  have ready := ready_row stack below h live
  obtain ⟨j, e, point, _, state, tr⟩ := onward d (goes h ctl)
  intro f' cs b' a' stands
  have frames : { d.f with point := next } :: callers = f' :: cs := stands.frames
  obtain ⟨rfl, rfl⟩ := List.cons.inj frames
  obtain ⟨fn', j', point', body', state'⟩ := stands.node
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_state (R := d.R) (c := next) point d.body state point' body' state'
  have moved : Ready d.R (framesAt d.R m' (HostCalls.waiting d.st d.f callers (d.m.counts d.f.origin).hostCalls dest
      writes next none) { d.f with point := next } callers d.b a') m'.store dest writes
      (d.R.env.inputs.hostWrites d.f.origin (d.m.counts d.f.origin).hostCalls)
      (d.R.env.inputs.hostOutcome d.f.origin (d.m.counts d.f.origin).hostCalls) := by
    refine ready.map fun q _ ty lands => lands.move ?_ (by rw [store]) ?_ (fun _ _ _ _ _ => by rw [store]) ?_
    · rw [store]
      exact congrFun (stackRootTy_point (prog := d.R.prog) d.point point) d.store
    · rintro g c s (⟨rfl, rfl, rfl⟩ | ⟨mem, rest⟩)
      · refine ⟨d.f, d.output, .inl ⟨rfl, rfl, rfl⟩, rfl, fun n live => (tr.live n).mp live, fun z hz good => ?_⟩
        obtain ⟨y, hy, name', good', _⟩ := tr.refs z hz good
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        rw [Holder.atHeader_invalid] at good'
        rw [Holder.atHeader_name] at name'
        exact ⟨w, hw, good', name'⟩
      · exact ⟨g, s, .inr ⟨mem, rest⟩, rfl, fun _ h => h, fun z hz good => ⟨z, hz, good, rfl⟩⟩
    · intro above g rest suf
      have suf : (above :: g :: rest) <:+ ({ d.f with point := next } :: callers) := suf
      rcases List.suffix_cons_iff.mp suf with eq | suf
      · obtain ⟨rfl, tail⟩ := List.cons.inj eq
        exact ⟨d.f, g, rest, by rw [tail]; exact List.suffix_refl _, rfl⟩
      · exact ⟨above, g, rest, suf.trans (List.suffix_cons _ _), rfl⟩
  refine ⟨fun _ => ?_, ?_, fun _ => moved⟩
  · rw [store]
    exact unprepared h
  · obtain ⟨td, v, out, fit, lands, _⟩ := moved.last
    exact ⟨td, v, out, fit, lands⟩

/-- The host's writes for a waiting call leave the strand's frames in
agreement but at the place of the outcome, which takes it. -/
theorem produced_level (reach : R.Reached m) (run : R.AgreedRun m) (mem : x ∈ m.strands)
    (mode : x.mode = .host k dest writes next none) (step : stepAt R.code R.env m (.host x.id) = some m')
    (awaits : Awaits R m x k dest writes none) (stands : Stands R x f callers b a) :
    ∃ (N : Machine P) (td : Ty) (v : Owned), Level R (framesAt R m x f callers b a) N [dest] ∧
      m'.store = N.store ∧ m'.trace = N.trace ∧ R.env.inputs.hostOutcome x.origin k = .owned v ∧
      fitsTy R.tc td v = true ∧ Lands R (framesAt R m x f callers b a) N.store dest td := by
  obtain ⟨_, _, _, _, _, live, _⟩ := HostCalls.produced_strands step
  obtain ⟨bare, _, ready⟩ := awaits f callers b a stands
  have level := level_waiting reach run live mem mode stands
    (bare (reachableWellFormed C P R.code R.env m reach.2.2.1).2.1)
  obtain ⟨vs, u, wrote, eq⟩ := OtherRoots.produced_event reach mem mode step
  obtain ⟨td, v, out, fit, after, lands⟩ := (ready rfl).produced reach (stands.static reach mem) wrote
    (Machine.emit_store _ _ _) (Level.emit level _ trivial)
  exact ⟨u.markHost m.trace.size, td, v, after.mark _, by rw [eq]; rfl, by rw [eq]; rfl, out, fit, lands⟩

theorem awaits_waiting (reach : R.Reached m) (run : R.AgreedRun m) (mem : x ∈ m.strands)
    (mode : x.mode = .host k dest writes next produced) : Awaits R m x k dest writes produced := by
  refine OtherRoots.waiting (R := R) (Q := fun m x => ∀ k dest writes next produced,
    x.mode = .host k dest writes next produced → Awaits R m x k dest writes produced) ?_ ?_ ?_ reach run x mem
    ⟨_, _, _, _, _, mode⟩ k dest writes next produced mode
  · intro m m₁ s st f callers store evs name args dest writes next here agreed _ step made k d ws n p mode
    cases (show (Mode.host (m.counts f.origin).hostCalls dest writes next none : Mode P) = .host k d ws n p from mode)
    have res : R.result m st f = .ok store evs (.host name args true dest writes next) := made.row
    exact with_control (Q := fun R m f st store => st.completed = false → m₁.store = store →
        Awaits R m₁ (HostCalls.waiting st f callers (m.counts f.origin).hostCalls dest writes next none)
          (m.counts f.origin).hostCalls dest writes none)
      (fun d stack ctl live store => call_awaits stack live ctl store) here agreed made.running made.frames res
      made.live (OtherRoots.made_store made step)
  · intro m m' x here _ before _ waits same old k d ws n p mode f callers b a stands
    obtain ⟨bare, last, ready⟩ := old k d ws n p mode f callers b a stands
    have own : ∀ g ∈ f :: callers, ∀ y, m'.store.root? (.binding g.act y) = m.store.root? (.binding g.act y) :=
      fun g hg y => same (.binding g.act y)
        ((reached_inv1 here.1 here.2.2.1).2 x before g (by rw [stands.frames]; exact hg)).1
    have move : ∀ q ∈ d :: ws, ∀ ty, Lands R (framesAt R m x f callers b a) m.store q ty →
        Lands R (framesAt R m' x f callers b a) m'.store q ty := fun q hq ty lands => by
      refine lands.move (rootTy_same own) (same q.root (OtherRoots.host_readable here before mode q hq))
        (fun g c e at' => ?_) (fun g c e at' y => ?_) fun above g rest suf => ⟨above, g, rest, suf, rfl⟩
      · exact ⟨g, e, at', rfl, fun _ h => h, fun z hz good => ⟨z, hz, good, rfl⟩⟩
      · rcases at' with ⟨rfl, _⟩ | ⟨hg, _⟩
        · exact own _ List.mem_cons_self y
        · exact own g (List.mem_cons_of_mem _ hg) y
    refine ⟨fun nd => ?_, ?_, fun fresh => (ready fresh).map move⟩
    · exact unprepared_same (fun n _ => own f List.mem_cons_self n) nd
        (bare (reachableWellFormed C P R.code R.env m here.2.2.1).2.1)
    · obtain ⟨td, v, out, fit, lands⟩ := last
      exact ⟨td, v, out, fit, move _ List.mem_cons_self _ lands⟩
  · intro m m' x k d ws n here agreed step before mode old k' d' ws' n' p mode' f callers b a stands
    cases (show (Mode.host k d ws n (some (R.env.inputs.hostOutcome x.origin k)) : Mode P) = .host k' d' ws' n' p
      from mode')
    obtain ⟨N, td, v, level, store, _, out, fit, lands⟩ := produced_level here agreed before mode step
      (old k d ws n none mode) (stands := (⟨stands.frames, stands.node⟩ : Stands R x f callers b a))
    refine ⟨fun _ => ?_, ⟨td, v, out, fit, ?_⟩, fun no => nomatch no⟩
    · rw [store]
      exact (level.rests.facts f b a (.inl ⟨rfl, rfl, rfl⟩)).unprepared
    · rw [store]
      exact Lands.valued lands

/-! ## The host's production -/

/-- The strand after the host's production. -/
abbrev answered (R : Realized C P Ty) (x : Strand P) (k : Nat) (dest : Place) (writes : List Place) (next : P) :
    Strand P :=
  { x with mode := .host k dest writes next (some (R.env.inputs.hostOutcome x.origin k)) }

/-- The strand the host produces for, before and after, with its frames in
agreement but at the place of the outcome. -/
theorem production (reach : R.Reached m) (run : R.AgreedRun m) {s : StrandId}
    (step : stepAt R.code R.env m (.host s) = some m') :
    ∃ (x : Strand P) (k : Nat) (dest : Place) (writes : List Place) (next : P) (N : Machine P) (f : Frame P)
      (callers : List (Frame P)) (b : Body Ty) (a : AState Ty), m.ended = none ∧ m.strand? s = some x ∧ x.id = s ∧
      x.pending = [] ∧ Stands R x f callers b a ∧ Level R (framesAt R m x f callers b a) N [dest] ∧
      m'.store = N.store ∧ m'.trace = N.trace ∧
      m'.strands = setL m.strands (answered R x k dest writes next) ∧ m'.strand? s = some (answered R x k dest writes next) := by
  obtain ⟨x, k, dest, writes, next, live, found, mem, id, _, mode, strands⟩ := HostCalls.produced_strands step
  subst id
  obtain ⟨f, callers, b, a, stands, _⟩ := stands_waiting reach run live mem mode
  obtain ⟨N, _, _, level, store, trace, _⟩ := produced_level reach run mem mode step
    (awaits_waiting reach run mem mode) stands
  refine ⟨x, k, dest, writes, next, N, f, callers, b, a, live, found, rfl,
    HostCalls.idle reach.1 reach.2.2.1 mem ⟨_, _, _, _, _, mode⟩, stands, level, store, trace, strands, ?_⟩
  have eq := strandAt_setL_self (st := answered R x k dest writes next) (xs := m.strands) found rfl
  rw [← strands] at eq
  exact eq

/-- The host's production keeps both invariants of the strand it is for. -/
theorem production_own (reach : R.Reached m) (run : R.AgreedRun m) {s : StrandId}
    (step : stepAt R.code R.env m (.host s) = some m') (found : m'.strand? s = some X) :
    R.StackAgrees m' X.awaited (pendingPlaces X.pending) X.frames ∧
      ∀ g ∈ X.frames, R.SharesAt m' X.frames g ∧ R.PreparedAt m'.store X.frames g := by
  obtain ⟨x, k, dest, writes, next, N, f, callers, b, a, _, before, _, owes, stands, level, store, trace, _, after⟩ :=
    production reach run step
  obtain rfl := Option.some.inj (after.symm.trans found)
  have arrived := level.arrives stands reach (src := .host s) (fun h => nomatch h) step before after rfl store
    (fun r ok => by rw [trace]; exact ok)
  refine ⟨?_, arrived.2⟩
  show R.StackAgrees m' [dest] (pendingPlaces x.pending) x.frames
  rw [owes]
  exact arrived.1

/-- Every other strand is as it was. -/
theorem production_others (reach : R.Reached m) (run : R.AgreedRun m) {s t : StrandId}
    (step : stepAt R.code R.env m (.host s) = some m') (ne : t ≠ s) {o : Strand P} (found : m'.strand? t = some o) :
    m.ended = none ∧ m.strand? t = some o ∧ OtherStrands.Quiet (StrandLocal.Readable t o.holding) m m' := by
  obtain ⟨x, k, dest, writes, next, _, _, _, _, _, live, _, id, _, _, _, _, _, strands, _⟩ := production reach run step
  rcases strand_after strands id found with ⟨same, _⟩ | ⟨_, before⟩
  · exact absurd same ne
  · exact ⟨live, before, OtherStrands.production_quiet reach run.agree.1 step ne before⟩

theorem production_agrees (reach : R.Reached m) (run : R.AgreedRun m) {s : StrandId}
    (step : stepAt R.code R.env m (.host s) = some m') : R.AllAgree m' := by
  refine ⟨(FrameStep.inv_reaches (reach.2.2.1.tail step) (FrameStep.inv_start R.code)).record, fun _ t o found => ?_⟩
  by_cases same : t = s
  · subst same
    exact (production_own reach run step found).1
  obtain ⟨live, before, quiet⟩ := production_others reach run step same found
  have old := run.agree.2 live t o before
  cases frames : o.frames with
  | nil => exact True.intro
  | cons g rest =>
    have ranges : rangesWellFormed m.store = true :=
      ranges_at live run.agree before (g := g) (by rw [frames]; exact List.mem_cons_self)
    obtain ⟨new, after, apart⟩ := quiet.events
    rw [← frames]
    exact ExitOthers.stackAgrees_kept (src := .host s) stateRootsHeld reach live (fun h => nomatch h) step before found rfl
      (OtherStrands.same_of_quiet reach.2.2.1 step quiet) ranges ((quiet.ranges ranges).trans ranges.symm)
      ⟨new, [], by rw [after]; simp, fun e he => (apart e he).1, fun _ h => by cases h⟩ old

theorem production_shares (reach : R.Reached m) (run : R.AgreedRun m) {s : StrandId}
    (step : stepAt R.code R.env m (.host s) = some m') : R.AllShare m' := by
  intro _ t o found
  by_cases same : t = s
  · subst same
    exact (production_own reach run step found).2
  obtain ⟨live, before, quiet⟩ := production_others reach run step same found
  intro g hg
  have ranges : rangesWellFormed m.store = true := ranges_at live run.agree before hg
  exact others_keep_at reach (src := .host s) (fun h => nomatch h) step live run.agree run.share before found rfl (quiet.ranges ranges)
    (OtherStrands.same_of_quiet reach.2.2.1 step quiet).root g hg

theorem production_fits (reach : R.Reached m) (run : R.AgreedRun m) {s : StrandId}
    (step : stepAt R.code R.env m (.host s) = some m') : OpenStates.FitsAs R (R.StateNamed m) m' := by
  obtain ⟨x, k, dest, writes, next, N, f, callers, b, a, _, found, id, _, stands, level, store, _, strands, _⟩ :=
    production reach run step
  refine OpenStates.set_awaiting (extra := []) (st := x) run.fits (st' := answered R x k dest writes next)
    (by rw [List.append_nil]; exact strands) rfl (fun _ no => nomatch no) (fun y hy ne o ho => ?_) ?_
  · exact OtherRoots.production_root reach step hy (by rw [← id]; exact ne) (r := .state o) ho fun _ h => nomatch h
  · refine ⟨?_, (run.fits x (List.mem_of_find?_eq_some found)).2⟩
    show StackStatesFit R (R.StateNamed m) m'.store x.frames x.holding [dest]
    rw [store, stands.frames]
    exact level.fits

/-- The host's production keeps the storage of the entry's caller. -/
theorem production_lent (reach : R.Reached m) (run : R.AgreedRun m) {s : StrandId}
    (step : stepAt R.code R.env m (.host s) = some m') : CallerFit R m' := by
  obtain ⟨x, k, dest, writes, next, N, f, callers, b, a, _, _, id, _, stands, level, store, _, strands, _⟩ :=
    production reach run step
  refine ReturnPlaces.set_lent_one (st := x) (ReturnPlaces.callerFit reach run)
    (st' := answered R x k dest writes next) strands rfl (fun y hy ne _ root z t _ => ?_) ?_
  · exact OtherRoots.production_root reach step hy (by rw [← id]; exact ne) (r := callerRoot z) root.symm
      fun _ h => nomatch h
  · show CallerKept R m'.store (x.id = []) x.frames [dest]
    rw [stands.frames]
    exact level.lends store fun h => h

/-! ## The step that takes the outcome -/

/-- The strand once it has its outcome. -/
abbrev took (x : Strand P) : Strand P := { x with steps := x.steps + 1, mode := .run }

/-- The step in which a strand takes the outcome of its host call leaves its
frames in agreement. -/
theorem resumed {s : StrandId} (from_ : R.StepFrom m s x m') (owes : x.pending = []) (waits : x.atHost) :
    ∃ (N : Machine P) (f : Frame P) (callers : List (Frame P)) (b : Body Ty) (a : AState Ty),
      Stands R x f callers b a ∧ Level R (framesAt R m x f callers b a) N [] ∧ m'.store = N.store ∧
      m'.trace = N.trace ∧ m'.strands = setL m.strands (took x) := by
  obtain ⟨reach, _, found, step, _, run, _⟩ := from_
  obtain ⟨m₂, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨y, found', going⟩, more⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (found.symm.trans found')
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some found
  obtain ⟨k, dest, writes, next, produced, mode⟩ := waits
  obtain ⟨f, callers, b, a, stands, rfl⟩ := stands_waiting reach run live mem mode
  have strands := resumed_strands live found going more owes stands.frames mode taken
  obtain ⟨v, m₁, given', wrote, rfl⟩ := HostCalls.resume_step live found going more owes mode taken
  have red : x.redirect = [] := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 x mem).redirect
  rw [Strand.reached_nil red] at wrote
  obtain ⟨bare, ⟨td, w, out, fit, lands⟩, _⟩ := awaits_waiting reach run mem mode f callers b a stands
  have value : v = .owned w := by
    rcases (HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode).2 with none' | some'
    · cases none'.symm.trans given'
    · rw [Option.some.inj (given'.symm.trans some')]
      exact out
  rw [value] at wrote
  have level := level_waiting reach run live mem mode stands
    (bare (reachableWellFormed C P R.code R.env m reach.2.2.1).2.1)
  have after := write_outcome reach (stands.static reach mem) (Level.emit level s (k := .hostResume k) trivial)
    (by rw [Machine.emit_store]; exact lands) fit wrote
  exact ⟨m₁, f, callers, b, a, stands, after, by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]; exact strands⟩

theorem resume_agrees {s : StrandId} (from_ : R.StepFrom m s x m') (owes : x.pending = []) (waits : x.atHost) :
    R.AllAgree m' := by
  obtain ⟨N, f, callers, b, a, stands, level, store, trace, strands⟩ := resumed from_ owes waits
  have id : x.id = s := ExitOthers.strand_id from_.2.2.1
  have found := own_strand from_ strands id
  refine RowControl.allAgree_of_others otherStrandsAgree from_ found (fun _ => ?_) fun _ t y old new => ?_
  · show R.StackAgrees m' [] (pendingPlaces x.pending) x.frames
    rw [owes]
    exact (level.arrives stands from_.1 (src := .strand s) (fun h => nomatch h) from_.2.2.2.1 from_.2.2.1 found rfl
      store (fun r ok => by rw [trace]; exact ok)).1
  · rcases strand_after strands id new with ⟨same, _⟩ | ⟨_, before⟩
    · rw [same, from_.2.2.1] at old
      cases old
    · rw [before] at old
      cases old

theorem resume_shares {s : StrandId} (from_ : R.StepFrom m s x m') (owes : x.pending = []) (waits : x.atHost) :
    R.AllShare m' := by
  obtain ⟨N, f, callers, b, a, stands, level, store, trace, strands⟩ := resumed from_ owes waits
  have id : x.id = s := ExitOthers.strand_id from_.2.2.1
  have found := own_strand from_ strands id
  refine allShare_step from_ strands id (by rw [store]; exact level.rests.ranges) (fun t o ne ho busy r reads => ?_)
    fun g hg => ?_
  · exact (OtherStrands.same_of_quiet (src := .strand s) from_.1.2.2.1 from_.2.2.2.1
      (OtherStrands.step_quiet from_ owes ne ho busy)).root r reads
  · exact (level.arrives stands from_.1 (src := .strand s) (fun h => nomatch h) from_.2.2.2.1 from_.2.2.1 found rfl
      store (fun r ok => by rw [trace]; exact ok)).2 g hg

theorem resume_fits {s : StrandId} (from_ : R.StepFrom m s x m') (owes : x.pending = []) (waits : x.atHost) :
    OpenStates.FitsAs R (R.StateNamed m) m' := by
  obtain ⟨N, f, callers, b, a, stands, level, store, _, strands⟩ := resumed from_ owes waits
  refine OpenStates.set_fit_one (st := x) from_.2.2.2.2.2.1.fits strands rfl (Strand.awaited_run rfl)
    (others_hold from_ owes) ⟨?_, (from_.2.2.2.2.2.1.fits x (List.mem_of_find?_eq_some from_.2.2.1)).2⟩
  show StackStatesFit R (R.StateNamed m) m'.store x.frames x.holding []
  rw [store, stands.frames]
  exact level.fits

/-- The step that takes the outcome keeps the storage of the entry's caller. -/
theorem resume_lent {s : StrandId} (from_ : R.StepFrom m s x m') (owes : x.pending = []) (waits : x.atHost) :
    CallerFit R m' := by
  obtain ⟨N, f, callers, b, a, stands, level, store, _, strands⟩ := resumed from_ owes waits
  refine ReturnPlaces.set_kept_one (st := x) (ReturnPlaces.callerFit from_.1 from_.2.2.2.2.2.1) strands rfl
    (Strand.awaited_run rfl) (others_lent from_ owes) ?_
  show CallerKept R m'.store (x.id = []) x.frames []
  rw [stands.frames]
  exact level.lends store fun h => h

end HostSites
end Kernel
