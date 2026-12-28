import Whitefoot.OwnProofs.ReachRoots
import Whitefoot.OwnProofs.StrandLocal
import Whitefoot.OwnProofs.ExitStacks
import Whitefoot.OwnProofs.StackOrder

/-!
# A strand's stack under the roots it reads (#1586)

`StrandLocal` shows the frame invariant of one frame follows from the same
invariant in a store that agrees on the roots the frame reads. This file
carries that to a strand's whole stack: its running frame and the frames that
wait on calls, with the valuation each frame has after the step and the roots
its references select. Nothing here mentions a scope exit: a step that writes
no root a strand reads, ends no reference through one and binds none, leaves
that strand's stack in agreement, whatever the step is. The one global fact the
frame invariant reads is that every range reference holds distinct slots of its
base (`rangesWellFormed`), which the step's own frame can break; it is a
premise.
-/

namespace Kernel
namespace StrandLocal

variable {Z : Root → Prop} {s s' : Store}

/-! ## The references a frame names select roots it reads -/

theorem rootsOf_mono {ts : List Place} {base : RefSupport} {A B : Root → Prop}
    (h : ExitFacts.rootsOf ts base A) (hab : ∀ r, A r → B r) : ExitFacts.rootsOf ts base B :=
  ⟨fun q hq => hab _ (h.1 q hq), fun q hb => hab _ (h.2 q hb)⟩

theorem rootsOf_and {ts : List Place} {base : RefSupport} {A B : Root → Prop}
    (hA : ExitFacts.rootsOf ts base A) (hB : ExitFacts.rootsOf ts base B)
    (hz : ∀ r, A r → B r → Z r) : ExitFacts.rootsOf ts base Z :=
  ⟨fun q hq => hz _ (hA.1 q hq) (hB.1 q hq), fun q hb => hz _ (hA.2 q hb) (hB.2 q hb)⟩

theorem heldIn_of_rootsOf {held : Held}
    (h : ∀ ts, held.targets = some ts → ExitFacts.rootsOf ts held.support Z) : HeldIn Z held := by
  cases held with
  | owned v => exact trivial
  | ref p ks =>
    exact ⟨(h [p] rfl).1 p (List.mem_singleton_self p), fun q hq => (h [p] rfl).2 q
      (by simpa [Held.support, RefSupport.places, Held.base, Held.selectors] using hq)⟩
  | range b es ks =>
    exact ⟨⟨(h es rfl).2 b (by simp [Held.support, RefSupport.places, Held.base]), (h es rfl).1⟩,
      fun q hq => (h es rfl).2 q (by simp [Held.support, RefSupport.places, Held.base, Held.selectors, hq])⟩

/-- A binding whose selection is accessible from its activation and lies in
held states selects under the roots `Z` names, where `Z` holds of what is both. -/
theorem namedIn_of {A : Root → Prop} {store : Store} {act : ActId} {x : String} {objects : List ObjId}
    (hz : ∀ r, r.isFrozen = false → A r → ExitFacts.stateHeld objects r → Z r)
    (hout : ∀ held ts, store.root? (.binding act x) = some held → held.targets = some ts →
      ExitFacts.rootsOf ts held.support (·.isFrozen = false))
    (hacc : ∀ held ts, store.root? (.binding act x) = some held → held.targets = some ts →
      ExitFacts.rootsOf ts held.support A)
    (hheld : ExitFacts.selectionHeld store objects act x) : NamedIn Z store act x := by
  intro held hr
  exact heldIn_of_rootsOf fun ts ht => rootsOf_and (hacc held ts hr ht)
    (rootsOf_and (hout held ts hr ht) (hheld held ts hr ht) fun r out held => And.intro out held)
    fun r reach ok => hz r ok.1 reach ok.2

theorem readable_of_accessible {id : StrandId} {holding : List ObjId} {act : ActId}
    (hid : act.1 = id) :
    ∀ r, r.isFrozen = false → ExitFacts.accessible act r → ExitFacts.stateHeld holding r →
      Readable id holding r := by
  intro r hout hacc hheld
  cases r with
  | binding a n => exact hacc.1.trans hid
  | constant c => exact trivial
  | state o => exact hheld
  | frozen o => cases hout
  | word o => exact False.elim hacc

/-! ## The store's shape under the roots a strand reads -/

theorem range_roots {st : Store} (h : rangesWellFormed st = true) {r : Root} {b : RunBase} {es ks : List Place}
    (hr : st.root? r = some (.range b es ks)) : ∀ e ∈ es, e.root = b.root := by
  obtain ⟨hs, _⟩ := ov_root_range h hr
  intro e he
  obtain ⟨k, hk⟩ := hs e he
  exact (congrArg Place.root hk).trans rfl

theorem readable_or_nb {id : StrandId} {holding : List ObjId} {a : ActId} {x : String} {q : Root}
    (hz : Readable id holding (.binding a x)) (hq : ExitFacts.accessible a q) :
    Readable id holding q ∨ NB q := by
  cases q with
  | binding a' n => exact Or.inl (hq.1.trans hz)
  | constant c => exact Or.inr (NB.constant c)
  | state o => exact Or.inr (NB.state o)
  | frozen o => exact Or.inr (NB.of_frozen rfl)
  | word o => exact False.elim hq

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A store gives a walk under the roots `Z` names what it needs where only
bindings hold references, each selects places its activation can reach, and
`Z` names, with a binding, each binding its activation can reach. -/
theorem walkFacts_of_closed {store : Store}
    (refs : ∀ r v ts, store.root? r = some v → v.targets = some ts →
      ∃ a x, r = .binding a x ∧ ExitFacts.rootsOf ts v.support (ExitFacts.accessible a))
    (closed : ∀ a x q, Z (.binding a x) → ExitFacts.accessible a q → Z q ∨ NB q)
    (hrange : rangesWellFormed store = true) : WalkFacts Z store where
  refs := by
    intro r h ts hr ht
    obtain ⟨a, x, eq, _⟩ := refs r h ts hr ht
    exact ⟨a, x, eq⟩
  closed := by
    intro r h hz hr
    cases h with
    | owned v => exact trivial
    | ref p =>
      obtain ⟨a, x, rfl, hacc⟩ := refs r _ [p] hr rfl
      exact closed a x _ hz (hacc.1 p (List.mem_singleton_self p))
    | range b es =>
      obtain ⟨a, x, rfl, hacc⟩ := refs r _ es hr rfl
      exact closed a x _ hz (hacc.2 b (by simp [Held.support, RefSupport.places, Held.base]))
  ranges := fun r b es ks hr => range_roots hrange hr

/-- A store gives a walk through the roots a strand reads what it needs where
only bindings hold references and each selects places its activation can
reach: what a binding of the strand holds selects under its roots, constants
or states, and a range's elements lie under its base's root. -/
theorem walkFacts_of_refs {store : Store}
    (refs : ∀ r v ts, store.root? r = some v → v.targets = some ts →
      ∃ a x, r = .binding a x ∧ ExitFacts.rootsOf ts v.support (ExitFacts.accessible a))
    (id : StrandId) (holding : List ObjId) (hrange : rangesWellFormed store = true) :
    WalkFacts (Readable id holding) store :=
  walkFacts_of_closed refs (fun _ _ _ hz hq => readable_or_nb hz hq) hrange

/-- The store of a machine a realized run reaches gives a walk what it needs. -/
theorem walkFacts_readable {R : Realized C P Ty} {m : Machine P} (reach : R.Reached m)
    (id : StrandId) (holding : List ObjId) (hrange : rangesWellFormed m.store = true) :
    WalkFacts (Readable id holding) m.store := by
  refine walkFacts_of_refs ?_ id holding hrange
  intro r v ts hr ht
  obtain ⟨a, x, rfl⟩ := StackOrder.refsAt reach hr ht
  exact ⟨a, x, rfl, StackOrder.targetsAt reach hr ht⟩

/-! ## One frame -/

/-- What the locations of a frame's valid holders select outside every frozen
value they select in a store that agrees on `Z`. -/
theorem hloc_of_same (hf : WalkFacts Z s) (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation}
    {act : ActId} (hact : ∀ n, Z (.binding act n)) {a : AState Ty}
    (hholder : ∀ g ∈ a.holders, g.invalid = none → NamedIn Z s act g.name)
    (hout : ∀ g ∈ a.holders, g.invalid = none → ∀ held ts, s.root? (.binding act g.name) = some held →
      held.targets = some ts → ExitFacts.rootsOf ts held.support (·.isFrozen = false)) :
    ∀ g ∈ a.holders, g.invalid = none → ∀ held ts, s.root? (.binding act g.name) = some held →
      held.targets = some ts → ∀ l ∈ g.targets, locHolds tc val s act l ts held.base = true →
      locHolds tc val s' act l ts held.base = true := by
  intro g hg hinv held ts hr ht l _ here
  have hh := hholder g hg hinv held hr
  have out := hout g hg hinv held ts hr ht
  refine locHolds_local hf h hact l (heldIn_targets hh ht) (heldIn_base hh) (held_ne ht) (fun q hq => ?_) here
  rcases hq with hq | hq
  · exact out.1 q hq
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact out.2 _ (by simp [Held.support, RefSupport.places, hb])

theorem rootsOf_of_heldIn {held : Held} {ts : List Place} (h : HeldIn Z held) (ht : held.targets = some ts) :
    ExitFacts.rootsOf ts held.support Z := by
  cases held with
  | owned v => cases ht
  | ref p ks =>
    cases ht
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rw [List.mem_singleton.mp hq]
      exact h.1
    · rcases List.mem_append.mp hq with none | hq
      · cases none
      · exact h.2 q hq
  | range b es ks =>
    cases ht
    refine ⟨h.1.2, fun q hq => ?_⟩
    rcases List.mem_append.mp hq with base | hq
    · obtain rfl : q = b.toPlace := List.mem_singleton.mp base
      exact h.1.1
    · exact h.2 q hq

omit [Code C P] in
/-- A frame whose entry copies and valid holders select under the roots `Z`
names agrees after a step that leaves these roots as they were, appends events
none of which names one of them, keeps the stack's root types and gives the
frame a valuation that keeps or carries the old one's. -/
theorem frameAgreesAt_named {R : Realized C P Ty} {m m' : Machine P} {frames : List (Frame P)}
    {g : Frame P} {holes releasing : List Place}
    (h : SameOn Z m.store m'.store) (nd : (m.store.roots.map (·.1)).Nodup)
    (nd' : (m'.store.roots.map (·.1)).Nodup) (hf : WalkFacts Z m.store)
    (hact : ∀ n, Z (.binding g.act n)) (hrt : R.rootTy frames m'.store = R.rootTy frames m.store)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (reads : ExitFacts.atFrame R g fun b a =>
      (∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedIn Z m.store g.act (entryName x)) ∧
        ∀ gg ∈ a.holders, gg.invalid = none → NamedIn Z m.store g.act gg.name ∧ ∀ held ts,
          m.store.root? (.binding g.act gg.name) = some held → held.targets = some ts →
          ExitFacts.recorded m.trace 0 (.binding g.act gg.name) ts held.support)
    (hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart Z e) ∧ ∀ e ∈ new1, EvApart Z e)
    (hval : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      R.stateAt fn j = some a →
      R.val m' g = R.val m g ∨
        CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g) m'.store g.act)
    (ha : R.FrameAgreesAt m frames g holes releasing) : R.FrameAgreesAt m' frames g holes releasing := by
  obtain ⟨fn, j, b, a, hn, hb, hs, hag⟩ := ha
  obtain ⟨hent, holders⟩ := reads fn j b a hn hb hs
  have hholder : ∀ gg ∈ a.holders, gg.invalid = none → NamedIn Z m.store g.act gg.name :=
    fun gg hgg hinv => (holders gg hgg hinv).1
  have hloc : ∀ gg ∈ a.holders, gg.invalid = none → ∀ held ts,
      m.store.root? (.binding g.act gg.name) = some held → held.targets = some ts →
      gg.targets.any (fun l => locHolds R.tc (R.val m g) m.store g.act l ts held.base) = true →
      gg.targets.any (fun l => locHolds R.tc (R.val m' g) m'.store g.act l ts held.base) = true := by
    have same := hloc_of_same (tc := R.tc) (val := R.val m g) hf h hact hholder fun gg _ _ => out gg.name
    rcases hval fn j b a hn hb hs with heq | hcar
    · rw [heq]
      intro gg hgg hinv held ts hr ht hany
      obtain ⟨l, hl, here⟩ := List.any_eq_true.mp hany
      exact List.any_eq_true.mpr ⟨l, hl, same gg hgg hinv held ts hr ht l hl here⟩
    · exact hloc_of_carried h hact hcar same
  have htrace : ∀ gg ∈ a.holders, gg.invalid = none → ∀ held ts,
      m.store.root? (.binding g.act gg.name) = some held → held.targets = some ts →
      refValid m.trace (.binding g.act gg.name) = true →
        refValid m'.trace (.binding g.act gg.name) = true := by
    intro gg hgg hinv held ts hr ht hv
    obtain ⟨named, record⟩ := holders gg hgg hinv
    obtain ⟨i, _, hlast, _⟩ := record held ts hr ht
    have hroots : ExitFacts.rootsOf ts held.support Z := rootsOf_of_heldIn (named held hr) ht
    obtain ⟨new0, new1, heq, h0, h1⟩ := hnew
    obtain ⟨hl1, hv1⟩ := valid_extend hroots.1 hroots.2 (hact gg.name) new0 hlast hv h0
    obtain ⟨_, hv2⟩ := valid_extend hroots.1 hroots.2 (hact gg.name) new1 hl1 hv1 h1
    rw [heq]
    exact hv2
  have key := frameAgrees_local (val' := R.val m' g) (trace' := m'.trace) h nd nd' hact hent
    hholder hrange hloc htrace hag
  refine ⟨fn, j, b, a, hn, hb, hs, ?_⟩
  rw [hrt]
  exact key

omit [Code C P] in
/-- The case where what the frame reads is bounded by the roots it can reach
and the states its strand holds [SHARE-2]. -/
theorem frameAgreesAt_roots {R : Realized C P Ty} {m m' : Machine P} {frames : List (Frame P)}
    {g : Frame P} {holes releasing : List Place} {holding : List ObjId}
    (h : SameOn Z m.store m'.store) (nd : (m.store.roots.map (·.1)).Nodup)
    (nd' : (m'.store.roots.map (·.1)).Nodup) (hf : WalkFacts Z m.store)
    (hact : ∀ n, Z (.binding g.act n)) (hrt : R.rootTy frames m'.store = R.rootTy frames m.store)
    (hz : ∀ r, ExitFacts.accessible g.act r → ExitFacts.stateHeld holding r → Z r)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (origins : ExitFacts.atFrame R g fun b a =>
      ExitFacts.parameterRoots m.store g.act b ∧
        ExitFacts.records m.store m.trace g.act a (ExitFacts.accessible g.act))
    (hstates : ExitFacts.atFrame R g (ExitFacts.frameStatesHeld m.store holding g.act))
    (hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart Z e) ∧ ∀ e ∈ new1, EvApart Z e)
    (hval : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      R.stateAt fn j = some a →
      R.val m' g = R.val m g ∨
        CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g) m'.store g.act)
    (ha : R.FrameAgreesAt m frames g holes releasing) : R.FrameAgreesAt m' frames g holes releasing := by
  refine frameAgreesAt_named h nd nd' hf hact hrt hrange (fun fn j b a hn hb hs => ?_) hnew hval ha
  obtain ⟨hpar, hrec⟩ := origins fn j b a hn hb hs
  obtain ⟨hhold, hpass⟩ := hstates fn j b a hn hb hs
  refine ⟨fun x t mem hrow => ?_, fun gg hgg hinv => ?_⟩
  · exact namedIn_of hz
      (fun held ts hr ht => rootsOf_mono (hpar x t mem held ts hr ht) (fun r hr' => hr'.1))
      (hpass x t mem hrow)
  · obtain ⟨_, hr2⟩ := hrec gg hgg hinv
    exact ⟨namedIn_of hz (fun held ts hr ht => (hr2 held ts hr ht).2) (hhold gg hgg hinv),
      fun held ts hr ht => (hr2 held ts hr ht).1⟩

omit [Code C P] in
/-- The case where `Z` names the bindings of every frame of the stack, which
keeps the stack's root types. -/
theorem frameAgreesAt_local {R : Realized C P Ty} {m m' : Machine P} {frames : List (Frame P)}
    {g : Frame P} {holes releasing : List Place} {holding : List ObjId}
    (h : SameOn Z m.store m'.store) (nd : (m.store.roots.map (·.1)).Nodup)
    (nd' : (m'.store.roots.map (·.1)).Nodup) (hf : WalkFacts Z m.store)
    (hframes : ∀ g' ∈ frames, ∀ n, Z (.binding g'.act n)) (hg : g ∈ frames)
    (hz : ∀ r, r.isFrozen = false → ExitFacts.accessible g.act r → ExitFacts.stateHeld holding r → Z r)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (origins : ExitFacts.atFrame R g fun b a =>
      ExitFacts.parameterRoots m.store g.act b ∧
        ExitFacts.records m.store m.trace g.act a (ExitFacts.accessible g.act))
    (hstates : ExitFacts.atFrame R g (ExitFacts.frameStatesHeld m.store holding g.act))
    (hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart Z e) ∧ ∀ e ∈ new1, EvApart Z e)
    (hval : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      R.stateAt fn j = some a →
      R.val m' g = R.val m g ∨
        CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g) m'.store g.act)
    (ha : R.FrameAgreesAt m frames g holes releasing) : R.FrameAgreesAt m' frames g holes releasing :=
  frameAgreesAt_roots h nd nd' hf (hframes g hg)
    (stackRootTy_congr (prog := R.prog) (nodeOf := R.nodeOf) h frames fun g' hg' => .of_all (hframes g' hg'))
    hz hrange origins hstates hnew hval ha

omit [Code C P] in
theorem waitsHeldAt_local {R : Realized C P Ty} {m m' : Machine P} {g above : Frame P}
    (h : SameOn Z m.store m'.store) (hg : ∀ n, Z (.binding g.act n))
    (ha : ∀ n, Z (.binding above.act n)) (hw : R.WaitsHeldAt m g above) :
    R.WaitsHeldAt m' g above := by
  obtain ⟨fn, r, fa, ja, h1, h2, h3⟩ := hw
  refine ⟨fn, r, fa, ja, h1, h2, ?_⟩
  rw [waitsHeld_congr h hg ha]
  exact h3

/-! ## The stack -/

omit [Code C P] in
/-- A place typed against a stack's roots lies under a binding of one of the
stack's activations or of the entry's caller, a constant or a state. -/
theorem typedAt_stack_root {tc : TypeCells Ty} {s : Store} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {frames : List (Frame P)} {t : Ty} {d : Place}
    (nf : d.root.isFrozen = false) (h : typedAt tc s (stackRootTy prog nodeOf frames s) t d = true) :
    (∃ g ∈ frames, ∃ n, d.root = .binding g.act n) ∨ (∃ c, d.root = .constant c) ∨
      (∃ o, d.root = .state o) ∨ ∃ n, d.root = .binding ([], 0) n := by
  cases hr : d.root with
  | binding a n =>
    cases hf : frames.find? (·.act == a) with
    | none =>
      by_cases caller : a = ([], 0)
      · exact .inr (.inr (.inr ⟨n, by rw [caller]⟩))
      · simp [typedAt, hr, stackRootTy, hf, NodeMap.callerTy, caller] at h
    | some g =>
      have he : g.act = a := by simpa using List.find?_some hf
      exact .inl ⟨g, List.mem_of_find?_eq_some hf, n, by rw [he]⟩
  | constant c => exact .inr (.inl ⟨c, rfl⟩)
  | state o => exact .inr (.inr (.inl ⟨o, rfl⟩))
  | frozen o => rw [hr] at nf; cases nf
  | word o => simp [typedAt, hr, stackRootTy] at h

omit [Code C P] in
/-- The frames `older` that wait keep their agreement where each piece of it
is kept. The running frame need not agree: it enters only as the frame above
the first that waits. -/
theorem suspendedAgree_local {R : Realized C P Ty} {m m' : Machine P} {frames older : List (Frame P)}
    (hsub : ∀ g ∈ older, g ∈ frames)
    (hT : ∀ g ∈ older, ∀ holes rel, R.FrameAgreesAt m frames g holes rel →
      R.FrameAgreesAt m' frames g holes rel)
    (hW : ∀ g ∈ older, ∀ above ∈ frames, R.WaitsHeldAt m g above → R.WaitsHeldAt m' g above)
    (hP : ∀ g ∈ older, ∀ above ∈ frames, ∀ rest holes, (∀ x ∈ rest, x ∈ older) →
      R.PendingHeld m g rest holes above → R.PendingHeld m' g rest holes above) :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), above ∈ frames →
      (∀ g ∈ rest, g ∈ older) →
      R.SuspendedAgree m frames holes above rest → R.SuspendedAgree m' frames holes above rest
  | [], _, _, _, _, _ => by simp [Realized.SuspendedAgree]
  | g :: rest, holes, above, habove, hrest, hs => by
    simp only [Realized.SuspendedAgree] at hs ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hs
    have ho : g ∈ older := hrest g (List.mem_cons_self ..)
    have hg : g ∈ frames := hsub g ho
    have hrest' : ∀ x ∈ rest, x ∈ older := fun x hx => hrest x (List.mem_cons_of_mem _ hx)
    exact ⟨hT g ho _ _ h1, hW g ho above habove h2,
      hP g ho above habove rest _ hrest' h3,
      suspendedAgree_local hsub hT hW hP rest (holes ++ above.dests) g hg hrest' h4⟩

omit [Code C P] in
theorem stackAgrees_local {R : Realized C P Ty} {m m' : Machine P} {holes releasing : List Place} :
    ∀ (frames : List (Frame P)),
      (∀ g ∈ frames, ∀ holes rel, R.FrameAgreesAt m frames g holes rel →
        R.FrameAgreesAt m' frames g holes rel) →
      (∀ g ∈ frames, ∀ above ∈ frames, R.WaitsHeldAt m g above → R.WaitsHeldAt m' g above) →
      (∀ g ∈ frames, ∀ above ∈ frames, ∀ rest holes, (∀ x ∈ rest, x ∈ frames) →
        R.PendingHeld m g rest holes above → R.PendingHeld m' g rest holes above) →
      R.StackAgrees m holes releasing frames → R.StackAgrees m' holes releasing frames
  | [], _, _, _, _ => by simp [Realized.StackAgrees]
  | f :: rest, hT, hW, hP, hag => by
    simp only [Realized.StackAgrees] at hag ⊢
    obtain ⟨h1, h2⟩ := hag
    exact ⟨hT f (List.mem_cons_self ..) holes releasing h1,
      suspendedAgree_local (older := rest) (fun _ hg => List.mem_cons_of_mem _ hg)
        (fun g hg => hT g (List.mem_cons_of_mem _ hg)) (fun g hg => hW g (List.mem_cons_of_mem _ hg))
        (fun g hg above ha more holes hm => hP g (List.mem_cons_of_mem _ hg) above ha more holes
          fun x hx => List.mem_cons_of_mem _ (hm x hx)) rest holes f (List.mem_cons_self ..)
        (fun _ hg => hg) h2⟩

/-! ## The valuation across a step -/

/-- A strand's frames after a step that leaves the strand's record as it was
have, each, the valuation they had or one that carries it
(`CapturesKept`). -/
theorem val_of_kept {R : Realized C P Ty} {m m' : Machine P} {src : StepSource} {t : StrandId}
    {st st' : Strand P}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (hreach : Reaches R.code R.env (Machine.start R.code) m)
    (goes : src ≠ .terminate)
    (hstep : stepAt R.code R.env m src = some m') (hst : m.strand? t = some st)
    (hst' : m'.strand? t = some st') (hfr : st'.frames = st.frames) :
    ∀ g ∈ st.frames, ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      R.stateAt fn j = some a →
      R.val m' g = R.val m g ∨
        CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g) m'.store g.act := by
  intro g hg fn j b a hn hb ha
  have hk := capturesKept_of_realizes hreal m m' src t t st st' g g hreach goes hstep hst hg hst' rfl
  cases hfs : st.frames with
  | nil => rw [hfs] at hg; cases hg
  | cons g0 rest =>
    rw [hfs] at hg
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact Or.inr ((hk.1 rest (hfr.trans hfs) fn j b a hn hb (Realized.ins_of_stateAt hb ha)).1)
    · exact Or.inl (hk.2.2 g0 rest g0 rest hfs hmem (hfr.trans hfs) hmem)

end StrandLocal
end Kernel
