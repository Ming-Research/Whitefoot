module

public import Whitefoot.OwnProofs.ReachRoots
public import Whitefoot.OwnProofs.SharedHolders
public import Whitefoot.OwnProofs.StrandLocal
public import Whitefoot.OwnProofs.ExitStacks
public import Whitefoot.OwnProofs.StackOrder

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

@[expose] public section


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
held states selects under the roots `Z` names, where `Z` holds of what is both
and of the frozen values the binding names. -/
theorem namedIn_of {A : Root → Prop} {store : Store} {act : ActId} {x : String} {objects : List ObjId}
    (hz : ∀ r, r.isFrozen = false → A r → ExitFacts.stateHeld objects r → Z r)
    (hacc : ∀ held ts, store.root? (.binding act x) = some held → held.targets = some ts →
      ExitFacts.rootsOf ts held.support A)
    (hheld : ExitFacts.selectionHeld store objects act x) :
    NamedIn (fun r => r.isFrozen = false → Z r) store act x := by
  intro held hr
  exact heldIn_of_rootsOf fun ts ht => rootsOf_and (hacc held ts hr ht) (hheld held ts hr ht)
    fun r reach ok out => hz r out reach ok

/-- What a held value names is what its selection and its dependencies are. -/
theorem heldIn_named {held : Held} (h : ∀ q ∈ held.named, Z q.root) : HeldIn Z held := by
  cases held with
  | owned v => exact trivial
  | ref p ks =>
    exact ⟨h p (by simp [Held.named, Held.targets]), fun q hq => h q (by simp [Held.named, Held.selectors, hq])⟩
  | range b es ks =>
    exact ⟨⟨h b.toPlace (by simp [Held.named, Held.basePlace, Held.base]),
      fun q hq => h q (by simp [Held.named, Held.targets, hq])⟩,
      fun q hq => h q (by simp [Held.named, Held.selectors, hq])⟩

theorem named_of_heldIn {held : Held} (h : HeldIn Z held) : ∀ q ∈ held.named, Z q.root := by
  intro q hq
  simp only [Held.named, List.mem_append] at hq
  cases held with
  | owned v => simp [Held.targets, Held.basePlace, Held.base, Held.selectors] at hq
  | ref p ks =>
    rcases hq with (hq | hq) | hq
    · obtain rfl : q = p := by simpa [Held.targets] using hq
      exact h.1
    · simp [Held.basePlace, Held.base] at hq
    · exact h.2 q hq
  | range b es ks =>
    rcases hq with (hq | hq) | hq
    · exact h.1.2 q (by simpa [Held.targets] using hq)
    · obtain rfl : q = b.toPlace := by simpa [Held.basePlace, Held.base] using hq
      exact h.1.1
    · exact h.2 q hq

/-- Frozen values a binding names join the roots it selects under elsewhere. -/
theorem namedIn_frozen {W : Root → Prop} {store : Store} {act : ActId} {x : String}
    (plain : NamedIn (fun r => r.isFrozen = false → Z r) store act x) (sub : ∀ r, Z r → W r)
    (frozen : ∀ held, store.root? (.binding act x) = some held → ∀ q ∈ held.named, q.root.isFrozen = true →
      W q.root) : NamedIn W store act x := by
  intro held root
  refine heldIn_named fun q hq => ?_
  cases nf : q.root.isFrozen with
  | false => exact sub _ (named_of_heldIn (plain held root) q hq nf)
  | true => exact frozen held root q hq nf

theorem readable_of_accessible {ord : ActOrder} {id : StrandId} {holding : List ObjId} {act : ActId}
    (hid : ord.home act.1 = id) :
    ∀ r, r.isFrozen = false → ExitFacts.accessible ord act r → ExitFacts.stateHeld holding r →
      Readable ord.home id holding r := by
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

theorem readable_or_nb {ord : ActOrder} {id : StrandId} {holding : List ObjId} {a : ActId} {x : String} {q : Root}
    (hz : Readable ord.home id holding (.binding a x)) (hq : ExitFacts.accessible ord a q) :
    Readable ord.home id holding q ∨ NB q := by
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
theorem walkFacts_of_closed {ord : ActOrder} {store : Store}
    (refs : ∀ r v ts, store.root? r = some v → v.targets = some ts →
      ∃ a x, r = .binding a x ∧ ExitFacts.rootsOf ts v.support (ExitFacts.accessible ord a))
    (closed : ∀ a x q, Z (.binding a x) → ExitFacts.accessible ord a q → Z q ∨ NB q)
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
theorem walkFacts_of_refs {ord : ActOrder} {store : Store}
    (refs : ∀ r v ts, store.root? r = some v → v.targets = some ts →
      ∃ a x, r = .binding a x ∧ ExitFacts.rootsOf ts v.support (ExitFacts.accessible ord a))
    (id : StrandId) (holding : List ObjId) (hrange : rangesWellFormed store = true) :
    WalkFacts (Readable ord.home id holding) store :=
  walkFacts_of_closed refs (fun _ _ _ hz hq => readable_or_nb hz hq) hrange

/-- The store of a machine a realized run reaches gives a walk what it needs. -/
theorem walkFacts_readable {R : SeqRun C P Ty} {m : Machine P} (reach : R.Reached m)
    (id : StrandId) (holding : List ObjId) (hrange : rangesWellFormed m.store = true) :
    WalkFacts (Readable R.order.home id holding) m.store := by
  refine walkFacts_of_refs ?_ id holding hrange
  intro r v ts hr ht
  obtain ⟨a, x, rfl⟩ := StackOrder.refsAt reach hr ht
  exact ⟨a, x, rfl, StackOrder.targetsAt reach hr ht⟩

/-! ## One frame -/

/-- A location leads a reference outside every frozen value to the same places
in a store that agrees on `Z`. -/
theorem hloc_of_same (hf : WalkFacts Z s) (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation}
    {act : ActId} (hact : ∀ n, Z (.binding act n)) {held : Held} {ts : List Place} {r : Root}
    (root : s.root? r = some held) (ht : held.targets = some ts) (hh : HeldIn Z held)
    (outside : held.intoFrozen = false) (l : Loc Ty) (here : locHolds tc val s act l ts held.base = true) :
    locHolds tc val s' act l ts held.base = true := by
  refine locHolds_local hf h hact l (heldIn_targets hh ht) (heldIn_base hh) (held_ne ht) (fun q hq => ?_) here
  cases held with
  | owned v => cases ht
  | ref p ks =>
    cases ht
    rcases hq with hq | hq
    · rw [List.mem_singleton.mp hq]
      exact outside
    · cases hq
  | range b es ks =>
    cases ht
    rcases hq with hq | hq
    · rw [hf.ranges r b _ ks root q hq]
      exact outside
    · obtain rfl : b.toPlace = q := Option.some.inj hq
      exact outside

/-- The roots `Z` names and the frozen values the two stores share. -/
def AndFrozen (Z : Root → Prop) (s s' : Store) (r : Root) : Prop :=
  Z r ∨ r.isFrozen = true ∧ s'.root? r = s.root? r

theorem SameOn.andFrozen (h : SameOn Z s s') : SameOn (AndFrozen Z s s') s s' where
  root r at_ := at_.elim (h.root r) And.right
  act a n at_ := at_.elim (h.act a n) fun no => (by cases no.1)

theorem WalkFacts.andFrozen (hf : WalkFacts Z s) : WalkFacts (AndFrozen Z s s') s where
  refs := hf.refs
  ranges := hf.ranges
  closed r x at_ root := by
    have none : r.isFrozen = true → x.targets = none := fun inside => by
      cases ht : x.targets with
      | none => rfl
      | some ts =>
        obtain ⟨a, n, rfl⟩ := hf.refs r x ts root ht
        cases inside
    rcases at_ with z | ⟨inside, _⟩
    · have old := hf.closed r x z root
      cases x with
      | owned v => exact trivial
      | ref p => exact old.imp_left .inl
      | range b es => exact old.imp_left .inl
    · have plain := none inside
      cases x with
      | owned v => exact trivial
      | ref p => cases plain
      | range b es => cases plain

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

/-- What a step from machine `m` to `m'` keeps for the references of the frames
`frames`, where the entry's caller keeps the objects it lends into: the frozen values they, their arguments and stored handles name
(`FrozenBindings.FrozenKept`), a location that leads each reference into the
one it is into, under the valuations `v` (`SharesKept.FrozenLands`), and no
event of the step binds or ends one of these values [SHARE-1, REF-2]. -/
structure FrozenStill (R : SeqRun C P Ty) (v : Frame P → Valuation) (m m' : Machine P) (frames : List (Frame P)) :
    Prop where
  lent : Anchors.LentIn R.lent m.store
  kept : ∀ g ∈ frames, FrozenBindings.FrozenKept m.store m'.store g.act
  lands : ∀ g ∈ frames, SharesKept.FrozenLands R (v g) m.store m'.store g
  apart : ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Handled m.store) e

/-- Events that two descriptions of a trace add are the same events. -/
theorem new_events {t t' : History} {new0 new1 new : List Event}
    (one : t' = (t ++ new0.toArray) ++ new1.toArray) (two : t' = t ++ new.toArray) : new = new0 ++ new1 := by
  have eq := congrArg Array.toList (two.symm.trans one)
  simpa using eq

omit [Code C P] in
/-- A valid reference of a frame that agrees with the analysis is live. -/
theorem live_of_agrees {lent : ObjId → Bool} {tc : TypeCells Ty} {val : Valuation} {s : Store} {trace : History}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty}
    {waiting : List (String × Place)}
    (hag : frameAgrees lent tc val s trace rt b act holes releasing a waiting = true) {g : Holder Ty}
    (mem : g ∈ a.holders) (valid : g.invalid = none) {held : Held} (root : s.root? (.binding act g.name) = some held) :
    selectorRootsLive lent s held = true := by
  unfold frameAgrees at hag
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hag
  have here := (hag.2 g mem).resolve_left (by simp [valid])
  rw [root] at here
  cases ht : held.targets with
  | none => simp [ht] at here
  | some ts =>
    simp only [ht, Bool.and_eq_true] at here
    have fits := here.2
    unfold heldFits at fits
    split at fits
    · exact (Bool.and_eq_true_iff.mp fits).2
    · cases fits

/-- A frame whose entry copies and valid holders select, outside frozen values,
under the roots `Z` names agrees after a step that leaves these roots as they
were, appends events none of which names one of them, keeps what the frame
names of frozen values, no event of the step at one of these, and gives the
frame a valuation that keeps or carries the old one's. -/
theorem frameAgrees_named {lent : ObjId → Bool} {tc : TypeCells Ty} {val val' : Valuation} {s s' : Store}
    {trace trace' : History}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty}
    {waiting : List (String × Place)}
    (caller : Anchors.LentIn lent s) (h : SameOn Z s s') (kept : FrozenBindings.FrozenKept s s' act)
    (lands : ∀ gg ∈ a.holders, gg.invalid = none → ∀ held, s.root? (.binding act gg.name) = some held →
      held.intoFrozen = true →
      ∃ l ∈ gg.targets, locHolds tc val s' act l (held.targets.getD []) held.base = true)
    (apart : ∃ new : List Event, trace' = trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Handled s) e)
    (nd : (s.roots.map (·.1)).Nodup) (nd' : (s'.roots.map (·.1)).Nodup) (hf : WalkFacts Z s)
    (hact : ∀ n, Z (.binding act n)) (hrange : rangesWellFormed s' = rangesWellFormed s)
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true →
      NamedIn (fun r => r.isFrozen = false → Z r) s act (entryName x))
    (holders : ∀ gg ∈ a.holders, gg.invalid = none →
      NamedIn (fun r => r.isFrozen = false → Z r) s act gg.name ∧ ∀ held ts,
      s.root? (.binding act gg.name) = some held → held.targets = some ts →
      ExitFacts.recorded trace 0 (.binding act gg.name) ts held.support)
    (hnew : ∃ new0 new1 : List Event, trace' = (trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart Z e) ∧ ∀ e ∈ new1, EvApart Z e)
    (hval : val' = val ∨ ∃ rebound, CapturesCarried tc rebound a val val' s' act)
    (hag : frameAgrees lent tc val s trace rt b act holes releasing a waiting = true) :
    frameAgrees lent tc val' s' trace' rt b act holes releasing a waiting = true := by
  obtain ⟨handles, arguments⟩ := kept
  have handled : ∀ gg ∈ a.holders, gg.invalid = none → ∀ held, s.root? (.binding act gg.name) = some held →
      ∀ q ∈ held.named, q.root.isFrozen = true → Handled s q.root := by
    intro gg hgg hinv held root q hq inside
    cases hr : q.root with
    | frozen o =>
      obtain ⟨p, at_⟩ := Anchors.object_held caller (live_of_agrees hag hgg hinv root) hq hr
      exact ⟨o, p, rfl, at_⟩
    | _ => rw [hr] at inside; cases inside
  have hh : SameOn (AndFrozen Z s s') s s' := h.andFrozen
  have hfw : WalkFacts (AndFrozen Z s s') s := hf.andFrozen
  have hactw : ∀ n, AndFrozen Z s s' (.binding act n) := fun n => .inl (hact n)
  have hentw : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true →
      NamedIn (AndFrozen Z s s') s act (entryName x) := fun x t param row =>
    namedIn_frozen (hent x t param row) (fun _ => .inl) fun held root q hq inside =>
      .inr ⟨inside, arguments x held root q hq inside⟩
  have hholder : ∀ gg ∈ a.holders, gg.invalid = none →
      NamedIn (AndFrozen Z s s') s act gg.name := fun gg hgg hinv =>
    namedIn_frozen (holders gg hgg hinv).1 (fun _ => .inl) fun held root q hq inside => by
      obtain ⟨o, p, eq, at_⟩ := handled gg hgg hinv held root q hq inside
      exact .inr ⟨inside, by rw [eq]; exact handles p o at_⟩
  have hloc : ∀ gg ∈ a.holders, gg.invalid = none → ∀ held ts,
      s.root? (.binding act gg.name) = some held → held.targets = some ts →
      gg.targets.any (fun l => locHolds tc val s act l ts held.base) = true →
      gg.targets.any (fun l => locHolds tc val' s' act l ts held.base) = true := by
    have same : ∀ gg ∈ a.holders, gg.invalid = none → ∀ held ts,
        s.root? (.binding act gg.name) = some held → held.targets = some ts →
        gg.targets.any (fun l => locHolds tc val s act l ts held.base) = true →
        gg.targets.any (fun l => locHolds tc val s' act l ts held.base) = true := by
      intro gg hgg hinv held ts hr ht hany
      cases into : held.intoFrozen with
      | false =>
        obtain ⟨l, hl, here⟩ := List.any_eq_true.mp hany
        exact List.any_eq_true.mpr ⟨l, hl, hloc_of_same hfw hh hactw hr ht (hholder gg hgg hinv held hr) into l here⟩
      | true =>
        obtain ⟨l, hl, here⟩ := lands gg hgg hinv held hr into
        rw [ht] at here
        exact List.any_eq_true.mpr ⟨l, hl, here⟩
    rcases hval with heq | ⟨_, hcar⟩
    · rw [heq]
      exact same
    · exact hloc_of_carried h hact hcar same
  have htrace : ∀ gg ∈ a.holders, gg.invalid = none → ∀ held ts,
      s.root? (.binding act gg.name) = some held → held.targets = some ts →
      refValid trace (.binding act gg.name) = true →
        refValid trace' (.binding act gg.name) = true := by
    intro gg hgg hinv held ts hr ht hv
    obtain ⟨named, record⟩ := holders gg hgg hinv
    obtain ⟨i, _, hlast, _⟩ := record held ts hr ht
    have hroots : ExitFacts.rootsOf ts held.support (fun r => Z r ∨ Handled s r) :=
      rootsOf_of_heldIn (namedIn_frozen named (fun _ => .inl)
        (fun held root q hq inside => .inr (handled gg hgg hinv held root q hq inside)) held hr) ht
    obtain ⟨new0, new1, heq, h0, h1⟩ := hnew
    obtain ⟨new, heq', clear⟩ := apart
    have split := new_events heq heq'
    obtain ⟨hl1, hv1⟩ := valid_extend hroots.1 hroots.2 (.inl (hact gg.name)) new0 hlast hv fun e he =>
      (h0 e he).or (clear e (by rw [split]; exact List.mem_append_left _ he))
    obtain ⟨_, hv2⟩ := valid_extend hroots.1 hroots.2 (.inl (hact gg.name)) new1 hl1 hv1 fun e he =>
      (h1 e he).or (clear e (by rw [split]; exact List.mem_append_right _ he))
    rw [heq]
    exact hv2
  exact frameAgrees_local (val' := val') (trace' := trace') hh handles nd nd' hactw hentw
    hholder hrange hloc htrace hag

/-- A frame whose entry copies and valid holders select, outside frozen values,
under the roots `Z` names agrees after a step that leaves these roots as they
were, appends events none of which names one of them, keeps the stack's root
types and what the frame names of frozen values (`FrozenStill`) and gives the
frame a valuation that keeps or carries the old one's. -/
theorem frameAgreesAt_named {R : SeqRun C P Ty} {m m' : Machine P} {frames all : List (Frame P)}
    {g : Frame P} {holes releasing : List Place}
    (h : SameOn Z m.store m'.store) (still : FrozenStill R (R.val m) m m' all) (mem : g ∈ all)
    (nd : (m.store.roots.map (·.1)).Nodup)
    (nd' : (m'.store.roots.map (·.1)).Nodup) (hf : WalkFacts Z m.store)
    (hact : ∀ n, Z (.binding g.act n)) (hrt : R.rootTy frames m'.store = R.rootTy frames m.store)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (reads : ExitFacts.atFrame R g fun b a =>
      (∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true →
        NamedIn (fun r => r.isFrozen = false → Z r) m.store g.act (entryName x)) ∧
        ∀ gg ∈ a.holders, gg.invalid = none →
          NamedIn (fun r => r.isFrozen = false → Z r) m.store g.act gg.name ∧ ∀ held ts,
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
  refine ⟨fn, j, b, a, hn, hb, hs, ?_⟩
  rw [hrt]
  exact frameAgrees_named still.lent h (still.kept g mem) (still.lands g mem fn j b a hn hb hs) still.apart nd nd' hf hact hrange
    hent holders hnew ((hval fn j b a hn hb hs).imp id fun carried => ⟨_, carried⟩) hag

/-- The case where what the frame reads is bounded by the roots it can reach
and the states its strand holds [SHARE-2]. -/
theorem frameAgreesAt_roots {R : SeqRun C P Ty} {m m' : Machine P} {frames all : List (Frame P)}
    {g : Frame P} {holes releasing : List Place} {holding : List ObjId}
    (h : SameOn Z m.store m'.store) (still : FrozenStill R (R.val m) m m' all) (mem : g ∈ all)
    (nd : (m.store.roots.map (·.1)).Nodup)
    (nd' : (m'.store.roots.map (·.1)).Nodup) (hf : WalkFacts Z m.store)
    (hact : ∀ n, Z (.binding g.act n)) (hrt : R.rootTy frames m'.store = R.rootTy frames m.store)
    (hz : ∀ r, r.isFrozen = false → ExitFacts.accessible R.order g.act r → ExitFacts.stateHeld holding r → Z r)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (origins : ExitFacts.atFrame R g fun b a =>
      ExitFacts.parameterRoots R.order m.store g.act b ∧
        ExitFacts.records m.store m.trace g.act a (ExitFacts.accessible R.order g.act))
    (hstates : ExitFacts.atFrame R g (ExitFacts.frameStatesHeld m.store holding g.act))
    (hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart Z e) ∧ ∀ e ∈ new1, EvApart Z e)
    (hval : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      R.stateAt fn j = some a →
      R.val m' g = R.val m g ∨
        CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g) m'.store g.act)
    (ha : R.FrameAgreesAt m frames g holes releasing) : R.FrameAgreesAt m' frames g holes releasing := by
  refine frameAgreesAt_named h still mem nd nd' hf hact hrt hrange (fun fn j b a hn hb hs => ?_) hnew hval ha
  obtain ⟨hpar, hrec⟩ := origins fn j b a hn hb hs
  obtain ⟨hhold, hpass⟩ := hstates fn j b a hn hb hs
  refine ⟨fun x t mem hrow => ?_, fun gg hgg hinv => ?_⟩
  · exact namedIn_of hz
      (fun held ts hr ht => rootsOf_mono (hpar x t mem held ts hr ht) (fun r hr' => hr'.1))
      (hpass x t mem hrow)
  · obtain ⟨_, hr2⟩ := hrec gg hgg hinv
    exact ⟨namedIn_of hz (fun held ts hr ht => (hr2 held ts hr ht).2) (hhold gg hgg hinv),
      fun held ts hr ht => (hr2 held ts hr ht).1⟩

/-- The case where `Z` names the bindings of every frame of the stack, which
keeps the stack's root types. -/
theorem frameAgreesAt_local {R : SeqRun C P Ty} {m m' : Machine P} {frames all : List (Frame P)}
    {g : Frame P} {holes releasing : List Place} {holding : List ObjId}
    (h : SameOn Z m.store m'.store) (still : FrozenStill R (R.val m) m m' all) (mem : g ∈ all)
    (nd : (m.store.roots.map (·.1)).Nodup)
    (nd' : (m'.store.roots.map (·.1)).Nodup) (hf : WalkFacts Z m.store)
    (hframes : ∀ g' ∈ frames, ∀ n, Z (.binding g'.act n)) (hg : g ∈ frames)
    (hz : ∀ r, r.isFrozen = false → ExitFacts.accessible R.order g.act r → ExitFacts.stateHeld holding r → Z r)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (origins : ExitFacts.atFrame R g fun b a =>
      ExitFacts.parameterRoots R.order m.store g.act b ∧
        ExitFacts.records m.store m.trace g.act a (ExitFacts.accessible R.order g.act))
    (hstates : ExitFacts.atFrame R g (ExitFacts.frameStatesHeld m.store holding g.act))
    (hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart Z e) ∧ ∀ e ∈ new1, EvApart Z e)
    (hval : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      R.stateAt fn j = some a →
      R.val m' g = R.val m g ∨
        CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g) m'.store g.act)
    (ha : R.FrameAgreesAt m frames g holes releasing) : R.FrameAgreesAt m' frames g holes releasing :=
  frameAgreesAt_roots h still mem nd nd' hf (hframes g hg)
    (stackRootTy_congr (prog := R.prog) (nodeOf := R.nodeOf) h frames fun g' hg' => .of_all (hframes g' hg'))
    hz hrange origins hstates hnew hval ha

omit [Code C P] in
theorem waitsHeldAt_local {edge : Option WaitEdge} {R : SeqRun C P Ty} {m m' : Machine P} {g above : Frame P}
    (h : SameOn Z m.store m'.store) (hg : ∀ n, Z (.binding g.act n))
    (ha : ∀ n, Z (.binding above.act n)) (hw : R.WaitsHeldAt m g above edge) :
    R.WaitsHeldAt m' g above edge := by
  obtain ⟨fn, r, fa, h1, h2, h3⟩ := hw
  refine ⟨fn, r, fa, h1, h2, ?_⟩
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

/-- The frames `older` that wait keep their agreement where each piece of it
is kept. The running frame need not agree: it enters only as the frame above
the first that waits. -/
theorem suspendedAgree_local {R : SeqRun C P Ty} {m m' : Machine P} {frames older : List (Frame P)}
    (hsub : ∀ g ∈ older, g ∈ frames)
    (hT : ∀ g ∈ older, ∀ holes rel, R.FrameAgreesAt m frames g holes rel →
      R.FrameAgreesAt m' frames g holes rel)
    (hW : ∀ g ∈ older, ∀ above ∈ frames, R.WaitsHeldAt m g above → R.WaitsHeldAt m' g above)
    (hP : ∀ g ∈ older, ∀ above ∈ frames, ∀ rest holes, (∀ x ∈ rest, x ∈ older) →
      R.PendingHeld m g rest holes above → R.PendingHeld m' g rest holes above) :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), above ∈ frames →
      (∀ g ∈ rest, g ∈ older) →
      R.SuspendedAgree m frames holes above rest → R.SuspendedAgree m' frames holes above rest
  | [], _, _, _, _, _ => by simp [SeqRun.SuspendedAgree]
  | g :: rest, holes, above, habove, hrest, hs => by
    simp only [SeqRun.SuspendedAgree] at hs ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hs
    have ho : g ∈ older := hrest g (List.mem_cons_self ..)
    have hg : g ∈ frames := hsub g ho
    have hrest' : ∀ x ∈ rest, x ∈ older := fun x hx => hrest x (List.mem_cons_of_mem _ hx)
    exact ⟨hT g ho _ _ h1, hW g ho above habove h2,
      hP g ho above habove rest _ hrest' h3,
      suspendedAgree_local hsub hT hW hP rest (holes ++ above.dests) g hg hrest' h4⟩

theorem stackAgrees_local {R : SeqRun C P Ty} {m m' : Machine P} {holes releasing : List Place} :
    ∀ (frames : List (Frame P)),
      (∀ g ∈ frames, ∀ holes rel, R.FrameAgreesAt m frames g holes rel →
        R.FrameAgreesAt m' frames g holes rel) →
      (∀ g ∈ frames, ∀ above ∈ frames, R.WaitsHeldAt m g above → R.WaitsHeldAt m' g above) →
      (∀ g ∈ frames, ∀ above ∈ frames, ∀ rest holes, (∀ x ∈ rest, x ∈ frames) →
        R.PendingHeld m g rest holes above → R.PendingHeld m' g rest holes above) →
      R.StackAgrees m holes releasing frames → R.StackAgrees m' holes releasing frames
  | [], _, _, _, _ => by simp [SeqRun.StackAgrees]
  | f :: rest, hT, hW, hP, hag => by
    simp only [SeqRun.StackAgrees] at hag ⊢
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
theorem val_of_kept {R : SeqRun C P Ty} {m m' : Machine P} {src : StepSource} {t : StrandId}
    {st st' : Strand P}
    (carries : R.Carries m src m')
    (hreach : R.At m)
    (goes : src ≠ .terminate)
    (hstep : R.Goes m src m') (hst : m.strand? t = some st)
    (hst' : m'.strand? t = some st') (hfr : st'.frames = st.frames) :
    ∀ g ∈ st.frames, ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      R.stateAt fn j = some a →
      R.val m' g = R.val m g ∨
        CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g) m'.store g.act := by
  intro g hg fn j b a hn hb ha
  have hk := carries t t st st' g g hreach goes hstep hst hg hst' rfl
  cases hfs : st.frames with
  | nil => rw [hfs] at hg; cases hg
  | cons g0 rest =>
    rw [hfs] at hg
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact (hk.1 rest (hfr.trans hfs)).elim (fun stays => .inl stays.2) fun carried =>
        .inr (carried fn j b a hn hb (Realized.ins_of_stateAt hb ha)).1
    · exact Or.inl (hk.2.2 g0 rest g0 rest hfs hmem (hfr.trans hfs) hmem)

end StrandLocal
end Kernel
