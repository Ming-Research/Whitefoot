import Whitefoot.OwnProofs.ExitStacks
import Whitefoot.OwnProofs.ExitRoots
import Whitefoot.OwnProofs.RowPrefixBindings
import Whitefoot.OwnProofs.RowTailSelections

/-!
# Part L4, block E: where a frame's state selections come from

`StateRootsHeld` (`OwnProofs/ExitStacks.lean`) reads the shared state each
frame uses. This file states what shows those states are held: at a frame's
own point, each state a valid holder or an argument temporary actually
selects is the state of the statement open at the node's label, which the
strand holds, or a state the last recorded binding of one of the frame's
entry targets selects (`FrameStateOrigins`). The state is read from the
selection the store holds, never from the analysis's possible targets, which
can keep an alternative the run does not select, and never from the store's
statement bindings, since the binding of a statement that has ended stays in
the store until its scope exits.

`StateOriginsLanding` is what one row must leave for that to hold at the next
point of each control. Both are premised only on `AtomicStackHolds`. They are
proved in `StateRuns.lean` and `StateLanding.lean`, and `StateHeld.lean` reads
the first to prove `StateRootsHeld`. Here are the statements, the
fact their proofs share about where a resolved selection's states come from,
and the check that a call's reference arguments have no referent step left to
resolve.
-/

namespace Kernel
namespace ExitFacts

/-- A selection uses the state of object `o`: its one place, or its base or
one of its elements, lies in that state. -/
def SelUses : Sel → ObjId → Prop
  | .one q, o => q.root = .state o
  | .elems b es, o => b.root = .state o ∨ ∃ q ∈ es, q.root = .state o

/-- A reference with targets `ts` and support `support` uses the state of
object `o`: a target, a range's base even when it selects no element, or a
key set the reference depends on lies in that state [PRE-1]. -/
def UsesState (ts : List Place) (support : RefSupport) (o : ObjId) : Prop :=
  ExitHistory.Selects ts support.base (.state o) ∨ ∃ q ∈ support.selectors, q.root = .state o

/-- The binding `name` of the activation holds a reference that uses the
state of object `o` (`UsesState`). -/
def selectsState (store : Store) (act : ActId) (name : String) (o : ObjId) : Prop :=
  ∃ held ts, store.root? (.binding act name) = some held ∧ held.targets = some ts ∧
    UsesState ts held.support o

/-- The binding `name` of the activation holds a reference one of whose
targets, or its range's base, lies in the state of object `o`. A key set the
reference depends on is not one of these. -/
def holdsState (store : Store) (act : ActId) (name : String) (o : ObjId) : Prop :=
  ∃ held ts, store.root? (.binding act name) = some held ∧ held.targets = some ts ∧
    ExitHistory.Selects ts held.support.base (.state o)

theorem holdsState.uses {store : Store} {act : ActId} {name : String} {o : ObjId}
    (h : holdsState store act name o) : selectsState store act name o :=
  have ⟨held, ts, get, ht, sel⟩ := h
  ⟨held, ts, get, ht, .inl sel⟩

/-- The same, read from the binding's last record in the trace. A step that
leaves an activation alone keeps the roots its references use and its last
records, and the two together keep this. -/
def selectsTarget (store : Store) (trace : History) (act : ActId) (name : String) (o : ObjId) : Prop :=
  selectsState store act name o ∧
    ∃ k ts base, lastBind trace (.binding act name) = some (k, ts, base) ∧
      ExitHistory.Selects ts base.base (.state o)

/-- The statement open at a node, read from the forward pass's label. A node
the pass did not reach, and a node before any statement begins, have none. -/
def labelAt {Ty : Type} (b : Body Ty) (j : Nat) : Option (Option String) :=
  (b.opensOnEntry[j]?).bind id

/-- The state of `o` is selected, or a key set it depends on is rooted at the
state, by the last binding the trace records of an entry target of the
activation. Only a call into the activation and its self transfer record that
binding. The body `b` is kept as the activation's code: a place rooted at a
parameter's target needs only the parameter to be declared, of either mode,
so the entry target the trace records is read for any name, without asking
the body which of its parameters are references. -/
def entryRecords {Ty : Type} (trace : History) (act : ActId) (_b : Body Ty) (o : ObjId) : Prop :=
  ∃ x k ts base, lastBind trace (.binding act (entryName x)) = some (k, ts, base) ∧
    UsesState ts base o

/-- A state a frame at node `j` of `b` may use: the object of the statement
open at the node, which the strand holds, or one an entry target selects. -/
def stateOrigin {Ty : Type} (held : List ObjId) (trace : History) (act : ActId) (b : Body Ty)
    (j : Nat) (o : ObjId) : Prop :=
  (∃ x, labelAt b j = some (some x) ∧ o ∈ held) ∨ entryRecords trace act b o

/-- `x` is a binding of the statement open at node `j`: its target's, or one of
those beside it [SHARE-2]. -/
def isOpen {Ty : Type} (b : Body Ty) (j : Nat) (x : String) : Prop :=
  ∃ t, labelAt b j = some (some t) ∧ x ∈ b.statementBinders t

/-- The last binding of `x` the trace records is to the whole state of `o`. A
statement can hold several objects, and this says which one a target rooted at
a binding of it lies in. -/
def bindsTo (trace : History) (act : ActId) (x : String) (o : ObjId) : Prop :=
  ∃ k support, lastBind trace (.binding act x) = some (k, [⟨.state o, []⟩], support)

/-- A binding to the state of an object the strand holds. -/
def bindsHeld (trace : History) (held : List ObjId) (act : ActId) (x : String) (o : ObjId) : Prop :=
  o ∈ held ∧ bindsTo trace act x o

/-- What `FrameStateOrigins` says of one frame, whose analysis state on entry
to its node is `a`: each state a holder the analysis still holds valid, or
the argument temporary of a reference parameter, selects has an origin. -/
def originsAt {Ty : Type} (store : Store) (trace : History) (held : List ObjId) (act : ActId)
    (b : Body Ty) (j : Nat) (a : AState Ty) : Prop :=
  ∀ o, ((∃ h ∈ a.holders, h.invalid = none ∧ selectsState store act h.name o) ∨
      ∃ (i : Nat) (x : String) (t : Ty), b.params[i]? = some (x, t, .ref) ∧ selectsState store act (tempName "arg" i) o) →
    stateOrigin held trace act b j o

/-- What the run keeps at a frame, which implies `originsAt`: a valid holder's
state is an entry target's or is reached through a target of the holder rooted
at the binding of the statement open at the node that names the state's
object, and a valid holder of a statement's binding stands only where its statement is open, with a target
rooted at that binding. The targets rooted at the binding are what let the
end of a statement invalidate every holder reached through it, its own
binding's holder included. Where the state is one the reference selects and
not only one a key set lies in, the target rooted at the binding is one of
the holder's own targets, so an access checked at those targets is checked at
the state (`WritableStates.lean`). -/
def trackedAt {Ty : Type} (store : Store) (trace : History) (held : List ObjId) (act : ActId)
    (b : Body Ty) (j : Nat) (a : AState Ty) : Prop :=
  (∀ h ∈ a.holders, h.invalid = none → ∀ o, selectsState store act h.name o →
    entryRecords trace act b o ∨
      ∃ x, isOpen b j x ∧ bindsHeld trace held act x o ∧
        (Joins.Has (fun l => l.root = .state x) h.targets ∨
          Joins.HasSet (fun l => l.root = .state x) h.dependencies)) ∧
  (∀ (i : Nat) x t, b.params[i]? = some (x, t, .ref) → ∀ o, selectsState store act (tempName "arg" i) o →
    stateOrigin held trace act b j o) ∧
  (∀ x ∈ b.atomicBinders, ∀ h ∈ a.holders, h.name = x → h.invalid = none →
    isOpen b j x ∧ Joins.Has (fun l => l.root = .state x) h.targets) ∧
  ∀ h ∈ a.holders, h.invalid = none → ∀ o, selectsTarget store trace act h.name o →
    entryRecords trace act b o ∨
      ∃ x, isOpen b j x ∧ bindsHeld trace held act x o ∧ Joins.Has (fun l => l.root = .state x) h.targets

theorem originsAt_of_trackedAt {Ty : Type} {store : Store} {trace : History} {held : List ObjId}
    {act : ActId} {b : Body Ty} {j : Nat} {a : AState Ty}
    (h : trackedAt store trace held act b j a) : originsAt store trace held act b j a := by
  obtain ⟨holders, temps, _⟩ := h
  intro o sel
  rcases sel with ⟨g, mem, valid, s⟩ | ⟨i, x, t, par, s⟩
  · rcases holders g mem valid o s with e | ⟨_, ⟨t, lab, _⟩, ⟨ho, _⟩, _⟩
    · exact Or.inr e
    · exact Or.inl ⟨t, lab, ho⟩
  · exact temps i x t par o s

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The tracked facts at a frame, read at the frame's point. -/
def trackedFrame (R : Realized C P Ty) (store : Store) (trace : History) (held : List ObjId)
    (g : Frame P) : Prop :=
  ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
    R.stateAt fn j = some a → trackedAt store trace held g.act b j a

/-- What a row at node `j` of `b`, whose entry state is `a`, leaves for the
state origins at the next point of its control: the tracked facts at the
frame's resumption, with the holding the control leaves. A join and an
atomic begin leave the frame at its own point while the strand waits, so the
frame is also read there. A call or a start gives the new frame arguments
whose states have the caller's origins. -/
def originLanding (R : Realized C P Ty) (store : Store) (trace : History) (held : List ObjId)
    (f : Frame P) (b : Body Ty) (j : Nat) (a : AState Ty) : Control P → Prop
  | .goto n | .scopeExit _ _ n | .create _ _ _ _ n | .share _ _ n | .input _ n | .host _ _ _ _ _ n =>
    trackedFrame R store trace held {f with point := n}
  | .call _ args _ n | .start _ args _ n _ =>
    trackedFrame R store trace held {f with point := n} ∧
      ∀ y v, (y, v) ∈ args → ∀ ts o, v.targets = some ts →
        UsesState ts v.support o → stateOrigin held trace f.act b j o
  | .join n | .joinOne _ n =>
    trackedFrame R store trace held {f with point := n} ∧ originsAt store trace held f.act b j a
  | .atomicBegin o h n =>
    trackedFrame R store trace (h.held o) {f with point := n} ∧ originsAt store trace [] f.act b j a
  | .atomicEnd n => trackedFrame R store trace [] {f with point := n}
  | .ret _ | .endExecution .. => True
  | _ => False

end ExitFacts

/-- Every frame of every strand, at its own point, uses only states that have
an origin: the open statement's object, which its strand holds, or an entry
target's. This is what `StateRootsHeld` reads for valid holders and argument
temporaries, apart from the entry copies, the saved destinations and the
waiting frames' resume points. -/
def FrameStateOrigins : Prop :=
  AtomicStackHolds →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) {K : Machine P → Prop}
    (m : Machine P) (s : StrandId) (st : Strand P),
    R.ReachedWith K m → m.ended = none → m.strand? s = some st →
    ∀ f ∈ st.frames, ∀ fn j b a, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
      R.stateAt fn j = some a → ExitFacts.originsAt m.store m.trace st.holding f.act b j a

/-- A successful row of the running frame, from a frame that keeps what is
tracked, leaves the origins its control needs at the next point. The row's
store and trace are those after its events, before the control takes effect. -/
def StateOriginsLanding : Prop :=
  AtomicStackHolds →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) {K : Machine P → Prop}
    (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (fn j : Nat) (b : Body Ty) (a : AState Ty) (store : Store) (evs : List RowEvent)
    (ctl : Control P),
    R.ReachedWith K m → RunningFrame R.code R.env m s st f → st.frames = f :: callers →
    R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
    ExitFacts.trackedAt m.store m.trace st.holding f.act b j a →
    R.result m st f = .ok store evs ctl →
    ExitFacts.originLanding R store (m.afterRow s store evs).trace st.holding f b j a ctl

/-! ## Where a resolved selection's states come from

A reference the machine forms, a call's reference argument and a self-tail
call's prepared argument select what the run-time resolution of a written
place gives. When the place has no referent step below its holder, the states
of the selection are those of the selection its start holds: a reference
variable's, the one an entry target holds, or the one the open statement's
binding holds. -/

namespace RowTail

section Selections

variable {Ty : Type}

theorem selStep_uses {tc : TypeCells Ty} {val : Valuation} {st : Store} {z y : Sel}
    {a : StepR Ty} {o : ObjId} (ha : a ≠ .deref) (h : selStep tc val st z a = some y)
    (u : ExitFacts.SelUses y o) : ExitFacts.SelUses z o := by
  cases z with
  | one q =>
    have un := selStep_under (R := q.root) (z := .one q) rfl ha h
    cases y with
    | one q' =>
      have e : q'.root = q.root := un
      have e' : q'.root = .state o := u
      exact e.symm.trans e'
    | elems b es =>
      rcases u with hb | ⟨e, he, hr⟩
      · exact un.1.symm.trans hb
      · exact (un.2 e he).symm.trans hr
  | elems b es =>
    cases a
    case index t i =>
      simp only [selStep] at h
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨e, List.mem_of_getElem? he, u⟩
    case range t lo hi =>
      simp only [selStep] at h
      split at h
      · cases h
      · obtain rfl := Option.some.inj h
        rcases u with hb | ⟨e, he, hr⟩
        · exact Or.inl hb
        · exact Or.inr ⟨e, List.mem_of_mem_drop (List.mem_of_mem_take he), hr⟩
    case measure m =>
      simp only [selStep] at h
      split at h
      · obtain rfl := Option.some.inj h
        exact Or.inl u
      · cases h
    all_goals first
      | exact absurd rfl ha
      | simp [selStep] at h

/-- Resolution steps without a referent step use a state only where the
selection they start from does. -/
theorem fold_uses {tc : TypeCells Ty} {val : Valuation} {st : Store} {o : ObjId}
    {step : Sel → StepR Ty → Option Sel}
    (as : ∀ z a y, step z a = some y → selStep tc val st z a = some y) :
    ∀ (steps : List (StepR Ty)) (z x : Sel), .deref ∉ steps →
      steps.foldl (fun (acc : Option Sel) a => acc.bind fun sel => step sel a) (some z) = some x →
      ExitFacts.SelUses x o → ExitFacts.SelUses z o
  | [], z, x, _, h, u => by
    have same : z = x := Option.some.inj h
    subst same
    exact u
  | a :: rest, z, x, hd, h, u => by
    have ha : a ≠ .deref := fun e => hd (by rw [← e]; exact List.mem_cons_self)
    have hrest : .deref ∉ rest := fun m => hd (List.mem_cons_of_mem _ m)
    simp only [List.foldl_cons, Option.bind_some] at h
    cases hy : step z a with
    | none =>
      rw [hy, foldl_none step] at h
      cases h
    | some y =>
      rw [hy] at h
      exact selStep_uses ha (as _ _ _ hy) (fold_uses as rest y x hrest h u)

/-- A reference's selection uses the states its targets and base are in. -/
theorem held_uses {h : Held} {z : Sel} {o : ObjId} (hz : h.sel? = some z)
    (u : ExitFacts.SelUses z o) :
    ∃ ts, h.targets = some ts ∧ ExitHistory.Selects ts h.base (.state o) := by
  cases h with
  | owned v => simp [Held.sel?] at hz
  | ref q =>
    simp only [Held.sel?, Option.some.injEq] at hz
    subst hz
    exact ⟨[q], rfl, Or.inl ⟨q, List.mem_singleton_self q, u⟩⟩
  | range b es =>
    simp only [Held.sel?, Option.some.injEq] at hz
    subst hz
    refine ⟨es, rfl, ?_⟩
    rcases u with hb | ⟨q, hq, hr⟩
    · exact Or.inr ⟨b, rfl, hb⟩
    · exact Or.inl ⟨q, hq, hr⟩

theorem rootSel_state_held {st : Store} {act : ActId} {x : String} {z : Sel} {o : ObjId}
    (h : rootSel st act (.state x) = some z) (u : ExitFacts.SelUses z o) :
    ∃ ks, st.root? (.binding act x) = some (.ref ⟨.state o, []⟩ ks) := by
  simp only [rootSel] at h
  split at h
  · rename_i o' ks heq
    simp only [Option.some.injEq] at h
    subst h
    have e : Root.state o' = Root.state o := u
    cases e
    exact ⟨ks, heq⟩
  · cases h

/-- The states a resolved selection uses come from where its start gets them,
when the place has no referent step below its holder and each step selects
what `selStep` does, in the store `now` its steps are taken in. -/
theorem resolved_with {c : Ctx Ty} {val : Valuation} {st now : Store} {act : ActId}
    {refs : List (String × Option Sel)} {p : RPlace Ty} {sel : Sel} {o : ObjId}
    {step : Sel → StepR Ty → Option Sel}
    (as : ∀ z a y, step z a = some y → selStep c.tc val now z a = some y)
    (nd : .deref ∉ (writtenSteps c p).2)
    (res : resolvePlaceWith step c.body st act refs p = some sel) (u : ExitFacts.SelUses sel o) :
    (∃ r s, holderOf c p = some r ∧ refs.lookup r = some (some s) ∧ ExitFacts.SelUses s o) ∨
    (∃ r, holderOf c p = some r ∧ refs.lookup r = none ∧ ExitFacts.holdsState st act r o) ∨
    (∃ x, holderOf c p = none ∧ p.root = .refParam x ∧
      ExitFacts.holdsState st act (entryName x) o) ∨
    (∃ x, holderOf c p = none ∧ p.root = .state x ∧
      ∃ ks, st.root? (.binding act x) = some (.ref ⟨.state o, []⟩ ks)) := by
  rw [resolve_split] at res
  cases hz : startSel c st act refs p with
  | none =>
    rw [hz, foldl_none step] at res
    cases res
  | some z =>
    rw [hz] at res
    have uz : ExitFacts.SelUses z o := fold_uses as _ z sel nd res u
    unfold startSel at hz
    obtain ⟨r, hh⟩ | hh : (∃ r, holderOf c p = some r) ∨ holderOf c p = none := by
      cases h : holderOf c p with
      | none => exact Or.inr rfl
      | some r => exact Or.inl ⟨r, rfl⟩
    · simp only [hh] at hz
      cases hl : refs.lookup r with
      | some s =>
        simp only [hl] at hz
        subst hz
        exact Or.inl ⟨r, z, hh, hl, uz⟩
      | none =>
        simp only [hl] at hz
        cases hr : st.root? (.binding act r) with
        | none => simp [hr] at hz
        | some held =>
          simp only [hr, Option.bind_some] at hz
          obtain ⟨ts, ht, sl⟩ := held_uses hz uz
          exact Or.inr (Or.inl ⟨r, hh, hl, held, ts, hr, ht, sl⟩)
    · simp only [hh] at hz
      obtain ⟨x, hr⟩ | ⟨x, hr⟩ | ⟨x, hr⟩ | ⟨x, hr⟩ :
          (∃ x, p.root = .binding x) ∨ (∃ x, p.root = .refParam x) ∨
          (∃ x, p.root = .constant x) ∨ (∃ x, p.root = .state x) := by
        cases h : p.root with
        | binding x => exact Or.inl ⟨x, rfl⟩
        | refParam x => exact Or.inr (Or.inl ⟨x, rfl⟩)
        | constant x => exact Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))
        | state x => exact Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))
      · rw [hr] at hz
        simp only [rootSel, Option.some.injEq] at hz
        subst hz
        exfalso
        simp [ExitFacts.SelUses, Place.binding] at uz
      · rw [hr] at hz
        obtain ⟨held, hg, sl⟩ := rootSel_ref_held hz
        obtain ⟨ts, ht, sel'⟩ := held_uses sl uz
        exact Or.inr (Or.inr (Or.inl ⟨x, hh, hr, held, ts, hg, ht, sel'⟩))
      · rw [hr] at hz
        simp only [rootSel, Option.some.injEq] at hz
        subst hz
        exfalso
        simp [ExitFacts.SelUses] at uz
      · rw [hr] at hz
        exact Or.inr (Or.inr (Or.inr ⟨x, hh, hr, rootSel_state_held hz uz⟩))

/-- The same of a place resolved as a formation resolves it. -/
theorem resolved_states {c : Ctx Ty} {val : Valuation} {st : Store} {act : ActId}
    {refs : List (String × Option Sel)} {p : RPlace Ty} {sel : Sel} {o : ObjId}
    (nd : .deref ∉ (writtenSteps c p).2)
    (res : resolveFormation c val st act refs p = some sel) (u : ExitFacts.SelUses sel o) :
    (∃ r s, holderOf c p = some r ∧ refs.lookup r = some (some s) ∧ ExitFacts.SelUses s o) ∨
    (∃ r, holderOf c p = some r ∧ refs.lookup r = none ∧ ExitFacts.holdsState st act r o) ∨
    (∃ x, holderOf c p = none ∧ p.root = .refParam x ∧
      ExitFacts.holdsState st act (entryName x) o) ∨
    (∃ x, holderOf c p = none ∧ p.root = .state x ∧
      ∃ ks, st.root? (.binding act x) = some (.ref ⟨.state o, []⟩ ks)) :=
  resolved_with (step := formationStep c.tc val st) (fun _ _ _ h => formation_sel h) nd res u

end Selections

end RowTail

/-! ## A call's reference arguments have no referent step left

The checks of a node's events at the point where each reference argument is
formed require a fresh resolution of its place, and a fresh resolution takes
no referent step below the reference variable it starts at. -/

section Arguments

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

theorem argumentSources_noDeref {c : Ctx Ty} {val : Valuation} {entry : Store}
    {rt : Store → Root → Option Ty} {act : ActId} {before : Nat → Option Store}
    {s : CaptureState Ty} :
    ∀ (args : List (Arg Ty)) (n : Nat) (ts : List Ty) (p : RPlace Ty),
      argumentSources c val entry rt act before s n ts args = true → Arg.ref p ∈ args →
      .deref ∉ (writtenSteps c p).2 := by
  intro args
  induction args with
  | nil =>
    intro n ts p h m
    cases m
  | cons a rest ih =>
    intro n ts p h m
    cases ts with
    | nil => cases a <;> simp [argumentSources] at h
    | cons t ts =>
      cases a with
      | own l =>
        simp only [argumentSources] at h
        rcases List.mem_cons.mp m with e | m'
        · cases e
        · exact ih _ _ p h m'
      | ref q =>
        simp only [argumentSources, Bool.and_eq_true] at h
        rcases List.mem_cons.mp m with e | m'
        · have same : p = q := Arg.ref.inj e
          subst same
          obtain ⟨now, _, typed⟩ := any_witness h.1
          obtain ⟨y, hy, _⟩ := any_witness typed
          exact RowTail.fresh_noDeref hy
        · exact ih _ _ p h.2 m'

/-- Each reference argument of a call or an in-place update of a row's node
has no referent step below its reference variable, which the node's check at
the argument's operand gives. -/
theorem RowWhole.refArg_noDeref (d : RowWhole C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) {p : RPlace Ty}
    (mem : (∃ f xs ws dst tl, e = .call f xs ws dst tl ∧ Arg.ref p ∈ xs) ∨
      (∃ q f xs ws, e = .update q f xs ws ∧ Arg.ref p ∈ xs)) :
    .deref ∉ (writtenSteps d.context p).2 := by
  have src := d.event_source_checks he
  rcases mem with ⟨f, xs, ws, dst, tl, rfl, m⟩ | ⟨q, f, xs, ws, rfl, m⟩
  · simp only [eventSources] at src
    exact argumentSources_noDeref xs _ _ p src m
  · simp only [eventSources] at src
    exact argumentSources_noDeref xs _ _ p src m

end Arguments

end Kernel
