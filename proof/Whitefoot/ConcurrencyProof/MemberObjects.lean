import Whitefoot.ConcurrencyProof.CleanupOwned
import Whitefoot.ConcurrencyProof.MemberOrdinaryControl
import Whitefoot.ConcurrencyProof.ObjectRoots
import Whitefoot.ConcurrencyProof.StepHandles

/-! # No other context takes up an object created beside a member

Between a member's launch and a machine at which it is unfinished, every
handle of a shared object created since the launch on the member's side of
each context boundary stays on that side: in a binding there, or in the state
of an object the member's context holds or of another such object
(`Confined`). No strand holds such an object. A strand of another context can
neither read one of these handles, so it takes no further one, nor write a
place where one is; and on the member's side only members step, since the
context that started them waits, and a member begins no atomic statement.

So no strand reaches the state of such an object through a statement
(`unheld`), and no strand of another context releases one or ends its life.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for `OutsideHandles.lean`.
-/

namespace Kernel
namespace MemberObjects

open HandleSources (Standing)
open Ordinary (Same stateAlong keepsAlong compatibleAlong)
open OwnedCleanup (frozen_passed recorded_passed live_passed kind_of_some kind_some kind_unique)
open RootChanges (KindIs)
open StrandCount (hands)

variable {C P : Type} {o : ObjId} {m n u v w start : Machine P} {y z : StrandId} {k : ObjKind}

/-! ## What strands hold -/

/-- A list whose terms are zero sums to zero. -/
theorem sum_zero {f : Strand P → Nat} : ∀ {xs : List (Strand P)}, (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    have rest := sum_zero fun z hz => h z (List.mem_cons_of_mem x hz)
    simp only [List.map_cons, List.sum_cons, rest, h x List.mem_cons_self]

/-- A strand whose statement holds an object holds a handle of it. -/
theorem hands_pos {xs : List (Strand P)} {t : Strand P} (mem : t ∈ xs) (held : o ∈ t.holding) :
    hands xs o ≠ 0 := by
  have le := StrandCount.part_le mem o
  have own : 1 ≤ StrandCount.part (StrandJoins.claimed xs) t o := by
    unfold StrandCount.part StrandCount.mark
    have has : t.holding.contains o = true := by simpa using held
    rw [has]
    simp
  omega

/-- The strands hold no handle of an object that no stored or unjoined handle
and no statement names. -/
theorem hands_none {K : ObjId → Prop} (stand : Standing K u) (held : ∀ t ∈ u.strands, ∀ o, HeldLive.Holds t o → K o)
    (none_ : ¬ K o) : hands u.strands o = 0 := by
  unfold hands
  refine sum_zero fun t ht => ?_
  unfold StrandCount.part StrandCount.mark
  have quiet : (t.holding.contains o || t.mode.begun o) = false := by
    refine Bool.eq_false_iff.mpr fun yes => none_ (held t ht o ?_)
    simpa using yes
  rw [quiet]
  split
  · rename_i joins
    cases value : t.result with
    | none => rfl
    | some h =>
      have no : o ∉ h.handleList := fun mem => none_ (stand.results t ht
        ((StrandJoins.joinsLater_iff u t.id).mpr joins) o (by
          unfold HandleSources.left_
          rw [value]
          simpa using mem))
      simp [HandleCount.heldCount, List.count_eq_zero.mpr no]
  · rfl

/-- The count of handles before an execution has ended. -/
theorem held_open (running : m.ended = none) :
    handlesHeld m o = (storeHandles m.store).count o + hands m.strands o := by
  have same : handlesHeld m o = handlesHeld { m with endedByHost := false } o := by
    unfold handlesHeld
    simp only [running]
    cases m.endedByHost <;> rfl
  rw [same, StrandCount.held_eq { m with endedByHost := false } rfl o]
  simp [running, HandleCount.heldCount]

section
variable [Code C P] {c : C} {env : Env} {src : StepSource}

theorem kinds_step (path : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (kind : KindIs u o k) : KindIs v o k := by
  have g := (OtherStep.Inv.step (OtherStep.Inv.path path (OtherStep.Inv.start c)) step).life o
  obtain ⟨ob, found, eq⟩ := kind
  rw [found] at g
  cases look : v.obj? o with
  | none =>
    rw [look] at g
    simp only [OtherStep.Progress] at g
  | some b =>
    rw [look] at g
    simp only [OtherStep.Progress] at g
    exact ⟨b, look, g.1.trans eq⟩

/-- A strand holds, or has begun a statement on, only a shared object. -/
theorem held_shared (rows : RowsStayLocalIn c env m) :
    ∀ u, PassesThrough c env m u → ∀ t ∈ u.strands, ∀ o, HeldLive.Holds t o → KindIs u o .shared := by
  refine OwnedCleanup.passed ?_ fun u v src path step after h => ?_
  · intro t ht o held
    cases List.mem_singleton.mp ht
    rcases held with h | h
    · exact absurd (show o ∈ ([] : List ObjId) from h) List.not_mem_nil
    · exact Bool.noConfusion (show false = true from h)
  · intro t ht o held
    rcases HeldLive.stepRecords step with ⟨x, X, look, _, here, fol, all⟩ | same
    · have mem := List.mem_of_find?_eq_some look
      rcases all t ht with was | rfl | born
      · exact kinds_step path step (h t was o held)
      · rcases fol.holds o held with was | ⟨_, f, fs, s, evs, hd, next, mode, pend, frames, row⟩
        · exact kinds_step path step (h x mem o was)
        · refine kinds_step path step ?_
          cases src with
          | strand s₀ =>
            have id : x.id = s₀ := Lineage.foundId look
            have turn : StepTaken c env m u x.id := ⟨path, v, by rw [id]; exact step, after⟩
            have live := ((rows.1 u x f fs s evs _ turn mem mode pend frames row).2.2.2.1).2
            unfold Machine.liveRoot at live
            cases found : u.obj? o with
            | none =>
              rw [found] at live
              cases live
            | some ob =>
              rw [found] at live
              refine ⟨ob, found, ?_⟩
              cases kind : ob.kind with
              | shared => rfl
              | frozen | word => simp [kind, ObjKind.root] at live
          | host s₀ =>
            have look : u.strand? s₀ = some x := look
            simp [stepAt, produceStep, look, mode] at step
          | terminate =>
            have same := StrandOrigins.strand?_same (HeldLive.terminateStrands step) StepSource.terminate.concerns
            have eq : x = t := Option.some.inj (look.symm.trans (same.symm.trans here))
            rw [← eq] at held
            exact h x mem o held
      · simp [HeldLive.Holds, born.holding, born.mode, Mode.begun] at held
    · exact kinds_step path step (h t (same ▸ ht) o held)

/-! ## The strands beside a member -/

/-- What the proof takes of an execution that reaches the unended `w` and of
member `y`, unfinished since its launch left `start`. The strand of the
member reaches the objects `hz` through the statement of the context it runs
in. -/
structure Beside (c : C) (env : Env) (w start : Machine P) (y : StrandId) (hz : List ObjId) : Prop where
  running : w.ended = none
  adv : Ordinary.Advances c env w
  steps : Lineage.Preserves c env w
  made : HandlesNotMade c env w
  lists : CreationsListHandles c env w
  rows : RowsStayLocalIn c env w
  counted : ∀ u, PassesThrough c env w u → HandlesCountedIn u
  birth : Reaches c env (Machine.start c) start
  live : ∀ u, Reaches c env start u → Reaches c env u w →
    ∃ t, u.strand? y = some t ∧ t.completed = false ∧ t.member = true ∧ t.reach.holding = hz

/-- An object created since the launch, on the member's side of each context
boundary. -/
def Fresh (w start : Machine P) (y : StrandId) (o : ObjId) : Prop :=
  start.obj? o = none ∧ Same w y o.1

/-- A root on the member's side: of a binding there, or of the state of an
object the member's context holds or of a fresh one. -/
def Near (w start : Machine P) (y : StrandId) (hz : List ObjId) (r : Root) : Prop :=
  (∃ act name, r = .binding act name ∧ Same w y act.1) ∨
    ∃ o, r = .state o ∧ (o ∈ hz ∨ Fresh w start y o)

/-- The handles of `o` are at places on the member's side, no strand holds
one, and only a strand on that side owes the end of its life. -/
structure Confined (w start : Machine P) (y : StrandId) (hz : List ObjId) (u : Machine P) (o : ObjId) :
    Prop where
  leaves : ∀ p, HandleLeaves.Leaf u.store o p → Near w start y hz p.root
  hands : hands u.strands o = 0
  ends : ∀ t ∈ u.strands, ∀ r, Pending.endOfLife o r ∈ t.pending → Same w y t.id

/-- Each fresh shared object is `Confined`, and only a strand on the member's
side owes the release of a fresh object's state. -/
def AllConfined (w start : Machine P) (y : StrandId) (hz : List ObjId) (u : Machine P) : Prop :=
  ∀ o, Fresh w start y o → (KindIs u o .shared → Confined w start y hz u o) ∧
    ∀ t ∈ u.strands, ∀ p f, Pending.release p f ∈ t.pending → p.root = .state o → Same w y t.id

theorem prefix_eq {a b : StrandId} (h : a <+: b) (g : b <+: a) : a = b := by
  have le := h.length_le
  have ge := g.length_le
  rw [List.prefix_iff_eq_take.mp h, List.take_of_length_le ge]

/-- The context a strand runs in, unfinished, whose statement the strand
reaches; it waits for a strand it started, where the strand is a member. -/
theorem rooted (state : Ordinary.State w u) (empty : ∀ t ∈ u.strands, t.member = true → t.holding = [])
    {a : Strand P} (mem : a ∈ u.strands) (active : a.completed = false) :
    ∃ r ∈ u.strands, r.member = false ∧ r.completed = false ∧ Same w a.id r.id ∧
      a.reach.holding = r.reach.holding ∧
      (a.member = true → ∃ ids cs next, r.mode = .joining ids cs next ∧ r.pending = [] ∧
        ∃ z ∈ ids, Ordinary.Active u z) := by
  suffices ∀ n, ∀ b ∈ u.strands, b.completed = false → b.id.length < n →
      ∃ r ∈ u.strands, r.member = false ∧ r.completed = false ∧ Same w b.id r.id ∧
        b.reach.holding = r.reach.holding ∧
        (b.member = true → ∃ ids cs next, r.mode = .joining ids cs next ∧ r.pending = [] ∧
          ∃ z ∈ ids, Ordinary.Active u z) from
    this _ a mem active (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ _ _ lt; omega
  | succ n ih =>
    intro b hb unfinished lt
    cases isMember : b.member with
    | false => exact ⟨b, hb, isMember, unfinished, .refl, rfl, fun h => by cases h⟩
    | true =>
      obtain ⟨p, hp, par⟩ := state.parent b hb unfinished isMember
      have shorter := par.shorter
      have through : b.reach.holding = p.reach.holding := by
        rw [← par.inherited]
        unfold Strand.reach
        rw [empty b hb isMember]
        rfl
      cases above : p.member with
      | false =>
        obtain ⟨ids, cs, next, mode, listed⟩ := par.waiting
        exact ⟨p, hp, above, par.active, par.same, through, fun _ =>
          ⟨ids, cs, next, mode, par.pending, b.id, listed, b, state.index.lookup b hb, unfinished⟩⟩
      | true =>
        obtain ⟨r, hr, plain, alive, same, holds, waits⟩ := ih p hp par.active (by omega)
        exact ⟨r, hr, plain, alive, par.same.trans same, through.trans holds, fun _ => waits above⟩

section
variable {hz : List ObjId}

theorem Beside.passes (b : Beside c env w start y hz) (from_ : Reaches c env start u)
    (to : Reaches c env u w) : PassesThrough c env w u :=
  ⟨Lineage.append b.birth from_, to⟩

/-- An object's record stays along a path. -/
theorem obj_kept (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u v)
    (here : u.obj? o ≠ none) : v.obj? o ≠ none := by
  induction path with
  | refl => exact here
  | step a b d src step _ ih => exact ih (reach.tail step) (OwnedCleanup.kept_some reach step here)

/-- No frozen object or word holds a handle of a shared object, at any depth. -/
theorem leaf_ordinary (made : HandlesNotMade c env m) (lists : CreationsListHandles c env m)
    (rows : RowsStayLocalIn c env m) (path : PassesThrough c env m u) (kind : KindIs u o .shared) {p : Place}
    (leaf : HandleLeaves.Leaf u.store o p) : ¬ ∃ t, p.root = .frozen t ∨ p.root = .word t := by
  intro root
  obtain ⟨content, found, inside⟩ := Store.handleAtRoot leaf (List.mem_singleton.mpr rfl)
  have look := HandleLeaves.root_of_mem (recorded_passed made u path).store.unique found
  have none_ := frozen_passed made lists rows u path _ _ look root
  obtain ⟨ob, has, shared⟩ := kind
  have yes : u.holdsShared content = true := List.any_eq_true.mpr ⟨o, inside, by rw [has]; simp [shared]⟩
  rw [yes] at none_
  cases none_

theorem Beside.leaf_ordinary (b : Beside c env w start y hz) (path : PassesThrough c env w u)
    (kind : KindIs u o .shared) {p : Place} (leaf : HandleLeaves.Leaf u.store o p) :
    ¬ ∃ t, p.root = .frozen t ∨ p.root = .word t :=
  MemberObjects.leaf_ordinary b.made b.lists b.rows path kind leaf

/-- No context lies below a member, so what lies below it is on its side. -/
theorem Beside.same_below (b : Beside c env w start y hz) {a : StrandId}
    (here : ∃ t, w.strand? a = some t ∧ t.member = true) (below : a <+: z) (birth : Reaches c env start w) :
    Same w a z := by
  obtain ⟨t, look, isMember⟩ := here
  intro x ctx
  refine ⟨fun pre => pre.trans below, fun pre => ?_⟩
  rcases ov_prefix_total _ _ _ pre below with up | down
  · exact up
  · obtain ⟨s, found, plain⟩ := ctx
    have ids : s.id = x := Lineage.foundId found
    subst ids
    obtain ⟨t', look', no⟩ := (b.steps.state (b.passes birth (.refl _))).contexts s found plain a ⟨t, look⟩ down
    cases Option.some.inj (look.symm.trans look')
    rw [isMember] at no
    cases no

/-- What the proof reads of one step of the execution beside the member. -/
structure Turn (c : C) (env : Env) (w start : Machine P) (y : StrandId) (hz : List ObjId)
    (u v : Machine P) (src : StepSource) (x : Strand P) : Prop where
  beside : Beside c env w start y hz
  from_ : Reaches c env start u
  step : stepAt c env u src = some v
  to : Reaches c env v w
  look : u.strand? src.concerns = some x
  active : x.completed = false

namespace Turn
variable {x : Strand P} (h : Turn c env w start y hz u v src x)
include h

theorem rest : Reaches c env u w := .step _ _ _ _ h.step h.to

theorem before : PassesThrough c env w u := h.beside.passes h.from_ h.rest

theorem after : PassesThrough c env w v := ⟨h.before.1.tail h.step, h.to⟩

theorem state : Ordinary.State w u := stateAlong h.beside.adv h.before

theorem state' : Ordinary.State w v := stateAlong h.beside.adv h.after

theorem all : HeldLive.All u := HeldLive.All.passed h.beside.counted h.before

theorem mem : x ∈ u.strands := List.mem_of_find?_eq_some h.look

theorem ident : x.id = src.concerns := Lineage.foundId h.look

theorem contexts : ∀ z, IsContext u z → IsContext w z :=
  (keepsAlong h.beside.adv h.before.1 h.rest (.refl _)).contexts

theorem empty : ∀ t ∈ u.strands, t.member = true → t.holding = [] := fun t ht isMember =>
  ((h.beside.steps.state h.before).get (h.state.index.lookup t ht)).empty isMember

/-- A member is a member still at `w`. -/
theorem stays (isMember : x.member = true) : ∃ t, w.strand? x.id = some t ∧ t.member = true := by
  obtain ⟨k, taken, chosen⟩ := (h.beside.steps.state h.before).marked x (h.state.index.lookup x h.mem) isMember
  exact (h.beside.steps.state (h.beside.passes (Lineage.append h.from_ h.rest) (.refl _))).taken x.id k
    ⟨(keepsAlong h.beside.adv h.before.1 h.rest (.refl _)).members _ taken, chosen⟩

theorem kind_back (kind : KindIs v o k) (here : u.obj? o ≠ none) : KindIs u o k := by
  obtain ⟨k', was⟩ := kind_of_some here
  rw [kind_unique kind (kinds_step h.before.1 h.step was)]
  exact was

/-- Every record after the step but the stepping strand's own is an old one,
or one of a strand that owes nothing. -/
theorem others {t : Strand P} (ht : t ∈ v.strands) (ne : t.id ≠ x.id) : t ∈ u.strands ∨ t.pending = [] := by
  have inv := FrameStep.inv_reaches h.before.1 (FrameStep.inv_start c)
  rcases StrandOrigins.moved inv (StrandOrigins.everyone h.before.1) h.step with rfl | ⟨_, _, _, moved⟩
  · exact .inl (HeldLive.terminateStrands h.step ▸ ht)
  · exact (moved.others _ _ (h.ident ▸ ne) (h.state'.index.lookup t ht)).imp List.mem_of_find?_eq_some
      fun begun => begun.1.pending

/-- Where an owed step after the step comes from. -/
theorem queue {t : Strand P} (ht : t ∈ v.strands) {q : Pending} (hq : q ∈ t.pending) :
    (∃ t₀ ∈ u.strands, t₀.id = t.id ∧ q ∈ t₀.pending) ∨ (t.id = x.id ∧ OtherStep.Added u t q) := by
  by_cases eq : t.id = x.id
  · exact ((OtherStep.Inv.path h.before.1 (OtherStep.Inv.start c)).queued h.step t ht q hq).imp_right
      fun new => ⟨eq, new⟩
  · rcases h.others ht eq with old | none_
    · exact .inl ⟨t, old, rfl, hq⟩
    · rw [none_] at hq
      cases hq

/-- A step of a strand on the member's side is a member's, which reaches what
the member's context holds. -/
theorem inner (same : Same w y x.id) : x.member = true ∧ x.reach.holding = hz := by
  obtain ⟨t, look, alive, isMember, holds⟩ := h.beside.live u h.from_ h.rest
  have idt : t.id = y := Lineage.foundId look
  obtain ⟨r, hr, plain, active, side, reaches, waits⟩ :=
    rooted h.state h.empty (List.mem_of_find?_eq_some look) alive
  obtain ⟨r', hr', plain', active', side', reaches', _⟩ := rooted h.state h.empty h.mem h.active
  have one : r = r' := by
    have between : Same w r.id r'.id := side.symm.trans ((idt ▸ same).trans side')
    have ctx := h.contexts r.id ⟨r, h.state.index.lookup r hr, plain⟩
    have ctx' := h.contexts r'.id ⟨r', h.state.index.lookup r' hr', plain'⟩
    have eq := prefix_eq ((between _ ctx).mp (Ordinary.prefixSelf _)) ((between _ ctx').mpr (Ordinary.prefixSelf _))
    exact Option.some.inj ((h.state.index.lookup r hr).symm.trans (eq ▸ h.state.index.lookup r' hr'))
  subst one
  refine ⟨?_, reaches'.trans (reaches.symm.trans holds)⟩
  cases kind : x.member with
  | true => rfl
  | false =>
    obtain ⟨ids, cs, next, mode, pending, z, listed, child⟩ := waits isMember
    have ctx := h.contexts r.id ⟨r, h.state.index.lookup r hr, plain⟩
    have ctx' := h.contexts x.id ⟨x, h.state.index.lookup x h.mem, kind⟩
    have eq := prefix_eq ((side' _ ctx').mp (Ordinary.prefixSelf _)) ((side' _ ctx).mpr (Ordinary.prefixSelf _))
    obtain rfl : x = r := Option.some.inj
      ((h.state.index.lookup x h.mem).symm.trans (eq ▸ h.state.index.lookup r hr))
    obtain ⟨t', look', _, clear⟩ := (h.beside.steps u v src h.before.1 h.step h.to
      (h.beside.steps.state h.before)).stepping
    obtain rfl : x = t' := Option.some.inj (h.look.symm.trans look')
    exact absurd child (clear ids cs next mode pending z listed)

/-- What an unfinished strand reaches through a statement, a strand of its
side holds. -/
theorem holder {t : Strand P} (ht : t ∈ u.strands) (alive : t.completed = false)
    (reach : o ∈ t.reach.holding) : ∃ r ∈ u.strands, Same w t.id r.id ∧ o ∈ r.holding :=
  (h.state.support t ht alive).2 o reach

/-- What the member's context holds, no strand of another context reaches,
and it has a handle. -/
theorem mine (in_ : o ∈ hz) :
    (o ∈ x.reach.holding → Same w y x.id) ∧ HeldLive.Counted u o := by
  obtain ⟨t, look, alive, _, holds⟩ := h.beside.live u h.from_ h.rest
  have idt : t.id = y := Lineage.foundId look
  obtain ⟨r, hr, side, own⟩ := h.holder (List.mem_of_find?_eq_some look) alive (by rw [holds]; exact in_)
  refine ⟨fun reach => ?_, HeldLive.heldCounted (h.beside.counted u h.before) (h.all r hr o (.inl own)) hr (.inl own)⟩
  obtain ⟨r', hr', side', own'⟩ := h.holder h.mem h.active reach
  rw [idt] at side
  exact side.trans ((h.state.exclusive r hr r' hr' o own own') ▸ side'.symm)

/-- No unfinished strand reaches a fresh object through a statement. -/
theorem fresh_unheld (conf : AllConfined w start y hz u) (fresh : Fresh w start y o) {t : Strand P}
    (ht : t ∈ u.strands) (alive : t.completed = false) : o ∉ t.reach.holding := by
  intro reach
  obtain ⟨r, hr, _, own⟩ := h.holder ht alive reach
  have kind := held_shared h.beside.rows u h.before r hr o (.inl own)
  exact hands_pos hr own ((conf o fresh).1 kind).hands

theorem trace : Ordinary.Emits src.concerns (u.originOf src.concerns) (Ordinary.Allowed w u x)
    u.trace v.trace ∧ ∀ act, ¬ (act ∈ u.store.acts ↔ act ∈ v.store.acts) →
      Ordinary.Changes u (u.originOf src.concerns) act := by
  have move := h.beside.adv w u v src h.before.1 h.step h.to h.state
    (compatibleAlong h.beside.adv v h.after)
  obtain ⟨a, look, _, log⟩ := move.trace
  obtain rfl : x = a := Option.some.inj (h.look.symm.trans look)
  exact ⟨log, move.acts⟩

/-- Where a step changes what a place holds, it writes there as `Issued`
says, or begins or ends the activation. -/
theorem changes {p : Place} (ne : v.store.get? p ≠ u.store.get? p) :
    (∃ q, q.root = p.root ∧ Ordinary.Issued w u x q) ∨
      ∃ act name, p.root = .binding act name ∧ Ordinary.Changes u (u.originOf src.concerns) act := by
  obtain ⟨log, acts⟩ := h.trace
  rcases frameWrites C P c env u v src p h.before.1 h.step ne with
    ⟨e, he, a, kind, write, over⟩ | ⟨act, name, root, changed⟩
  · have ok := (log.events he).2.2
    rw [kind] at ok
    refine .inl ⟨a.place, Classical.byContradiction fun apart => ?_, ok.2 write⟩
    rw [ov_overlaps_of_root apart] at over
    cases over
  · exact .inr ⟨act, name, root, acts act changed⟩

/-- A strand of another context changes no place on the member's side, unless
the place is in an object it creates. -/
theorem outer_keeps (conf : AllConfined w start y hz u) (other : ¬ Same w y x.id) {p : Place}
    (near : Near w start y hz p.root) (there : ∀ o, p.root = .state o → u.obj? o ≠ none) :
    v.store.get? p = u.store.get? p := by
  refine Classical.byContradiction fun ne => ?_
  rcases h.changes ne with ⟨q, root, issued⟩ | ⟨act, name, root, change⟩
  · rw [← root] at near there
    rcases near with ⟨act, name, eq, side⟩ | ⟨o, eq, side⟩
    · rcases issued with ⟨write, _⟩ | ⟨k, o, eq', _⟩
      · exact other (side.trans (write.loc act name eq).symm)
      · rw [eq] at eq'
        cases k <;> cases eq'
    · -- the strand neither holds the object nor owes its cleanup
      have held : o ∉ x.reach.holding := fun reach => by
        rcases side with in_ | fresh
        · exact other ((h.mine in_).1 reach)
        · exact h.fresh_unheld conf fresh h.mem h.active reach
      rcases issued with ⟨write, own | ⟨t, head, rest, look, pending, clean⟩⟩ | ⟨k, o', eq', gone⟩
      · exact held (own o eq)
      · obtain rfl : x = t := Option.some.inj ((h.state.index.lookup x h.mem).symm.trans look)
        rcases side with in_ | fresh
        · obtain ⟨ob, found, pos⟩ := (h.mine in_).2
          rcases write.held o eq with reach | ⟨ob', found', zero⟩
          · exact held reach
          · cases Option.some.inj (found.symm.trans found')
            exact pos zero
        · have first : head ∈ x.pending := by rw [pending]; exact List.mem_cons_self
          rcases clean with ⟨f, rfl⟩ | ⟨ob, o', r, found, rfl, at_⟩
          · exact other ((conf o fresh).2 x h.mem q f first eq)
          · have both : ob.kind.root o' = .state o := by rw [← eq, at_]
            cases kind : ob.kind with
            | shared =>
              rw [kind] at both
              cases both
              exact other (((conf o fresh).1 ⟨ob, found, kind⟩).ends x h.mem r first)
            | frozen | word => rw [kind] at both; cases both
      · rw [eq] at eq'
        have same : o' = o := by cases k <;> cases eq'; rfl
        subst same
        exact there o' eq gone
  · rcases near with ⟨act', name', eq, side⟩ | ⟨o, eq, _⟩
    · rw [root] at eq
      cases eq
      obtain ⟨t, look, alive, _⟩ := h.beside.live u h.from_ h.rest
      have idt : t.id = y := Lineage.foundId look
      have together := h.state.changed h.contexts change (List.mem_of_find?_eq_some look) alive (idt ▸ side)
      have origin := (h.state.strands x h.mem).sameOrigin
      rw [Machine.originOf, h.look, idt] at together
      exact other (together.trans origin.symm)
    · rw [root] at eq
      cases eq

/-- A strand of another context reads no handle of a confined object, so it
takes no further one. -/
theorem outer_no_rise (conf : AllConfined w start y hz u) (other : ¬ Same w y x.id)
    (fresh : Fresh w start y o) (kind : KindIs u o .shared) {b b' : Obj} (look : u.obj? o = some b)
    (look' : v.obj? o = some b') : b'.handles ≤ b.handles := by
  refine Nat.le_of_not_lt fun more => ?_
  obtain ⟨x', f, fs, s, evs, ctl, src', here, mode, pending, frames, row, taken, adds⟩ :=
    StepHandles.rise h.step look look' more
  subst src'
  obtain rfl : x = x' := Option.some.inj (h.look.symm.trans here)
  have sources := h.beside.rows.1 u x f fs s evs ctl ⟨h.before.1, v, taken, h.to⟩ h.mem mode pending frames row
  have selects : SelectsHandle u.store x f (ReadIn (RowEvent.accesses evs)) o := by
    have picked := sources.2.2.2.1
    rcases adds with ⟨d, next, rfl⟩ | ⟨hd, next, rfl⟩
    · exact picked
    · exact picked.1
  cases selects with
  | @selected p held _ _ local_ get has at_ =>
    cases held with
    | owned value =>
      obtain ⟨q, cover, leaf⟩ := HandleLeaves.below get has
      have near := ((conf o fresh).1 kind).leaves q leaf
      rw [(ov_covers_iff.mp cover).1] at near
      rcases at_ with ⟨a, name, eq⟩ | ⟨t, eq, reach⟩
      · have point := h.state.point h.all h.contexts
        have side := point.selected x h.mem f (by rw [frames]; exact List.mem_cons_self) p local_ a name eq
        rcases near with ⟨a', name', eq', mine⟩ | ⟨t, eq', _⟩
        · rw [eq] at eq'
          cases eq'
          exact other (mine.trans side.symm)
        · rw [eq] at eq'
          cases eq'
      · rcases near with ⟨a', name', eq', _⟩ | ⟨t', eq', side⟩
        · rw [eq] at eq'
          cases eq'
        · rw [eq] at eq'
          cases eq'
          rcases side with in_ | new
          · exact other ((h.mine in_).1 reach)
          · exact h.fresh_unheld conf new h.mem h.active reach
    | ref | range => simp [Held.handleList] at has
  | @frozen t p held _ _ _ root get has =>
    cases held with
    | owned value =>
      obtain ⟨q, cover, leaf⟩ := HandleLeaves.below get has
      exact h.beside.leaf_ordinary h.before kind leaf
        ⟨t, .inl ((ov_covers_iff.mp cover).1.trans root)⟩
    | ref | range => simp [Held.handleList] at has

/-- The origin a stepping strand runs at is on its side. -/
theorem side : Same w x.id (u.originOf src.concerns) := by
  have origin := (h.state.strands x h.mem).sameOrigin
  rw [Machine.originOf, h.look]
  exact origin

/-- The strand that creates an object gives it its origin. -/
theorem born (gone : u.obj? o = none) (here : v.obj? o ≠ none) : Same w x.id o.1 := by
  have origin := ((objectRootSteps C P c env env u u v src o h.before.1 (.refl _) h.step).2.2.1 gone here).1
  rw [origin]
  exact h.side

/-- A step a member owes puts a handle at a new place only in the receiver of
a close. -/
theorem owed_leaf (isMember : x.member = true) {head : Pending} {rest : List Pending}
    (pending : x.pending = head :: rest) {p : Place} (leaf : HandleLeaves.Leaf v.store o p) :
    HandleLeaves.Leaf u.store o p ∨ ∃ i d, head = .endOfLife i (some d) ∧ d.root = p.root := by
  have step := h.step
  have look := h.look
  cases src with
  | strand s =>
    have look : u.strand? s = some x := look
    obtain ⟨m₂, es, raw⟩ := stepBy_next step
    rw [ReplaySteps.commitOf step raw] at leaf
    obtain ⟨live, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
    rw [stepStrand_pending live look h.active room pending] at raw
    exact StepHandles.owedLeaf raw leaf
  | host s =>
    have look : u.strand? s = some x := look
    cases mode : x.mode with
    | host k d writes next produced =>
      have no := ((h.beside.steps.state h.before).get look).host k d writes next produced mode
      rw [isMember] at no
      cases no.2.2.2
    | run | joining | atomic => simp [stepAt, produceStep, look, mode] at step
  | terminate =>
    have unended := Ordinary.openBefore h.to h.beside.running
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    simp [commit] at unended

/-- A handle a member's step puts at a new place is on the member's side. -/
theorem inner_new (same : Same w y x.id) (kind : KindIs v o .shared) {p : Place}
    (leaf : HandleLeaves.Leaf v.store o p) (new : ¬ HandleLeaves.Leaf u.store o p) : Near w start y hz p.root := by
  obtain ⟨isMember, holds⟩ := h.inner same
  rcases h.changes (p := p) (fun e => new (e.symm.trans leaf)) with ⟨q, root, issued⟩ | ⟨act, name, root, change⟩
  · rw [← root]
    cases at_ : q.root with
    | binding act name =>
      rcases issued with ⟨write, _⟩ | ⟨k, _, eq, _⟩
      · exact .inl ⟨act, name, rfl, same.trans (write.loc act name at_)⟩
      · rw [at_] at eq
        cases k <;> cases eq
    | constant name =>
      rcases issued with ⟨write, _⟩ | ⟨k, _, eq, _⟩
      · exact absurd at_ (write.mutableRoot name)
      · rw [at_] at eq
        cases k <;> cases eq
    | frozen t => exact (h.beside.leaf_ordinary h.after kind leaf ⟨t, .inl (root.symm.trans at_)⟩).elim
    | word t => exact (h.beside.leaf_ordinary h.after kind leaf ⟨t, .inr (root.symm.trans at_)⟩).elim
    | state t =>
      rcases issued with ⟨_, own | clean⟩ | ⟨k, t', eq, gone⟩
      · exact .inr ⟨t, rfl, .inl (holds ▸ own t at_)⟩
      · -- a step the member owes puts a handle only in a receiver of a close
        obtain ⟨x', head, rest, look, pending, _⟩ := clean
        obtain rfl : x = x' := Option.some.inj ((h.state.index.lookup x h.mem).symm.trans look)
        rcases h.owed_leaf isMember pending leaf with old | ⟨i, d, rfl, to⟩
        · exact absurd old new
        · have owed := h.state.pending x h.mem (.endOfLife i (some d)) (by rw [pending]; exact List.mem_cons_self)
          change _ ∧ (∀ q, some d = some q → Ordinary.Granted w u x q) at owed
          have held := (owed.2 d rfl).2 t (to.trans (root.symm.trans at_))
          exact .inr ⟨t, rfl, .inl (holds ▸ held)⟩
      · rw [at_] at eq
        have one : t' = t := by cases k <;> cases eq; rfl
        subst one
        have here : v.obj? t' ≠ none := fun none_ => by
          have empty := ((ObjectPlaces.reachedState (o := t') (ObjectPlaces.stepLaw c) h.after.1).2
            ((ObjectPlaces.life_none v t').mpr none_)).2
          obtain ⟨_, some_, _⟩ := rel_get?_owned leaf
          rw [← root, at_, empty] at some_
          cases some_
        refine .inr ⟨t', rfl, .inr ⟨Classical.byContradiction fun was => ?_, same.trans (h.born gone here)⟩⟩
        exact obj_kept h.beside.birth h.from_ was gone
  · rw [root]
    refine .inl ⟨act, name, rfl, same.trans ?_⟩
    have under := change.above
    have lower := ((h.beside.steps.state h.before).get h.look).owner.under
    rw [Machine.originOf, h.look] at under
    exact h.beside.same_below (h.stays isMember) (lower.trans under) (Lineage.append h.from_ h.rest)

/-- What `AllConfined` says of one fresh shared object after a step of a
strand of another context: its handles are where they were. -/
theorem outer_same (conf : AllConfined w start y hz u) (other : ¬ Same w y x.id)
    (fresh : Fresh w start y o) (kind : KindIs v o .shared) :
    KindIs u o .shared ∧ hands v.strands o = 0 ∧ (∀ p, HandleLeaves.Leaf v.store o p → HandleLeaves.Leaf u.store o p) ∧
      (OtherStep.Zero v o → HeldLive.Alive v o → OtherStep.Zero u o) := by
  have was : KindIs u o .shared := h.kind_back kind fun gone =>
    other (fresh.2.trans (h.born gone (kind_some kind)).symm)
  have now := (conf o fresh).1 was
  obtain ⟨b, look, shared⟩ := was
  obtain ⟨b', look', _⟩ := kind
  have keep : ∀ p, HandleLeaves.Leaf u.store o p → HandleLeaves.Leaf v.store o p := fun p leaf => by
    obtain ⟨_, some_, _⟩ := rel_get?_owned leaf
    refine (h.outer_keeps conf other (now.leaves p leaf) fun t eq gone => ?_).trans leaf
    have empty := ((ObjectPlaces.reachedState (o := t) (ObjectPlaces.stepLaw c) h.before.1).2
      ((ObjectPlaces.life_none u t).mpr gone)).2
    rw [eq, empty] at some_
    cases some_
  have unique := (recorded_passed h.beside.made u h.before).store.unique
  have unique' := (recorded_passed h.beside.made v h.after).store.unique
  have le := HandleLeaves.count_le unique unique' keep
  have few := h.outer_no_rise conf other fresh ⟨b, look, shared⟩ look look'
  refine ⟨⟨b, look, shared⟩, ?_⟩
  cases alive : b'.live with
  | false =>
    have dead : ¬ HeldLive.Alive v o := by
      rintro ⟨a, found, live⟩
      cases Option.some.inj (look'.symm.trans found)
      rw [alive] at live
      cases live
    have live := live_passed h.beside.made h.beside.counted v h.after
    exact ⟨hands_none live (HeldLive.All.passed h.beside.counted h.after) dead,
      fun p leaf => absurd (live.store.held o leaf.held) dead, fun _ yes => absurd yes dead⟩
  | true =>
    have before : b.live = true := by
      have g := (OtherStep.Inv.step (OtherStep.Inv.path h.before.1 (OtherStep.Inv.start c)) h.step).life o
      rw [look, look'] at g
      simp only [OtherStep.Progress] at g
      cases live : b.live with
      | true => rfl
      | false => rw [g.2.2.1 live] at alive; cases alive
    have count := h.beside.counted u h.before o b look before
    have count' := h.beside.counted v h.after o b' look' alive
    rw [held_open (Ordinary.openBefore h.rest h.beside.running), now.hands] at count
    rw [held_open (Ordinary.openBefore h.to h.beside.running)] at count'
    refine ⟨by omega, fun p leaf => Classical.byContradiction fun new => ?_, fun zero _ => ?_⟩
    · have := HandleLeaves.count_lt unique unique' keep leaf new
      omega
    · obtain ⟨a, found, none_⟩ := zero
      cases Option.some.inj (look'.symm.trans found)
      exact ⟨b, look, by omega⟩

/-- A step keeps every fresh object confined. -/
theorem next (conf : AllConfined w start y hz u) : AllConfined w start y hz v := by
  intro o fresh
  by_cases same : Same w y x.id
  · refine ⟨fun kind => ⟨fun p leaf => ?_, ?_, fun t ht r mem => ?_⟩, fun t ht p f mem root => ?_⟩
    · by_cases was : HandleLeaves.Leaf u.store o p
      · have here := (recorded_passed h.beside.made u h.before).store.held o was.held
        exact ((conf o fresh).1 (h.kind_back kind here)).leaves p was
      · exact h.inner_new same kind leaf was
    · rw [StepHandles.memberHands h.before.1 h.step (h.beside.steps.state h.before)
        (h.beside.steps.state h.after) h.look (h.inner same).1]
      by_cases here : u.obj? o = none
      · refine hands_none (recorded_passed h.beside.made u h.before) (fun t ht o held => ?_) (fun no => no here)
        obtain ⟨ob, found, _⟩ := h.all t ht o held
        rw [found]
        simp
      · exact ((conf o fresh).1 (h.kind_back kind here)).hands
    · rcases h.queue ht mem with ⟨t₀, h₀, eq, old⟩ | ⟨eq, _⟩
      · obtain ⟨⟨ob, found, _⟩, _⟩ := h.state.pending t₀ h₀ _ old
        rw [← eq]
        exact ((conf o fresh).1 (h.kind_back kind (by rw [found]; simp))).ends t₀ h₀ r old
      · rw [eq]
        exact same
    · rcases h.queue ht mem with ⟨t₀, h₀, eq, old⟩ | ⟨eq, _⟩
      · rw [← eq]
        exact (conf o fresh).2 t₀ h₀ p f old root
      · rw [eq]
        exact same
  · refine ⟨fun kind => ?_, fun t ht p f mem root => ?_⟩
    · obtain ⟨was, free, old, zeros⟩ := h.outer_same conf same fresh kind
      have now := (conf o fresh).1 was
      refine ⟨fun p leaf => now.leaves p (old p leaf), free, fun t ht r mem => ?_⟩
      rcases h.queue ht mem with ⟨t₀, h₀, eq, old⟩ | ⟨_, added⟩
      · rw [← eq]
        exact now.ends t₀ h₀ r old
      · obtain ⟨ob, found, zero, live⟩ := (reachableWellFormed C P c env v h.after.1).2.2.2.2.2.2 t ht o r mem
        exact absurd (zeros ⟨ob, found, zero⟩ ⟨ob, found, live⟩) added
    · rcases h.queue ht mem with ⟨t₀, h₀, eq, old⟩ | ⟨eq, admitted | ⟨t₀, h₀, eq₀, o', r, rest, ob, pend, found, at_⟩⟩
      · rw [← eq]
        exact (conf o fresh).2 t₀ h₀ p f old root
      · -- the strand would hold the object
        have write : Ordinary.Writable w v t p := h.state'.pending t ht _ mem
        have reach := (Ordinary.Granted.admitted (u := v) (a := { kind := .consume, place := p })
          write.loc rfl admitted).2 o root
        cases isMember : t.member with
        | true =>
          obtain ⟨t', look, cont⟩ := (h.beside.steps u v src h.before.1 h.step h.to
            (h.beside.steps.state h.before)).strand src.concerns x h.look
          obtain rfl : t = t' := Option.some.inj
            ((h.state'.index.lookup t ht).symm.trans ((eq.trans h.ident).symm ▸ look))
          rw [cont.inheritReach (cont.member.symm.trans isMember)] at reach
          exact absurd reach (h.fresh_unheld conf fresh h.mem h.active)
        | false =>
          have own : o ∈ t.holding := by
            have none_ := h.state'.within t ht isMember
            unfold Strand.reach at reach
            split at reach
            · change o ∈ t.within at reach
              rw [none_] at reach
              cases reach
            · exact reach
          have kind := held_shared h.beside.rows v h.after t ht o (.inl own)
          exact absurd (h.outer_same conf same fresh kind).2.1 (hands_pos ht own)
      · have both : ob.kind.root o' = .state o := by rw [← root, at_]
        cases kind : ob.kind with
        | shared =>
          rw [kind] at both
          cases both
          rw [← eq₀]
          exact ((conf o fresh).1 ⟨ob, found, kind⟩).ends t₀ h₀ r (by rw [pend]; exact List.mem_cons_self)
        | frozen | word => rw [kind] at both; cases both

end Turn

/-- At the launch no fresh object exists. -/
theorem Beside.launch (b : Beside c env w start y hz) : AllConfined w start y hz start := by
  intro o fresh
  refine ⟨fun kind => absurd fresh.1 (kind_some kind), fun t ht p f mem root => ?_⟩
  have absent := (ObjectPlaces.life_none start o).mpr fresh.1
  have dead := ((((ObjectPlaces.reachedState (o := o) (ObjectPlaces.stepLaw c) b.birth).2 absent).1.threads
    t ht).2.1 _ mem) root.symm
  rw [absent] at dead
  cases dead

/-- The strand that takes a step on the way. -/
theorem Beside.turn (b : Beside c env w start y hz) (from_ : Reaches c env start u)
    (step : stepAt c env u src = some v) (to : Reaches c env v w) :
    ∃ x, Turn c env w start y hz u v src x := by
  have before := b.passes from_ (.step _ _ _ _ step to)
  obtain ⟨x, look, active, _⟩ := (b.adv w u v src before.1 step to (stateAlong b.adv before)
    (compatibleAlong b.adv v ⟨before.1.tail step, to⟩)).trace
  exact ⟨x, b, from_, step, to, look, active⟩

/-- Every fresh object is confined as long as the member is unfinished. -/
theorem Beside.confined (b : Beside c env w start y hz) (from_ : Reaches c env start u)
    (to : Reaches c env u w) : AllConfined w start y hz u := by
  have along : ∀ {a u : Machine P}, Reaches c env start a → Reaches c env a u → Reaches c env u w →
      AllConfined w start y hz a → AllConfined w start y hz u := by
    intro a u first path
    induction path with
    | refl => exact fun _ conf => conf
    | step m m' m'' src step tail ih =>
      intro to conf
      obtain ⟨x, turn⟩ := b.turn first step (Lineage.append tail to)
      exact ih (first.tail step) to (turn.next conf)
  exact along (.refl _) from_ to b.launch

end

end

end MemberObjects
end Kernel
