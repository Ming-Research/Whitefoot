module

public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.OwnProofs.Aliasing
public import Whitefoot.OwnProofs.ExitDests
public import Whitefoot.OwnProofs.HostPlaces
public import Whitefoot.OwnProofs.OtherStrands
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.RowDests
public import Whitefoot.OwnProofs.SharesReached
public import Whitefoot.OwnProofs.WaitingWrites

/-!
# What a call writes and consumes, from its start to its return (#2030)

For a return in part L8, `DirectPath` follows the callee from the step
that makes the call. The stack stays above the caller's depth and no row
replaces a frame. The strand runs the callee and the
calls below it, and other strands run beside it. The roots the frames that
wait below the callee name are there before the call (`Ongoing.Old`): bindings
of activations older than the callee's, named constants, and the states of the
objects the strand holds while one of those frames has a statement open.

At every machine of the call, each event since the call (`Ongoing.Spares`)

* binds no reference in an old root and ends none of them;
* writes or consumes in an old root only under a place the call's written
  paths select in the store the calling row leaves, and strictly under it where
  it takes the value away (`At.steps`, `At.row`). Only those the callee's row
  writes count: a path may also select a length of a map, which no row writes
  (`CallScope.CallWritten`).

The call's written paths are chapter 7's, each ended before its first position
or window part (`RowStep`). The places they select are thus the ones the
truncated paths select, the whole array for a row `writes(v[i])`, and not the
one element chapter 9's path names.

So a write or a consumption of the call under no such place is at one of the
other roots: a binding of an activation made since the call or of another
strand, the state of an object created since the call, of one an atomic
statement begun since the call holds open, of one another strand holds, or of
one whose life has ended. The last may be older than the call: the callee may
drop the last handle of an object its caller made, and the release then consumes
the whole state of that object.

A reference to old roots therefore stays valid through the call where no place
the call's written paths select lies strictly above what it selects, or at or
above its range's base or a key set it depends on (`Ongoing.valid_through`).
While the callee makes no self-tail transfer, its entry bindings are kept too
(`Ongoing.Kept`), so this holds of the references the call passes as well.

An access is followed up the stack by the waiting conditions: what the running
frame may write is in a root no frame below names, or under what the frame
below it may write (`WaitsHeldAt`), and what the callee may write lies under
the selected places (`CallScope.Within`). A place a frame saves for its return
is followed the same way from the row that saves it, and so are the places a
host call names: the calling row's frame may write each of them, and the host
writes no other, at the call, at its production of the outcome or at the resume.
-/

@[expose] public section


namespace Kernel
namespace CallWrites

open StateHeld Strands StrandLocal

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- At this machine no running row hands over in place. Part L8 supplies these facts for the
machines it describes before a return. -/
structure Direct (c : C) (env : Env) (m : Machine P) : Prop where
  rows : ∀ {s st f store evs entry args rel}, RunningFrame c env m s st f →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] ≠ .ok store evs (.tail entry args rel)

/-- A path above the caller along which the original callee stays in place. -/
inductive DirectPath (c : C) (env : Env) (s : StrandId) (d : Nat) : Machine P → Machine P → Prop where
  | refl (m : Machine P) : DirectPath c env s d m m
  | step (m m' n : Machine P) (src : StepSource) : stepAt c env m src = some m' →
      (∀ st, m'.strand? s = some st → d < st.frames.length) →
      Direct c env m → DirectPath c env s d m' n → DirectPath c env s d m n

theorem DirectPath.above {c : C} {env : Env} {s : StrandId} {d : Nat} {m n : Machine P}
    (path : DirectPath c env s d m n) : ReachesAbove c env s d m n := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src step deep _ _ ih => exact .step _ _ _ src step deep ih

/-- The same restrictions on the rows and pending drops of a sequential run.
Its path can also cross a shift between members. -/
structure RunDirect (R : SeqRun C P Ty) (m : Machine P) : Prop where
  rows : ∀ {s st f store evs entry args rel}, R.Running m s st f →
    R.result m st f ≠ .ok store evs (.tail entry args rel)
  drops : ∀ st ∈ m.strands, ∀ a, Pending.drop a ∈ st.pending → st.frames = []

inductive RunDirectPath (R : SeqRun C P Ty) (s : StrandId) (d : Nat) : Machine P → Machine P → Prop where
  | refl (m : Machine P) : RunDirectPath R s d m m
  | step (m m' n : Machine P) (src : StepSource) : R.Goes m src m' →
      (∀ st, m'.strand? s = some st → d < st.frames.length) →
      RunDirect R m → RunDirectPath R s d m' n → RunDirectPath R s d m n

omit [DecidableEq Ty] in
theorem RunDirectPath.above {R : SeqRun C P Ty} {s : StrandId} {d : Nat} {m n : Machine P}
    (path : RunDirectPath R s d m n) : R.PassesAbove s d m n := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src step deep _ _ ih => exact .step _ _ _ src step deep ih

/-! ## The roots there before the call -/

/-- A call under way: the callee's activation at its depth in its strand
(`call`), the callee's body, the places the call's written paths select in the
store its calling row leaves, the objects the strand holds at the call, and the
frames that wait below the callee. -/
structure Ongoing (R : SeqRun C P Ty) where
  call : CallScope.Call
  positive : 0 < call.act.2 ∨ call.act.1 = []
  body : Body Ty
  chosen : Place → Prop
  held : List ObjId
  below : List (Frame P)
  /-- Number of the activation that began the call. The current activation
  may be newer, but its predecessor's bindings are never caller roots. -/
  first : { n : Nat // n ≤ call.act.2 } := ⟨call.act.2, Nat.le_refl _⟩

variable {R : SeqRun C P Ty} {m m' n : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P} {w : Ongoing R}

theorem reached_rows {m : Machine P} (h : R.Reached m) : rowsOnRefParams R.prog = true := by
  have form := h.1.2.1
  simp only [programFormed, Bool.and_eq_true] at form
  exact form.2.1

namespace Ongoing

/-- A root the frames below the callee can name. -/
def Old (w : Ongoing R) : Root → Prop
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  | .binding a _ => a.1 = w.call.act.1 ∧ a.2 < w.first.val
=======
  | .binding a _ => R.order.home a.1 = R.order.home w.call.act.1 ∧ R.order.rank a < R.order.rank w.call.act
>>>>>>> de7dcff8b2
  | .state o => o ∈ w.held ∧ ∃ x ∈ w.below, Opened R x
  | .constant _ => True
  | .frozen _ => False
  | .word _ => False

/-- An old root, or an entry binding of a callee that makes no self-tail
transfer. -/
def Kept (w : Ongoing R) (r : Root) : Prop :=
  w.Old r ∨ ∃ x, r = .binding w.call.act (entryName x)

/-- The place lies in no old root, or under one the call's written paths select. -/
def Allowed (w : Ongoing R) (p : Place) : Prop :=
  w.Old p.root → ∃ c, w.chosen c ∧ c.covers p = true

/-- What the call lets an event do to the roots there before it. -/
structure Spares (w : Ongoing R) (e : Event) : Prop where
  binds : ∀ r ts base, e.kind = .refBind r ts base → ¬ w.Kept r
  ends : ∀ rs, e.kind = .scopeEnd rs → ∀ r ∈ rs, ¬ w.Kept r
  completes : ∀ o, e.kind = .atomicEnd o → ¬ w.Kept (.state o)
  changes : ∀ a, e.kind = .access a → a.kind ≠ .read → w.Old a.place.root →
    ∃ c, w.chosen c ∧ c.covers a.place = true ∧
      (a.kind = .consume → a.updateTarget = false → c.path.length < a.place.path.length)

omit [Code C P] [DecidableEq Ty] in
theorem Spares.of_apart {e : Event} (h : EvApart w.Kept e) : w.Spares e where
  binds r ts base kind := h.1 r ts base kind
  ends rs kind := h.2.2.1 rs kind
  completes o kind := h.2.2.2 o kind
  changes a kind ne old := (h.2.1 a kind ne (.inl old)).elim

omit [Code C P] [DecidableEq Ty] in
theorem Spares.of_access {e : Event} {a : Access} (kind : e.kind = .access a)
    (h : a.kind ≠ .read → w.Old a.place.root → ∃ c, w.chosen c ∧ c.covers a.place = true ∧
      (a.kind = .consume → a.updateTarget = false → c.path.length < a.place.path.length)) : w.Spares e where
  binds r ts base eq := by rw [kind] at eq; cases eq
  ends rs eq := by rw [kind] at eq; cases eq
  completes o eq := by rw [kind] at eq; cases eq
  changes b eq := by
    rw [kind] at eq
    cases eq
    exact h

/-- A place the call's strand has a host call at `m` name, for its outcome or for
a value the host gives: the running row makes the call, or the strand waits on
it. After production only the outcome remains to be written. -/
def HostNames (w : Ongoing R) (m : Machine P) (q : Place) : Prop :=
  ∃ st, m.strand? w.call.strand = some st ∧
    ((∃ f callers store evs name args waits d ws next, R.Calm m ∧ st.pending = [] ∧ st.mode = .run ∧ st.frames = f :: callers ∧
      R.result m st f = .ok store evs (.host name args waits d ws next) ∧ q ∈ d :: ws) ∨
      ∃ k d ws p v, st.mode = .host k d ws p v ∧ q ∈ d :: ws ∧ (v = none ∨ q = d))

/-- The call's strand waits on the host for a value that it writes at the
place. -/
def Awaits (w : Ongoing R) (m : Machine P) (q : Place) : Prop :=
  ∃ st k ws p v, m.strand? w.call.strand = some st ∧ st.mode = .host k q ws p v

/-- What an event of a step to `m'` leaves of the roots there before the call: it
spares them, and a value it takes from one of their places to write a later one
there (`Access.updateTarget`) leaves the place saved in the running frame, which
is a later one than the callee's, or, where the update calls a host function,
written already or awaited from the host. A change of a kept root is one the
strand's row makes, the write of a result to a place a frame above the callee's
saved, or the write of a place a host call names (`source`). -/
structure Leaves (w : Ongoing R) (m m' : Machine P) (e : Event) : Prop where
  spares : w.Spares e
  source : EvApart w.Kept e ∨
    (∃ st f callers store evs ctl ev, R.Calm m ∧ m.strand? w.call.strand = some st ∧ st.pending = [] ∧ st.mode = .run ∧
      st.frames = f :: callers ∧ R.result m st f = .ok store evs ctl ∧ ev ∈ evs ∧ e.kind = ev.toEvKind) ∨
    (∃ st k above g d, m.strand? w.call.strand = some st ∧ st.frames = k :: above ++ g :: w.below ∧ d ∈ k.dests ∧
      e.kind = .access ⟨.write, d, false, false⟩) ∨
    ∃ q, w.HostNames m q ∧ e.kind = .access ⟨.write, q, false, false⟩
  takes : ∀ a, e.kind = .access a → a.kind = .consume → a.updateTarget = true → w.Old a.place.root →
    (∃ X k rest, m'.strand? w.call.strand = some X ∧ X.frames = k :: rest ∧
      w.call.depth + 1 < X.frames.length ∧ a.place ∈ k.dests) ∨
      m'.store.holds a.place = true ∨ w.Awaits m' a.place

omit [DecidableEq Ty] in
theorem Leaves.of_apart {e : Event} (h : EvApart w.Kept e) : w.Leaves m m' e where
  spares := .of_apart h
  source := .inl h
  takes a kind take _ old := (h.2.1 a kind (by rw [take]; decide) (.inl old)).elim

omit [DecidableEq Ty] in
/-- An event that says nothing of a kept root, or writes one of some places the
call may write, leaves the kept roots as `Leaves` says. -/
theorem Leaves.only {ps : List Place} {e : Event} (h : OtherStrands.Quiet.OnlyAt w.Kept ps e)
    (allowed : ∀ q ∈ ps, w.Allowed q) (names : ∀ q ∈ ps, w.HostNames m q) : w.Leaves m m' e := by
  rcases h with apart | ⟨p, mem, kind⟩
  · exact .of_apart apart
  · refine ⟨Spares.of_access kind fun _ old => ?_, .inr (.inr (.inr ⟨p, names p mem, kind⟩)), fun a is take => by
      rw [kind] at is
      cases is
      cases take⟩
    obtain ⟨c, hc, over⟩ := allowed p mem old
    exact ⟨c, hc, over, fun no => by cases no⟩

omit [Code C P] [DecidableEq Ty] in
/-- No binding of the callee's activation or of a later one is old. -/
theorem young {a : ActId} {x : String} (later : R.order.rank w.call.act ≤ R.order.rank a) : ¬ w.Old (.binding a x) := by
  intro old
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  have old : a.1 = w.call.act.1 ∧ a.2 < w.first.val := old
  exact Nat.not_lt.mpr (Nat.le_trans w.first.property later) old.2
=======
  have old : R.order.home a.1 = R.order.home w.call.act.1 ∧ R.order.rank a < R.order.rank w.call.act := old
  exact Nat.not_lt.mpr later old.2
>>>>>>> de7dcff8b2

omit [Code C P] [DecidableEq Ty] in
theorem unkept {a : ActId} {x : String} (old : ¬ w.Old (.binding a x))
    (named : a = w.call.act → ∀ y, x ≠ entryName y) : ¬ w.Kept (.binding a x) := by
  rintro (h | ⟨y, eq⟩)
  · exact old h
  · obtain ⟨act, name⟩ := Root.binding.inj eq
    exact named act y name

omit [Code C P] [DecidableEq Ty] in
/-- A source name is no entry binding's. -/
theorem source_name {x : String} (written : machineName x = false) (y : String) : x ≠ entryName y := by
  rintro rfl
  rw [Creation.entry_machine] at written
  cases written

omit [Code C P] [DecidableEq Ty] in
/-- No binding of another strand is kept. -/
theorem foreign {a : ActId} {x : String} (ne : R.order.home a.1 ≠ R.order.home w.call.act.1) : ¬ w.Kept (.binding a x) := by
  refine unkept (fun old => ?_) fun same => (ne (by rw [same])).elim
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  have old : a.1 = w.call.act.1 ∧ a.2 < w.first.val := old
=======
  have old : R.order.home a.1 = R.order.home w.call.act.1 ∧ R.order.rank a < R.order.rank w.call.act := old
>>>>>>> de7dcff8b2
  exact ne old.1

end Ongoing

open Ongoing

/-! ## A machine of the call -/

/-- The callee is above its waiting frames. The frames above it and a host
call in progress save only destinations the call may write. -/
def Ongoing.Stack (w : Ongoing R) (m : Machine P) : Prop :=
  ∃ st above g, m.strand? w.call.strand = some st ∧ st.frames = above ++ g :: w.below ∧
    g.act = w.call.act ∧ (∀ k ∈ above, ∀ d ∈ k.dests, w.Allowed d) ∧
    ((∃ x ∈ w.below, Opened R x) → st.holding = w.held) ∧
    ∀ k d ws p v, st.mode = .host k d ws p v → ∀ q ∈ d :: ws, w.Allowed q

/-- Every activation awaiting cleanup on this strand belongs to the call
or one of its nested calls. The bound includes the first activation itself. -/
def Ongoing.Drops (w : Ongoing R) (m : Machine P) : Prop :=
  ∀ y, m.strand? w.call.strand = some y →
    ∀ a ∈ FrameReach.drops y.pending, w.first.val ≤ a.2

omit [Code C P] [DecidableEq Ty] in
theorem Ongoing.drops_empty (found : m.strand? w.call.strand = some st)
    (none : st.pending = []) : w.Drops m := by
  intro y look a mem
  obtain rfl := Option.some.inj (found.symm.trans look)
  rw [none] at mem
  cases mem

/-- The call is under way at `m`: its callee's activation is on the strand's
stack over the frames `below`, what the callee may write lies under the
selected places, each place a frame above it saves for its return is one the
call may write, the strand holds what it held at the call while a frame below
has a statement open, and a host call the strand waits on names places the call
may write. -/
structure Ongoing.At (w : Ongoing R) (m : Machine P) : Prop where
  body : R.prog[w.call.fn]? = some w.body
  live : CallScope.Fixed w.call R w.chosen w.body m
  depth : w.below.length = w.call.depth
  drops : w.Drops m
  stack : w.Stack m

omit [Code C P] [DecidableEq Ty] in
/-- The stack of the call's strand, with the callee's point. -/
theorem Ongoing.At.parts (at' : w.At m) (found : m.strand? w.call.strand = some st) :
    ∃ above g, st.frames = above ++ g :: w.below ∧ g.act = w.call.act ∧
      (∃ j, R.nodeOf g.point = some (w.call.fn, j)) ∧ (∀ k ∈ above, ∀ d ∈ k.dests, w.Allowed d) ∧
      ((∃ x ∈ w.below, Opened R x) → st.holding = w.held) := by
  obtain ⟨y, above, g, there, frames, act, dests, holding, _⟩ := at'.stack
  obtain rfl := Option.some.inj (found.symm.trans there)
  obtain ⟨x, hx, above', a, below', shape, size, _, _, eq, k, here⟩ := at'.live.2.1
  have same : st = x := Option.some.inj (found.symm.trans hx)
  subst same
  rw [frames] at shape
  obtain ⟨_, tail⟩ := List.append_inj' shape (by
    rw [List.length_cons, List.length_cons, size, at'.depth])
  obtain ⟨rfl, _⟩ := List.cons.inj tail
  exact ⟨above, g, frames, act, ⟨k, here⟩, dests, holding⟩

omit [Code C P] [DecidableEq Ty] in
/-- The places a host call names that the call's strand waits on are ones the
call may write. -/
theorem Ongoing.At.hosts (at' : w.At m) (found : m.strand? w.call.strand = some st) {k : Nat} {d : Place}
    {ws : List Place} {p : P} {v : Option Held} (mode : st.mode = .host k d ws p v) : ∀ q ∈ d :: ws, w.Allowed q := by
  obtain ⟨_, _, _, there, _, _, _, _, hosts⟩ := at'.stack
  obtain rfl := Option.some.inj (found.symm.trans there)
  exact hosts k d ws p v mode

/-- Of a stack whose frames `below` wait under the callee, the running frame is
the callee's or a later one, and `below` waits under it. -/
theorem front_order {ord : ActOrder} {above below rest : List (Frame P)} {g f : Frame P}
    (cut : f :: rest = above ++ g :: below)
    (order : (f :: rest).Pairwise fun f g => ord.home g.act.1 = ord.home f.act.1 ∧ ord.rank g.act < ord.rank f.act) :
    (∀ x ∈ below, x ∈ rest) ∧ ord.home f.act.1 = ord.home g.act.1 ∧ ord.rank g.act ≤ ord.rank f.act ∧ (f.act = g.act → above = [] ∧ f = g) := by
  cases above with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj cut
    exact ⟨fun _ h => h, rfl, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩
  | cons k above =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj cut
    have older := (List.pairwise_cons.mp order).1 g (by simp)
    exact ⟨fun x hx => by simp [hx], older.1.symm, Nat.le_of_lt older.2, fun same =>
      (Nat.lt_irrefl _ (by have lt := older.2; rwa [same] at lt)).elim⟩

/-- A pending list can acquire a drop only for the previous top
activation. This also covers a transfer nested above the tracked frame. -/
theorem Ongoing.At.drops_after (at' : w.At m) (reach : R.Reached m) {src : StepSource}
    (step : stepAt R.code R.env m src = some m') : w.Drops m' := by
  obtain ⟨x, above, g, found, shape, act, _⟩ := at'.stack
  have top : ∀ a ks rest, FrameReach.keys x = (a, ks) :: rest → w.first.val ≤ a.2 := by
    intro a ks rest keys
    have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some found)
    unfold FrameReach.keys at keys
    cases stack : x.frames with
    | nil => rw [stack] at keys; cases keys
    | cons f fs =>
      rw [stack, List.map_cons] at keys
      have eq : f.act = a := congrArg Prod.fst (List.cons.inj keys).1
      rw [stack] at shape order
      rw [← eq]
      exact Nat.le_trans w.first.property (by rw [← act]; exact (front_order shape order).2.2.1)
  intro y now a mem
  rcases FrameReach.record reach.2.2.1 step found with same | ⟨X, _, _, _, there, moved⟩
  · obtain rfl := Option.some.inj (same.symm.trans now)
    exact at'.drops _ found a mem
  obtain rfl := Option.some.inj (there.symm.trans now)
  have turn := moved.turn
  clear moved
  cases turn with
  | same _ hd => exact at'.drops _ found a (hd ▸ mem)
  | drop _ hd => exact at'.drops _ found a (by rw [hd]; exact List.mem_cons_of_mem _ mem)
  | push _ _ _ _ _ _ _ hp | pop _ _ _ _ _ hp | link _ _ _ _ hp | joined _ _ hp =>
    rw [hp] at mem
    cases mem
  | discard _ _ keys _ hd | tail _ _ keys _ _ _ hd =>
    rw [hd] at mem
    rw [List.mem_singleton.mp mem]
    exact top _ _ _ keys

omit [Code C P] [DecidableEq Ty] in
/-- A pending drop or a release preceding it affects neither a caller
binding nor an entry copy of the current activation. -/
theorem Ongoing.At.dropped (at' : w.At m) (found : m.strand? s = some st)
    (own : w.call.act.1 = w.call.strand) {a : ActId} (ours : a.1 = s)
    (past : st.frames = [] ∨ ExitFacts.replaced st.frames a)
    (due : Pending.drop a ∈ st.pending) (x : String) : ¬ w.Kept (.binding a x) := by
  by_cases same : s = w.call.strand
  case neg => exact foreign fun eq => same (ours.symm.trans (eq.trans own))
  subst same
  obtain ⟨above, g, shape, act, _⟩ := at'.parts found
  have later := at'.drops _ found a (List.mem_filterMap.mpr ⟨.drop a, due, rfl⟩)
  refine unkept (fun old => Nat.not_lt.mpr later old.2) fun eq => ?_
  exact (ExitFacts.finished_ne past g (by rw [shape]; simp) (act.trans eq.symm)).elim

/-! ## What a frame of the call may write -/

/-- A place under one a frame of the call may write is one the call may write:
from the frame that runs down to the callee, each frame's writes are covered by
what the frame below it may write, or lie in roots no frame further down
names. This holds of all the entries, and of the structural ones among
themselves (`view`). -/
theorem writes_under {view : Body Ty → Body Ty} {S : Place → Prop}
    (covers : ∀ {g above : Frame P} {fn r : Nat} {b : Body Ty} {a : AState Ty},
      WaitingWrites.Waits R m g above fn r b a → ∀ q, WaitingWrites.Writes R m view above q →
        coverHeld g.act (b.openBinder r).isSome (writeEntryPlaces m.store (view b) g.act) q = true)
    (reach : R.Reached m) (body : R.prog[w.call.fn]? = some w.body)
    (within : CallScope.Within S (view w.body) w.call.act m.store) {frames : List (Frame P)} {g : Frame P}
    (act : g.act = w.call.act) (point : ∃ j, R.nodeOf g.point = some (w.call.fn, j)) :
    ∀ (above : List (Frame P)) {holes : List Place} {f : Frame P} {rest : List (Frame P)},
      f :: rest = above ++ g :: w.below → WaitingWrites.Order R (f :: rest) →
      R.SuspendedAgree m frames holes f rest → ∀ {q p : Place}, WaitingWrites.Writes R m view f q →
      q.covers p = true → w.Old p.root → CallScope.Under S p := by
  intro above
  induction above with
  | nil =>
    intro holes f rest shape _ _ q p writes cover _
    obtain ⟨rfl, rfl⟩ := List.cons.inj shape
    obtain ⟨j, point⟩ := point
    obtain ⟨fn', j', b', point', body', mem⟩ := writes
    rw [point] at point'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
    obtain rfl := Option.some.inj (body.symm.trans body')
    have mem : q ∈ writeEntryPlaces m.store (view w.body) f.act := mem
    obtain ⟨x, hx, hw, held, root, sel⟩ := writeEntry_iff.mp mem
    rw [act] at root
    obtain ⟨c, hc, over⟩ := within x hx hw held root q sel
    exact ⟨c, hc, ov_covers_trans over cover⟩
  | cons k above ih =>
    intro holes f rest shape order agrees q p writes cover old
    obtain ⟨rfl, tail⟩ := List.cons.inj shape
    cases rest with
    | nil => simp at tail
    | cons y rest =>
      obtain ⟨_, waits, _, agrees⟩ := agrees
      obtain ⟨fn', r, b', a, wait⟩ := WaitingWrites.waits_of reach waits
      obtain ⟨later, _, young', _⟩ := front_order tail order.tail.acts
      have cov := covers wait q writes
      have root : p.root = q.root := (ov_covers_iff.mp cover).1
      unfold coverHeld at cov
      rcases Bool.or_eq_true_iff.mp cov with own | covered
      · exfalso
        rw [root] at old
        cases hr : q.root with
        | binding c x =>
          simp only [hr, beq_iff_eq] at own
          rw [hr, own] at old
          exact Ongoing.young (by rw [← act]; exact young') old
        | state o =>
          simp only [hr] at own
          rw [hr] at old
          obtain ⟨_, x, hx, opened⟩ : o ∈ w.held ∧ ∃ x ∈ w.below, Opened R x := old
          obtain ⟨z, label⟩ := WaitingWrites.label_of_binder own
          exact (List.pairwise_cons.mp order.tail.opened).1 x (later x hx)
            ⟨fn', r, b', z, wait.point, wait.body, label⟩ opened
        | constant c => simp [hr] at own
        | frozen o => rw [hr] at old; exact old
        | word o => rw [hr] at old; exact old
      · obtain ⟨q', hq', over⟩ := List.any_eq_true.mp covered
        exact ih tail order.tail agrees ⟨fn', r, b', wait.point, wait.body, hq'⟩ (ov_covers_trans over cover) old

private theorem writes_allowed (reach : R.Reached m) (body : R.prog[w.call.fn]? = some w.body)
    (within : CallScope.Within w.chosen w.body w.call.act m.store) {frames : List (Frame P)} {g : Frame P}
    (act : g.act = w.call.act) (point : ∃ j, R.nodeOf g.point = some (w.call.fn, j)) (above : List (Frame P))
    {holes : List Place} {f : Frame P} {rest : List (Frame P)} (shape : f :: rest = above ++ g :: w.below)
    (order : WaitingWrites.Order R (f :: rest)) (agrees : R.SuspendedAgree m frames holes f rest) {q p : Place}
    (writes : WaitingWrites.Writes R m id f q) (cover : q.covers p = true) : w.Allowed p :=
  writes_under (view := id) (fun wait q hq => (wait.allows q hq).1) reach body within act point above
    shape order agrees writes cover

/-- The callee's frame `g` lies in the running stack `frames`, whose running
frame is `f`, over the frames that wait below it. -/
structure Front (w : Ongoing R) (frames : List (Frame P)) (above : List (Frame P)) (g : Frame P) : Prop where
  shape : frames = above ++ g :: w.below
  act : g.act = w.call.act
  point : ∃ j, R.nodeOf g.point = some (w.call.fn, j)

/-- A place a row of the call writes, or saves for its control, is one the call
may write. -/
theorem origin_allowed (d : RowDone C P Ty) (w : Ongoing d.R) (stack : d.st.frames = d.f :: callers)
    {above : List (Frame P)} {g : Frame P} (front : Front w (d.f :: callers) above g)
    (body : d.R.prog[w.call.fn]? = some w.body)
    (within : CallScope.Within w.chosen w.body w.call.act d.m.store) {p : Place}
    (origin : WriteSource.Origin d.toRowRun p) : w.Allowed p := by
  have reach : d.R.Reached d.m := d.toRowContext.reached
  have order := WaitingWrites.order_of reach d.running.2.1 d.running.2.2.1
  rw [stack] at order
  obtain ⟨later, _, young', _⟩ := front_order front.shape order.acts
  rcases origin with ⟨e, mem, writes, q, selected, cover⟩ | ⟨y, root⟩ | ⟨y, binder, o, root, ks, bound⟩
  · obtain ⟨z, hz, over⟩ := WaitingWrites.entry_writes (d := d) (view := id) ⟨e, mem, writes, q, selected, cover⟩
    exact writes_allowed reach body within front.act front.point above front.shape order
      (SharesKept.agrees_top d.history.agree d.running stack d.point d.body d.state).2 hz over
  · intro old
    rw [root] at old
    exact (Ongoing.young (by rw [← front.act]; exact young') old).elim
  · intro old
    rw [root] at old
    obtain ⟨_, x, hx, opened⟩ : o ∈ w.held ∧ ∃ x ∈ w.below, Opened d.R x := old
    exact (OpenBelow.callers_closed reach d.running stack d.point d.body binder
      ⟨_, [⟨.state o, []⟩], bound, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ x (later x hx) opened).elim

/-- A place a host call made by a row of the call names is one the call may
write: it is under one the row's frame may write, in a binding of that frame, or
in the state its own statement holds open. -/
theorem host_allowed (d : RowDone C P Ty) (w : Ongoing d.R) (stack : d.st.frames = d.f :: callers)
    {above : List (Frame P)} {g : Frame P} (front : Front w (d.f :: callers) above g)
    (body : d.R.prog[w.call.fn]? = some w.body)
    (within : CallScope.Within w.chosen w.body w.call.act d.m.store) {name : String} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : P}
    (ctl : d.ctl = .host name args waits dest writes next) : ∀ q ∈ dest :: writes, w.Allowed q := by
  intro q hq
  obtain ⟨h⟩ := HostPlaces.host_call d ctl
  have order := WaitingWrites.order_of d.toRowContext.reached d.running.2.1 d.running.2.2.1
  rw [stack] at order
  obtain ⟨later, _, young', _⟩ := front_order front.shape order.acts
  rcases h.source hq with ⟨e, mem, writes, z, selected, cover⟩ | ⟨y, root, _⟩ | ⟨o, root, opened⟩
  · exact origin_allowed d w stack front body within (.entry e mem writes z selected cover)
  · exact origin_allowed d w stack front body within (.own y root)
  · intro old
    rw [root] at old
    obtain ⟨_, x, hx, other⟩ : o ∈ w.held ∧ ∃ x ∈ w.below, Opened d.R x := old
    exact ((List.pairwise_cons.mp order.opened).1 x (later x hx) opened other).elim

/-- What an ordinary row of the call writes or consumes in an old root lies
under a selected place, strictly where the value is taken away: a row takes
values from bindings of its own activation and from slots of a window. -/
private theorem ordinary_changes (d : RowDone C P Ty) (w : Ongoing d.R) (stack : d.st.frames = d.f :: callers)
    {above : List (Frame P)} {g : Frame P} (front : Front w (d.f :: callers) above g)
    (body : d.R.prog[w.call.fn]? = some w.body)
    (within : CallScope.Within w.chosen w.body w.call.act d.m.store) {a : Access}
    (mem : a ∈ RowEvent.accesses d.events) (ne : a.kind ≠ .read) (old : w.Old a.place.root) :
    ∃ c, w.chosen c ∧ c.covers a.place = true ∧
      (a.kind = .consume → a.updateTarget = false → c.path.length < a.place.path.length) := by
  obtain ⟨x, rfl⟩ := SelectionKept.access_of d.toRowRun mem
  by_cases take : x.access.kind = .consume ∧ x.access.updateTarget = false
  · rcases WriteSource.consume_origin d.toRowContext.toInput x take.1 take.2 with
      ⟨y, root⟩ | ⟨pre, op, dest, post, s, prior, events, boundary, k, i, place⟩
    · obtain ⟨c, hc, over⟩ := origin_allowed d w stack front body within (.own y root) old
      rw [root] at old
      have order := WaitingWrites.order_of d.toRowContext.reached d.running.2.1 d.running.2.2.1
      rw [stack] at order
      exact (Ongoing.young (by rw [← front.act]; exact (front_order front.shape order.acts).2.2.1) old).elim
    · have window := origin_allowed d w stack front body within
        (WriteSource.take_origin d.toRowContext.toInput events boundary k)
      rw [place] at old ⊢
      obtain ⟨c, hc, over⟩ := window old
      obtain ⟨root, path⟩ := ov_covers_iff.mp over
      refine ⟨c, hc, ov_covers_iff.mpr ⟨root, path.trans ⟨[Layout.slots, i], rfl⟩⟩, fun _ _ => ?_⟩
      have le := path.length_le
      simp only [Place.below, List.length_append, List.length_cons, List.length_nil]
      omega
  · obtain ⟨c, hc, over⟩ := origin_allowed d w stack front body within
      (WriteSource.write_origin d.toRowContext.toInput x (by simpa [Access.writes] using ne)
        (Access.off_word fun _ eq => by rw [eq] at old; exact old)) old
    exact ⟨c, hc, over, fun kind mark => (take ⟨kind, mark⟩).elim⟩

/-- Every event of a row a frame of the call runs spares what was there before
the call. This holds of the callee's last row too, whose control returns. -/
theorem Ongoing.At.row (at' : w.At m) (reach : R.Reached m) (history : R.AgreedRun m)
    (run : R.Running m w.call.strand st f) (res : R.result m st f = .ok store evs ctl)
    {ev : RowEvent} (mem : ev ∈ evs) {e : Event} (kind : e.kind = ev.toEvKind) : w.Spares e := by
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  obtain ⟨above, g, shape, act, point, _, _⟩ := at'.parts run.2.2.1
  rw [stack] at shape
  have front : Front w (f :: callers) above g := ⟨shape, act, point⟩
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [stack] at order
  obtain ⟨_, _, young', _⟩ := front_order shape order
  have own : ∀ x, ¬ w.Old (.binding f.act x) := fun x => Ongoing.young (by rw [← act]; exact young')
  obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of reach run res
  cases ev with
  | access x v =>
    refine Spares.of_access kind fun ne old => ?_
    have mem : x ∈ RowEvent.accesses evs := List.mem_filterMap.mpr ⟨_, mem, rfl⟩
    exact ordinary_changes (SharesKept.contextOf reach history run stack res here) w stack front at'.body
      at'.live.1 mem ne old
  | refBind r ts base =>
    obtain ⟨name, rfl⟩ := FrameSteps.row_binds reach run res r ts base mem
    have kept : ¬ w.Kept (.binding f.act name) := by
      rintro (old | ⟨y, eq⟩)
      · exact own name old
      obtain ⟨_, rfl⟩ := Root.binding.inj eq
      exact CallScope.reserved_unrecorded (SharesKept.contextOf reach history run stack res here).toRowWhole
        (Creation.entry_machine y) mem
    exact {
      binds := fun q us base' eq => by
        rw [kind] at eq
        cases eq
        exact kept
      ends := fun rs eq => by rw [kind] at eq; cases eq
      completes := fun o eq => by rw [kind] at eq; cases eq
      changes := fun x eq => by rw [kind] at eq; cases eq }

/-! ## The stack a step of the strand leaves -/

/-- Advancing the top frame can replace its activation. In that case
the actual running row gives the arguments and cleanup and the new frame
inherits the origin. Both cases preserve destinations in `Move.top`. -/
def Advance (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f g : Frame P) : Prop :=
  g.act = f.act ∨ ∃ sid store evs args rel, RunningFrame R.code R.env m sid st f ∧
    R.result m st f = .ok store evs (.tail g.point args rel) ∧
    g.act = (f.origin, (m.counts f.origin).acts) ∧ g.origin = f.origin

omit [DecidableEq Ty] in
theorem Advance.same {g : Frame P} (move : Advance R m st f g) (direct : Direct R.code R.env m) :
    g.act = f.act := by
  rcases move with eq | ⟨_, _, _, _, _, run, row, _⟩
  · exact eq
  · exact (direct.rows run row).elim

/-- How a step of a strand changes its stack and the objects it holds: it keeps
them, moves the running frame on, pushes the frame of a call, or pops the
running frame. A statement begins or ends only where no other frame has one
open. -/
inductive Move (R : SeqRun C P Ty) (m : Machine P) (st X : Strand P) : Prop
  | same (frames : X.frames = st.frames) (holding : X.holding = st.holding)
  | top {f g : Frame P} {cs : List (Frame P)} (was : st.frames = f :: cs) (now : X.frames = g :: cs)
      (act : Advance R m st f g) (dests : g.dests = f.dests)
      (holding : (∃ x ∈ cs, Opened R x) → X.holding = st.holding)
  | push {f f' g : Frame P} {cs : List (Frame P)} {store : Store} {evs : List RowEvent} {entry resume : P}
      {args : List (String × Held)} {ds : List Place} (pending : st.pending = []) (mode : st.mode = .run)
      (was : st.frames = f :: cs) (res : R.result m st f = .ok store evs (.call entry args ds resume))
      (now : X.frames = g :: f' :: cs) (saved : g.dests = ds) (act : f'.act = f.act) (dests : f'.dests = f.dests)
      (holding : X.holding = st.holding)
  | pop {f : Frame P} {cs : List (Frame P)} {store : Store} {evs : List RowEvent} {out : List Owned}
      (pending : st.pending = []) (mode : st.mode = .run) (res : R.result m st f = .ok store evs (.ret out))
      (was : st.frames = f :: cs) (now : X.frames = cs)
      (holding : X.holding = st.holding)

/-- The strand runs a row that starts another. -/
def Starts (R : SeqRun C P Ty) (m : Machine P) (st : Strand P) : Prop :=
  st.pending = [] ∧ st.mode = .run ∧ ∃ f cs store evs entry args dest next walk, st.frames = f :: cs ∧
    R.result m st f = .ok store evs (.start entry args dest next walk)

/-- A step of a strand moves its stack so (`Move`), and gives a strand that was
not there only by a row that starts one. -/
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
theorem step_strands (h : R.StepFrom m s st m') : (∃ X, m'.strand? s = some X ∧ Move R m st X) ∧
=======
theorem step_strands (h : R.StepFrom m s st m')
    (direct : RunDirect R m) : (∃ X, m'.strand? s = some X ∧ Move R m st X) ∧
>>>>>>> de7dcff8b2
    ∀ t x, m.strand? t = none → m'.strand? t = some x → Starts R m st := by
  obtain ⟨reach, _, found, step, _⟩ := id h
  obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (found.symm.trans found')
  have acts : st ∈ m.strands := List.mem_of_find?_eq_some found
  have mine : st.id = s := ExitOthers.strand_id found
  have put : ∀ {X : Strand P}, n.strands = setL m.strands X → X.id = s → Move R m st X →
      (∃ X, m'.strand? s = some X ∧ Move R m st X) ∧
        ∀ t x, m.strand? t = none → m'.strand? t = some x → Starts R m st := by
    intro X strands id move
    have strands : m'.strands = setL m.strands X := by rw [eq]; exact strands
    refine ⟨⟨X, SharesKept.own_strand h strands id, move⟩, fun t x old new => ?_⟩
    rcases SharesKept.strand_after strands id new with ⟨same, _⟩ | ⟨_, before⟩
    · rw [same, found] at old
      cases old
    · rw [before] at old
      cases old
  have stayed : ∀ {m₃ : Machine P} {X : Strand P}, n = m₃.setStrand X → m₃.strands = m.strands → X.id = st.id →
      X.frames = st.frames → X.holding = st.holding →
      (∃ X, m'.strand? s = some X ∧ Move R m st X) ∧
        ∀ t x, m.strand? t = none → m'.strand? t = some x → Starts R m st := by
    intro m₃ X moved kept id frames holding
    refine put (X := X) ?_ (id.trans mine) (.same frames holding)
    rw [moved, setStrand_strands, kept]
  cases pending : st.pending with
  | cons p tail =>
    rw [stepStrand_pending live found going supplied pending] at taken
    cases p with
    | release q walk =>
      cases released : release walk m st.id q with
      | error err => simp [pendingStep, released] at taken
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, released] at taken
        cases taken
        exact stayed rfl (release_strands released) rfl rfl rfl
    | endOfLife o recv =>
      cases ended : endOfLife m st.id o recv with
      | error err => simp [pendingStep, ended] at taken
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, ended] at taken
        cases taken
        exact stayed rfl (endOfLife_strands ended) rfl rfl rfl
    | drop a =>
      simp only [pendingStep] at taken
      split at taken
      · cases taken
      · cases taken
        exact stayed rfl (Machine.emit_strands m st.id (activationEnd m a)) rfl rfl rfl
  | nil =>
    have shape := (reached_strands reach.1 reach.2.2.1).2.2 st acts
    rcases shape.mode with mode | ⟨f, below, ids, nx, stack, join, _⟩ |
        ⟨f, below, o', hd', seen', nx, stack, atomic, empty, _⟩ | ⟨f, below, k, dest, writes, produced, stack, host⟩
    · obtain ⟨f, callers, store, evs, ctl, stack, res⟩ := row_of_stepFrom h pending mode
      have run := SharesKept.running_of h pending mode stack
      obtain ⟨_, _, _, _, _, _, here⟩ := SharesKept.at_of reach run res
      have kind := controlMatches_realizable here.control
      obtain ⟨n', _, control, eq'⟩ := rowStep_of_stepFrom h pending mode stack res
      have same : n'.strands = n.strands := by
        have both := congrArg Machine.strands (eq'.symm.trans eq)
        exact both
      have rows : (m.afterRow s store evs).strands = m.strands := Machine.afterRow_strands m s store evs
      cases ctl
      case tail =>
        have strands := tail_strands control
        rw [rows, Machine.afterRow_counts, same] at strands
        exact put strands mine (.top stack rfl (.inr ⟨s, _, _, _, _, run, res, rfl, rfl⟩) rfl fun _ => rfl)
      case goto =>
        have strands := goto_strands control
        rw [rows, same] at strands
        exact put strands mine (.top stack rfl (.inl rfl) rfl fun _ => rfl)
      case scopeExit =>
        obtain ⟨_, strands⟩ := scopeExit_strands control
        rw [rows, same] at strands
        exact put strands mine (.top stack rfl (.inl rfl) rfl fun _ => rfl)
      case call =>
        have strands := call_strands control
        rw [rows, same] at strands
        exact put strands mine (.push pending mode stack res rfl rfl rfl rfl rfl)
      case ret =>
        rcases ret_strands control with strands | ⟨empty, _, _, strands⟩ | ⟨empty, _, _, strands⟩ |
          ⟨_, _, waiting, strands⟩
        · rw [rows, same] at strands
          have whole : m'.strands = m.strands := by rw [eq]; exact strands
          refine ⟨⟨st, (congrArg (strandAt · s) whole).trans found, .same rfl rfl⟩, fun t x old new => ?_⟩
          rw [show m'.strand? t = none from (congrArg (strandAt · t) whole).trans old] at new
          cases new
        · rw [rows, same] at strands
          exact put strands mine (.pop pending mode res (stack.trans (by rw [empty])) rfl rfl)
        · rw [rows, same] at strands
          exact put strands mine (.pop pending mode res (stack.trans (by rw [empty])) rfl rfl)
        · rw [rows, same] at strands
          exact put strands mine (.pop pending mode res (stack.trans (by rw [waiting])) rfl rfl)
      case create =>
        have strands := ctlCreate_strands control
        rw [rows, same] at strands
        exact put strands mine (.top stack rfl (.inl rfl) rfl fun _ => rfl)
      case start =>
        obtain ⟨S, strands, _⟩ := start_strands control
        rw [rows, same] at strands
        have born : ∀ {X : Strand P}, n.strands = setL (m.strands ++ [S]) X → X.id = s → Move R m st X →
            (∃ X, m'.strand? s = some X ∧ Move R m st X) ∧
              ∀ t x, m.strand? t = none → m'.strand? t = some x → Starts R m st := by
          intro X strands id move
          refine ⟨⟨X, ?_, move⟩, fun _ _ _ _ => ⟨pending, mode, _, _, _, _, _, _, _, _, _, stack, res⟩⟩
          rw [eq]
          show strandAt n.strands s = some X
          rw [strands]
          exact strandAt_setL_self (strandAt_append_some found) (mine.trans id.symm)
        exact born strands mine (.top stack rfl (.inl rfl) rfl fun _ => rfl)
      case join =>
        have strands := join_strands control
        rw [rows, same] at strands
        exact put strands mine (.top stack rfl (.inl rfl) rfl fun _ => rfl)
      case joinOne =>
        obtain ⟨_, _, _, _, _, strands⟩ := joinOne_strands control
        rw [rows, same] at strands
        exact put strands mine (.top stack rfl (.inl rfl) rfl fun _ => rfl)
      case close =>
        obtain ⟨_, _, _, _, strands⟩ := ctlClose_strands control
        rw [rows, same] at strands
        exact put strands mine (.top stack rfl (.inl rfl) rfl fun _ => rfl)
      case share =>
        have strands := ctlShare_strands control
        rw [rows, same] at strands
        exact put strands mine (.top stack rfl (.inl rfl) rfl fun _ => rfl)
      case atomicEnd n₀ =>
        obtain ⟨_, strands⟩ := ctlAtomicEnd_strands control
        rw [rows, same] at strands
        refine put strands mine (.top stack rfl (.inl rfl) rfl ?_)
        rintro ⟨x, hx, opened⟩
        exact (closed_opened ((row_leaves atomicStackHolds reach run stack res).ends n₀ rfl x hx) opened).elim
      case atomicBegin =>
        obtain ⟨_, strands⟩ := ctlAtomicBegin_strands control
        rw [rows, same] at strands
        exact put strands mine (.same stack.symm rfl)
      case input =>
        have strands := ctlInput_strands control
        rw [rows, same] at strands
        exact put strands mine (.top stack rfl (.inl rfl) rfl fun _ => rfl)
      case host =>
        obtain ⟨_, strands, _⟩ := ctlHost_strands control
        rw [rows, same] at strands
        exact put strands mine (.top stack rfl (.inl rfl) rfl fun _ => rfl)
      case endExecution =>
        have strands := ctlEnd_strands control
        rw [rows, same] at strands
        have whole : m'.strands = m.strands := by rw [eq]; exact strands
        refine ⟨⟨st, (congrArg (strandAt · s) whole).trans found, .same rfl rfl⟩, fun t x old new => ?_⟩
        rw [show m'.strand? t = none from (congrArg (strandAt · t) whole).trans old] at new
        cases new
      all_goals simp [Control.realizable, Control.concurrent] at kind
    · obtain ⟨X, strands, id, _, _, _, holding, _, _, _, now⟩ :=
        joining_strands live found going supplied pending join stack taken
      exact put strands (id.trans mine) (.top stack now (.inl rfl) rfl fun _ => holding)
    · obtain ⟨X, strands, id, _, _, _, _, _, kind⟩ :=
        atomic_strands live found going supplied pending atomic stack taken
      rcases kind with ⟨holding, still, _⟩ | ⟨_, _, now⟩
      · exact put strands (id.trans mine) (.same still holding)
      · refine put strands (id.trans mine) (.top stack now (.inl rfl) rfl ?_)
        rintro ⟨x, hx, opened⟩
        have holds := (atomicStackHolds C P Ty R m s st reach live found).1
        rw [empty] at holds
        exact (closed_opened (StateRuns.closed_stack st.frames holds x
          (by rw [stack]; exact List.mem_cons_of_mem _ hx)) opened).elim
    · exact put (resumed_strands live found going supplied pending stack host taken) mine (.same rfl rfl)

/-- A step of a strand moves its stack so (`Move`). -/
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
theorem own_move (h : R.StepFrom m s st m') : ∃ X, m'.strand? s = some X ∧ Move R m st X :=
  (step_strands h).1
=======
theorem own_move (h : R.StepFrom m s st m')
    (direct : RunDirect R m) : ∃ X, m'.strand? s = some X ∧ Move R m st X :=
  (step_strands h direct).1
>>>>>>> de7dcff8b2

/-- A step of a strand leaves the record of every other strand there. -/
theorem other_record (h : R.StepFrom m s st m') {t : StrandId} {y : Strand P} (ne : t ≠ s)
    (found : m.strand? t = some y) : m'.strand? t = some y := by
  apply Classical.byContradiction
  intro changed
  have absent := ((h.1.2.2.1.records (src := .strand s) h.2.2.2.1).1 t ne
    (by rw [found]; exact changed)).1
  rw [found] at absent
  cases absent

/-- A strand that waits on the host after its own step made its call in it, so
the call's strand then waits at places the call may write. -/
private theorem step_hosts (at' : w.At m) (h : R.StepFrom m w.call.strand st m') {X : Strand P}
    (there : m'.strand? w.call.strand = some X) :
    ∀ k d ws p v, X.mode = .host k d ws p v → ∀ q ∈ d :: ws, w.Allowed q := by
  intro k d ws p v mode
  obtain ⟨reach, _, found, step, _⟩ := id h
  have mem : X ∈ m'.strands := List.mem_of_find?_eq_some there
  rcases HostCalls.step_waits reach.1 reach.2.2.1 step (fun _ hy waits => HostCalls.idle reach.1 reach.2.2.1 hy waits)
      mem ⟨_, _, _, _, _, mode⟩ with ⟨_, ne⟩ | ⟨x, f, callers, store, evs, name, args, dest, writes, next, made, rfl⟩
  · exact (ne (ExitOthers.strand_id there)).elim
  · cases (show (Mode.host (m.counts f.origin).hostCalls dest writes next none : Mode P) = .host k d ws p v from mode)
    have run := made.running
    obtain rfl := Option.some.inj (found.symm.trans run.2.2.1)
    have res : R.result m st f = .ok store evs (.host name args true d ws p) := made.row
    obtain ⟨above, g, shape, act, point, _, _⟩ := at'.parts found
    rw [made.frames] at shape
    obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of reach run res
    exact host_allowed (SharesKept.contextOf reach h.2.2.2.2.2.1 run made.frames res here) w made.frames
      ⟨shape, act, point⟩ at'.body at'.live.1 rfl

<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
/-- Update the activation at the call's depth, retaining its first number
and both the selection and the waiting frames of the original call. -/
def Ongoing.atNumber (w : Ongoing R) (n : Nat) (later : w.call.act.2 ≤ n) : Ongoing R :=
  { w with call := { w.call with act := (w.call.act.1, n) }
           positive := w.positive.imp_left (Nat.lt_of_lt_of_le · later)
           first := ⟨w.first.val, Nat.le_trans w.first.property later⟩ }

/-- The row replacing the tracked frame. Transfers higher up the stack
or on another strand leave that frame in place. -/
def Ongoing.Transfer (w : Ongoing R) (m : Machine P) (s : StrandId) (st : Strand P) (n : Nat) : Prop :=
  n = (m.counts w.call.act.1).acts ∧ s = w.call.strand ∧ ∃ f store evs entry args rel, st.frames = f :: w.below ∧
    f.act = w.call.act ∧ RunningFrame R.code R.env m s st f ∧
    R.result m st f = .ok store evs (.tail entry args rel)

/-- A step above the waiting caller either keeps this activation or replaces
it at the same depth. In the latter case the frame located by chapter 7's
write bound is the one the machine just installed. -/
theorem Ongoing.At.follow (at' : w.At m) (h : R.StepFrom m s st m')
    (stays : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length) :
    w.At m' ∨ ∃ (n : Nat) (later : w.call.act.2 < n), w.Transfer m s st n ∧ (w.atNumber n (Nat.le_of_lt later)).At m' := by
=======
/-- The call is under way still after a step of a strand that leaves the callee
on its stack. -/
private theorem step_at (at' : w.At m) (h : R.StepFrom m s st m')
    (direct : RunDirect R m)
    (stays : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length) : w.At m' := by
>>>>>>> de7dcff8b2
  obtain ⟨reach, _, found, step, _⟩ := id h
  have close : ∀ (u : Ongoing R), u.body = w.body → u.call.fn = w.call.fn →
      u.below.length = u.call.depth → u.Drops m' → u.Stack m' →
      CallScope.Live u.call R u.chosen u.body m' → u.At m' := by
    intro u body fn depth drops stack live
    refine ⟨by rw [body, fn]; exact at'.body, ?_, depth, drops, stack⟩
    obtain ⟨y, above, g, there, shape, act, _⟩ := stack
    obtain ⟨a, fixed⟩ := live
    obtain ⟨x, hx, top, z, below, frames, size, _, _, eq, _⟩ := fixed.2.1
    obtain rfl : y = x := Option.some.inj (there.symm.trans hx)
    rw [shape] at frames
    obtain ⟨_, tail⟩ := List.append_inj' frames (by
      rw [List.length_cons, List.length_cons, size, depth])
    obtain ⟨rfl, _⟩ := List.cons.inj tail
    obtain rfl : a = u.call.act := eq.symm.trans act
    exact fixed
  have live : CallScope.Live w.call R w.chosen w.body m' := by
    obtain ⟨n, _, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
    subst eq
    exact CallScope.strandStep (u := n) reach at'.body ⟨w.call.act, at'.live⟩ taken stays
  have drops := at'.drops_after reach (src := .strand s) step
  suffices stack' : w.Stack m' ∨ ∃ (n : Nat) (later : w.call.act.2 < n),
      w.Transfer m s st n ∧ (w.atNumber n (Nat.le_of_lt later)).Stack m' by
    rcases stack' with same | ⟨n, later, transfer, stack⟩
    · exact .inl (close w rfl rfl at'.depth drops same live)
    · exact .inr ⟨n, later, transfer, close _ rfl rfl at'.depth drops stack live⟩
  by_cases same : w.call.strand = s
  · subst same
    obtain ⟨above, g, shape, act, _, saved, holding⟩ := at'.parts found
    obtain ⟨X, there, move⟩ := own_move h
    have hosts := step_hosts at' h there
    cases move with
    | same frames kept =>
      left
      exact ⟨X, above, g, there, frames.trans shape, act, saved, fun o => kept.trans (holding o), hosts⟩
    | @top f f' cs was now act' dests kept =>
      rw [was] at shape
      cases above with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj shape
        rcases act' with unchanged | ⟨sid, store, evs, args, rel, run, row, fresh, _⟩
        · left
          exact ⟨X, [], f', there, now, unchanged.trans act, (fun _ hk => by cases hk),
            fun o => (kept o).trans (holding o), hosts⟩
        right
        have origin := (StackOrder.frameOrigin reach (List.mem_of_find?_eq_some found) f
          (by rw [was]; exact List.mem_cons_self)).trans (congrArg Prod.fst act)
        rw [origin] at fresh
        refine ⟨_, at'.live.2.counted reach, ⟨rfl, rfl, f, store, evs, f'.point, args, rel, was, act,
          SharesKept.running_of h run.2.2.2.1 run.2.2.2.2.1 was, row⟩, X, [], f', there, now, fresh,
          (fun _ hk => by cases hk), fun o => (kept o).trans (holding o), hosts⟩
      | cons k above =>
        left
        obtain ⟨rfl, rfl⟩ := List.cons.inj shape
        refine ⟨X, f' :: above, g, there, now, act, fun k hk => ?_, fun ⟨x, hx, o⟩ =>
          (kept ⟨x, by simp [hx], o⟩).trans (holding ⟨x, hx, o⟩), hosts⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · rw [dests]
          exact saved f List.mem_cons_self
        · exact saved k (List.mem_cons_of_mem _ hk)
    | @push f f' k cs store evs entry resume args ds pending mode was res now eq act' dests kept =>
      left
      have run := SharesKept.running_of h pending mode was
      obtain ⟨above', g', shape', act₁, point, _, _⟩ := at'.parts found
      rw [was] at shape'
      obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of reach run res
      have new : ∀ d ∈ k.dests, w.Allowed d := by
        intro d hd
        rw [eq] at hd
        exact origin_allowed (SharesKept.contextOf reach h.2.2.2.2.2.1 run was res here) w was
          ⟨shape', act₁, point⟩ at'.body at'.live.1
          (RowEdits.dest_origin (SharesKept.contextOf reach h.2.2.2.2.2.1 run was res here) hd)
      rw [was] at shape
      cases above with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj shape
        refine ⟨X, [k], f', there, now, act'.trans act, fun z hz => ?_, fun o => kept.trans (holding o), hosts⟩
        rw [List.mem_singleton.mp hz]
        exact new
      | cons y above =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj shape
        refine ⟨X, k :: f' :: above, g, there, now, act, fun z hz => ?_, fun o => kept.trans (holding o), hosts⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact new
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [dests]
          exact saved f List.mem_cons_self
        · exact saved z (List.mem_cons_of_mem _ hz)
    | @pop f cs _ _ _ _ _ _ was now kept =>
      rw [was] at shape
      cases above with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj shape
        have deep := stays X there
        rw [now, at'.depth] at deep
        exact (Nat.lt_irrefl _ deep).elim
      | cons y above =>
        left
        obtain ⟨rfl, rfl⟩ := List.cons.inj shape
        exact ⟨X, above, g, there, now, act, fun z hz => saved z (List.mem_cons_of_mem _ hz),
          fun o => kept.trans (holding o), hosts⟩
  · left
    obtain ⟨y, above, g, there, rest⟩ := at'.stack
    exact ⟨y, above, g, other_record h same there, rest⟩

/-! ## The events of a step -/

/-- The old roots, and the callee's entry bindings, are ones the call's strand
reads. -/
theorem kept_readable (at' : w.At m) (reach : R.Reached m) (live : m.ended = none)
    (found : m.strand? w.call.strand = some st) {r : Root} (kept : w.Kept r) :
    Readable R.order.home w.call.strand st.holding r := by
  obtain ⟨above, g, shape, act, _, _, holding⟩ := at'.parts found
  have own : R.order.home w.call.act.1 = w.call.strand := by
    rw [← act, ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some found) g (by rw [shape]; simp),
      ExitOthers.strand_id found]
  rcases kept with old | ⟨x, rfl⟩
  · cases r with
    | binding a x =>
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
      have old : a.1 = w.call.act.1 ∧ a.2 < w.first.val := old
=======
      have old : R.order.home a.1 = R.order.home w.call.act.1 ∧ R.order.rank a < R.order.rank w.call.act := old
>>>>>>> de7dcff8b2
      exact old.1.trans own
    | constant c => exact True.intro
    | state o =>
      obtain ⟨mem, opened⟩ : o ∈ w.held ∧ ∃ x ∈ w.below, Opened R x := old
      show o ∈ st.holding
      rw [holding opened]
      exact mem
    | frozen o => exact (show False from old).elim
    | word o => exact (show False from old).elim
  · exact own

/-- A step a strand owes consumes no kept root and ends none: it ends an
object's life, releases the state of an object whose life has ended or a binding
of its running frame, or retires the last activation of a strand with no frame. -/
private theorem owed_spares (at' : w.At m) (h : R.StepFrom m s st m')
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
    {p : Pending} {tail : List Pending}
=======
    (direct : RunDirect R m) {p : Pending} {tail : List Pending}
>>>>>>> de7dcff8b2
    (pending : st.pending = p :: tail) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, w.Leaves m m' e := by
  obtain ⟨reach, agree, found, step, _⟩ := id h
  obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit step
  have live := (stepStrand_next_shape taken).1
  have acts : st ∈ m.strands := List.mem_of_find?_eq_some found
  obtain ⟨y, above, g, there, _⟩ := at'.stack
  obtain ⟨above, g, shape, act, _, _, holding⟩ := at'.parts there
  have own : R.order.home w.call.act.1 = w.call.strand := by
    rw [← act, ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some there) g (by rw [shape]; simp),
      ExitOthers.strand_id there]
  have finished : ∀ (a : ActId) z, R.order.home a.1 = s → st.frames = [] → ¬ w.Kept (.binding a z) := by
    intro a z ours none
    refine foreign fun same => ?_
    have eq : s = w.call.strand := ours.symm.trans (same.trans own)
    subst eq
    obtain rfl := Option.some.inj (found.symm.trans there)
    rw [none] at shape
    simp at shape
  have top : ∀ f callers, st.frames = f :: callers → ∀ z, (∀ t, z ≠ entryName t) →
      ¬ w.Kept (.binding f.act z) := by
    intro f callers stack z named
    have fid : R.order.home f.act.1 = s :=
      (ExitHistory.frame_ids reach live acts f (by rw [stack]; exact List.mem_cons_self)).trans
        (ExitOthers.strand_id found)
    refine unkept (fun old => ?_) fun _ => named
    by_cases same : s = w.call.strand
    · subst same
      obtain rfl := Option.some.inj (found.symm.trans there)
      have order := StackOrder.activationOrder reach acts
      rw [stack] at order shape
      exact Ongoing.young (by rw [← act]; exact (front_order shape order).2.2.1) old
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
    · have old : f.act.1 = w.call.act.1 ∧ f.act.2 < w.first.val := old
=======
    · have old : R.order.home f.act.1 = R.order.home w.call.act.1 ∧ R.order.rank f.act < R.order.rank w.call.act := old
>>>>>>> de7dcff8b2
      exact same (fid.symm.trans (old.1.trans own))
  have origin := pendingHeadOrigin C P Ty R m s st p tail reach live found pending
  cases p with
  | endOfLife o' recv =>
    obtain ⟨m₁, pend, ended, eq⟩ := ConsumeKeeps.endOfLife_step_shape step found pending
    cases recv with
    | none =>
      obtain ⟨new, grows, inert⟩ := (ConsumeKeeps.endOfLife_shape ended).1.trace agree.1
      refine ⟨new, by rw [eq]; exact grows, fun e he => .of_apart
        (OwedRetire.evApart_of_harmless (d := .frozen o') (.inl (inert e he)) ?_)⟩
      rintro (old | ⟨_, no⟩)
      · exact old
      · cases no
    | some d =>
      have due : ExitFacts.lifeReceiver R st.frames (some d) tail := origin
      rcases due with none_ | ⟨f, callers, _, to, stack, _, x, _, _, fn, j, b, rfl, _, body, decl, _⟩
      · cases none_
      obtain rfl := Option.some.inj to
      obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
      have source := ExitPlaces.sourceNames names (List.mem_of_getElem? body) x (by rw [decl]; rfl)
      obtain ⟨ob, _, _, _, strands, _, traced⟩ := ConsumeKeeps.life_shape ended
      obtain ⟨evs, a, grows, kinds⟩ := traced agree.1
      have unheld : ¬ w.Kept (ob.kind.root o') := by
        rintro (old | ⟨_, no⟩)
        · generalize ob.kind = k at old
          cases k with
          | frozen => exact old
          | word => exact old
          | shared =>
            obtain ⟨mem, opened⟩ : o' ∈ w.held ∧ ∃ x ∈ w.below, Opened R x := old
            rw [← holding opened] at mem
            refine ConsumeKeeps.life_unheld h.next_live ended (by rw [eq]; rfl)
              (st' := { st with steps := st.steps + 1, pending := pend ++ tail }) (by rw [eq, ← strands]; rfl)
              (fun same => ?_) (List.mem_of_find?_eq_some there) mem
            obtain rfl := Hold.strand_eq_of_id reach (List.mem_of_find?_eq_some there) acts same
            exact ⟨rfl, rfl⟩
        · generalize ob.kind = k at no
          cases k <;> cases no
      refine ⟨evs ++ [⟨s, .access { kind := .write, place := Place.binding f.act x }, a, false⟩], ?_, fun e he => ?_⟩
      · rw [show m'.trace = m₁.trace by rw [eq]; rfl, grows]
        apply Array.ext'
        simp
      apply Leaves.of_apart
      rcases List.mem_append.mp he with he | he
      · have kind := List.mem_map_of_mem (f := fun e : Event => e.kind) he
        rw [kinds] at kind
        simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
        refine OwedRetire.evApart_of_harmless (d := ob.kind.root o') ?_ unheld
        rcases kind with kind | kind
        · exact .inl (by rw [kind]; trivial)
        · exact .inr (by rw [kind]; exact ⟨rfl, rfl, rfl⟩)
      · rw [List.mem_singleton.mp he]
        refine ⟨fun _ _ _ e => (by cases e), fun w e _ => ?_, fun _ e => (by cases e), fun _ e => (by cases e)⟩
        have e : EvKind.access { kind := .write, place := Place.binding f.act x } = .access w := e
        cases e
        exact top f callers stack x (source_name source)
  | release q walk =>
    obtain ⟨_, _, _, released, eq⟩ := ConsumeKeeps.release_step_shape step found pending
    obtain ⟨_, _, ext, _⟩ := ConsumeKeeps.release_shape released
    obtain ⟨new, grows, harmless⟩ := ext.trace agree.1
    refine ⟨new, by rw [eq]; exact grows, fun e he => .of_apart
      (OwedRetire.evApart_of_harmless (harmless e he) ?_)⟩
    rcases origin with ⟨k, o', rfl⟩ | ⟨f, callers, stack, z, root, named, _⟩ | ⟨a, none, ours, rfl, _⟩ |
      ⟨a, x, past, ours, root, _, _, _, last⟩
    · rintro (old | ⟨_, no⟩)
      · cases k with
        | frozen => exact old
        | word => exact old
        | shared =>
          obtain ⟨mem, opened⟩ : o' ∈ w.held ∧ ∃ x ∈ w.below, Opened R x := old
          rw [← holding opened] at mem
          obtain ⟨ob, here, dead⟩ := ExitHistory.pendingObjectsEnded reach st acts
            (⟨ObjKind.root .shared o', []⟩ : Place) walk .shared o' (by rw [pending]; exact List.mem_cons_self) rfl
          obtain ⟨ob', here', alive⟩ :=
            reach.statementsLive y (List.mem_of_find?_eq_some there) o' (.inl mem)
          obtain rfl := Option.some.inj (here.symm.trans here')
          rw [dead] at alive
          cases alive
      · cases k <;> cases no
    · rw [root]
      exact top f callers stack z named
    · exact finished a _ ours none
    · rw [root]
      exact at'.dropped found own ours (.inr past) (by
        rw [pending]
        exact List.mem_cons_of_mem _ (List.mem_of_getLast? last)) x
  | drop a =>
    obtain ⟨past, ours, _⟩ := origin
    obtain ⟨_, _, _, _, _, eq⟩ := OwedRetire.drop_step_shape step found pending
    obtain ⟨new, grows, ends⟩ := ExitSeparate.emit_new m s (activationEnd m a) agree.1
    refine ⟨new, by rw [eq]; exact grows, fun e he => .of_apart ?_⟩
    obtain ⟨roots, kind, named⟩ := OwedRetire.activationEnd_own (ends e he)
    refine ExitOthers.evApart_scopeEnd kind fun z hz => ?_
    obtain ⟨name, rfl⟩ := named z hz
    exact at'.dropped found own ours past (by rw [pending]; exact List.mem_cons_self) name

/-- A return to a frame that waits resumes it. -/
private theorem returned_frames {env : Env} {m₂ : Machine P} {g : Frame P} {rest : List (Frame P)}
    {r : List Owned} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f (g :: rest) (.ret r) accs eff = .next m₂ e) :
    m₂.strands = setL m.strands { st with frames := g :: rest } := by
  simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       have hs := writePairs_strands ‹writePairs _ _ _ _ = .ok _›
       simp only [setStrand_strands, hs, Machine.dropActivation, Machine.dropActivations, Machine.emit_strands])

omit [Code C P] [DecidableEq Ty] in
private theorem emptied {m₂ : Machine P} {X : Strand P} (strands : m₂.strands = setL m.strands X)
    (id : X.id = st.id) (empty : X.frames = []) :
    ∃ X : Strand P, X.id = st.id ∧ X.frames = [] ∧ m₂.strands = setL m.strands X := ⟨X, id, empty, strands⟩

omit [Code C P] [DecidableEq Ty] in
/-- The last return of a strand that goes on leaves it no frame. -/
private theorem last_return {env : Env} {m₂ : Machine P} {r : List Owned} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f [] (.ret r) accs eff = .next m₂ e) (live : m₂.ended = none) :
    ∃ X : Strand P, X.id = st.id ∧ X.frames = [] ∧ m₂.strands = setL m.strands X := by
  simp only [applyControl] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; unfold Machine.emit Machine.noteBindings at live; split at live <;> cases live; done)
    | (rename_i hw; have same := lifecycleWrite_strands hw; cases h
       exact emptied ((setStrand_strands _ _).trans (congrArg (fun xs => setL xs _) same)) rfl rfl)
    | (cases h
       exact emptied ((setStrand_strands _ _).trans
         (congrArg (fun xs => setL xs _) (Machine.lastReturn_strands ..))) rfl rfl)

/-- What a control of a row of the call writes, binds and ends is no kept root,
but for the places a return or a host call writes. -/
private theorem control_unread (at' : w.At m) (h : R.StepFrom m w.call.strand st m') (pending : st.pending = [])
    (mode : st.mode = .run) (stack : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl)
    (goes : ∀ r, ctl ≠ .ret r) (calls : ∀ name args waits d ws next, ctl ≠ .host name args waits d ws next) :
    OtherStrands.Quiet.Unread w.Kept (m.afterRow w.call.strand store evs) f callers ctl := by
  obtain ⟨reach, _, found, _, _⟩ := id h
  have run := SharesKept.running_of h pending mode stack
  obtain ⟨_, passed, given, handed, _⟩ := OtherStrands.row_keeps h run stack res
  have acts : st ∈ m.strands := List.mem_of_find?_eq_some found
  obtain ⟨above, g, shape, act, _, _, holding⟩ := at'.parts found
  have order := StackOrder.activationOrder reach acts
  rw [stack] at order shape
  obtain ⟨_, _, young', _⟩ := front_order shape order
  have ids := ExitHistory.frame_ids reach run.2.1 acts
  have mine : st.id = w.call.strand := ExitOthers.strand_id found
  have own : R.order.home w.call.act.1 = w.call.strand := by
    rw [← act]
    exact (ids g (by rw [stack, shape]; simp)).trans mine
  have written : ∀ x, machineName x = false → ¬ w.Kept (.binding f.act x) := fun x source =>
    unkept (Ongoing.young (by rw [← act]; exact young')) fun _ => source_name source
  obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of reach run res
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
  have source : ∀ ev ∈ node.evs, ∀ x ∈ ev.names, machineName x = false :=
    ReleaseOwners.event_names names (List.mem_of_getElem? here.body) node (List.mem_of_getElem? here.atNode)
  have control := here.control
  constructor
  · exact fun r eq => (goes r eq).elim
  · rintro es rs n rfl x hx
    refine written x ?_
    unfold controlMatches at control
    generalize ended : nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at control
    obtain ⟨rels, ends⟩ := pair
    simp only [Bool.and_eq_true, beq_iff_eq] at control
    have eq : es = ends := control.1.1
    have mem : x ∈ (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).2 := by
      rw [ended, ← eq]
      exact hx
    obtain ⟨pre, scopes, last, inside⟩ := ReleaseOwners.exit_last _ 0 a node.evs x mem
    exact source (.scopeExit scopes) (by rw [last]; simp) x inside
  · intro x
    rw [Machine.afterRow_counts]
    have fresh : R.order.rank w.call.act < R.order.rank (f.origin, (m.counts f.origin).acts) := by
      rw [← act]
      exact StackOrder.below_next reach acts stack (show g ∈ st.frames by rw [stack, shape]; simp)
    refine unkept (Ongoing.young (Nat.le_of_lt fresh)) fun same => ?_
    rw [← same] at fresh
    exact (Nat.lt_irrefl _ fresh).elim
  · intro entry args dest n walk starts x
    rw [Machine.afterRow_counts]
    refine foreign fun same => ?_
    obtain ⟨_, _, applied, committed⟩ := rowStep_of_stepFrom h pending mode stack res
    subst ctl
    have home := Strands.started_home (home := R.order.home) applied fun y mem =>
      h.next_reached.2.2.1.home (x := y) (by rw [committed]; exact mem)
    rw [Machine.afterRow_counts] at home
    have eq : f.origin ++ [(m.counts f.origin).started] = w.call.strand := home.symm.trans (same.trans own)
    have ids := reach.2.2.1.inv.ids st acts
    rw [mine, ← eq] at ids
    exact Nat.lt_irrefl _ (ids _ _ (List.prefix_refl _))
  · intro kind
    rw [Machine.afterRow_counts]
    rintro (old | ⟨_, no⟩)
    · cases kind with
      | shared =>
        obtain ⟨mem, opened⟩ : (f.origin, (m.counts f.origin).creations) ∈ w.held ∧ ∃ x ∈ w.below, Opened R x := old
        rw [← holding opened] at mem
        exact Hold.unheld reach found f.origin mem
      | frozen => exact old
      | word => exact old
    · cases kind <;> cases no
  · rintro kind walk v d n rfl
    obtain ⟨x, _, _, _, rfl, source, _⟩ := WaitingCreate.destination reach run res
    exact written x source
  · rintro o d n rfl
    obtain ⟨x, p, last, rfl⟩ := OtherStrands.share_own control
    exact written x (source _ (Ev.mem_of_getLast? last) x (by simp [Ev.names]))
  · rintro handle dest n rfl
    obtain ⟨_, y, last, eq, _⟩ := controlMatches_close control
    exact ⟨y, eq, written y (source _ (Ev.mem_of_getLast? last) y (by simp [Ev.names]))⟩
  · exact fun r eq => (goes r eq).elim
  · exact passed
  · exact given
  · exact handed
  · rintro d n rfl
    obtain ⟨x, _, last, rfl, _⟩ := controlMatches_input control
    exact written x (source _ (Ev.mem_of_getLast? last) x (by simp [Ev.names]))
  · exact fun name args waits d ws next eq => (calls name args waits d ws next eq).elim

/-- A step of the call's own strand. -/
private theorem own_spares (at' : w.At m) (h : R.StepFrom m w.call.strand st m') (pending : st.pending = [])
    (stays : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length)
    (goes : w.below = [] → m'.ended = none) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, w.Leaves m m' e := by
  obtain ⟨reach, _, found, step, _⟩ := id h
  obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (found.symm.trans found')
  have acts : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st acts
  have calm : ∀ {k : Machine P}, OtherStrands.Quiet w.Kept k n →
      ∃ new : List Event, m'.trace = k.trace ++ new.toArray ∧ ∀ e ∈ new, w.Leaves m m' e := by
    intro k quiet
    obtain ⟨new, grows, apart⟩ := quiet.events
    exact ⟨new, by rw [eq]; exact grows, fun e he => .of_apart (apart e he).1⟩
  obtain ⟨above, g, frames, act, _, saved, _⟩ := at'.parts found
  have order := StackOrder.activationOrder reach acts
  have recording := ExitHistory.recording reach
  rcases shape.mode with mode | ⟨f, below, ids, nx, stack, join, joins⟩ |
      ⟨f, below, o', hd', seen', nx, stack, atomic, _, _⟩ | ⟨f, below, k, dest, writes, produced, stack, host⟩
  · obtain ⟨f, callers, store, evs, ctl, stack, res⟩ := row_of_stepFrom h pending mode
    have run := SharesKept.running_of h pending mode stack
    obtain ⟨n', e', control, eq'⟩ := rowStep_of_stepFrom h pending mode stack res
    obtain ⟨_, _, _, _, _, _, here⟩ := SharesKept.at_of reach run res
    have kind := controlMatches_realizable here.control
    have quiet : OtherStrands.Quiet w.Kept (m.afterRow w.call.strand store evs) (m.afterRow w.call.strand store evs) :=
      .refl ((Machine.afterRow_record _ _ _ _).trans recording)
    obtain ⟨first, grows, rows⟩ := ExitSeparate.afterRow_new m w.call.strand store evs recording
    have row : ∀ e ∈ first, w.Leaves m m' e := by
      intro e he
      obtain ⟨ev, mem, kind⟩ := rows e he
      refine ⟨at'.row reach h.2.2.2.2.2.1 run res mem kind,
        .inr (.inl ⟨st, f, callers, store, evs, ctl, ev, run.1.2.2, found, pending, mode, stack, res, mem, kind⟩),
        fun x is take mark old => ?_⟩
      have mem : x ∈ RowEvent.accesses evs := by
        rw [kind] at is
        cases ev with
        | access y v =>
          cases is
          exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩
        | refBind => cases is
      have acts := here.acts
      simp only [stepActs, Bool.and_eq_true] at acts
      have young' : R.order.rank g.act ≤ R.order.rank f.act := by
        have order := order
        have frames := frames
        rw [stack] at order frames
        exact (front_order frames order).2.2.1
      rcases Dests.dest_called acts.2 (Dests.marked_dest acts.1.2 x mem mark) with
        ⟨y, eq⟩ | ⟨entry, args, resume, rfl⟩ | ⟨name, args, waits, writes, next, rfl⟩
      · rw [eq] at old
        exact (Ongoing.young (by rw [← act]; exact young') old).elim
      · have strands := call_strands control
        rw [Machine.afterRow_strands] at strands
        have now := SharesKept.own_strand h ((congrArg Machine.strands eq').trans strands)
          (show st.id = _ from ExitOthers.strand_id found)
        refine .inl ⟨_, _, _, now, rfl, ?_, List.mem_singleton_self _⟩
        have size := congrArg List.length frames
        rw [stack, List.length_append, List.length_cons, List.length_cons, at'.depth] at size
        simp only [List.length_cons]
        omega
      · cases waits with
        | false =>
          refine .inr (.inl ?_)
          have holds : n'.store.holds x.place = true := HostPlaces.call_holds
            (st := { st with steps := st.steps + 1, frames := f :: callers }) control shape.redirect
          rw [eq']
          exact holds
        | true =>
          obtain ⟨_, strands, ⟨no, _⟩ | ⟨_, rfl⟩⟩ := ctlHost_strands control
          · cases no
          rw [Machine.afterRow_strands] at strands
          have now := SharesKept.own_strand h ((congrArg Machine.strands eq').trans strands)
            (show st.id = _ from ExitOthers.strand_id found)
          exact .inr (.inr ⟨_, _, _, _, _, now, rfl⟩)
    have joined : (∃ new : List Event, n'.trace = (m.afterRow w.call.strand store evs).trace ++ new.toArray ∧
        ∀ e ∈ new, w.Leaves m m' e) →
        ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, w.Leaves m m' e := by
      rintro ⟨second, more, rest⟩
      refine ⟨first ++ second, ?_, fun e he => ?_⟩
      · rw [eq']
        show n'.trace = _
        rw [more, grows, Array.append_assoc]
        simp
      · exact (List.mem_append.mp he).elim (row e) (rest e)
    apply joined
    by_cases returns : ∃ r, ctl = .ret r
    · obtain ⟨r, rfl⟩ := returns
      rw [stack] at frames order
      obtain ⟨_, _, young', only⟩ := front_order frames order
      cases above with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj frames
        cases under : w.below with
        | nil =>
          rw [under] at control
          obtain ⟨X, id, empty, strands⟩ := last_return control (by
            have now := goes under
            rw [eq'] at now
            exact now)
          rw [Machine.afterRow_strands] at strands
          have there := SharesKept.own_strand h ((congrArg Machine.strands eq').trans strands)
            ((show X.id = st.id from id).trans (ExitOthers.strand_id found))
          have deep := stays _ there
          rw [empty] at deep
          exact (Nat.not_lt_zero _ deep).elim
        | cons z zs =>
          rw [under] at control
          have strands := returned_frames control
          rw [Machine.afterRow_strands] at strands
          have there := SharesKept.own_strand h ((congrArg Machine.strands eq').trans strands)
            (show st.id = _ from ExitOthers.strand_id found)
          have deep := stays _ there
          rw [← at'.depth, under] at deep
          exact (Nat.lt_irrefl _ deep).elim
      | cons k above =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj frames
        have later : f.act ≠ w.call.act := fun same => by
          have no := (only (same.trans act.symm)).1
          cases no
        have own : ∀ x, ¬ w.Kept (.binding f.act x) := fun x =>
          unkept (Ongoing.young (by rw [← act]; exact young')) fun same => (later same).elim
        cases rest : above.append (g :: w.below) with
        | nil => simp at rest
        | cons z zs =>
          rw [rest] at control
          obtain ⟨u, ended, new, after, writes⟩ := quiet.returned_writes
            (st := { st with steps := st.steps + 1, frames := f :: z :: zs }) shape.redirect own control
          obtain ⟨old, before, apart⟩ := ended.events
          refine ⟨old ++ new, by rw [after, before, Array.append_assoc]; simp, fun e he => ?_⟩
          rcases List.mem_append.mp he with he | he
          · exact .of_apart (apart e he).1
          · obtain ⟨d, hd, kind⟩ := writes e he
            refine ⟨Spares.of_access kind fun _ old => ?_,
              .inr (.inr (.inl ⟨st, f, above, g, d, found, stack, hd, kind⟩)), fun a is take => by
              rw [kind] at is
              cases is
              cases take⟩
            obtain ⟨c, hc, over⟩ := saved f List.mem_cons_self d hd old
            exact ⟨c, hc, over, fun no => by cases no⟩
    · by_cases completes : ∃ next, ctl = .atomicEnd next
      · -- The statement that ends was opened in this frame: none that waits has one open.
        obtain ⟨next, rfl⟩ := completes
        have closed := (row_leaves atomicStackHolds reach run stack res).ends next rfl
        have waiting : ∀ x ∈ w.below, x ∈ callers := by
          intro x hx
          rw [stack] at frames
          cases above with
          | nil =>
            obtain ⟨_, rfl⟩ := List.cons.inj frames
            exact hx
          | cons k above =>
            obtain ⟨_, rfl⟩ := List.cons.inj frames
            exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
        have none_ : ∀ o, ¬ w.Kept (.state o) := by
          rintro o (⟨_, x, hx, opened⟩ | ⟨_, no⟩)
          · exact closed_opened (closed x (waiting x hx)) opened
          · cases no
        simp only [applyControl] at control
        split at control
        · rename_i done
          cases control
          obtain ⟨new, after, apart⟩ := OtherStrands.Quiet.completed_events quiet.record (fun o _ => none_ o) done
          exact ⟨new, after, fun e he => .of_apart (apart e he)⟩
        · cases control
      have vals := HostCalls.supplied_counts (funext (Machine.afterRow_counts m w.call.strand store evs))
        (HostCalls.supplied_at reach.1 run going res)
      by_cases calls : ∃ name args waits d ws next, ctl = .host name args waits d ws next
      · obtain ⟨name, args, waits, d, ws, next, rfl⟩ := calls
        obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of reach run res
        obtain ⟨above', g', shape', act', point, _, _⟩ := at'.parts found
        rw [stack] at shape'
        have allowed := host_allowed (SharesKept.contextOf reach h.2.2.2.2.2.1 run stack res here) w stack
          ⟨shape', act', point⟩ at'.body at'.live.1 rfl
        obtain ⟨new, after, all⟩ := (OtherStrands.Quiet.Adds.host (Z := w.Kept)
          (st := { st with steps := st.steps + 1, frames := f :: callers }) quiet.record shape.redirect vals
          control).events
        exact ⟨new, after, fun e he => .only (all e he) allowed fun q hq =>
          ⟨st, found, .inl ⟨f, callers, store, evs, name, args, waits, d, ws, next, run.1.2.2, pending, mode, stack, res, hq⟩⟩⟩
      have un := control_unread at' h pending mode stack res (fun r eq => returns ⟨r, eq⟩)
        fun name args waits d ws next eq => calls ⟨name, args, waits, d, ws, next, eq⟩
      obtain ⟨new, after, apart⟩ := (quiet.control
        (st := { st with steps := st.steps + 1, frames := f :: callers }) kind shape.redirect un vals
        (fun next eq => (completes ⟨next, eq⟩).elim) control).events
      exact ⟨new, after, fun e he => .of_apart (apart e he).1⟩
  · refine calm (OtherStrands.joining_apart reach found join pending joins ?_ ?_ taken)
    · intro x source
      rw [stack] at frames order
      exact unkept (Ongoing.young (by rw [← act]; exact (front_order frames order).2.2.1)) fun _ => source_name source
    · intro i hi x
      refine foreign fun same => ?_
      have own : R.order.home w.call.act.1 = w.call.strand := by
        rw [← act, ExitHistory.frame_ids reach live acts g (by rw [frames]; simp), ExitOthers.strand_id found]
      have eq : i = w.call.strand := (joins.home reach.2.2.1 i hi).symm.trans (same.trans own)
      have done := Hold.joining_done live found going supplied pending join taken
      have waits := List.find?_eq_none.mp (show ids.find? _ = none from done) i hi
      rw [eq] at waits
      simp only [found] at waits
      have completed : st.completed = true := by simpa using waits
      rw [going] at completed
      cases completed
  · refine calm ?_
    simp only [stepStrand, live, found, going, supplied, pending, atomic, Bool.false_eq_true, ↓reduceIte] at taken
    exact (OtherStrands.Quiet.refl recording).guarded taken
  · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 acts host
    obtain ⟨v, m₁, out, wrote, rfl⟩ := HostCalls.resume_step live found going supplied pending host taken
    have plain : v.targets = none := by
      rcases given with none' | some'
      · rw [none'] at out
        cases out
      · rw [some'] at out
        cases out
        exact (HostCalls.host_pairs (at' := st.reached) vals).1
    obtain ⟨new, after, all⟩ :=
      (OtherStrands.Quiet.Adds.resumed (Z := w.Kept) (writes := []) recording shape.redirect plain wrote).events
    refine ⟨new, by rw [eq]; exact after, fun e he => .only (all e he) ?_ ?_⟩
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact at'.hosts found host _ List.mem_cons_self
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨st, found, .inr ⟨_, _, _, _, _, host, List.mem_cons_self, .inr rfl⟩⟩

/-! ## From the call to its return -/

omit [DecidableEq Ty] in
/-- An execution that has not ended had not ended before. -/
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
theorem goes_before {c : C} {env : Env} {d : Nat} (path : ReachesAbove c env s d m n) (live : n.ended = none) :
=======
theorem goes_before {d : Nat} (here : R.At m) (path : R.PassesAbove s d m n) (live : n.ended = none) :
>>>>>>> de7dcff8b2
    m.ended = none := by
  cases path with
  | refl => exact live
  | step _ _ _ src step _ _ =>
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
    cases ended : m.ended with
    | none => rfl
    | some v =>
      rw [endedTakesNoStep C P c env m src (by simp [ended])] at step
      cases step
=======
    cases here.steps step with
    | shift sh => exact sh.live
    | honest step =>
      cases ended : m.ended with
      | none => rfl
      | some v =>
        rw [endedTakesNoStep C P R.code R.env m src (by simp [ended])] at step
        cases step
>>>>>>> de7dcff8b2

/-- A step of any strand that leaves the callee on its stack keeps the call
under way, and spares what was there before it. Where no frame waits below the
callee, as below a strand's first, its return would end the strand or the
execution, which goes on (`goes`). -/
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
theorem Ongoing.At.events (at' : w.At m) (h : R.StepFrom m s st m')
=======
theorem Ongoing.At.step (at' : w.At m) (h : R.StepFrom m s st m')
    (direct : RunDirect R m)
>>>>>>> de7dcff8b2
    (stays : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length)
    (goes : w.below = [] → m'.ended = none) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, w.Leaves m m' e := by
  cases pending : st.pending with
  | cons p tail => exact owed_spares at' h pending
  | nil =>
    by_cases same : w.call.strand = s
    · subst same
      exact own_spares at' h pending stays goes
    · obtain ⟨y, above, g, there, frames, _⟩ := at'.stack
      obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit h.2.2.2.1
      have live := (stepStrand_next_shape taken).1
      obtain ⟨new, grows, apart⟩ :=
        (OtherStrands.step_quiet h pending same there (by rw [frames]; simp)).events
      refine ⟨new, grows, fun e he => .of_apart ?_⟩
      obtain ⟨binds, changes, ends, completes⟩ := (apart e he).1
      exact ⟨fun r ts b kind kept => binds r ts b kind (kept_readable at' h.1 live there kept),
        fun a kind ne kept => changes a kind ne (kept_readable at' h.1 live there kept),
        fun rs kind r hr kept => ends rs kind r hr (kept_readable at' h.1 live there kept),
        fun o kind kept => completes o kind (kept_readable at' h.1 live there kept)⟩

/-- Specialization to a step without a replacement. -/
theorem Ongoing.At.step (at' : w.At m) (h : R.StepFrom m s st m')
    (direct : Direct R.code R.env m)
    (stays : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length)
    (goes : w.below = [] → m'.ended = none) :
    w.At m' ∧ ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, w.Leaves m m' e := by
  refine ⟨(at'.follow h stays).resolve_right ?_, at'.events h stays goes⟩
  rintro ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, run, row⟩, _⟩
  exact direct.rows run row

/-- The host's production of an outcome keeps the call under way, and spares
what was there before it. -/
theorem Ongoing.At.production (at' : w.At m) (reach : R.Reached m)
    (step : stepAt R.code R.env m (.host s) = some m') :
    w.At m' ∧ ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, w.Leaves m m' e := by
  obtain ⟨y, above, g, there, frames, act, saved, holding, hosts⟩ := at'.stack
  obtain ⟨st, k, dest, writes, next, live, found, mem, id, _, mode, strands⟩ := HostCalls.produced_strands step
  have recording := ExitHistory.recording reach
  constructor
  · by_cases same : w.call.strand = s
    · subst same
      obtain rfl := Option.some.inj (found.symm.trans there)
      have now : m'.strand? w.call.strand =
          some { st with mode := .host k dest writes next (some (R.env.inputs.hostOutcome st.origin k)) } := by
        show strandAt m'.strands _ = _
        rw [strands]
        exact strandAt_setL_self found rfl
      refine ⟨at'.body, CallScope.hostFixed reach at'.live step ?_, at'.depth, at'.drops_after reach step, _, above, g, now, frames, act, saved,
        holding, ?_⟩
      · intro z hz
        obtain rfl := Option.some.inj (now.symm.trans hz)
        refine .inl ?_
        show w.call.depth < st.frames.length
        rw [frames, List.length_append, List.length_cons, at'.depth]
        omega
      · intro k' d ws p v eq
        cases eq
        exact hosts _ _ _ _ _ mode
    · have now : m'.strand? w.call.strand = some y := by
        show strandAt m'.strands _ = _
        rw [strands]
        refine strandAt_setL_other there fun eq => same ?_
        exact (ExitOthers.strand_id there).symm.trans (Eq.trans eq id)
      refine ⟨at'.body, CallScope.hostFixed reach at'.live step ?_, at'.depth, at'.drops_after reach step, y, above, g, now, frames, act, saved,
        holding, hosts⟩
      intro z hz
      obtain rfl := Option.some.inj (now.symm.trans hz)
      refine .inl ?_
      rw [frames, List.length_append, List.length_cons, at'.depth]
      omega
  · by_cases same : w.call.strand = s
    · subst same
      obtain ⟨x, k', dest', writes', next', n, _, found', _, mode', made, rfl⟩ := stepAt_host step
      obtain rfl := Option.some.inj (found.symm.trans found')
      obtain ⟨vals, _⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode'
      have straight := ((reached_strands reach.1 reach.2.2.1).2.2 st mem).redirect
      obtain ⟨new, after, all⟩ := (OtherStrands.Quiet.Adds.produced (Z := w.Kept) (dest := dest') recording straight
        (HostCalls.host_pairs vals).2 made).events
      exact ⟨new, after, fun e he => .only (all e he) (at'.hosts found mode') fun q hq =>
        ⟨st, found, .inr ⟨_, _, _, _, _, mode', hq, .inl rfl⟩⟩⟩
    · obtain ⟨new, grows, apart⟩ := (OtherStrands.production_quiet reach recording step same there).events
      refine ⟨new, grows, fun e he => .of_apart ?_⟩
      obtain ⟨binds, changes, ends, completes⟩ := (apart e he).1
      exact ⟨fun r ts b kind kept => binds r ts b kind (kept_readable at' reach live there kept),
        fun a kind ne kept => changes a kind ne (kept_readable at' reach live there kept),
        fun rs kind r hr kept => ends rs kind r hr (kept_readable at' reach live there kept),
        fun o kind kept => completes o kind (kept_readable at' reach live there kept)⟩

<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
/-- The frame at the original call depth after one step, including a
replacement, host production or termination. -/
theorem Ongoing.At.advance (at' : w.At m) (here : R.Reached m) {src : StepSource}
    (edge : R.Edge m src m') (step : stepAt R.code R.env m src = some m')
    (deep : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length) :
    w.At m' ∨ ∃ s st k, ∃ lt : w.call.act.2 < k, src = .strand s ∧ R.StepFrom m s st m' ∧
      w.Transfer m s st k ∧ (w.atNumber k (Nat.le_of_lt lt)).At m' := by
  cases src with
  | strand s =>
    have byStep : stepBy R.code R.env m s = some m' := step
    obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
    obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
    have run := allAgree_of_agreeing returnAgrees R m here
    have h : R.StepFrom m s st m' := ⟨here, run.agree, found, byStep, run.share, run, edge⟩
    rcases at'.follow h deep with kept | ⟨k, lt, transfer, moved⟩
    · exact .inl kept
    · exact .inr ⟨s, st, k, lt, rfl, h, transfer, moved⟩
  | host s => exact .inl (at'.production here step).1
  | terminate =>
    obtain ⟨_, _, _, strands, _, _, store, _⟩ := stepAt_terminate step
    refine .inl ⟨at'.body, ?_, at'.depth, at'.drops_after here step, ?_⟩
    · unfold CallScope.Fixed
      rw [strands, store]
      exact at'.live
    · obtain ⟨y, above, g, there, rest⟩ := at'.stack
      refine ⟨y, above, g, ?_, rest⟩
      show strandAt m'.strands w.call.strand = some y
      rw [strands]
      exact there

theorem Ongoing.At.forward (at' : w.At m) (here : R.Reached m) {src : StepSource}
    (edge : R.Edge m src m') (step : stepAt R.code R.env m src = some m')
    (deep : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length) :
    ∃ k le, (w.atNumber k le).At m' := by
  rcases at'.advance here edge step deep with kept | ⟨_, _, k, lt, _, _, _, moved⟩
  · exact ⟨_, Nat.le_refl _, kept⟩
  · exact ⟨k, Nat.le_of_lt lt, moved⟩

/-- The same call over any finite interval above its caller. -/
theorem Ongoing.At.along (at' : w.At m) (start : Reaches R.code R.env (Machine.start R.code) m)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m n) (reach : R.Reached n) :
    ∃ k le, (w.atNumber k le).At n := by
  suffices ∀ k le, (w.atNumber k le).At m → ∃ j hj, (w.atNumber j hj).At n from
    this _ (Nat.le_refl _) at'
  clear at'
  induction path with
  | refl => exact fun k le now => ⟨k, le, now⟩
  | step m m' n src step deep rest ih =>
    intro k le now
    have here := reach.earlier start (CallScope.reaches_of_above (.step _ _ _ src step deep rest))
    have next := reach.earlier (start.tail step) (CallScope.reaches_of_above rest)
    obtain ⟨j, hj, after⟩ := now.forward here (next.edge here.2.2.1 step) step deep
    exact ih (start.tail step) reach j (Nat.le_trans le hj) after
=======
/-- A shift only begins or ends private bindings above the activation
of a live call, or on a different strand. -/
theorem Ongoing.At.unchanged (at' : w.At m) (reach : R.Reached m) (sh : R.Shift m s m') :
    ∀ a, sh.Changes a → ∀ x, ¬ w.Kept (.binding a x) := by
  intro a change x
  obtain ⟨y, above, g, found, frames, act, _⟩ := at'.stack
  have home : R.order.home w.call.act.1 = w.call.strand := by
    rw [← act, ExitHistory.frame_ids reach sh.live (List.mem_of_find?_eq_some found) g
      (by rw [frames]; simp), ExitOthers.strand_id found]
  by_cases same : w.call.strand = s
  · rw [same] at found
    have eq := Option.some.inj (sh.found.symm.trans found)
    have lt : R.order.rank w.call.act < R.order.rank a := by
      rw [← act]
      exact change.2.1 g (by rw [← sh.frames, eq, frames]; simp)
    refine unkept (Ongoing.young (Nat.le_of_lt lt)) fun e => ?_
    rw [e] at lt
    exact (Nat.lt_irrefl _ lt).elim
  · exact foreign fun eq => same (home.symm.trans (eq.symm.trans change.1))

/-- Moving to a member or leaving it preserves the suspended part of
the call. Only the top frame can have a new point and origin. -/
theorem Ongoing.At.shift (at' : w.At m) (reach : R.Reached m) (sh : R.Shift m s m')
    (deep : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length) :
    w.At m' ∧ ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, w.Spares e := by
  obtain ⟨new, grows, apart⟩ :=
    (OtherStrands.shift_quiet_of reach.2.2.1 sh (at'.unchanged reach sh)).events
  refine ⟨⟨at'.body, CallScope.shiftFixed reach.2.2.1 at'.live sh (fun y hy => .inl (deep y hy)),
    at'.depth, ?_⟩, new, grows, fun e he => .of_apart (apart e he).1⟩
  obtain ⟨y, above, g, found, frames, act, saved, held, hosts⟩ := at'.stack
  by_cases same : w.call.strand = s
  · subst s
    obtain rfl := Option.some.inj (found.symm.trans sh.found)
    rw [sh.frames] at frames
    cases above with
    | nil =>
      obtain ⟨eq, tail⟩ := List.cons.inj frames
      refine ⟨_, [], { sh.f with point := sh.pt, origin := sh.origin }, sh.now,
        ?_, (congrArg Frame.act eq).trans act, (fun _ hk => by cases hk), held, hosts⟩
      exact congrArg (List.cons _) tail
    | cons k above =>
      obtain ⟨eq, tail⟩ := List.cons.inj frames
      subst k
      refine ⟨_, { sh.f with point := sh.pt, origin := sh.origin } :: above, g, sh.now,
        ?_, act, ?_, held, hosts⟩
      · exact congrArg (List.cons _) tail
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | mem
        · exact saved sh.f List.mem_cons_self
        · exact saved k (List.mem_cons_of_mem _ mem)
  · exact ⟨y, above, g, (sh.others same).trans found, frames, act, saved, held, hosts⟩
>>>>>>> de7dcff8b2

/-- At each machine from one of the call to one of the call, the call is under
way, and each event between them spares what was there before the call. -/
theorem Ongoing.At.steps (at' : w.At m) (start : R.At m)
    (path : RunDirectPath R w.call.strand w.call.depth m n) (reach : R.Reached n)
    (goes : w.below = [] → n.ended = none) :
    w.At n ∧ ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, w.Spares e := by
  induction path with
  | refl => exact ⟨at', [], by simp, fun _ he => by cases he⟩
  | step m m' n src step deep direct rest ih =>
    have here : R.Reached m := reach.earlier start (CallScope.reaches_of_above (.step _ _ _ src step deep rest.above))
    have next : R.Reached m' := reach.earlier (start.tail step) (CallScope.reaches_of_above rest.above)
    have one : w.At m' ∧ ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, w.Spares e := by
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
      cases src with
      | strand s =>
        have byStep : stepBy R.code R.env m s = some m' := step
        obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
        obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
        have run := allAgree_of_agreeing returnAgrees R m here
        obtain ⟨now, new, grows, all⟩ :=
          at'.step ⟨here, run.agree, found, byStep, run.share, run, next.edge here.2.2.1 byStep⟩ direct deep
            fun empty => goes_before rest.above (goes empty)
        exact ⟨now, new, grows, fun e he => (all e he).spares⟩
      | host s =>
        obtain ⟨now, new, grows, all⟩ := at'.production here step
        exact ⟨now, new, grows, fun e he => (all e he).spares⟩
      | terminate =>
        obtain ⟨status, _, _, strands, _, _, store, trace⟩ := stepAt_terminate step
        refine ⟨⟨at'.body, ?_, at'.depth, at'.drops_after here step, ?_⟩, [_], trace (ExitHistory.recording here), fun e he => ?_⟩
        · have live := at'.live
          unfold CallScope.Fixed at live ⊢
          rw [strands, store]
          exact live
        · obtain ⟨y, above, g, there, rest⟩ := at'.stack
          refine ⟨y, above, g, ?_, rest⟩
          show strandAt m'.strands w.call.strand = some y
          rw [strands]
          exact there
        · rw [List.mem_singleton.mp he]
          constructor <;> intros <;> contradiction
=======
      have goesStep := step
      cases start.steps step with
      | shift sh => exact at'.shift here sh deep
      | honest step =>
        cases src with
        | strand s =>
          have byStep : stepBy R.code R.env m s = some m' := step
          obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
          obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
          have run := allAgree_of_agreeing returnAgrees R m here
          obtain ⟨now, new, grows, all⟩ :=
            at'.step ⟨here, run.agree, found, byStep, run.share, run, next.edge here.2.2.1 goesStep, goesStep⟩ direct deep
              fun empty => goes_before next.2.2.1 rest.above (goes empty)
          exact ⟨now, new, grows, fun e he => (all e he).spares⟩
        | host s =>
          obtain ⟨now, new, grows, all⟩ := at'.production here step
          exact ⟨now, new, grows, fun e he => (all e he).spares⟩
        | terminate =>
          obtain ⟨status, _, _, strands, _, _, store, trace⟩ := stepAt_terminate step
          refine ⟨⟨at'.body, ?_, at'.depth, ?_⟩, [_], trace (ExitHistory.recording here), fun e he => ?_⟩
          · have live := at'.live
            unfold CallScope.Fixed at live ⊢
            rw [strands, store]
            exact live
          · obtain ⟨y, above, g, there, rest⟩ := at'.stack
            refine ⟨y, above, g, ?_, rest⟩
            show strandAt m'.strands w.call.strand = some y
            rw [strands]
            exact there
          · rw [List.mem_singleton.mp he]
            constructor <;> intros <;> contradiction
>>>>>>> de7dcff8b2
    obtain ⟨now, first, grows, all⟩ := one
    obtain ⟨last, second, more, also⟩ := ih now (start.tail step) reach goes
    refine ⟨last, first ++ second, by rw [more, grows, Array.append_assoc]; simp, fun e he => ?_⟩
    exact (List.mem_append.mp he).elim (all e) (also e)

/-- Each event spares the old roots and the entry copies of the activation
current at that step. Its number lies between those at the endpoints. -/
theorem Ongoing.At.steps_across (at' : w.At m) (start : Reaches R.code R.env (Machine.start R.code) m)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m n) (reach : R.Reached n)
    (goes : w.below = [] → n.ended = none)
    : ∃ k le, (w.atNumber k le).At n ∧ ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧
      ∀ e ∈ new, ∃ j hj, j ≤ k ∧ (w.atNumber j hj).Spares e := by
  suffices ∀ a ha, (w.atNumber a ha).At m → ∃ k le, (w.atNumber k le).At n ∧ a ≤ k ∧
      ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧
        ∀ e ∈ new, ∃ j hj, j ≤ k ∧ (w.atNumber j hj).Spares e by
    obtain ⟨k, le, last, _, rest⟩ := this _ (Nat.le_refl _) at'
    exact ⟨k, le, last, rest⟩
  clear at'
  induction path with
  | refl => exact fun a ha at' => ⟨a, ha, at', Nat.le_refl _, [], by simp, fun _ he => by cases he⟩
  | step m m' n src step deep rest ih =>
    intro a ha at'
    have here : R.Reached m := reach.earlier start (CallScope.reaches_of_above (.step _ _ _ src step deep rest))
    have next : R.Reached m' := reach.earlier (start.tail step) (CallScope.reaches_of_above rest)
    obtain ⟨k, le, now⟩ := at'.forward here (next.edge here.2.2.1 step) step deep
    have one : ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, (w.atNumber a ha).Spares e := by
      cases src with
      | strand s =>
        have byStep : stepBy R.code R.env m s = some m' := step
        obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
        obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
        have run := allAgree_of_agreeing returnAgrees R m here
        obtain ⟨new, grows, all⟩ :=
          at'.events ⟨here, run.agree, found, byStep, run.share, run, next.edge here.2.2.1 byStep⟩ deep
            fun empty => goes_before rest (goes empty)
        exact ⟨new, grows, fun e he => (all e he).spares⟩
      | host s =>
        obtain ⟨_, new, grows, all⟩ := at'.production here step
        exact ⟨new, grows, fun e he => (all e he).spares⟩
      | terminate =>
        obtain ⟨_, _, _, _, _, _, _, trace⟩ := stepAt_terminate step
        refine ⟨[_], trace (ExitHistory.recording here), fun e he => ?_⟩
        rw [List.mem_singleton.mp he]
        constructor <;> intros <;> contradiction
    obtain ⟨first, grows, all⟩ := one
    obtain ⟨j, hj, last, upper, second, more, also⟩ :=
      ih (start.tail step) reach goes k (Nat.le_trans ha le) now
    have between := Nat.le_trans le upper
    refine ⟨j, hj, last, between, first ++ second, by rw [more, grows, Array.append_assoc]; simp,
      fun e he => ?_⟩
    exact (List.mem_append.mp he).elim (fun earlier => ⟨a, ha, between, all e earlier⟩) (also e)

/-- A replacement strictly increases the activation number. When the
original frame runs again, every intervening step spared its entry copies,
even if a nested call or another strand transferred. -/
theorem Ongoing.At.steps_same (at' : w.At m) (start : Reaches R.code R.env (Machine.start R.code) m)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m n) (reach : R.Reached n)
    (goes : w.below = [] → n.ended = none)
    (same : ∀ k le, (w.atNumber k le).At n → k = w.call.act.2) :
    w.At n ∧ ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, w.Spares e := by
  obtain ⟨k, le, last, new, grows, all⟩ := at'.steps_across start path reach goes
  have eq := same k le last
  subst k
  refine ⟨last, new, grows, fun e he => ?_⟩
  obtain ⟨j, hj, upper, saved⟩ := all e he
  have eq := Nat.le_antisymm hj upper
  subst j
  exact saved

/-- The call a step makes, as `Ongoing` states it: its selected places are the
ones it writes at (`CallScope.CallWritten`). -/
def calling (R : SeqRun C P Ty) (m₀ : Machine P) (s : StrandId) (st₀ : Strand P) (g₀ : Frame P)
    (callers : List (Frame P)) (store₀ : Store) (resume : P) (args : List (String × Held)) (writes : List (RPlace Ty))
    (callee : Nat) (b : Body Ty) (pos : 0 < (m₀.counts g₀.origin).acts) : Ongoing R where
  call := ⟨s, st₀.frames.length, (g₀.origin, (m₀.counts g₀.origin).acts), callee⟩
  positive := .inl pos
  body := b
  chosen := CallScope.CallWritten R.tc (R.val m₀ g₀) store₀ g₀.act args writes b
  held := st₀.holding
  below := { g₀ with point := resume } :: callers

/-- A call is under way at the machine its step leaves. -/
theorem calling_at {m₀ m₁ : Machine P} {st₀ : Strand P} {g₀ : Frame P} {fn' j' : Nat} {store₀ : Store}
    {evs₀ : List RowEvent} {entry resume : P} {args : List (String × Held)} {dests : List Place} {b' : Body Ty}
    {node' : Node Ty} {e : Ev Ty} {callee : Nat} {writes : List (RPlace Ty)}
    (run₀ : R.Running m₀ s st₀ g₀) (point₀ : R.nodeOf g₀.point = some (fn', j'))
    (row : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (hb' : R.prog[fn']? = some b') (hn' : b'.nodes[j']? = some node') (last : node'.evs.getLast? = some e)
    (called : e.callee = some (callee, writes)) (step : R.Goes m₀ (.strand s) m₁)
    (after : R.Reached m₁) (stack : st₀.frames = g₀ :: callers) :
    ∃ (b : Body Ty) (pos : 0 < (m₀.counts g₀.origin).acts), R.prog[callee]? = some b ∧
      (calling R m₀ s st₀ g₀ callers store₀ resume args writes callee b pos).At m₁ := by
  obtain ⟨st₁, f₁, b, pos, there, head, body, act, live⟩ :=
    CallScope.begun run₀ point₀ row hb' hn' last called step after
  rw [act] at live
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  have before : R.Reached m₀ := after.before (src := .strand s) run₀.1 step
=======
  have before : R.Reached m₀ := after.before (src := .strand s) run₀.1.1 step
>>>>>>> de7dcff8b2
  have run := allAgree_of_agreeing returnAgrees R m₀ before
  have h : R.StepFrom m₀ s st₀ m₁ := ⟨before, run.agree, run₀.2.2.1, SeqRun.At.ran run₀ step, run.share, run, after.edge run₀.1.1 step, step⟩
  obtain ⟨n, _, control, eq⟩ := rowStep_of_stepFrom h run₀.2.2.2.1 run₀.2.2.2.2.1 stack row
  have strands := call_strands control
  rw [Machine.afterRow_strands] at strands
  have now := SharesKept.own_strand h ((congrArg Machine.strands eq).trans strands)
    (show st₀.id = _ from ExitOthers.strand_id run₀.2.2.1)
  obtain rfl := Option.some.inj (there.symm.trans now)
  obtain rfl := Option.some.inj head
  have pos' : 0 < (m₀.counts g₀.origin).acts := by
    rw [act] at pos
    exact pos
  refine ⟨b, pos', body, ⟨body, ?_, by simp [calling, stack], Ongoing.drops_empty there run₀.2.2.2.1, _, [], _, there, rfl, act,
    fun _ hk => (by cases hk), fun _ => rfl, fun k d ws p v mode => ?_⟩⟩
  rotate_left
  · have before : st₀.mode = .host k d ws p v := mode
    rw [run₀.2.2.2.2.1] at before
    cases before
  exact live

/-! ## The references a call keeps -/

/-- What an event leaves of a reference in root `r` that selects `ts` and depends
on `base`: it is of none of the kinds that end one [REF-2, PRE-1, SHARE-2]. -/
structure PreservesRef (r : Root) (ts : List Place) (base : RefSupport) (e : Event) : Prop where
  binds : ∀ q us b, e.kind = .refBind q us b → q ≠ r
  ends : ∀ rs, e.kind = .scopeEnd rs → ∀ x ∈ rs, x ≠ r ∧ ∀ q ∈ ts ++ base.places, q.root ≠ x
  completes : ∀ o, e.kind = .atomicEnd o → ∀ q ∈ ts ++ base.places, q.root ≠ .state o
  written : ∀ a, e.kind = .access a → a.kind ≠ .read →
    (∀ q ∈ ts, machineRel.properPrefix a.place q = false) ∧ ∀ q ∈ base.places, a.place.covers q = false
  taken : ∀ a, e.kind = .access a → a.kind = .consume → a.updateTarget = false → ∀ q ∈ ts, a.place.covers q = false

theorem PreservesRef.nothing {e : Event} {r : Root} {ts : List Place} {base : RefSupport} (h : PreservesRef r ts base e) :
    ∀ ev : InvEv Place Root, invEvOf (fun _ => none) e = some ev →
      ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false ∧
        (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false := by
  intro ev hev
  unfold invEvOf at hev
  split at hev
  · rename_i a kind
    split at hev
    · rename_i writes
      cases hev
      obtain ⟨targets, support⟩ := h.written a kind (by rw [writes]; decide)
      exact ⟨StrandLocal.any_eq_false_of targets, StrandLocal.any_eq_false_of support, rfl⟩
    · rename_i takes
      obtain ⟨targets, support⟩ := h.written a kind (by rw [takes]; decide)
      split at hev
      · cases hev
        exact ⟨StrandLocal.any_eq_false_of targets, StrandLocal.any_eq_false_of support, rfl⟩
      · rename_i mark
        cases hev
        exact ⟨StrandLocal.any_eq_false_of (h.taken a kind takes (by simpa using mark)),
          StrandLocal.any_eq_false_of support, rfl⟩
    · cases hev
  · rename_i rs kind
    cases hev
    refine ⟨StrandLocal.any_eq_false_of fun q hq => ?_, StrandLocal.any_eq_false_of fun q hq => ?_, ?_⟩
    · show rs.any (fun x => q.root == x) = false
      exact StrandLocal.any_eq_false_of fun x hx =>
        beq_false_of_ne ((h.ends rs kind x hx).2 q (List.mem_append_left _ hq))
    · show rs.any (fun x => q.root == x) = false
      exact StrandLocal.any_eq_false_of fun x hx =>
        beq_false_of_ne ((h.ends rs kind x hx).2 q (List.mem_append_right _ hq))
    · show rs.contains r = false
      cases has : rs.contains r with
      | false => rfl
      | true => exact ((h.ends rs kind r (List.contains_iff_mem.mp has)).1 rfl).elim
  · simp at hev

/-- A valid reference stays in its root and valid over events that end no
reference like it. -/
theorem valid_over {r : Root} {ts : List Place} {base : RefSupport} :
    ∀ (new : List Event) {t : History} {i : Nat}, lastBind t r = some (i, ts, base) → refValid t r = true →
      (∀ e ∈ new, PreservesRef r ts base e) →
      lastBind (t ++ new.toArray) r = some (i, ts, base) ∧ refValid (t ++ new.toArray) r = true := by
  intro new
  induction new with
  | nil =>
    intro t i bound valid _
    simpa using ⟨bound, valid⟩
  | cons e es ih =>
    intro t i bound valid all
    have passes := all e List.mem_cons_self
    have same : lastBind (t.push e) r = lastBind t r := by
      rw [Creation.last_push]
      split
      · rename_i q us b kind
        have other : (q == r) = false := beq_false_of_ne (passes.binds q us b kind)
        simp [other]
      · rfl
    have still := Creation.valid_push bound valid e same passes.nothing (by
      unfold completesState
      split
      · rename_i o kind
        have none_ : ((ts ++ base.places).any fun q => q.root == .state o) = false :=
          StrandLocal.any_eq_false_of fun q hq => beq_false_of_ne (passes.completes o kind q hq)
        rw [none_, Bool.and_false]
      · rfl)
    rw [ConsumeKeeps.append_cons_toArray]
    exact ih (same.trans bound) still fun x hx => all x (List.mem_cons_of_mem _ hx)

omit [Code C P] [DecidableEq Ty] in
/-- An event that spares what was there before the call ends no reference to
old places that no selected place lies above. -/
theorem Ongoing.Spares.preservesRef {e : Event} (spares : w.Spares e) {r : Root} (kept : w.Kept r) {ts : List Place}
    {base : RefSupport} (roots : ∀ q ∈ ts, w.Old q.root) (places : ∀ q ∈ base.places, w.Old q.root)
    (targets : ∀ c, w.chosen c → ∀ q ∈ ts, machineRel.properPrefix c q = false)
    (support : ∀ c, w.chosen c → ∀ q ∈ base.places, c.covers q = false) : PreservesRef r ts base e where
  binds q us b kind same := spares.binds q us b kind (by rw [same]; exact kept)
  ends rs kind x hx := ⟨fun same => spares.ends rs kind x hx (by rw [same]; exact kept), fun q hq same =>
    spares.ends rs kind x hx (.inl (by
      rw [← same]
      exact (List.mem_append.mp hq).elim (roots q) (places q)))⟩
  completes o kind q hq same := spares.completes o kind (.inl (by
    rw [← same]
    exact (List.mem_append.mp hq).elim (roots q) (places q)))
  written a kind ne := by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · cases over : machineRel.properPrefix a.place q with
      | false => rfl
      | true =>
        have same : a.place.root = q.root := by
          simp only [machineRel, Bool.and_eq_true, beq_iff_eq] at over
          exact over.1.1
        obtain ⟨c, hc, above, _⟩ := spares.changes a kind ne (by rw [same]; exact roots q hq)
        have no := targets c hc q hq
        rw [properPrefix_of_cover above over] at no
        cases no
    · cases over : a.place.covers q with
      | false => rfl
      | true =>
        have same := (ov_covers_iff.mp over).1
        obtain ⟨c, hc, above, _⟩ := spares.changes a kind ne (by rw [← same]; exact places q hq)
        have no := support c hc q hq
        rw [ov_covers_trans above over] at no
        cases no
  taken a kind takes mark q hq := by
    cases over : a.place.covers q with
    | false => rfl
    | true =>
      obtain ⟨same, front⟩ := ov_covers_iff.mp over
      obtain ⟨c, hc, above, strict⟩ :=
        spares.changes a kind (by rw [takes]; decide) (by rw [← same]; exact roots q hq)
      have less := strict takes mark
      obtain ⟨root, path⟩ := ov_covers_iff.mp (ov_covers_trans above over)
      have no := targets c hc q hq
      have yes : machineRel.properPrefix c q = true := by
        simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
        exact ⟨⟨root.symm, Nat.lt_of_lt_of_le less front.length_le⟩, path⟩
      rw [yes] at no
      cases no

omit [Code C P] [DecidableEq Ty] in
/-- A valid reference in a kept root stays there and valid over events of the
call, where the places it selects, its range's base and its key sets lie in old
roots, no place the call's written paths select lies strictly above one it
selects, and none lies at or above its base or a key set. -/
theorem Ongoing.valid_through {r : Root} (kept : w.Kept r) {ts : List Place} {base : RefSupport}
    (roots : ∀ q ∈ ts, w.Old q.root) (places : ∀ q ∈ base.places, w.Old q.root)
    (targets : ∀ c, w.chosen c → ∀ q ∈ ts, machineRel.properPrefix c q = false)
    (support : ∀ c, w.chosen c → ∀ q ∈ base.places, c.covers q = false)
    (new : List Event) {t : History} {i : Nat} (bound : lastBind t r = some (i, ts, base)) (valid : refValid t r = true)
    (all : ∀ e ∈ new, w.Spares e) :
    lastBind (t ++ new.toArray) r = some (i, ts, base) ∧ refValid (t ++ new.toArray) r = true :=
  valid_over new bound valid fun e he => (all e he).preservesRef kept roots places targets support

/-- What survives for a clause whose original holder may have left scope.
Scope ends still invalidate the selected roots, range base and selecting keys.
Atomic completion is checked on the original strand. -/
def selectionSurvives (r : Root) (ts : List Place) (base : RefSupport) (e : Event) : Bool :=
  !completesState r ts base e &&
    match invEvOf (fun _ => none) e with
    | some ev => !(ts.any (invalidates machineRel ev)) && !(base.endedBy ev)
    | none => true

omit [Code C P] [DecidableEq Ty] in
theorem Ongoing.Spares.selection {e : Event} (spares : w.Spares e) (x : String)
    {ts : List Place} {base : RefSupport} (roots : ∀ q ∈ ts, w.Old q.root)
    (places : ∀ q ∈ base.places, w.Old q.root)
    (targets : ∀ c, w.chosen c → ∀ q ∈ ts, machineRel.properPrefix c q = false)
    (support : ∀ c, w.chosen c → ∀ q ∈ base.places, c.covers q = false) (r : Root) :
    selectionSurvives r ts base e = true := by
  have safe := spares.preservesRef (ts := ts) (base := base) (r := .binding w.call.act (entryName x))
    (.inr ⟨x, rfl⟩) roots places targets support
  have no : completesState r ts base e = false := by
    unfold completesState
    split
    · rename_i o kind
      have apart : ((ts ++ base.places).any fun q => q.root == .state o) = false :=
        StrandLocal.any_eq_false_of fun q hq => beq_false_of_ne (safe.completes o kind q hq)
      rw [apart, Bool.and_false]
    · rfl
  unfold selectionSurvives
  rw [no]
  cases inv : invEvOf (fun _ => none) e with
  | none => rfl
  | some ev =>
    obtain ⟨one, two, _⟩ := safe.nothing ev inv
    simp [one, two]

end CallWrites
end Kernel
