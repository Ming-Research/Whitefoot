module

public import Whitefoot.OwnProofs.EntryAnchors
public import Whitefoot.OwnProofs.CallReturn
public import Whitefoot.OwnProofs.FrozenSteps
public import Whitefoot.OwnProofs.HostPlaces
public import Whitefoot.OwnProofs.LentKept
public import Whitefoot.OwnProofs.Narrowing
public import Whitefoot.OwnProofs.OtherRoots
public import Whitefoot.OwnProofs.RowBoundary
public import Whitefoot.OwnProofs.SharesKept
public import Whitefoot.OwnProofs.StatementBindingsTyped
public import Whitefoot.OwnProofs.TailArguments
public import Whitefoot.OwnProofs.WaitingWrites
public import Whitefoot.OwnProofs.UpdateReturn

/-!
# The key sets an activation's arguments were passed with stay held (#766)

A call passes a reference only with its key sets live [PRE-1]. For an
external argument, `ExternalKeys` separates structural clearance from
backing at a use of the original formal. For ordinary calls the key sets are
live on entry to each later row of the activation (`entryKeySetsHeld`). It holds
of every frame of every machine of an agreed run (`keysHeld`), by induction on
the run, together with a second fact: no place a frame writes on its return
covers a key set of a frame below it (`StackKeys`).

An argument names a frozen value only through a handle it depends on
(`StackKeys.anchored`), and a step leaves each frozen value a stored handle
names (`FrozenSteps`), so what an argument depends on inside one stays too
(`StackKeys.stays`).

* The row of a frame keeps its own arguments' key sets
  (`RowBoundary.entry_keys`), and it keeps those of the frames that wait below
  it, which are apart from all it may write
  (`WaitingKept.Here.entry_key_kept`).
* A call passes only live key sets (`RowDone.argumentKeys`), and the place it
  saves for its result covers no live one: it is a binding of the calling
  activation, or it holds no release work and a live key set is release work
  (`dest_quiet`).
* A return writes only that place.
* A host call names places its own frame may write (`HostCall.source`), which
  are apart from the key sets its stack's arguments depend on (`source_keys`);
  they stay so while the strand waits for the host (`waiting_keys`).
* No other step writes a root in which an argument of another strand or of a
  waiting frame lies.

The statements read off the boundary induction (`RowBoundary.boundary_sound`)
are at the end.
-/

@[expose] public section


namespace Kernel
namespace EntryKeys

open ExitFacts BinderSet Strands ControlSame Hold StrandLocal OpenStates
open CallScope (EntriesFrom)
open OtherRoots (strand_of dest_readable both_read)
open HostPlaces (write_root)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-! ## The key sets of a stack -/

/-- An argument frame `g` was passed depends on key set `q`. -/
def Key (R : SeqRun C P Ty) (s : Store) (g : Frame P) (q : Place) : Prop :=
  ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ EntryKey s b g.act q

/-- Place `q` holds a live key set. -/
def Backed (s : Store) (q : Place) : Prop := selectorBacked (s.get? q) = true

/-- Frame `g` was passed argument `e`. -/
def Passed (R : SeqRun C P Ty) (s : Store) (g : Frame P) (e : Held) : Prop :=
  ∃ fn j b, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
    ∃ p ∈ b.params, s.root? (.binding g.act (entryName p.1)) = some e

/-- A key set or handle place `q` holds in store `s` is there in store `t`. -/
structure Stays (s t : Store) (q : Place) : Prop where
  backed : Backed s q → Backed t q
  handle : ∀ o, s.get? q = some (.owned (.handle o)) → t.get? q = some (.owned (.handle o))

/-- The key sets and handles the arguments of a stack's frames depend on are
held, the arguments name no frozen value but through such a handle, and no
place a frame writes on its return covers one of a frame below it. -/
structure StackKeys (R : SeqRun C P Ty) (s : Store) (gs : List (Frame P))
    (anchor : Frame P → Held → Prop := fun _ e => e.anchored R.lent s = true)
    (required : Frame P → Place → Prop := Key R s) : Prop where
  live : ∀ g ∈ gs, ∀ q, required g q → Backed s q
  clear : gs.Pairwise fun above g => ∀ q, Key R s g q → ∀ d ∈ above.dests, d.covers q = false
  anchored : ∀ g ∈ gs, ∀ e, Passed R s g e → anchor g e

/-- `StackKeys` of every strand. -/
def KeysHeld (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ y ∈ m.strands, StackKeys R m.store y.frames

omit [Code C P] [DecidableEq Ty] in
private theorem selectors_targets {e : Held} {q : Place} (h : q ∈ e.selectors) : ∃ ts, e.targets = some ts := by
  cases e with
  | owned => simp [Held.selectors] at h
  | ref | range => exact ⟨_, rfl⟩

omit [Code C P] [DecidableEq Ty] in
theorem Key.back {s t : Store} {g : Frame P} {q : Place} (came : EntriesFrom s t g.act) (h : Key R t g q) :
    Key R s g q := by
  obtain ⟨fn, j, b, point, body, p, hp, e, saved, he⟩ := h
  obtain ⟨ts, ht⟩ := selectors_targets he
  exact ⟨fn, j, b, point, body, p, hp, e, came p.1 e ts saved ht, he⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame moved within its function was passed the same arguments. -/
theorem Key.moved {s : Store} {f f' : Frame P} {fn j k : Nat} {q : Place} {b : Body Ty} (act : f'.act = f.act)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (point' : R.nodeOf f'.point = some (fn, k)) (h : Key R s f' q) : Key R s f q := by
  obtain ⟨fn', j', b', at', body', entry⟩ := h
  rw [point'] at at'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj at')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  rw [act] at entry
  exact ⟨fn, j, b, point, body, entry⟩

omit [Code C P] [DecidableEq Ty] in
theorem Key.passed {s : Store} {g : Frame P} {q : Place} (h : Key R s g q) :
    ∃ e, Passed R s g e ∧ q ∈ e.selectors :=
  have ⟨fn, j, b, point, body, p, hp, e, saved, he⟩ := h
  ⟨e, ⟨fn, j, b, point, body, p, hp, saved⟩, he⟩

omit [Code C P] [DecidableEq Ty] in
theorem Passed.key {s : Store} {g : Frame P} {e : Held} (h : Passed R s g e) {q : Place} (hq : q ∈ e.selectors) :
    Key R s g q :=
  have ⟨fn, j, b, point, body, p, hp, saved⟩ := h
  ⟨fn, j, b, point, body, p, hp, e, saved, hq⟩

/-- All original parameters with this argument retain their own use
condition, even when two entry copies are equal. -/
def External (b : Body Ty) (start : EntryStart) (s : Store) (e : Held) : Prop :=
  (e.targets.isSome = true → ∃ x ty, (x, ty, BindMode.ref) ∈ b.params ∧ (x, e) ∈ start.args) ∧
  ∀ x ty, (x, ty, BindMode.ref) ∈ b.params → (x, e) ∈ start.args →
    EntryAnchors.Uses b start s x e

/-- A use names both the original formal and its saved binding. An equal
argument under a different name cannot witness that formal's row use. -/
def UsedSelector (b : Body Ty) (start : EntryStart) (s : Store) (act : ActId)
    (x : String) (e : Held) (q : Place) : Prop :=
  (∃ ty, (x, ty, BindMode.ref) ∈ b.params) ∧ (x, e) ∈ start.args ∧
    s.root? (.binding act (entryName x)) = some e ∧ q ∈ e.selectors ∧ b.inRow x = true

/-- Structural clearance still concerns every key. Only a frozen key of
an unused saved occurrence may outlast its backing. -/
def ExternalKey (R : SeqRun C P Ty) (b : Body Ty) (start : EntryStart) (s : Store)
    (g : Frame P) (q : Place) : Prop :=
  Key R s g q ∧ (q.root.isFrozen = false ∨
    ∃ x e, Passed R s g e ∧ UsedSelector b start s g.act x e q)

abbrev ExternalKeys (R : SeqRun C P Ty) (b : Body Ty) (start : EntryStart) (s : Store)
    (gs : List (Frame P)) :=
  StackKeys R s gs (fun _ => External b start s) (ExternalKey R b start s)

/-- At the entry frame, backing still applies to every selector. An
external handle is required to persist only for a used parameter. -/
theorem StackKeys.external {s : Store} {g : Frame P} {b : Body Ty} {start : EntryStart}
    {tc : TypeCells Ty} {rt : Root → Option Ty}
    (values : ArgumentValues tc s rt b start.args (EntryAnchors.Supports b start s))
    (paired : ∀ e, Passed R s g e → e.targets.isSome = true →
      ∃ x ty, (x, ty, BindMode.ref) ∈ b.params ∧ (x, e) ∈ start.args) :
    ExternalKeys R b start s [g] where
  live f hf q key := by
    obtain rfl := List.mem_singleton.mp hf
    obtain ⟨e, passed, mem⟩ := key.1.passed
    obtain ⟨ts, targets⟩ := selectors_targets mem
    obtain ⟨x, ty, param, arg⟩ := paired e passed (by rw [targets]; rfl)
    exact (values.selectors x ty param e arg).1 q mem
  clear := by simp
  anchored f hf e passed := by
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨paired e passed, fun x ty param arg => (values.selectors x ty param e arg).uses⟩

/-- Instantiate the external stack at the machine start. The argument
pairing follows from the actual binding lookup, independently of the
row that will use it. -/
theorem external_start (c : C) (R : SeqRun C P Ty) {b : Body Ty} {rt : Root → Option Ty}
    {g : Frame P} (act : g.act = (Code.entryStart c).act)
    (args : EntryInputs R.tc (Machine.start c : Machine P).store rt b
      (Code.entryStart c).act (Code.entryStart c).args
      (fun _ h => ∀ a ∈ h.selectors, selectorBacked ((Machine.start c : Machine P).store.get? a) = true))
    (kept : FrozenKept b (Code.entryStart c)) :
    ExternalKeys R b (Code.entryStart c) (Machine.start c : Machine P).store [g] := by
  have values := (EntryInputs.external (c := c) args kept).1.values
  have distinct : b.boundNames.Nodup := by
    rw [← args.names]
    exact (Code.entryStart_formed (P := P) c).args
  have bound : EntryBindings b (StartState.before (P := P) c)
      (Code.entryStart c).act (Code.entryStart c).args :=
    ⟨StartState.before_fresh c, distinct, args.names, args.copies⟩
  apply StackKeys.external values
  rintro e ⟨_, _, _, _, _, p, _, saved⟩ ref
  rw [act, StartState.store_eq c] at saved
  exact bound.reference_arg values saved ref

omit [Code C P] [DecidableEq Ty] in
theorem Passed.back {s t : Store} {g : Frame P} {e : Held} {ts : List Place} (came : EntriesFrom s t g.act)
    (targets : e.targets = some ts) (h : Passed R t g e) : Passed R s g e :=
  have ⟨fn, j, b, point, body, p, hp, saved⟩ := h
  ⟨fn, j, b, point, body, p, hp, came p.1 e ts saved targets⟩

omit [Code C P] [DecidableEq Ty] in
theorem Passed.moved {s : Store} {f f' : Frame P} {fn j k : Nat} {e : Held} {b : Body Ty} (act : f'.act = f.act)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (point' : R.nodeOf f'.point = some (fn, k)) (h : Passed R s f' e) : Passed R s f e := by
  obtain ⟨fn', j', b', at', body', entry⟩ := h
  rw [point'] at at'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj at')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  rw [act] at entry
  exact ⟨fn, j, b, point, body, entry⟩

omit [Code C P] [DecidableEq Ty] in
theorem Stays.same {s t : Store} {q : Place} (same : RootKept.Same q.root s t) : Stays s t q := by
  have eq := StateProof.get?_of_same_root q same
  exact ⟨fun back => by unfold Backed; rw [eq]; exact back, fun _ held => eq.trans held⟩

omit [Code C P] [DecidableEq Ty] in
theorem Stays.trans {s t u : Store} {q : Place} (h : Stays s t q) (h' : Stays t u q) : Stays s u q :=
  ⟨fun back => h'.backed (h.backed back), fun o held => h'.handle o (h.handle o held)⟩

omit [Code C P] [DecidableEq Ty] in
theorem Stays.head {s t : Store} {q : Place} (h : RowKept.SameHead (s.get? q) (t.get? q)) : Stays s t q :=
  ⟨h.backed, fun _ held => h.handle held⟩

omit [Code C P] [DecidableEq Ty] in
/-- A key set or handle is in an owned value. -/
theorem Backed.owned {s : Store} {q : Place} (h : Backed s q) : ∃ v, s.root? q.root = some (.owned v) := by
  obtain ⟨r, path⟩ := q
  unfold Backed at h
  cases root : s.root? r with
  | none => cases path <;> simp [Store.get?, root, selectorBacked] at h
  | some w =>
    cases w with
    | owned v => exact ⟨v, rfl⟩
    | ref => cases path <;> simp [Store.get?, root, selectorBacked] at h
    | range => cases path <;> simp [Store.get?, root, selectorBacked] at h

omit [Code C P] [DecidableEq Ty] in
theorem Backed.same {s t : Store} {q : Place} (h : Backed s q) (same : RootKept.Same q.root s t) : Backed t q := by
  unfold Backed at h ⊢
  rw [StateProof.get?_of_same_root q same]
  exact h

omit [Code C P] [DecidableEq Ty] in
theorem Backed.present {s : Store} {q : Place} (h : Backed s q) : s.root? q.root ≠ none := by
  intro none
  unfold Backed at h
  obtain ⟨r, path⟩ := q
  have none : s.root? r = Option.none := none
  cases path <;> simp [Store.get?, none, selectorBacked] at h

omit [DecidableEq Ty] in
theorem StackKeys.none {s : Store} : StackKeys R s [] :=
  ⟨fun _ h => (by cases h), List.Pairwise.nil, fun _ h => (by cases h)⟩

variable {s t : Store} {f f' c : Frame P} {gs : List (Frame P)}

omit [DecidableEq Ty] in
theorem StackKeys.tail (h : StackKeys R s (f :: gs)) : StackKeys R s gs :=
  ⟨fun g hg => h.live g (List.mem_cons_of_mem _ hg), (List.pairwise_cons.mp h.clear).2,
    fun g hg => h.anchored g (List.mem_cons_of_mem _ hg)⟩

omit [DecidableEq Ty] in
/-- What a frame of the stack was passed is live. -/
theorem StackKeys.sound (h : StackKeys R s gs) {g : Frame P} (hg : g ∈ gs) {e : Held} (passed : Passed R s g e) :
    selectorRootsLive R.lent s e = true :=
  Anchors.live_iff.mpr ⟨fun q hq => h.live g hg q (passed.key hq), h.anchored g hg e passed⟩

omit [DecidableEq Ty] in
theorem StackKeys.below (h : StackKeys R s (f :: gs)) :
    ∀ g ∈ gs, ∀ q, Key R s g q → ∀ d ∈ f.dests, d.covers q = false := (List.pairwise_cons.mp h.clear).1

omit [DecidableEq Ty] in
theorem StackKeys.push (h : StackKeys R s gs) (live : ∀ e, Passed R s c e → selectorRootsLive R.lent s e = true)
    (clear : ∀ g ∈ gs, ∀ q, Key R s g q → ∀ d ∈ c.dests, d.covers q = false) : StackKeys R s (c :: gs) where
  live g hg := by
    rcases List.mem_cons.mp hg with rfl | hg
    · intro q key
      obtain ⟨e, passed, hq⟩ := key.passed
      exact Anchors.backed_of (live e passed) hq
    · exact h.live g hg
  clear := List.pairwise_cons.mpr ⟨clear, h.clear⟩
  anchored g hg := by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact fun e passed => (Anchors.live_iff.mp (live e passed)).2
    · exact h.anchored g hg

omit [DecidableEq Ty] in
/-- Another frame for the head, of the same saved places and arguments. -/
theorem StackKeys.head (h : StackKeys R s (f :: gs)) (dests : f'.dests = f.dests)
    (back : ∀ e, Passed R s f' e → Passed R s f e) : StackKeys R s (f' :: gs) :=
  h.tail.push (fun e passed => h.sound List.mem_cons_self (back e passed)) (by rw [dests]; exact h.below)

omit [DecidableEq Ty] in
/-- What an argument depends on in a frozen value stays with the frozen values
handles name, since a handle the argument depends on leads there. -/
theorem StackKeys.stays (h : StackKeys R s gs) (caller : Anchors.LentIn R.lent s)
    (vals : Anchors.ValuesKept s t) {g : Frame P} (hg : g ∈ gs) {q : Place} (key : Key R s g q) (rest : q.root.isFrozen = false → Stays s t q) : Stays s t q := by
  cases inside : q.root.isFrozen with
  | false => exact rest inside
  | true =>
    obtain ⟨e, passed, hq⟩ := key.passed
    obtain ⟨v, value⟩ := (h.live g hg q key).owned
    cases root : q.root with
    | frozen o =>
      obtain ⟨p, held⟩ := Anchors.object_held caller (h.sound hg passed) (List.mem_append_right _ hq) root
      rw [root] at value
      refine .same ?_
      rw [root]
      exact (vals o v value ⟨p, held⟩).trans value.symm
    | _ => rw [root] at inside; cases inside

omit [DecidableEq Ty] in
/-- A change of the store that installs no reference in an entry binding and
keeps the key sets and handles arguments depend on, and the frozen values
handles name, keeps the stack's. -/
theorem StackKeys.keep (h : StackKeys R s gs) (caller : Anchors.LentIn R.lent s)
    (came : ∀ g ∈ gs, EntriesFrom s t g.act) (vals : Anchors.ValuesKept s t)
    (kept : ∀ g ∈ gs, ∀ q, Key R s g q → q.root.isFrozen = false → Stays s t q) : StackKeys R t gs where
  live g hg q key :=
    have before := key.back (came g hg)
    (h.stays caller vals hg before (kept g hg q before)).backed (h.live g hg q before)
  clear := h.clear.imp_of_mem fun {_ _} _ hb apart q key => apart q (key.back (came _ hb))
  anchored g hg e passed := by
    cases targets : e.targets with
    | none =>
      cases e with
      | owned v => exact rfl
      | ref | range => cases targets
    | some ts =>
      have before := passed.back (came g hg) targets
      exact Anchors.anchored_moved (fun q hq nf => (kept g hg q (before.key hq) nf).handle) vals
        (h.anchored g hg e before)

/-! ## Where a key set lies -/

section Places

variable {st y z : Strand P} {g : Frame P} {callers : List (Frame P)} {q : Place}

/-- A key set an argument depends on lies outside the activation it was passed
to, in a root the activation can reach, and the frame names its object's
state. -/
theorem key_place (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (hy : y ∈ m.strands)
    (hg : g ∈ y.frames) (key : Key R m.store g q) :
    accessible R.order g.act q.root ∧ outsideAct g.act q = true ∧
      ∀ o, q.root = .state o → StateHeld.Names m.trace g o := by
  obtain ⟨fn, j, b, point, body, entry⟩ := key
  obtain ⟨fn', j', b', a, G, point', body', _, held⟩ := run.share live y.id y (strand_of reach hy) g hg
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  obtain ⟨_, _, apart⟩ := held
  have away := (apart q entry).1
  obtain ⟨p, _, e, saved, he⟩ := entry
  obtain ⟨ts, ht⟩ := selectors_targets he
  refine ⟨(StackOrder.targetsAt reach saved ht).2 q (List.mem_append.mpr (.inr he)), away,
    fun o root => ?_⟩
  obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt reach _ e ts saved ht
  exact .inl ⟨p.1, k, ts, e.support, last, .inr ⟨q, he, root⟩⟩

theorem key_readable (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (hy : y ∈ m.strands)
    (hg : g ∈ y.frames) (key : Key R m.store g q) (nf : q.root.isFrozen = false) :
    Readable R.order.home y.id y.holding q.root := by
  obtain ⟨near, _, names⟩ := key_place reach run live hy hg key
  have id := ExitHistory.frame_ids reach live hy g hg
  cases root : q.root with
  | binding a x =>
    rw [root] at near
    exact near.1.trans id
  | constant c => exact True.intro
  | state o =>
    exact StateHeld.named_held atomicStackHolds reach live (strand_of reach hy) g hg o (names o root)
  | frozen o =>
    rw [root] at nf
    cases nf
  | word o =>
    rw [root] at near
    exact near

/-- No argument of any frame depends on a key set in a binding of the
activation at the top of a stack. -/
theorem key_off_top (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (mem : st ∈ m.strands)
    (stack : st.frames = f :: callers) (hy : y ∈ m.strands) (hg : g ∈ y.frames) (key : Key R m.store g q)
    (x : String) : q.root ≠ .binding f.act x := by
  intro root
  obtain ⟨near, away, _⟩ := key_place reach run live hy hg key
  rw [root] at near
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  have same : y.id = st.id :=
    (ExitHistory.frame_ids reach live hy g hg).symm.trans
      (near.1.symm.trans (ExitHistory.frame_ids reach live mem f top))
  obtain rfl := strand_eq_of_id reach hy mem same
  rw [stack] at hg
  rcases List.mem_cons.mp hg with rfl | low
  · simp [outsideAct, root] at away
  · have order := StackOrder.activationOrder reach mem
    rw [stack] at order
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ((List.pairwise_cons.mp order).1 g low).2 near.le)

/-- No argument depends on a key set in an activation a call is about to
begin. -/
theorem key_not_called (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (mem : st ∈ m.strands)
    (stack : st.frames = f :: callers) (hy : y ∈ m.strands) (hg : g ∈ y.frames) (key : Key R m.store g q)
    (x : String) : q.root ≠ .binding (f.origin, (m.counts f.origin).acts) x := by
  intro root
  obtain ⟨near, _, _⟩ := key_place reach run live hy hg key
  rw [root] at near
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  have same : y.id = st.id :=
    (ExitHistory.frame_ids reach live hy g hg).symm.trans (near.1.symm.trans
      ((StackOrder.frameOrigin reach mem f top).trans (ExitHistory.frame_ids reach live mem f top)))
  obtain rfl := strand_eq_of_id reach hy mem same
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt near.le (StackOrder.below_next reach mem stack hg))

/-- Nor one in an activation a start is about to begin, which its own strand
runs. -/
theorem key_not_started (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (hy : y ∈ m.strands)
    (hg : g ∈ y.frames) (key : Key R m.store g q) {o : StrandId}
    (home : R.order.home (o ++ [(m.counts o).started]) = o ++ [(m.counts o).started]) (x : String) :
    q.root ≠ .binding (o ++ [(m.counts o).started], 0) x := by
  intro root
  obtain ⟨near, _, _⟩ := key_place reach run live hy hg key
  rw [root] at near
  exact id_ne_started reach hy o ((ExitHistory.frame_ids reach live hy g hg).symm.trans (near.1.symm.trans home))

end Places

/-! ## An ordinary row -/

section Row

variable (d : RowDone C P Ty) {callers : List (Frame P)} {g : Frame P} {q : Place}

/-- The key sets the running frame was passed are held on entry to its row,
where they are live: they lie outside the activation. -/
theorem entry_sets (d : RowInput C P Ty)
    (live : ∀ e, Passed d.R d.m.store d.f e → selectorRootsLive d.R.lent d.m.store e = true)
    (closed : Anchors.LentClosed d.R.lent d.m.store) :
    EntryKeySetsHeld d d.m.store := by
  refine ⟨fun p hp held root => ?_, closed⟩
  obtain ⟨_, _, _, apart⟩ := d.shared
  have key : ∀ q ∈ held.selectors, EntryKey d.m.store d.b d.f.act q := fun q hq => ⟨p, hp, held, root, hq⟩
  refine ⟨live held ⟨d.fn, d.j, d.b, d.point, d.body, p, hp, root⟩,
    fun q hq y t _ same => ?_⟩
  have out := (apart q (key q hq)).1
  simp [outsideAct, same] at out

omit [Code C P] in
/-- The saved name identifies the original argument even after the
parameter itself has been rebound. -/
theorem saved_original {b : Body Ty} {start : EntryStart} {tc : TypeCells Ty} {val : Valuation}
    {initial now : Store} {trace : History} {rt : Root → Option Ty} {a : ActId}
    (frame : EntryAnchors.InitialFrame tc val initial trace rt b start)
    (act : a = start.act) (came : EntriesFrom initial now a)
    {x : String} {ty : Ty} (param : (x, ty, BindMode.ref) ∈ b.params)
    {e : Held} (saved : now.root? (.binding a (entryName x)) = some e)
    {ts : List Place} (target : e.targets = some ts) : (x, e) ∈ start.args := by
  obtain ⟨v, arg, _, copy, _⟩ := frame.2 x ty param
  have old := came x e ts saved target
  rw [act, copy] at old
  exact Option.some.inj old ▸ arg

/-- Recover the actual original argument under the saved name. A different
parameter with an equal value cannot supply this use. -/
theorem external_sets (d : RowInput C P Ty) {start : EntryStart}
    {tc : TypeCells Ty} {val : Valuation} {initial : Store} {trace : History} {rt : Root → Option Ty}
    (frame : EntryAnchors.InitialFrame tc val initial trace rt d.b start)
    (act : d.f.act = start.act) (came : EntriesFrom initial d.m.store d.f.act)
    {stack : List (Frame P)} (keys : ExternalKeys d.R d.b start d.m.store stack) (mem : d.f ∈ stack) :
    PassedKeysHeld d d.m.store (SavedBacking d.b d.m.store) ∧
      ∀ x ty, (x, ty, BindMode.ref) ∈ d.b.params → ∀ e,
        d.m.store.root? (.binding d.f.act (entryName x)) = some e →
        EntryAnchors.Uses d.b start d.m.store x e := by
  constructor
  · intro p hp e saved
    have passed : Passed d.R d.m.store d.f e := ⟨d.fn, d.j, d.b, d.point, d.body, p, hp, saved⟩
    refine ⟨fun q member demand => keys.live _ mem q ⟨passed.key member, ?_⟩,
      fun q member y t _ same => ?_⟩
    · rcases demand with ordinary | ⟨⟨ty, param⟩, read⟩
      · exact .inl ordinary
      obtain ⟨ts, target⟩ := selectors_targets member
      exact .inr ⟨p.1, e, passed, ⟨ty, param⟩, saved_original frame act came param saved target, saved, member, read⟩
    · obtain ⟨_, _, _, apart⟩ := d.shared
      have out := (apart q ⟨p, hp, e, saved, member⟩).1
      simp [outsideAct, same] at out
  · intro x ty param e saved
    have passed : Passed d.R d.m.store d.f e :=
      ⟨d.fn, d.j, d.b, d.point, d.body, (x, ty, .ref), param, saved⟩
    cases target : e.targets with
    | some ts => exact (keys.anchored _ mem e passed).2 x ty param (saved_original frame act came param saved target)
    | none =>
      cases e with
      | owned =>
        intro _ z named
        change z ∈ ([] : List Place) at named
        cases named
      | ref | range => cases target

/-- The same exclusion and required backing at any event boundary, even
if a later event stops. The original use permission remains separate. -/
theorem external_boundary (d : RowInput C P Ty) {start : EntryStart}
    {tc : TypeCells Ty} {val : Valuation} {initial : Store} {trace : History} {rt : Root → Option Ty}
    (frame : EntryAnchors.InitialFrame tc val initial trace rt d.b start)
    (act : d.f.act = start.act) (came : EntriesFrom initial d.m.store d.f.act)
    {stack : List (Frame P)} (keys : ExternalKeys d.R d.b start d.m.store stack) (mem : d.f ∈ stack)
    {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent} (cut : d.boundary pre u prior) :
    PassedKeysHeld d u (SavedBacking d.b u) :=
  RowBoundary.saved_keys d (external_sets d frame act came keys mem).1 cut

/-- The same of a row whose machine is one of an agreed run. -/
private theorem row_sets (live : ∀ e, Passed d.R d.m.store d.f e → selectorRootsLive d.R.lent d.m.store e = true) :
    EntryKeySetsHeld d.toRowContext.toInput d.m.store :=
  entry_sets d.toRowContext.toInput live (lentKept d.reached d.history).lentIn.closed

theorem running_live (live : ∀ e, Passed d.R d.m.store d.f e → selectorRootsLive d.R.lent d.m.store e = true) :
    ∀ e, Passed d.R d.store d.f e → selectorRootsLive d.R.lent d.store e = true := by
  have after := RowBoundary.entry_keys d.toRowContext.toInput (row_sets d live) d.finalBoundary
  rintro e ⟨fn, j, b, point, body, p, hp, saved⟩
  rw [d.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [d.body] at body
  obtain rfl := Option.some.inj body
  exact (after.keys p hp e saved).1

/-- No cut of a row changes the binding of a saved parameter. -/
theorem boundary_entries (r : RowInput C P Ty) {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent}
    (cut : r.boundary pre u prior) : EntriesFrom r.m.store u r.f.act := by
  have same := r.toRowRun.boundary_invariant
    (Q := fun v => ∀ name, v.root? (.binding r.f.act (entryName name)) =
      r.m.store.root? (.binding r.f.act (entryName name)))
    (fun _ => rfl) (fun x before name => (RowPrefixReferencesProof.entry_binding r x name).trans (before name)) cut
  intro x w ts saved _
  exact (same x).symm.trans saved

theorem running_entries : EntriesFrom d.m.store d.store d.f.act :=
  boundary_entries d.toRowContext.toInput d.finalBoundary

/-- Recover both the call's live-selector check and the particular caller
handle at the point of use. A later failure of the row is immaterial. -/
theorem external_live (r : RowContext C P Ty)
    {tc : TypeCells Ty} {val : Valuation} {initial : Store} {trace : History} {rt : Root → Option Ty}
    (frame : EntryAnchors.InitialFrame tc val initial trace rt r.b (Code.entryStart r.R.code))
    (act : r.f.act = (Code.entryStart (P := P) r.R.code).act)
    (came : EntriesFrom initial r.m.store r.f.act)
    (entry : r.R.prog[0]? = some r.b) (kept : FrozenKept r.b (Code.entryStart (P := P) r.R.code))
    {stack : List (Frame P)} (keys : ExternalKeys r.R r.b (Code.entryStart r.R.code) r.m.store stack)
    (mem : r.f ∈ stack) {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent} (cut : r.boundary pre u prior)
    {x : String} {ty : Ty} {e : Held} {ts : List Place}
    (param : (x, ty, BindMode.ref) ∈ r.b.params) (read : r.b.inRow x = true)
    (saved : u.root? (.binding r.f.act (entryName x)) = some e) (target : e.targets = some ts) :
    KeySetsHeld r.toInput u e ∧ ∀ p ∈ e.named, ∀ i, p.root = .frozen i →
      ∃ q k, EntryAnchors.ProtectedBy r.b (Code.entryStart r.R.code) x u q k p := by
  have old := boundary_entries r.toInput cut x e ts saved target
  have arg := saved_original frame act came param old target
  obtain ⟨backed, uses⟩ := external_sets r.toInput frame act came keys mem
  obtain ⟨support, outside⟩ := RowBoundary.saved_keys r.toInput backed cut (x, ty, .ref) param e saved
  refine ⟨⟨?_, outside⟩, ?_⟩
  · change LiveSupport (lentObjects r.R.prog[0]? (Code.entryStart (P := P) r.R.code)) u x e
    rw [entry]
    exact EntryAnchors.live_of_used kept param arg read
      (fun q hq => support q hq (.inr ⟨⟨ty, param⟩, read⟩))
  · have same := r.toRowRun.boundary_invariant (Q := fun v => v.frozenRoots = r.m.store.frozenRoots) rfl
      (fun a before => (RowEdit.advance_frozen a.advance).trans before) cut
    exact (uses x ty param e old).moved (.of_roots same) (r.sparesLent cut r.b entry) read

/-- Forwarding below the saved selection may cross further frozen
handles without adding a selector. Keep the caller address as well as
the live-selector check the receiving activation uses. -/
theorem forward_external (r : RowContext C P Ty) {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent}
    (cut : r.boundary pre u prior) {x : String} {e next : Held}
    (current : KeySetsHeld r.toInput u e ∧ ∀ p ∈ e.named, ∀ i, p.root = .frozen i →
      ∃ q k, EntryAnchors.ProtectedBy r.b (Code.entryStart r.R.code) x u q k p)
    (selectors : next.selectors = e.selectors)
    (below : ∀ z ∈ next.named, z.root.isFrozen = true →
      ∃ p ∈ e.named, ∃ i, p.root = .frozen i ∧ (p.covers z = true ∨ EnteredFrom u p z)) :
    KeySetsHeld r.toInput u next ∧ ∀ z ∈ next.named, ∀ o, z.root = .frozen o →
      ∃ q k, EntryAnchors.ProtectedBy r.b (Code.entryStart r.R.code) x u q k z := by
  obtain ⟨⟨live, outside⟩, sources⟩ := current
  obtain ⟨backed, anchors⟩ := Anchors.live_iff.mp live
  refine ⟨⟨Anchors.live_iff.mpr ⟨by rw [selectors]; exact backed, Anchors.anchored_iff.mpr ?_⟩,
    by rw [selectors]; exact outside⟩, ?_⟩
  · intro z named frozen
    obtain ⟨p, mem, i, root, path⟩ := below z named frozen
    have stands := Anchors.anchored_iff.mp anchors p mem (by rw [root]; rfl)
    exact (stands.on (r.lentKept cut).lentIn.closed path).more (fun q hq => by rw [selectors]; exact hq)
  · intro z named o dest
    obtain ⟨p, mem, i, root, path⟩ := below z named (by rw [dest]; rfl)
    obtain ⟨q, k, source⟩ := sources p mem i root
    exact ⟨q, k, source.forward path⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame below the top of a stack has one directly above it. -/
private theorem above_of : ∀ {l : List (Frame P)} {f g : Frame P}, g ∈ l →
    ∃ above rest, (above :: g :: rest) <:+ (f :: l)
  | [], _, _, h => by cases h
  | z :: l, f, g, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨f, l, List.suffix_refl _⟩
    · obtain ⟨above, rest, suf⟩ := above_of (f := z) h
      exact ⟨above, rest, suf.trans (List.suffix_cons f _)⟩

/-- An ordinary row keeps the key sets of the frames that wait below it. -/
theorem waiting_kept (stack : d.st.frames = d.f :: callers) (hg : g ∈ callers) (key : Key d.R d.m.store g q) :
    Stays d.m.store d.store q := by
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  have hg' : g ∈ d.st.frames := by
    rw [stack]
    exact List.mem_cons_of_mem _ hg
  obtain ⟨_, waiting⟩ := running_agrees d.history d.running stack
  obtain ⟨above, rest, suf⟩ := above_of (f := d.f) hg
  obtain ⟨fn, r, b, a, here, ⟨G, shared⟩, _⟩ := Suspended.here_at d stack callers [] d.f ⟨[], stack.symm⟩
    (fun _ entry => .inl (WaitingWrites.entry_writes (view := id) entry))
    (fun _ entry => .inl (WaitingWrites.entry_writes (view := WaitingWrites.parts d.R) entry))
    (WaitingWrites.entry_not_constant d stack waiting) waiting suf
  obtain ⟨_, _, passed⟩ := shared
  obtain ⟨near, _, names⟩ := key_place d.reached d.history d.running.2.1 mem hg' key
  have foot : WaitingWrites.Foot d.R (g :: rest) q.root := .accessible near fun o root => by
    obtain ⟨x, hx, opened⟩ := WaitingWrites.named_open d.reached d.running here.suf (names o root)
    exact ⟨x, List.mem_cons_of_mem _ hx, opened⟩
  obtain ⟨fn', j', b', point, body, entry⟩ := key
  rw [here.waits.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [here.waits.body] at body
  obtain rfl := Option.some.inj body
  have kept := here.entry_key_kept entry passed foot
  exact ⟨(WaitingKept.chain d).sameHead kept (ov_covers_below q _) StoreEdits.below_lt
      (Q := fun x => selectorBacked x = true) fun same back => same.backed back,
    fun o => (WaitingKept.chain d).sameHead kept (ov_covers_below q _) StoreEdits.below_lt
      (Q := fun x => x = some (.owned (.handle o))) fun same held => same.handle held⟩

/-- A place the running frame may write covers no key set an argument of a frame
of the stack depends on. -/
theorem source_keys (stack : d.st.frames = d.f :: callers) {live : List String} {p : Place}
    (src : UpdateReturn.Source d.b d.f.act live (StateHeld.Opened d.R d.f) d.m.store p) (hg : g ∈ d.st.frames)
    (key : Key d.R d.m.store g q) : p.covers q = false := by
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  have order := WaitingWrites.order_of d.reached d.running.2.1 d.running.2.2.1
  rw [stack] at order
  obtain ⟨near, away, names⟩ := key_place d.reached d.history d.running.2.1 mem hg key
  have members := hg
  rw [stack] at members
  rcases List.mem_cons.mp members with rfl | low
  · refine Bool.eq_false_iff.mpr fun cover => ?_
    have root := (ov_covers_iff.mp cover).1
    rcases src with ⟨e, he, writes, z, hz, over⟩ | ⟨x, own, _⟩ | ⟨o, state, opened⟩
    · obtain ⟨fn', j', b', point, body, entry⟩ := key
      rw [d.point] at point
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
      rw [d.body] at body
      obtain rfl := Option.some.inj body
      obtain ⟨_, _, _, passed⟩ := d.shared
      have no := (passed q entry).2 e he writes z hz
      rw [ov_covers_trans over cover] at no
      cases no
    · simp [outsideAct, root, own] at away
    · obtain ⟨x, hx, other⟩ := WaitingWrites.named_open d.reached d.running
        (by rw [stack]; exact List.suffix_refl _) (names o (root.trans state))
      exact (List.pairwise_cons.mp order.opened).1 x hx opened other
  · obtain ⟨_, waiting⟩ := running_agrees d.history d.running stack
    obtain ⟨above, rest, suf⟩ := above_of (f := d.f) low
    have place := UpdateReturn.apart_below (q := p) stack waiting (fun waits w hw => (waits.allows w hw).1) callers d.f
      ⟨[], stack.symm⟩ (HostPlaces.source_apart d stack src) suf
    obtain ⟨fn, r, b, a, here, ⟨G, shared⟩, _⟩ := Suspended.here_at d stack callers [] d.f ⟨[], stack.symm⟩
      (fun _ entry => .inl (WaitingWrites.entry_writes (view := id) entry))
      (fun _ entry => .inl (WaitingWrites.entry_writes (view := WaitingWrites.parts d.R) entry))
      (WaitingWrites.entry_not_constant d stack waiting) waiting suf
    obtain ⟨_, _, passed⟩ := shared
    have foot : WaitingWrites.Foot d.R (g :: rest) q.root := .accessible near fun o root => by
      obtain ⟨x, hx, opened⟩ := WaitingWrites.named_open d.reached d.running here.suf (names o root)
      exact ⟨x, List.mem_cons_of_mem _ hx, opened⟩
    obtain ⟨fn', j', b', point, body, entry⟩ := key
    rw [here.waits.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    rw [here.waits.body] at body
    obtain rfl := Option.some.inj body
    exact here.entry_key_apart entry passed foot place

/-- A place a row's control saves for a call's result, or writes itself, is a
binding of the running activation or covers no live key set: it holds no
release work. -/
theorem dest_quiet {dest : Place} (hd : dest ∈ d.ctl.pendingDest) :
    (∃ y, dest = Place.binding d.f.act y) ∨ ∀ q, Backed d.store q → dest.covers q = false := by
  rcases RowOwners.dest_holds d hd with own | rest
  · exact .inl own
  refine .inr fun q back => Bool.eq_false_iff.mpr fun cover => ?_
  obtain ⟨w, value, work⟩ := UpdateReturn.selector_work back cover
  rcases rest with none | ⟨_, _, copied⟩
  · rw [none] at value
    cases value
  · cases w with
    | owned v =>
      have quiet : v.releaseWork = false := (copied.value v value).2
      have work : v.releaseWork = true := work
      rw [quiet] at work
      cases work
    | ref => cases work
    | range => cases work

/-- The references a call passes have live key sets. -/
theorem passed_live (live : ∀ e, Passed d.R d.m.store d.f e → selectorRootsLive d.R.lent d.m.store e = true)
    {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests resume) : ∀ n v, (n, v) ∈ args → selectorRootsLive d.R.lent d.store v = true :=
  d.argumentKeys ctl (fun before prior cut g hg valid => by
    obtain ⟨w, selected, held, _⟩ :=
      (RowBoundary.boundary_sound d.toRowContext (row_sets d live) (RowShape.endShaped d) _ _ before
        prior rfl cut).holds cut hg valid
    exact ⟨w, selected, held.1⟩) (d.toRowContext.lentKept d.finalBoundary).lentIn.closed

/-- So have the references a self-tail transfer passes. -/
theorem replaced_live (live : ∀ e, Passed d.R d.m.store d.f e → selectorRootsLive d.R.lent d.m.store e = true)
    {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (ctl : d.ctl = .tail entry args rel) : ∀ n v, (n, v) ∈ args → selectorRootsLive d.R.lent d.store v = true :=
  d.tailKeys ctl fun pre before prior _ cut g hg valid => by
    obtain ⟨w, selected, held, _⟩ :=
      (RowBoundary.boundary_sound d.toRowContext (row_sets d live) (RowShape.endShaped d) _ _ before
        prior rfl cut).holds cut hg valid
    exact ⟨w, selected, held.1⟩

end Row

/-! ## The row of a frame -/

section Rows

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty}

/-- What a row leaves for its control: the stack's key sets, held; the frame's
entry bindings as they were; places to write that cover no live key
set or are the activation's own; arguments with live key sets for a call or a
self-tail transfer and without references for a start. -/
structure RowKeys (R : SeqRun C P Ty) (m : Machine P) (f : Frame P) (callers : List (Frame P)) (store : Store)
    (ctl : Control P) : Prop where
  held : StackKeys R store (f :: callers)
  entries : EntriesFrom m.store store f.act
  dests : ∀ dest ∈ ctl.pendingDest, (∃ y, dest = Place.binding f.act y) ∨ ∀ q, Backed store q → dest.covers q = false
  passed : ∀ entry args dests resume, ctl = .call entry args dests resume →
    ∀ n v, (n, v) ∈ args → selectorRootsLive R.lent store v = true
  replaced : ∀ entry args rel, ctl = .tail entry args rel → ∀ n v, (n, v) ∈ args → selectorRootsLive R.lent store v = true
  started : ∀ entry args dest n walk, ctl = .start entry args dest n walk → ∀ z ∈ args, z.2.targets = none

theorem row_keys (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) : RowKeys R m f callers store ctl := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have mine := old st mem
  rw [stack] at mine
  obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
  have came : ∀ g ∈ callers, EntriesFrom m.store store g.act := fun g _ =>
    CallScope.EntriesFrom.row reach running res g.act
  have vals : Anchors.ValuesKept m.store store := .of_roots (SharesKept.row_frozen reach run running stack res)
  have whole : (∀ g ∈ callers, ∀ q, Key R m.store g q → Stays m.store store q) →
      (∀ e, Passed R store f e → selectorRootsLive R.lent store e = true) → StackKeys R store (f :: callers) := fun low top =>
    (mine.tail.keep (lentKept reach run).lentIn came vals
      fun g hg q key _ => low g hg q key).push top fun g hg q key d hd =>
      mine.below g hg q (key.back (came g hg)) d hd
  obtain ⟨⟨fn', j', b', a, point, body, state, agree⟩, _⟩ := running_agrees run running stack
  rw [rf.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [rf.body] at body
  obtain rfl := Option.some.inj body
  have pass := (Joins.final_pass reach.1.1 reach.1.2.1 rf.body).choose_spec
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store, events := evs, ctl, reached := reach, running, point := rf.point, body := rf.body
      atNode := rf.hn, state
      out := SeqRun.outAt_of (R := R) rf.body (pass.atNode (List.getElem?_eq_some_iff.mp rf.hn).1).after, result := res
      agrees := agree, shared := SeqRun.shares_of_running run.share running rf.point rf.body state
      history := run }
  have live : ∀ e, Passed d.R d.m.store d.f e → selectorRootsLive d.R.lent d.m.store e = true :=
    fun _ => mine.sound List.mem_cons_self
  refine ⟨whole (fun g hg q key => waiting_kept d stack hg key) (running_live d live),
    running_entries d, fun dest hd => dest_quiet d hd, fun entry args dests resume eq => ?_,
    fun entry args rel eq => ?_, fun entry args dest n walk eq => ?_⟩
  · exact passed_live d live eq
  · exact replaced_live d live eq
  · have passed := StackOrder.arguments d.toRowWhole
    have eq : d.ctl = .start entry args dest n walk := eq
    rw [eq] at passed
    exact passed

/-- A row keeps the key sets of the other strands' frames. -/
theorem row_others (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {y : Strand P} (hy : y ∈ m.strands) (ne : y.id ≠ st.id) :
    (∀ g ∈ y.frames, EntriesFrom m.store store g.act) ∧ StackKeys R store y.frames := by
  have came : ∀ g ∈ y.frames, EntriesFrom m.store store g.act := fun g _ =>
    CallScope.EntriesFrom.row reach running res g.act
  exact ⟨came, (old y hy).keep (lentKept reach run).lentIn came
    (.of_roots (SharesKept.row_frozen reach run running stack res)) fun g hg q key nf =>
    .same (row_other reach run running stack res hy ne (key_readable reach run running.2.1 hy hg key nf))⟩

end Rows

/-! ## The control of a row -/

section Controls

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {M1 m₂ : Machine P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
  {env : Env} {accs : List Access} {eff e : List Effect}

/-- No control installs a reference in an entry binding of a frame there
was. -/
theorem control_entries (reach : R.Reached m) (S : Hold.RowRan R m st f callers u ctl M1)
    (vals : HostCalls.supplied env M1 f.origin ctl)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e) {y : Strand P} (hy : y ∈ m.strands) {g : Frame P} (hg : g ∈ y.frames) :
    EntriesFrom u m₂.store g.act := by
  have equal : m₂.store = M1.store → EntriesFrom u m₂.store g.act := by
    intro eq x w ts saved _
    rw [eq, S.hM1] at saved
    exact saved
  have plain : StackOrder.Plain M1.store m₂.store → EntriesFrom u m₂.store g.act := by
    intro steps
    rw [← S.hM1]
    exact CallScope.EntriesFrom.plain steps _
  cases ctl with
  | goto n => exact equal (goto_store hss)
  | scopeExit es rs n => exact equal (scopeExit_store hss)
  | join n => exact equal (join_store hss)
  | joinOne dest n => exact equal (joinOne_store hss)
  | atomicBegin o hd n => exact equal (atomicBegin_store hss)
  | atomicEnd n => exact equal (atomicEnd_store hss)
  | call entry args dests resume =>
    rw [call_store hss, S.hM1]
    exact CallScope.EntriesFrom.bind (by rw [S.hM1c]; exact act_ne_called reach hy hg _) args
  | tail entry args rel =>
    rw [tail_store hss, S.hM1]
    exact CallScope.EntriesFrom.bind (by rw [S.hM1c]; exact act_ne_called reach hy hg _) args
  | start entry args dest n walk =>
    rw [start_store hss, S.hM1]
    exact CallScope.EntriesFrom.bind (by rw [S.hM1c]; exact act_ne_started reach hy hg _) args
  | ret r => exact plain (StackOrder.ret_store .refl hss)
  | share o dest n => exact plain (StatementBindings.share_plain hss)
  | close handle dest n => exact plain (close_ctl_plain hss)
  | create kind w v dest n => exact plain (StatementBindings.create_plain hss)
  | input dest n => exact plain (StackOrder.Plain.input .refl vals hss)
  | host name args waits dest writes n => exact plain (StackOrder.Plain.host .refl vals hss)
  | endExecution name args status dest => exact equal (StackOrder.end_store hss)
  | _ => exact (Bool.false_ne_true S.admitted).elim

/-- A control that returns nothing writes no root in which an argument's key
set lies. -/
theorem control_root (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none)
    (S : Hold.RowRan R m st f callers u ctl M1)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e)
    (homes : ∀ x ∈ m₂.strands, R.order.home x.id = x.id)
    (own : ctl.sends = false → ∀ q ∈ ctl.pendingDest, ∃ y, q = Place.binding f.act y)
    (noHost : ∀ name args waits d ws n, ctl ≠ .host name args waits d ws n)
    (noRet : ∀ r, ctl ≠ .ret r) {y : Strand P} (hy : y ∈ m.strands) {g : Frame P} (hg : g ∈ y.frames) {q : Place}
    (key : Key R m.store g q) (nf : q.root.isFrozen = false) : RootKept.Same q.root u m₂.store := by
  have off : ∀ p ∈ ctl.pendingDest, ctl.sends = false → p.root ≠ q.root := by
    intro p hp other root
    obtain ⟨x, rfl⟩ := own other p hp
    exact key_off_top reach run live S.hmem S.hfr hy hg key x root.symm
  rw [← S.hM1]
  cases ctl with
  | goto n => exact .of_eq (goto_store hss)
  | scopeExit es rs n => exact .of_eq (scopeExit_store hss)
  | join n => exact .of_eq (join_store hss)
  | joinOne dest n => exact .of_eq (joinOne_store hss)
  | atomicBegin o hd n => exact .of_eq (atomicBegin_store hss)
  | atomicEnd n => exact .of_eq (atomicEnd_store hss)
  | call entry args dests resume =>
    refine call_same hss fun x => ?_
    rw [S.hM1c]
    exact key_not_called reach run live S.hmem S.hfr hy hg key x
  | tail entry args rel =>
    refine ControlSame.tail_same hss fun x => ?_
    rw [S.hM1c]
    exact key_not_called reach run live S.hmem S.hfr hy hg key x
  | start entry args dest n walk =>
    have home := started_home hss homes
    rw [S.hM1c] at home
    exact start_same hss fun x => by
      rw [S.hM1c]
      exact key_not_started reach run live hy hg key home x
  | ret r => exact (noRet r rfl).elim
  | share o dest n =>
    exact share_ctl_same hss S.hred (.other (off dest List.mem_cons_self rfl))
  | close handle dest n =>
    obtain ⟨x, place⟩ := S.closes _ _ _ rfl
    refine close_ctl_same hss S.hred (.other fun root => ?_)
    rw [place] at root
    exact key_off_top reach run live S.hmem S.hfr hy hg key x root.symm
  | create kind w v dest n =>
    refine create_ctl_same hss ?_ S.hred (.other (off dest List.mem_cons_self rfl))
    intro same
    have read := key_readable reach run live hy hg key nf
    rw [same, S.hM1c] at read
    cases kind with
    | frozen => exact read
    | word => exact read
    | shared => exact Hold.unheld reach (strand_of reach hy) f.origin read
  | input dest n => exact input_ctl_same hss S.hred (.other (off dest List.mem_cons_self rfl))
  | host name args waits d ws n => exact (noHost name args waits d ws n rfl).elim
  | endExecution name args status dest => exact .of_eq (StackOrder.end_store hss)
  | _ => exact (Bool.false_ne_true S.admitted).elim

omit [Code C P] [DecidableEq Ty] in
/-- Writes to places that cover no key set, but at a constant, keep it. -/
private theorem pairs_stay {sid : StrandId} {holding : List ObjId} {q : Place} :
    ∀ (pairs : List (Place × Held)) (n n' : Machine P), writePairs n sid holding pairs = .ok n' →
      (∀ pv ∈ pairs, (∀ c, pv.1.root ≠ .constant c) → pv.1.covers q = false) → Stays n.store n'.store q
  | [], n, n', h, _ => by
    simp only [writePairs] at h
    cases h
    exact ⟨id, fun _ held => held⟩
  | (p, v) :: rest, n, n', h, off => by
    cases h1 : lifecycleWrite n sid holding p v with
    | error err => simp [writePairs, h1] at h
    | ok n1 =>
      simp only [writePairs, h1] at h
      have miss : p.covers q = false := off (p, v) List.mem_cons_self (write_root h1)
      have edit : RowKept.Edit n.store n1.store p := .inr ⟨_, StoreSame.lifecycleWrite_put h1⟩
      exact (Stays.head (edit.head (by rw [miss]; exact Bool.false_ne_true))).trans
        (pairs_stay rest n1 n' h fun pv hpv => off pv (List.mem_cons_of_mem _ hpv))

omit [Code C P] [DecidableEq Ty] in
/-- The last return of a stack writes no root in which an argument's key set
lies. -/
theorem last_stays {r : List Owned} {q : Place} (S : Hold.RowRan R m st f [] u (.ret r) M1)
    (hss : applyControl env M1 { st with frames := [f], steps := st.steps + 1 } f [] (.ret r) accs eff = .next m₂ e)
    (away : ∀ x, q.root ≠ .binding f.act x) : Stays u m₂.store q := by
  have last : applyControl env M1 { st with frames := [f], steps := st.steps + 1 } { f with dests := [] } [] (.ret r)
      accs eff = .next m₂ e := by
    first
      | exact hss
      | simpa only [applyControl, List.isEmpty_nil, ↓reduceIte] using hss
  rw [← S.hM1]
  exact .same (ret_same last S.hred away fun _ h => (by cases h))

/-- A return keeps each key set none of its saved places covers. -/
theorem ret_stays {r : List Owned} {q : Place} (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none)
    (S : Hold.RowRan R m st f callers u (.ret r) M1)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers (.ret r)
      accs eff = .next m₂ e) {y : Strand P} (hy : y ∈ m.strands) {g : Frame P} (hg : g ∈ y.frames)
    (key : Key R m.store g q) (clear : ∀ d ∈ f.dests, (∀ c, d.root ≠ .constant c) → d.covers q = false) :
    Stays u m₂.store q := by
  have away := key_off_top reach run live S.hmem S.hfr hy hg key
  cases callers with
  | nil => exact last_stays S hss away
  | cons g' rest =>
    rw [← S.hM1]
    obtain ⟨n, wrote, rfl, _⟩ := applyControl_ret_cons hss
    rw [setStrand_store]
    refine Stays.trans (.same ?_) (pairs_stay _ _ n wrote fun pv hpv => ?_)
    · rw [Machine.dropActivation_store, Machine.emit_store]
      exact RootKept.dropActivation_same _ _ away
    · split at hpv
      · obtain ⟨left, _⟩ := List.of_mem_zip hpv
        obtain ⟨d, hd, eq⟩ := List.mem_map.mp left
        have here : ({ st with frames := f :: g' :: rest, steps := st.steps + 1 } : Strand P).reached d = d :=
          Strand.reached_nil S.hred d
        rw [← eq, here]
        exact clear d hd
      · simp at hpv

omit [Code C P] [DecidableEq Ty] in
/-- What a new activation's binding holds is what it was passed. -/
theorem bound_value {A : ActId} {args : List (String × Held)} {n : String} {v : Held}
    (fresh : u.root? (.binding A n) = none) (h : (bindArgs u A args).root? (.binding A n) = some v) :
    (n, v) ∈ args := by
  rcases bindArgs_roots u A args _ (ov_root?_mem h) with old | ⟨x, w, mem, eq⟩
  · unfold Store.root? at fresh
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp fresh) _ old
    simp at no
  · cases eq
    exact mem

omit [DecidableEq Ty] in
/-- Replacing a strand, and perhaps adding one, where the others keep their
key sets. -/
theorem set_keys {st' : Strand P} {extra : List (Strand P)} (hs : m₂.strands = setL (m.strands ++ extra) st')
    (id : st'.id = st.id) (others : ∀ y ∈ m.strands, y.id ≠ st.id → StackKeys R m₂.store y.frames)
    (added : ∀ y ∈ extra, StackKeys R m₂.store y.frames) (own : StackKeys R m₂.store st'.frames) :
    KeysHeld R m₂ := by
  intro y hy
  rw [hs] at hy
  rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', ne⟩
  · exact own
  · rcases List.mem_append.mp hy' with h | h
    · exact others y h (by rw [← id]; exact ne)
    · exact added y h

omit [DecidableEq Ty] in
theorem set_keys_one {st' : Strand P} (hs : m₂.strands = setL m.strands st') (id : st'.id = st.id)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → StackKeys R m₂.store y.frames)
    (own : StackKeys R m₂.store st'.frames) : KeysHeld R m₂ :=
  set_keys (extra := []) (by rw [List.append_nil]; exact hs) id others (fun _ h => by cases h) own

/-- No place a host call names covers a key set an argument of its strand's
stack depends on. -/
theorem call_off {name : String} {args : List Owned} {waits : Bool} {d : Place} {ws : List Place} {n : P}
    (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs (.host name args waits d ws n)) :
    ∀ p ∈ d :: ws, ∀ g ∈ st.frames, ∀ q, Key R m.store g q → p.covers q = false :=
  HostPlaces.with_call
    (Q := fun R m _ x _ => ∀ p ∈ d :: ws, ∀ g ∈ x.frames, ∀ q, Key R m.store g q → p.covers q = false)
    (fun row stack h _ hp _ hg _ key => source_keys row stack (h.source hp) hg key) reach run running stack res

/-- None does while the strand waits for the host. -/
theorem waiting_off {m : Machine P} (reach : R.Reached m) (run : R.AgreedRun m) {x : Strand P}
    (hx : x ∈ m.strands) {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : x.mode = .host k dest writes next produced) :
    ∀ p ∈ dest :: writes, ∀ g ∈ x.frames, ∀ q, Key R m.store g q → p.covers q = false := by
  refine OtherRoots.waiting
    (Q := fun m x => ∀ k dest writes next produced, x.mode = .host k dest writes next produced →
      ∀ p ∈ dest :: writes, ∀ g ∈ x.frames, ∀ q, Key R m.store g q → p.covers q = false) ?_ ?_ ?_ reach run x hx
    ⟨_, _, _, _, _, mode⟩ k dest writes next produced mode
  · intro m m₁ s st f callers store evs name args dest writes next here now after step made _ k' dest' writes' next' p' eq
    have same : (Mode.host (m.counts f.origin).hostCalls dest writes next none : Mode P) =
        .host k' dest' writes' next' p' := eq
    cases same
    have off := call_off here now made.running made.frames made.row
    intro p hp g hg q key
    rw [OtherRoots.made_store made step] at key
    obtain ⟨fn, j, b, node, rf⟩ := row_facts here made.running made.row
    have came : ∀ g ∈ f :: callers, EntriesFrom m.store store g.act := by
      intro g hg
      rcases List.mem_cons.mp hg with top | _
      · rw [top]
        exact HostPlaces.with_call (Q := fun _ m f _ t => EntriesFrom m.store t f.act)
          (fun row _ _ => running_entries row) here now made.running made.frames made.row
      · exact CallScope.EntriesFrom.row here made.running made.row g.act
    obtain ⟨_, _, at_, _⟩ := rf.edge
    rcases List.mem_cons.mp hg with rfl | low
    · exact off p hp f (by rw [made.frames]; exact List.mem_cons_self) q
        ((key.moved (f := f) (f' := { f with point := next }) rfl rf.point rf.body at_).back
          (came f List.mem_cons_self))
    · exact off p hp g (by rw [made.frames]; exact List.mem_cons_of_mem _ low) q
        (key.back (came g (List.mem_cons_of_mem _ low)))
  · intro m m' x here _ hx _ _ same old k' dest' writes' next' p' eq p hp g hg q key
    have own := ((reached_inv1 here.1 here.2.2.1).2 x hx g hg).1
    refine old _ _ _ _ _ eq p hp g hg q (key.back fun y w ts saved _ => ?_)
    exact (same (.binding g.act (entryName y)) own).symm.trans saved
  · intro m m' x k dest writes next here _ step hx mode old k' dest' writes' next' p' eq p hp g hg q key
    have same : (Mode.host k dest writes next (some (R.env.inputs.hostOutcome x.origin k)) : Mode P) =
        .host k' dest' writes' next' p' := eq
    cases same
    refine old _ _ _ _ _ mode p hp g hg q (key.back (CallScope.EntriesFrom.plain ?_ _))
    exact StackOrder.Plain.production .refl step fun y k d w n found eq =>
      (HostCalls.supplied_waiting here.1 here.2.2.1 (List.mem_of_find?_eq_some found) eq).1

omit [Code C P] [DecidableEq Ty] in
theorem written_stays {ps : List Place} {s t : Store} (wrote : HostPlaces.Written ps s t) {q : Place}
    (away : ∀ p ∈ ps, (∀ c, p.root ≠ .constant c) → p.covers q = false) : Stays s t q :=
  ⟨wrote.heads away (Q := fun x => selectorBacked x = true) fun same back => same.backed back,
    fun o => wrote.heads away (Q := fun x => x = some (.owned (.handle o))) fun same held => same.handle held⟩

omit [Code C P] [DecidableEq Ty] in
theorem ExternalKey.back {s t : Store} {g : Frame P} {b : Body Ty} {start : EntryStart} {q : Place}
    (came : EntriesFrom s t g.act) (key : ExternalKey R b start t g q) : ExternalKey R b start s g q := by
  refine ⟨key.1.back came, key.2.imp_right ?_⟩
  rintro ⟨x, e, passed, param, arg, saved, mem, used⟩
  obtain ⟨ts, targets⟩ := selectors_targets mem
  exact ⟨x, e, passed.back came targets, param, arg, came x e ts saved targets, mem, used⟩

omit [DecidableEq Ty] in
theorem StackKeys.external_used {s : Store} {b : Body Ty} {start : EntryStart}
    (h : ExternalKeys R b start s gs) {g : Frame P} (hg : g ∈ gs)
    {x : String} {e : Held} {q : Place} (passed : Passed R s g e)
    (use : UsedSelector b start s g.act x e q) : Backed s q :=
  h.live g hg q ⟨passed.key use.2.2.2.1, .inr ⟨x, e, passed, use⟩⟩

omit [DecidableEq Ty] in
/-- Preserve backing through a release as well as through writes. The
used occurrence itself supplies the handle protecting its frozen key. -/
theorem StackKeys.external_keep {s t : Store} {b : Body Ty} {start : EntryStart}
    (h : ExternalKeys R b start s gs) (came : ∀ g ∈ gs, EntriesFrom s t g.act)
    (vals : Anchors.ValuesKept s t)
    (ordinary : ∀ g ∈ gs, ∀ q, Key R s g q → q.root.isFrozen = false → Stays s t q)
    (spared : ∀ a i, EntryAnchors.Source start (startWrites b start) a i →
      s.get? a = some (.owned (.handle i)) → t.get? a = some (.owned (.handle i))) :
    ExternalKeys R b start t gs where
  live g hg q key := by
    have before := key.back (came g hg)
    have backed := h.live g hg q before
    cases inside : q.root.isFrozen with
    | false => exact (ordinary g hg q before.1 inside).backed backed
    | true =>
      obtain ⟨x, e, passed, ⟨ty, param⟩, arg, _, mem, used⟩ :=
        before.2.resolve_left (by simp [inside])
      obtain ⟨v, value⟩ := backed.owned
      cases root : q.root with
      | frozen o =>
        obtain ⟨_, _, src⟩ := (h.anchored g hg e passed).2 x ty param arg used q
          (List.mem_append_right _ mem) o root
        rw [root] at value
        have same : RootKept.Same q.root s t := by
          rw [root]
          exact (vals o v value (src.live.held root)).trans value.symm
        exact (Stays.same same).backed backed
      | _ => rw [root] at inside; cases inside
  clear := h.clear.imp_of_mem fun {_ _} _ hb apart q key => apart q (key.back (came _ hb))
  anchored g hg e passed := by
    cases targets : e.targets with
    | none =>
      cases e with
      | owned v => exact ⟨by simp [Held.targets], fun _ _ _ _ _ _ mem => by cases mem⟩
      | ref | range => cases targets
    | some ts =>
      have old := h.anchored g hg e (passed.back (came g hg) targets)
      exact ⟨old.1, fun x ty param arg => (old.2 x ty param arg).moved vals spared⟩

omit [Code C P] [DecidableEq Ty] in
/-- Preserve the particular caller head of a used inherited selection.
The root value can change, for example through a write to a sibling. -/
theorem written_selection_at {b : Body Ty} {start : EntryStart} {s t : Store}
    {tc : TypeCells Ty} {rt rt' : Root → Option Ty} {x : String} {ty : Ty} {z : Sel}
    {ps : List Place} (old : EntryAnchors.TypedSelection tc b start x s rt ty z)
    (read : b.inRow x = true) (wrote : HostPlaces.Written ps s t)
    (nf : ∀ p ∈ ps, p.root.isFrozen = false)
    (under : ∀ p ∈ ps, CallerWrites b start p)
    (decl : ∀ y v, (y, v) ∈ start.caller → rt' (.binding ([], 0) y) = rt (.binding ([], 0) y)) :
    EntryAnchors.TypedSelection tc b start x t rt' ty z := by
  have clear {a : Place} {i : ObjId} (src : EntryAnchors.Source start (startWrites b start) a i) :
      ∀ p ∈ ps, p.covers a = false := fun p hp => (under p hp).clear src
  refine old.used read (written_values wrote nf) ?_ ?_
  · intro a i src get
    exact (written_stays wrote (q := a) (fun p hp _ => clear src p hp)).handle i get
  intro a i protectedAt
  apply wrote.address
  · intro p hp _
    apply RowKept.protect
    intro hit
    rw [clear protectedAt.source p hp] at hit
    cases hit
  · obtain ⟨y, v, mem, root, _⟩ := protectedAt.source.caller
    rw [root]
    exact decl y v mem

omit [Code C P] [DecidableEq Ty] in
theorem written_selection {b : Body Ty} {start : EntryStart} {s t : Store}
    {tc : TypeCells Ty} {rt rt' : Root → Option Ty} {x : String} {ty : Ty} {z : Sel}
    {ps : List Place} (old : EntryAnchors.TypedSelection tc b start x s rt ty z)
    (read : b.inRow x = true) (wrote : HostPlaces.Written ps s t)
    (nf : ∀ p ∈ ps, p.root.isFrozen = false)
    (under : ∀ p ∈ ps, ∃ w ∈ startWrites b start, w.covers p = true)
    (decl : ∀ y v, (y, v) ∈ start.caller → rt' (.binding ([], 0) y) = rt (.binding ([], 0) y)) :
    EntryAnchors.TypedSelection tc b start x t rt' ty z := by
  exact written_selection_at old read wrote nf (fun p hp _ _ _ _ => under p hp) decl

/-- No activation on a reached stack shadows the reserved caller. -/
theorem caller_type {now : Prop} {K : Machine P → Prop} {m : Machine P} {st : Strand P}
    (reach : R.ReachedOver now K m) (mem : st ∈ m.strands)
    {y : String} {v : Owned} (caller : (y, v) ∈ (Code.entryStart (P := P) R.code).caller)
    (s : Store) : R.rootTy st.frames s (.binding ([], 0) y) = R.nodeOf.callerTy (.binding ([], 0) y) := by
  have missing : st.frames.find? (·.act == ([], 0)) = none := List.find?_eq_none.mpr fun g hg eq =>
    StackOrder.callerAct_apart reach mem hg ⟨beq_iff_eq.mp eq, fun empty => by rw [empty] at caller; cases caller⟩
  simp only [SeqRun.rootTy, stackRootTy, missing]

theorem written_between {b : Body Ty} {x : String} {ty : Ty} {z : Sel}
    {s t : Store} {ps : List Place} {m n : Machine P} {st next : Strand P}
    {now later : Prop} {K L : Machine P → Prop}
    (before : R.ReachedOver now K m) (mem : st ∈ m.strands)
    (after : R.ReachedOver later L n) (member : next ∈ n.strands)
    (old : EntryAnchors.TypedSelection R.tc b (Code.entryStart R.code) x s (R.rootTy st.frames s) ty z)
    (read : b.inRow x = true) (wrote : HostPlaces.Written ps s t)
    (nf : ∀ p ∈ ps, p.root.isFrozen = false)
    (under : ∀ p ∈ ps, ∃ w ∈ startWrites b (Code.entryStart (P := P) R.code), w.covers p = true) :
    EntryAnchors.TypedSelection R.tc b (Code.entryStart R.code) x t (R.rootTy next.frames t) ty z :=
  written_selection old read wrote nf under fun _ _ caller =>
    (caller_type after member caller t).trans (caller_type before mem caller s).symm

omit [Code C P] in
/-- The entry frame's own write scope follows from the saved arguments.
A rebound parameter cannot change which argument the effect names. -/
theorem initial_scope {start : EntryStart} {tc : TypeCells Ty} {val : Valuation}
    {initial now : Store} {trace : History} {rt : Root → Option Ty} {b : Body Ty}
    (formed : start.Formed) (frame : EntryAnchors.InitialFrame tc val initial trace rt b start)
    (params : ∀ e ∈ b.row, ∃ t, (e.path.param, t, BindMode.ref) ∈ b.params)
    (came : EntriesFrom initial now start.act) :
    CallScope.Within (CallerWrites b start) b start.act now := by
  intro e mem writes h saved q selected
  obtain ⟨ty, param⟩ := params e mem
  obtain ⟨v, arg, _, copy, _⟩ := frame.2 _ _ param
  obtain ⟨ts, targets⟩ := CallScope.has_targets selected
  have eq := Option.some.inj (copy.symm.trans (came _ _ ts saved targets))
  subst v
  refine ⟨q, fun _ _ _ _ => ⟨q, ?_, ov_covers_refl q⟩, ov_covers_refl q⟩
  exact entryWrite_of_arg formed mem writes arg (CallScope.held_places selected)

/-- An alias formed inside the row needs protection only from the cut
where it was formed. Keep the particular caller address and object that
supported that formation, even when another handle reaches the same value. -/
theorem inherited_segment (d : RowInput C P Ty) {b : Body Ty} {name : String} {ty : Ty} {z : Sel}
    (scope : CallScope.Within (CallerWrites b (Code.entryStart d.R.code)) d.b d.f.act d.m.store)
    {q : Place} {k : ObjId} {a : Ty} {row : Row P} {s : Store} {prior : List RowEvent}
    (path : RowPrefix d.st.reach d.start d.m.store row s prior)
    (origin : EntryAnchors.ProtectedBy b (Code.entryStart d.R.code) name s q k z.storage)
    (typed : EntriesTyped.PositionAt d.R.tc s (d.R.rootTy d.st.frames s) q k a ty z)
    {pre : List (Ev Ty)} {u : Store} {later : List RowEvent} (cut : d.boundary pre u later)
    (lo : (RowEvent.accesses prior).length ≤ (RowEvent.accesses later).length) :
    EntryAnchors.ProtectedBy b (Code.entryStart d.R.code) name u q k z.storage ∧
      EntriesTyped.PositionAt d.R.tc u (d.R.rootTy d.st.frames u) q k a ty z := by
  obtain ⟨_, _, _, finish, rest⟩ := cut
  obtain ⟨_, all⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  refine RowBoundary.segment d.toRowRun (Q := fun v _ =>
    EntryAnchors.ProtectedBy b (Code.entryStart d.R.code) name v q k z.storage ∧
      EntriesTyped.PositionAt d.R.tc v (d.R.rootTy d.st.frames v) q k a ty z)
    path ⟨origin, typed⟩ finish ?_ lo ?_
  · intro x _ _ before
    rcases RowKept.edit_of_advance x.advance with same | ⟨wr, edit, _⟩
    · rw [← same]
      exact before
    have kept := Anchors.ValuesKept.of_roots (RowEdit.advance_frozen x.advance)
    have clear := row_source_clear d scope x wr origin.source
    have decl : d.R.rootTy d.st.frames x.after q.root = d.R.rootTy d.st.frames x.before q.root := by
      obtain ⟨_, _, _, root, _⟩ := origin.source.caller
      rw [root]
      rfl
    obtain ⟨same, current⟩ := before.2.edited kept edit (by rw [clear]; exact Bool.false_ne_true) decl
    exact ⟨⟨origin.used, origin.source, before.1.live.moved kept same⟩, current⟩
  · rw [all]
    simp [RowEvent.accesses]

/-- Replay a used inherited selection at each cut, including before a
later failure. The frame and original formal need not be the same body. -/
theorem row_selection (d : RowInput C P Ty) {b : Body Ty} {name : String} {ty : Ty} {z : Sel}
    (scope : CallScope.Within (CallerWrites b (Code.entryStart d.R.code)) d.b d.f.act d.m.store)
    (read : b.inRow name = true)
    (old : EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name d.m.store
      (d.R.rootTy d.st.frames d.m.store) ty z)
    {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent} (cut : d.boundary pre u prior) :
    EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name u (d.R.rootTy d.st.frames u) ty z := by
  intro frozen
  obtain ⟨q, k, a, source, live, position⟩ := old frozen
  have used := source
  rw [ite_eq_left read] at used
  obtain ⟨protectedAt, current⟩ := inherited_segment d scope (prior := []) .entry
    (name := name) ⟨read, used, live⟩ position cut (Nat.zero_le _)
  exact ⟨q, k, a, source, protectedAt.live, current⟩

/-- A used external selection keeps its original source in a callee's
row, even when that callee has a different name for the selection. -/
theorem inherited_at_boundary (d : RowContext C P Ty) {b : Body Ty} {name : String} {ty : Ty} {z : Sel}
    (entry : d.R.prog[0]? = some b) (read : b.inRow name = true)
    (old : EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name d.m.store
      (d.R.rootTy d.st.frames d.m.store) ty z)
    {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent} (cut : d.boundary pre u prior) :
    EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name u (d.R.rootTy d.st.frames u) ty z :=
  row_selection d.toInput (stack_scope d entry) read old cut

/-- The rest of argument evaluation can take a whole root, but cannot
replace it. A head whose root remains has the very same route at the call. -/
private theorem position_after_actual {d : RowDone C P Ty} {i j n : Nat} {before now : Store}
    {rt : Root → Option Ty} {q : Place} {k : ObjId} {a t : Ty} {z : Sel}
    (quiet : d.node.beginsAtomic = false)
    (eval : CallReplay.Evaluation d rt i j n before now d.store)
    (position : EntriesTyped.PositionAt d.R.tc now (d.R.rootTy d.st.frames now) q k a t z)
    (present : d.store.root? q.root ≠ none) :
    EntriesTyped.PositionAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) q k a t z := by
  have kept : d.store.root? q.root = now.root? q.root ∨ d.store.root? q.root = none := by
    refine eval.last.forward (fun s => s.root? q.root = now.root? q.root ∨ s.root? q.root = none)
      (.inl rfl) ?_
    intro x lo hi prev
    rcases eval.following x lo hi with same | ⟨whole, put⟩
    · rw [← same]
      exact prev
    have set : x.after = x.before.setRoot x.access.place.root none := by
      have eq : x.access.place = ⟨x.access.place.root, []⟩ := by
        exact congrArg (fun path => Place.mk x.access.place.root path) whole
      rw [eq] at put
      exact (Option.some.inj put).symm
    rw [set]
    by_cases eq : q.root = x.access.place.root
    · exact .inr (by rw [eq, Store.root?_setRoot_self])
    · rw [Store.root?_setRoot_other _ _ eq]
      exact prev
  have frozen := eval.last.forward (fun s => s.frozenRoots = now.frozenRoots) rfl
    fun x _ _ prev => (RowEdit.advance_frozen x.advance).trans prev
  have types := eval.last.forward (fun s => d.R.rootTy d.st.frames s = d.R.rootTy d.st.frames now) rfl
    fun x _ _ prev => (RowShares.access_types d.toRowContext.toInput quiet x).trans prev
  exact position.kept_root (.of_roots frozen) (kept.resolve_right present) (congrFun types q.root)

/-- A successful argument at the call traces the same prefix to its first
crossing at the evaluation cut. Later moves only remove whole bindings. -/
private theorem actual_prefix {d : RowDone C P Ty} {i j n : Nat} {before now : Store}
    {rt : Root → Option Ty} {xs front : List (StepR Ty)} {x y : Sel}
    (eval : CallReplay.Evaluation d rt i j n before now d.store)
    (law : LawfulCells d.R.tc) (nd : .deref ∉ xs)
    (formed : stepsFrom d.R.tc (d.R.val d.m d.f) d.store x xs = some y)
    (cross : beforeContent xs = some front) :
    front.foldl (fun (o : Option Sel) a => o.bind fun w => selStep d.R.tc (d.R.val d.m d.f) now w a) (some x) =
    front.foldl (fun (o : Option Sel) a => o.bind fun w => selStep d.R.tc (d.R.val d.m d.f) d.store w a) (some x) := by
  obtain ⟨rest, rfl⟩ := RowOperands.beforeContent_split cross
  unfold stepsFrom at formed
  rw [List.foldl_append] at formed
  cases h : stepsFrom d.R.tc (d.R.val d.m d.f) d.store x front with
  | none =>
    unfold stepsFrom at h
    rw [h, ov_formation_none] at formed
    contradiction
  | some z =>
    have early := eval.last.later law eval.following (fun mem => nd (List.mem_append_left _ mem)) h
    exact (RowBinding.formation_raw front (some x) early).trans (RowBinding.formation_raw front (some x) h).symm

private theorem direct_crossing {d : RowDone C P Ty} {i j n : Nat} {before now : Store}
    {rt : Root → Option Ty} {xs : List (StepR Ty)} {r : SRoot} {x y : Sel}
    (eval : CallReplay.Evaluation d rt i j n before now d.store)
    (law : LawfulCells d.R.tc) (nd : .deref ∉ xs)
    (root : ∀ s, rootSel s d.f.act r = some x)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] ⟨r, xs⟩ = some y)
    (refs : List (String × Option Sel)) :
    crossedHandle d.R.tc d.b (d.R.val d.m d.f) now now d.f.act refs ⟨r, xs⟩ =
      crossedHandle d.R.tc d.b (d.R.val d.m d.f) d.store d.store d.f.act [] ⟨r, xs⟩ := by
  unfold resolveFormation at formed
  rw [RowBinding.direct_resolution (p := ⟨r, xs⟩) nd, root] at formed
  simp only [crossedHandle]
  cases h : beforeContent xs with
  | none => rfl
  | some front =>
    have plain : StepR.deref ∉ front := by
      obtain ⟨_, split⟩ := RowOperands.beforeContent_split h
      rw [split] at nd
      exact fun mem => nd (List.mem_append_left _ mem)
    have eq := actual_prefix (x := x) eval law nd formed h
    simp only [Option.bind_some, RowBinding.direct_resolution (p := ⟨r, front⟩) plain, root, eq]

/-- The ordinary portion of writtenHeads is exactly what the actual
records, even if its holder was bound earlier in this row. -/
private theorem actual_selectors {d : RowDone C P Ty} {i j n : Nat} {before now : Store}
    {rt : Root → Option Ty} {pre : List (Ev Ty)} {prior : List RowEvent}
    {p : RPlace Ty} {y : Sel} {sa : AState Ty}
    (eval : CallReplay.Evaluation d rt i j n before now d.store)
    (law : LawfulCells d.R.tc) (cut : d.boundary pre before prior)
    (origin : ArgumentOrigin d.b sa p)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some y) :
    let s := formationStore d.m.store now d.f.act p.root
    pathSelectors s d.f.act (d.captures pre).selectors p ++
      crossedHandle d.R.tc d.b (d.R.val d.m d.f) s now d.f.act (d.captures pre).refs p =
      formedSelectors d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p := by
  cases origin with
  | own x _ xs _ _ nd =>
    have eq := direct_crossing (r := .binding x) (x := .one (Place.binding d.f.act x))
      eval law nd (fun _ => rfl) formed (d.captures pre).refs
    have empty (s : Store) (keys : String → Option (List Place)) :
        pathSelectors s d.f.act keys (⟨.binding x, xs⟩ : RPlace Ty) = [] := by
      cases xs with
      | nil => rfl
      | cons a _ => cases a <;> first | rfl | exact absurd List.mem_cons_self nd
    simp only [formationStore, formedSelectors, empty, eq]
  | constant x _ xs _ nd =>
    have eq := direct_crossing (r := .constant x) (x := .one ⟨.constant x, []⟩)
      eval law nd (fun _ => rfl) formed (d.captures pre).refs
    simp only [formationStore, formedSelectors, pathSelectors, eq]
  | holder g _ xs hd _ _ nd _ =>
    have hr : d.context.body.isRef g.name = true := by
      show d.b.isRef g.name = true
      simp [Body.isRef, hd]
    simp only [resolveFormation, resolvePlaceWith, hr, ↓reduceIte, List.lookup] at formed
    cases he : (d.store.root? (.binding d.f.act g.name)).bind Held.sel? with
    | none => rw [he, ov_formation_none] at formed; contradiction
    | some x =>
      rw [he] at formed
      obtain ⟨start, mid⟩ := eval.holder he
      obtain ⟨v, get, sel⟩ := Option.bind_eq_some_iff.mp he
      have ref : v.sel? ≠ none := by rw [sel]; simp
      have middle := eval.last.reference (fun a lo hi => (eval.following a lo hi).imp_right And.right) get ref
      have old := eval.first.reference (fun a lo hi => (eval.preceding a lo hi).imp_right CallReplay.Clear.put)
        middle ref
      have keys : pathSelectors now d.f.act (d.captures pre).selectors
          (⟨.binding g.name, .deref :: xs⟩ : RPlace Ty) = v.selectors := by
        simp only [pathSelectors, CaptureState.selectors, middle]
        cases newest : (d.captures pre).rev.find? (·.name == g.name) with
        | none => rfl
        | some b =>
          exact (RowFormedStep.captured_selectors d.toRowContext.toInput _ pre rfl cut newest old
            (OuterEntry.sel_targets sel)).symm
      have hr' : d.b.isRef g.name = true := hr
      simp only [formationStore, formedSelectors, keys]
      have atEnd : pathSelectors d.store d.f.act (fun _ => none)
          (⟨.binding g.name, .deref :: xs⟩ : RPlace Ty) = v.selectors := by simp [pathSelectors, get]
      rw [atEnd]
      apply congrArg (List.append v.selectors)
      simp only [crossedHandle, beforeContent]
      cases h : beforeContent xs with
      | none => rfl
      | some front =>
        have eq := actual_prefix (x := x) eval law nd formed h
        rcases RowBinding.boundary_lookup (d := d.toRowContext.toInput) cut start with absent | captured
        · simp only [Option.map_some, Option.bind_some, resolvePlaceWith, hr', ↓reduceIte, absent, mid,
            List.lookup, he, eq]
        · simp only [Option.map_some, Option.bind_some, resolvePlaceWith, hr', ↓reduceIte, captured,
            List.lookup, he, eq]

/-- Both call controls install their arguments in a new activation.
The successor stack excludes the caller's reserved activation even when
the transfer has discarded the frame that supplied the arguments. -/
theorem inherited_bind {d : RowDone C P Ty} {out : Machine P} {next : Strand P}
    {g : Frame P} {rest : List (Frame P)} {args : List (String × Held)}
    (step : d.R.StepFrom d.m d.strand d.st out)
    (found : out.strand? d.strand = some next) (frames : next.frames = g :: rest)
    (stored : out.store = bindArgs d.store g.act args)
    {b : Body Ty} {name : String} {ty : Ty} {z : Sel}
    (entry : d.R.prog[0]? = some b) (read : b.inRow name = true)
    (old : EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name d.m.store
      (d.R.rootTy d.st.frames d.m.store) ty z) :
    EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name out.store
      (d.R.rootTy next.frames out.store) ty z := by
  have row := inherited_at_boundary d.toRowContext entry read old d.toRowContext.finalBoundary
  have mem := List.mem_of_find?_eq_some found
  have top : g ∈ next.frames := by rw [frames]; exact List.mem_cons_self
  refine row.moved (.of_all ?_) ?_
  · intro o
    rw [stored]
    exact RootKept.bindArgs_same d.store g.act args (r := .frozen o) (by intro y eq; cases eq)
  intro q k a src _ head
  obtain ⟨y, v, arg, root, _⟩ := src.caller
  have same : out.store.root? q.root = d.store.root? q.root := by
    rw [stored]
    refine RootKept.bindArgs_same d.store g.act args (r := q.root) ?_
    intro x eq
    exact StackOrder.callerAct_apart step.next_reached mem top
      ⟨(Root.binding.inj (eq.symm.trans root)).1, fun empty => by rw [empty] at arg; cases arg⟩
  have decl : d.R.rootTy next.frames out.store q.root = d.R.rootTy d.st.frames d.store q.root := by
    rw [root]
    exact (caller_type step.next_reached mem arg out.store).trans
      (caller_type d.reached (List.mem_of_find?_eq_some d.running.2.2.1) arg d.store).symm
  exact ⟨RowOperands.get_congr same, (RowEdit.handleHead_root same decl).trans head⟩

omit [Code C P] [DecidableEq Ty] in
/-- Project an inherited selection onto the actual formal and its saved
copy. The original formal controls protection even after a rename.
This projects physical types only. The origin and permission to use each
copy are separate obligations. -/
theorem inherited_copies {tc : TypeCells Ty} {start : EntryStart} {b callee : Body Ty}
    {original formal : String} {ty : Ty} {z : Sel} {rt : Root → Option Ty}
    {u t : Store} {act : ActId} {args : List (String × Held)} {h : Held}
    (typed : EntryAnchors.TypedSelection tc b start original t rt ty z)
    {checked : ActId} (installed : t = bindArgs u act args) (bind : EntryBindings callee u checked args)
    (param : (formal, ty, BindMode.ref) ∈ callee.params)
    (arg : (formal, h) ∈ args) (sel : h.sel? = some z) (range : ∀ r, rangeHeldOk (r, h) = true) :
    EntriesTyped.FrozenBinding tc t rt act formal ty ∧
      EntriesTyped.FrozenBinding tc t rt act (entryName formal) ty := by
  subst t
  obtain ⟨v, actual, copy, _⟩ := entry_pair bind.names bind.copies param
  have shape : z.wellFormed = true := by
    cases h with
    | owned => cases sel
    | ref => cases sel; rfl
    | range base es selectors => cases sel; exact range base.root
  have names : (args.map Prod.fst).Nodup := bind.names.symm ▸ bind.distinct
  have lookup := bindArgs_lookup u act args names arg
  obtain rfl := Option.some.inj ((bindArgs_lookup u act args names actual).symm.trans lookup)
  exact ⟨typed.binding lookup sel shape, typed.binding (bindArgs_lookup u act args names copy) sel shape⟩

theorem inherited_call {d : RowDone C P Ty} {out : Machine P} {target resume : P}
    {args : List (String × Held)} {dests : List Place} {rest : List (Frame P)}
    (step : d.R.StepFrom d.m d.strand d.st out) (stack : d.st.frames = d.f :: rest)
    (ctl : d.ctl = .call target args dests resume)
    {b : Body Ty} {name : String} {ty : Ty} {z : Sel}
    (entry : d.R.prog[0]? = some b) (read : b.inRow name = true)
    (old : EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name d.m.store
      (d.R.rootTy d.st.frames d.m.store) ty z) :
    ∃ next g, out.strand? d.strand = some next ∧
      next.frames = g :: { d.f with point := resume } :: rest ∧ g.point = target ∧
      out.store = bindArgs d.store g.act args ∧
      EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name out.store
        (d.R.rootTy next.frames out.store) ty z := by
  have ran := d.ran
  rw [ctl] at ran
  obtain ⟨_, stored, _, next, found, frames⟩ :=
    step.callControl d.running.2.2.2.1 d.running.2.2.2.2.1 stack ran
  exact ⟨next, _, found, frames, rfl, stored, inherited_bind (d := d) step found frames stored entry read old⟩

/-- Reuse the checked call's argument pairing and range layout for both
copies in the installed frame, including a range with no elements. -/
theorem inherited_call_bindings {d : RowDone C P Ty} {out : Machine P} {target resume : P}
    {args : List (String × Held)} {dests : List Place} {rest : List (Frame P)}
    (step : d.R.StepFrom d.m d.strand d.st out) (stack : d.st.frames = d.f :: rest)
    (ctl : d.ctl = .call target args dests resume)
    {b cb : Body Ty} {name formal : String} {ty : Ty} {z : Sel} {h : Held}
    (entry : d.R.prog[0]? = some b) (read : b.inRow name = true)
    (old : EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name d.m.store
      (d.R.rootTy d.st.frames d.m.store) ty z)
    {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (param : (formal, ty, BindMode.ref) ∈ cb.params)
    (arg : (formal, h) ∈ args) (sel : h.sel? = some z) :
    ∃ st g, out.strand? d.strand = some st ∧ st.frames = g :: { d.f with point := resume } :: rest ∧
      EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) name out.store
        (d.R.rootTy st.frames out.store) ty z ∧
      EntriesTyped.FrozenBinding d.R.tc out.store (d.R.rootTy st.frames out.store) g.act formal ty ∧
      EntriesTyped.FrozenBinding d.R.tc out.store (d.R.rootTy st.frames out.store) g.act (entryName formal) ty := by
  obtain ⟨st, g, found, frames, _, stored, typed⟩ := inherited_call (d := d) step stack ctl entry read old
  obtain ⟨⟨_, bind⟩, call⟩ := d.checkedCall ctl last callee body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  have ranges := (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d.toRowContext)).2
  refine ⟨st, g, found, frames, typed, inherited_copies typed stored bind param arg sel ?_⟩
  exact call.passed bind (Q := fun v => ∀ r : Root, rangeHeldOk (r, v) = true) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ actual _ _ selected r => call.argumentRange law ranges actual selected r) formal h arg

/-- At the original activation, recover the write scope from the
entry frame and project the saved binding at an arbitrary event cut. -/
theorem saved_at_boundary (d : RowInput C P Ty) {val : Valuation} {initial : Store}
    {trace : History} {rt : Root → Option Ty} {name : String} {ty : Ty} {z : Sel} {h : Held}
    (frame : EntryAnchors.InitialFrame d.R.tc val initial trace rt d.b (Code.entryStart d.R.code))
    (act : d.f.act = (Code.entryStart d.R.code).act)
    (came : EntriesFrom initial d.m.store d.f.act)
    (read : d.b.inRow name = true)
    (saved : d.m.store.root? (.binding d.f.act (entryName name)) = some h)
    (sel : h.sel? = some z) (shape : z.wellFormed = true)
    (typed : EntryAnchors.TypedSelection d.R.tc d.b (Code.entryStart d.R.code) name d.m.store
      (d.R.rootTy d.st.frames d.m.store) ty z)
    {pre : List (Ev Ty)} {u : Store} {prior : List RowEvent} (cut : d.boundary pre u prior) :
    EntriesTyped.FrozenBinding d.R.tc u (d.R.rootTy d.st.frames u) d.f.act (entryName name) ty := by
  have rows : rowsOnRefParams d.R.prog = true := by
    have form := d.runs.1.2.1
    simp only [programFormed, Bool.and_eq_true] at form
    exact form.2.1
  have scope : CallScope.Within (CallerWrites d.b (Code.entryStart d.R.code)) d.b d.f.act d.m.store := by
    rw [act] at came ⊢
    exact initial_scope (Code.entryStart_formed d.R.code) frame
      (fun _ mem => rowParameter rows (List.mem_of_getElem? d.body) mem) came
  have current := row_selection d scope read typed cut
  refine current.binding ?_ sel shape
  exact d.toRowRun.boundary_invariant
    (Q := fun s => s.root? (.binding d.f.act (entryName name)) = some h) saved
    (fun x before => (RowPrefixReferencesProof.entry_binding d x name).trans before) cut

omit [DecidableEq Ty] in
/-- A write below an entry write cannot replace the external handle of a
used parameter. An unused copy needs no such guarantee. -/
theorem StackKeys.external_written {b : Body Ty} {start : EntryStart} {s t : Store}
    {ps : List Place} (h : ExternalKeys R b start s gs)
    (came : ∀ g ∈ gs, EntriesFrom s t g.act)
    (wrote : HostPlaces.Written ps s t) (nf : ∀ p ∈ ps, p.root.isFrozen = false)
    (under : ∀ p ∈ ps, ∃ w ∈ startWrites b start, w.covers p = true)
    (off : ∀ p ∈ ps, ∀ g ∈ gs, ∀ q, Key R s g q → p.covers q = false) :
    ExternalKeys R b start t gs := by
  refine h.external_keep came (written_values wrote nf)
    (fun g hg q key _ => written_stays wrote fun p hp _ => off p hp g hg q key) ?_
  intro a i src get
  exact (written_stays wrote (q := a) (fun p hp _ => source_clear src under p hp)).handle i get

/-- Writes of values at places strand `st` reads, which cover no key set its
stack's arguments depend on, keep the key sets of every frame's arguments. -/
theorem written_keys (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m) (live : m.ended = none)
    (mem : st ∈ m.strands) {ps : List Place} {t : Store} (plain : StackOrder.Plain m.store t)
    (wrote : HostPlaces.Written ps m.store t)
    (off : ∀ p ∈ ps, ∀ g ∈ st.frames, ∀ q, Key R m.store g q → p.covers q = false)
    (read : ∀ p ∈ ps, Readable R.order.home st.id st.holding p.root) : ∀ y ∈ m.strands, StackKeys R t y.frames := by
  intro y hy
  refine (old y hy).keep (lentKept reach run).lentIn (fun g _ => CallScope.EntriesFrom.plain plain g.act)
    (written_values wrote fun p hp => OtherRoots.readable_unfrozen (read p hp)) fun g hg q key nf =>
    written_stays wrote fun p hp nc => ?_
  by_cases same : y.id = st.id
  · rw [strand_eq_of_id reach hy mem same] at hg
    exact off p hp g hg q key
  · refine Bool.eq_false_iff.mpr fun cover => ?_
    have root := (ov_covers_iff.mp cover).1
    obtain ⟨c, eq⟩ := both_read reach hy mem same (key_readable reach run live hy hg key nf)
      (by rw [root]; exact read p hp)
    exact nc c (root.symm.trans eq)

/-- A call to the host keeps the key sets of every frame's arguments. -/
theorem host_keys {name : String} {args : List Owned} {waits : Bool} {d : Place} {ws : List Place} {n : P}
    (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u evs (.host name args waits d ws n))
    (S : Hold.RowStep R m st f callers u (.host name args waits d ws n) M1 fn j b node)
    (vals : HostCalls.supplied env M1 f.origin (.host name args waits d ws n))
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.host name args waits d ws n) accs eff = .next m₂ e) : KeysHeld R m₂ := by
  have live := running.2.1
  have base := row_keys reach run old running stack res
  have after := (row_lentKept reach run running stack res).lentIn
  have wrote : HostPlaces.Written (d :: ws) u m₂.store := by
    rw [← S.hM1]
    exact HostPlaces.call_written hss S.hred
  have ids := ExitHistory.frame_ids reach live S.hmem f (by rw [stack]; exact List.mem_cons_self)
  have read : ∀ q ∈ d :: ws, Readable R.order.home st.id st.holding q.root := fun q hq =>
    OtherRoots.readable_of (FrozenSteps.call_unfrozen reach run running stack res q hq)
      (StackOrder.hostPlaces reach running res q hq)
      (StateHeld.host_held atomicStackHolds reach running stack res q hq) ids
  have off := call_off reach run running stack res
  have frozen := written_values wrote fun p hp => OtherRoots.readable_unfrozen (read p hp)
  have others : ∀ y ∈ m.strands, y.id ≠ st.id → StackKeys R m₂.store y.frames := by
    intro y hy ne
    obtain ⟨rows, held⟩ := row_others reach run old running stack res hy ne
    refine held.keep after (fun g hg => control_entries reach S.toRowRan vals hss hy hg) frozen fun g hg q key nf =>
      written_stays wrote fun p hp nc => Bool.eq_false_iff.mpr fun cover => ?_
    have root := (ov_covers_iff.mp cover).1
    obtain ⟨c, eq⟩ := both_read reach hy S.hmem ne (key_readable reach run live hy hg (key.back (rows g hg)) nf)
      (by rw [root]; exact read p hp)
    exact nc c (root.symm.trans eq)
  have all : ∀ g ∈ f :: callers, EntriesFrom m.store u g.act := by
    intro g hg
    rcases List.mem_cons.mp hg with top | _
    · rw [top]
      exact base.entries
    · exact CallScope.EntriesFrom.row reach running res g.act
  have stay : StackKeys R m₂.store (f :: callers) :=
    base.held.keep after
      (fun g hg => control_entries reach S.toRowRan vals hss S.hmem (by rw [stack]; exact hg)) frozen
      fun g hg q key _ => written_stays wrote
        fun p hp _ => off p hp g (by rw [stack]; exact hg) q (key.back (all g hg))
  obtain ⟨mode, h2, _⟩ := ctlHost_strands hss
  rw [S.hM1s] at h2
  obtain ⟨_, _, at_, _⟩ := S.rf.edge
  exact set_keys_one (st := st) h2 rfl others
    (stay.head (f' := { f with point := n }) rfl fun _ key =>
      key.moved (f := f) (f' := { f with point := n }) rfl S.rf.point S.rf.body at_)

/-- A row and its control keep the key sets of every frame's arguments. -/
theorem control_keys (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u evs ctl) (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    (vals : HostCalls.supplied env M1 f.origin ctl)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e) (homes : ∀ x ∈ m₂.strands, R.order.home x.id = x.id) : KeysHeld R m₂ := by
  by_cases calls : ∃ name args waits d ws n, ctl = .host name args waits d ws n
  · obtain ⟨name, args, waits, d, ws, n, rfl⟩ := calls
    exact host_keys reach run old running stack res S vals hss
  have noHost : ∀ name args waits d ws n, ctl ≠ .host name args waits d ws n :=
    fun name args waits d ws n eq => calls ⟨name, args, waits, d, ws, n, eq⟩
  have live := running.2.1
  have base := row_keys reach run old running stack res
  have after := (row_lentKept reach run running stack res).lentIn
  have frozen : Anchors.ValuesKept u m₂.store :=
    FrozenSteps.control_values reach run running stack res S.hM1c S.hred S.hM1 hss
  have own := dest_own (ctl := ctl) reach running res
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  have low : ∀ g ∈ callers, g ∈ st.frames := fun g hg => by
    rw [stack]
    exact List.mem_cons_of_mem _ hg
  have came : ∀ g ∈ callers, EntriesFrom m.store u g.act := fun g _ =>
    CallScope.EntriesFrom.row reach running res g.act
  -- the frames of the other strands
  have others : ∀ y ∈ m.strands, y.id ≠ st.id → StackKeys R m₂.store y.frames := by
    intro y hy ne
    obtain ⟨rows, held⟩ := row_others reach run old running stack res hy ne
    refine held.keep after (fun g hg => control_entries reach S.toRowRan vals hss hy hg) frozen fun g hg q key nf => ?_
    have before := key.back (rows g hg)
    by_cases ret : ∃ r, ctl = .ret r
    · obtain ⟨r, rfl⟩ := ret
      refine ret_stays reach run live S.toRowRan hss hy hg before fun d hd nc => Bool.eq_false_iff.mpr fun cover => ?_
      obtain ⟨c, root⟩ := both_read reach hy S.hmem ne (key_readable reach run live hy hg before nf)
        (by
          rw [(ov_covers_iff.mp cover).1]
          refine dest_readable reach live S.hmem top hd ?_
          rw [← (ov_covers_iff.mp cover).1]
          exact nf)
      exact nc c ((ov_covers_iff.mp cover).1.symm.trans root)
    · exact .same (control_root reach run live S.toRowRan hss homes own noHost (fun r eq => ret ⟨r, eq⟩) hy hg before nf)
  -- the frames of this strand, where the control returns nothing
  have stay : (∀ r, ctl ≠ .ret r) → StackKeys R m₂.store (f :: callers) := by
    intro noRet
    have all : ∀ g ∈ f :: callers, EntriesFrom m.store u g.act := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact base.entries
      · exact came g hg
    exact base.held.keep after
      (fun g hg => control_entries reach S.toRowRan vals hss S.hmem (by rw [stack]; exact hg)) frozen
      fun g hg q key nf => .same (control_root reach run live S.toRowRan hss homes own noHost noRet S.hmem (by rw [stack]; exact hg)
        (key.back (all g hg)) nf)
  have moved : (∀ r, ctl ≠ .ret r) → ∀ (f' : Frame P) (k : Nat), f'.act = f.act → f'.dests = f.dests →
      R.nodeOf f'.point = some (fn, k) → StackKeys R m₂.store (f' :: callers) :=
    fun noRet f' k act dests point => (stay noRet).head dests fun _ key => key.moved act S.rf.point S.rf.body point
  cases ctl with
  | goto n =>
    have h2 := goto_strands hss
    rw [S.hM1s] at h2
    obtain ⟨_, k, hk, _⟩ := S.rf.edge
    exact set_keys_one (st := st) h2 rfl others (moved (fun _ h => nomatch h) { f with point := n } k rfl rfl hk)
  | scopeExit es rs n =>
    have h2 := scopeExit_out hss
    rw [S.hM1s] at h2
    obtain ⟨_, k, hk, _⟩ := S.rf.edge
    exact set_keys_one (st := st) h2 rfl others (moved (fun _ h => nomatch h) { f with point := n } k rfl rfl hk)
  | create kind w v dest n =>
    have h2 := ctlCreate_strands hss
    rw [S.hM1s] at h2
    obtain ⟨_, k, hk, _⟩ := S.rf.edge
    exact set_keys_one (st := st) h2 rfl others (moved (fun _ h => nomatch h) { f with point := n } k rfl rfl hk)
  | share o dest n =>
    have h2 := ctlShare_strands hss
    rw [S.hM1s] at h2
    obtain ⟨_, k, hk, _⟩ := S.rf.edge
    exact set_keys_one (st := st) h2 rfl others (moved (fun _ h => nomatch h) { f with point := n } k rfl rfl hk)
  | close handle dest n =>
    obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
    rw [S.hM1s] at h2
    obtain ⟨_, k, hk, _⟩ := S.rf.edge
    exact set_keys_one (st := st) h2 rfl others (moved (fun _ h => nomatch h) { f with point := n } k rfl rfl hk)
  | join n =>
    have h2 := join_strands hss
    rw [S.hM1s] at h2
    exact set_keys_one (st := st) h2 rfl others
      (moved (fun _ h => nomatch h) { f with children := [] } j rfl rfl S.rf.point)
  | joinOne dest n =>
    obtain ⟨i, _, _, _, _, h2⟩ := joinOne_strands hss
    rw [S.hM1s] at h2
    exact set_keys_one (st := st) h2 rfl others
      (moved (fun _ h => nomatch h) { f with children := f.children.filter (· != i) } j rfl rfl S.rf.point)
  | atomicBegin o hd n =>
    obtain ⟨_, h2⟩ := ctlAtomicBegin_strands hss
    rw [S.hM1s] at h2
    exact set_keys_one (st := st) h2 rfl others (stay fun _ h => nomatch h)
  | atomicEnd n =>
    obtain ⟨_, _, h2⟩ := atomicEnd_out hss
    rw [S.hM1s] at h2
    obtain ⟨⟨k, hk, _⟩, _⟩ := S.rf.edge
    exact set_keys_one (st := st) h2 rfl others (moved (fun _ h => nomatch h) { f with point := n } k rfl rfl hk)
  | start entry args dest n walk =>
    obtain ⟨started, h2, sid, frames, _, _, _⟩ := start_out hss
    rw [S.hM1s] at h2
    obtain ⟨_, _, k, hk, _⟩ := S.rf.edge
    refine set_keys (st := st) (extra := [started]) h2 rfl others (fun y hy => ?_)
      (moved (fun _ h => nomatch h) { f with point := n, children := f.children ++ [started.id] } k rfl rfl hk)
    rw [List.mem_singleton.mp hy, frames]
    refine StackKeys.none.push ?_ fun _ h => (by cases h)
    rintro v ⟨_, _, _, _, _, p, _, saved⟩
    have fresh := StatementBindings.fresh_root (A := (f.origin ++ [(M1.counts f.origin).started], 0)) reach res
      (fun inside => by
        have bound := reach.2.2.1.placed.2.2.child _ _ inside
        rw [S.hM1c] at bound
        exact Nat.lt_irrefl _ bound) (entryName p.1)
    rw [start_store hss, S.hM1] at saved
    have here : (bindArgs u (f.origin ++ [(M1.counts f.origin).started], 0) args).root?
        (.binding (f.origin ++ [(M1.counts f.origin).started], 0) (entryName p.1)) = some v := by
      rw [sid] at saved
      exact saved
    have quiet : v.targets = none := base.started entry args dest n walk rfl _ (bound_value fresh here)
    cases v with
    | owned w => exact Anchors.live_owned w
    | ref | range => cases quiet
  | call entry args dests resume =>
    have h2 := call_strands hss
    rw [S.hM1s] at h2
    obtain ⟨_, _, k, hk, _⟩ := S.rf.edge
    have noRet : ∀ r, Control.call entry args dests resume ≠ .ret r := fun _ h => nomatch h
    have first : EntriesFrom m.store u f.act := base.entries
    have fresh := StatementBindings.fresh_root (A := (f.origin, (M1.counts f.origin).acts)) reach res
      fun inside => by
        have bound := reach.2.2.1.placed.2.2.number _ inside
        rw [S.hM1c] at bound
        exact Nat.lt_irrefl _ bound
    refine set_keys_one (st := st) h2 rfl others
      ((moved noRet { f with point := resume } k rfl rfl hk).push
        (c := { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests := dests, origin := f.origin })
        ?_ ?_)
    · rintro v ⟨_, _, _, _, _, p, _, saved⟩
      rw [call_store hss, S.hM1] at saved
      have live := base.passed entry args dests resume rfl _ v (bound_value (fresh (entryName p.1)) saved)
      refine Anchors.live_kept (fun q hq => ?_) frozen live
      have back : Backed u q := Anchors.backed_of live hq
      refine StateProof.get?_of_same_root q ?_
      rw [← S.hM1]
      exact call_same hss fun x root => back.present (by rw [root]; exact fresh x)
    · intro g hg q key dest hd
      obtain ⟨g', hg', key'⟩ : ∃ g' ∈ f :: callers, Key R m₂.store g' q := by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨f, List.mem_cons_self, key.moved (f' := { f with point := resume }) rfl S.rf.point S.rf.body hk⟩
        · exact ⟨g, List.mem_cons_of_mem _ hg, key⟩
      have mem' : g' ∈ st.frames := by
        rw [stack]
        exact hg'
      have there := key'.back (control_entries reach S.toRowRan vals hss S.hmem mem')
      rcases base.dests dest hd with ⟨x, rfl⟩ | quiet
      · refine Bool.eq_false_iff.mpr fun cover => ?_
        have before : Key R m.store g' q := there.back (by
          rcases List.mem_cons.mp hg' with rfl | hg'
          · exact first
          · exact came g' hg')
        exact key_off_top reach run live S.hmem stack S.hmem mem' before x (ov_covers_iff.mp cover).1
      · exact quiet q (base.held.live g' hg' q there)
  | tail entry args rel =>
    have h2 := tail_strands hss
    rw [S.hM1s] at h2
    have fresh := StatementBindings.fresh_root (A := (f.origin, (M1.counts f.origin).acts)) reach res
      fun inside => by
        have bound := reach.2.2.1.placed.2.2.number _ inside
        rw [S.hM1c] at bound
        exact Nat.lt_irrefl _ bound
    have here := stay fun _ h => nomatch h
    refine set_keys_one (st := st) h2 rfl others
      (here.tail.push (c := { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests := f.dests,
                              origin := f.origin }) ?_ here.below)
    rintro v ⟨_, _, _, _, _, p, _, saved⟩
    rw [tail_store hss, S.hM1] at saved
    have live := base.replaced entry args rel rfl _ v (bound_value (fresh (entryName p.1)) saved)
    refine Anchors.live_kept (fun q hq => ?_) frozen live
    have back : Backed u q := Anchors.backed_of live hq
    refine StateProof.get?_of_same_root q ?_
    rw [← S.hM1]
    exact ControlSame.tail_same hss fun x root => back.present (by rw [root]; exact fresh x)
  | ret r =>
    cases callers with
    | nil =>
      rcases ret_strands hss with h2 | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, eq, _⟩
      · rw [S.hM1s] at h2
        intro y hy
        rw [h2] at hy
        by_cases same : y.id = st.id
        · obtain rfl := strand_eq_of_id reach hy S.hmem same
          have first : EntriesFrom m.store u f.act := base.entries
          rw [stack]
          refine base.held.keep after
            (fun g hg => control_entries reach S.toRowRan vals hss S.hmem (by rw [stack]; exact hg)) frozen
            fun g hg q key _ => ?_
          obtain rfl := List.mem_singleton.mp hg
          exact last_stays S.toRowRan hss (key_off_top reach run live S.hmem S.hfr S.hmem top (key.back first))
        · exact others y hy same
      · rw [S.hM1s] at h2
        exact set_keys_one (st := st) h2 rfl others StackKeys.none
      · rw [S.hM1s] at h2
        exact set_keys_one (st := st) h2 rfl others StackKeys.none
      · cases eq
    | cons g rest =>
      obtain ⟨n, wrote, eq, _⟩ := applyControl_ret_cons hss
      have h2 := congrArg Machine.strands eq
      rw [setStrand_strands, writePairs_strands wrote, Machine.dropActivation_strands, Machine.emit_strands,
        S.hM1s] at h2
      exact set_keys_one (st := st) h2 rfl others
        (base.held.tail.keep after (fun g' hg' => control_entries reach S.toRowRan vals hss S.hmem (low g' hg')) frozen
          fun g' hg' q key _ => ret_stays reach run live S.toRowRan hss S.hmem (low g' hg') (key.back (came g' hg'))
            fun d hd _ => base.held.below g' hg' q key d hd)
  | input dest n =>
    have h2 := ctlInput_strands hss
    rw [S.hM1s] at h2
    obtain ⟨_, k, hk, _⟩ := S.rf.edge
    exact set_keys_one (st := st) h2 rfl others (moved (fun _ h => nomatch h) { f with point := n } k rfl rfl hk)
  | host name args waits d ws n => exact (noHost name args waits d ws n rfl).elim
  | endExecution name args status dest =>
    have h2 := ctlEnd_strands hss
    rw [S.hM1s] at h2
    intro y hy
    rw [h2] at hy
    by_cases same : y.id = st.id
    · obtain rfl := strand_eq_of_id reach hy S.hmem same
      rw [stack]
      exact stay fun _ h => nomatch h
    · exact others y hy same
  | _ => exact False.elim S.rf.edge

end Controls

/-! ## The other steps of a strand -/

section Waits

variable {s : StrandId} {st : Strand P} {m₂ : Machine P} {e : List Effect}

omit [DecidableEq Ty] in
/-- A step that installs no reference and writes no root in which an argument's
key set lies, and moves the stepping strand's head at most within its function,
keeps the key sets. -/
theorem still_keys {st' : Strand P} (caller : Anchors.LentIn R.lent m.store) (old : KeysHeld R m) (mem : st ∈ m.strands)
    (hs : m₂.strands = setL m.strands st') (id : st'.id = st.id) (plain : StackOrder.Plain m.store m₂.store)
    (frozen : HandlesKept m.store m₂.store)
    (same : ∀ y ∈ m.strands, ∀ g ∈ y.frames, ∀ q, Key R m.store g q → q.root.isFrozen = false →
      RootKept.Same q.root m.store m₂.store)
    (head : StackKeys R m₂.store st.frames → StackKeys R m₂.store st'.frames) : KeysHeld R m₂ := by
  have all : ∀ y ∈ m.strands, StackKeys R m₂.store y.frames := fun y hy =>
    (old y hy).keep caller (fun g _ => CallScope.EntriesFrom.plain plain g.act) (.of_handles frozen)
      fun g hg q key nf => .same (same y hy g hg q key nf)
  exact set_keys_one (st := st) hs id (fun y hy _ => all y hy) (head (all st mem))

/-- A step a strand owes writes no root in which an argument's key set lies: it
releases an object whose end of life is past, a binding of the strand's top
activation or of one it replaced, or the result of a context with no frame left. -/
theorem pending_keys (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m) (live : m.ended = none)
    {p : Pending} {rest : List Pending} (hs : m.strand? s = some st) (hp : st.pending = p :: rest)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m₂ e)
    (frozen : HandlesKept m.store m₂.store) (later : m₂.statementsLive) : KeysHeld R m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have id : st.id = s := ExitOthers.strand_id hs
  have origin := pendingHeadOrigin C P Ty R m s st p rest reach live hs hp
  -- no frame was passed a key set in an activation of a strand with no frame left, or in one a
  -- self-tail transfer replaced
  have gone : ∀ a : ActId, st.frames = [] ∨ (ExitFacts.replaced R.order st.frames a ∧ Pending.drop a ∈ st.pending) →
      ∀ y ∈ m.strands, ∀ g ∈ y.frames, ∀ q, Key R m.store g q → R.order.home a.1 = s → ∀ x, q.root ≠ .binding a x := by
    intro a left y hy g hg q key own x root
    have near := (key_place reach run live hy hg key).1
    rw [root] at near
    have same : y.id = st.id :=
      (ExitHistory.frame_ids reach live hy g hg).symm.trans (near.1.symm.trans (own.trans id.symm))
    obtain rfl := strand_eq_of_id reach hy mem same
    rcases left with none | ⟨left, owed⟩
    · rw [none] at hg
      cases hg
    · obtain ⟨_, _, _, _, _, _, _, _, saved, he⟩ := key
      obtain ⟨ts, ht⟩ := selectors_targets he
      exact ((StackOrder.replacedBelow reach hy owed left hg saved ht).2 q (List.mem_append.mpr (.inr he))).2 x root
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      have h2 := setStrand_strands m₃ { st with steps := st.steps + 1, pending := pend ++ rest }
      rw [release_strands hr] at h2
      refine still_keys (st := st) (lentKept reach run).lentIn old mem h2 rfl (by
        rw [setStrand_store]
        exact StackOrder.Plain.release .refl hr) frozen ?_ fun h => h
      intro y hy g hg k key nf
      show RootKept.Same k.root m.store m₃.store
      refine StoreSame.release_same hr (.other fun root => ?_)
      rcases origin with ⟨kind, o, rfl⟩ | ⟨f, callers, stack, x, bound, _⟩ | ⟨a, none, own, rfl, _⟩ |
          ⟨a, x, left, own, bound, _, _, _, last⟩
      · have read := key_readable reach run live hy hg key nf
        rw [← root] at read
        cases kind with
        | shared =>
          obtain ⟨ob, found, dead⟩ := ExitHistory.pendingObjectsEnded reach st mem
            (⟨ObjKind.root .shared o, []⟩ : Place) walk .shared o (by rw [hp]; exact List.mem_cons_self) rfl
          obtain ⟨ob', found', alive⟩ :=
            reach.statementsLive y hy o (.inl read)
          rw [found] at found'
          obtain rfl := Option.some.inj found'
          rw [dead] at alive
          cases alive
        | frozen => exact read
        | word => exact read
      · exact key_off_top reach run live mem stack hy hg key x (root.symm.trans bound)
      · exact gone a (.inl none) y hy g hg k key own _ root.symm
      · exact gone a (.inr ⟨left, by rw [hp]; exact List.mem_cons_of_mem _ (List.mem_of_getLast? last)⟩) y hy g hg k key
          own x (root.symm.trans bound)
  | endOfLife o recv =>
    have due : ExitFacts.lifeReceiver R st.frames recv rest := origin
    cases hr : endOfLife m st.id o recv with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      have h2 := setStrand_strands m₃ { st with steps := st.steps + 1, pending := pend ++ rest }
      rw [endOfLife_strands hr] at h2
      refine still_keys (st := st) (lentKept reach run).lentIn old mem h2 rfl (by
        rw [setStrand_store]
        exact StackOrder.life_plain reach hr) frozen ?_ fun h => h
      intro y hy g hg k key nf
      show RootKept.Same k.root m.store m₃.store
      have read := key_readable reach run live hy hg key nf
      refine StoreSame.endOfLife_same hr fun d to => ?_
      subst to
      obtain ⟨f, callers, x, stack, rfl⟩ := due.root
      refine ⟨fun root => ?_, fun root => ?_, fun root => ?_, ?_⟩
      · -- the object has no handle left, and a frame reads only the states its strand holds
        rw [root] at read
        refine ConsumeKeeps.life_unheld later hr rfl h2 (fun same => ?_) hy read
        obtain rfl := strand_eq_of_id reach hy mem same
        exact ⟨rfl, rfl⟩
      · rw [root] at read
        exact read
      · rw [root] at read
        exact read
      · exact key_off_top reach run live mem stack hy hg key x
  | drop act =>
    obtain ⟨left, own, _⟩ := origin
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · cases hss
      have h2 := setStrand_strands ((m.emit st.id (activationEnd m act)).dropActivation act)
        { st with steps := st.steps + 1, pending := rest,
                  completed := st.completed || (st.frames.isEmpty && rest.isEmpty) }
      rw [Machine.dropActivation_strands, Machine.emit_strands] at h2
      have after : ((((m.emit st.id (activationEnd m act)).dropActivation act).setStrand
          { st with steps := st.steps + 1, pending := rest,
                    completed := st.completed || (st.frames.isEmpty && rest.isEmpty) } : Machine P)).store =
          m.store.dropActivation act := by
        rw [setStrand_store, Machine.dropActivation_store, Machine.emit_store]
      refine still_keys (st := st) (lentKept reach run).lentIn old mem h2 rfl (by rw [after]; exact .drop .refl _) frozen ?_ fun h => h
      intro y hy g hg k key _
      rw [after]
      exact RootKept.dropActivation_same _ _ (gone act (left.imp (fun h => h) fun left => ⟨left, by rw [hp]; exact List.mem_cons_self⟩) y hy g hg k key own)

/-- A join writes the joined strands' results to a binding of the waiting
activation and ends the joined strands' first activations. -/
theorem joining_keys (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m) {ids : List StrandId}
    {next : P} {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted R.env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next) (hfr : st.frames = g :: rest)
    (hj : Joining R.tc R.prog R.nodeOf m.strands g ids next)
    (h : stepStrand R.code R.env m s = .next m₂ e) : KeysHeld R m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_inv1 reach.1 reach.2.2.1).1
  obtain ⟨st', hstr, hid, _, _, _, hfr', _⟩ := joining_out hend hs hc hx hp hm hfr h
  have waited := joining_done hend hs hc hx hp hm h
  have ended : ∀ i ∈ ids, ∀ y, m.strand? i = some y → y.completed = true := by
    intro i hi y hy
    have all : ids.find? (fun i => match m.strand? i with | some x => !x.completed | none => false) = none := waited
    have one := List.find?_eq_none.mp all i hi
    simp only [hy] at one
    cases done : y.completed
    · simp [done] at one
    · rfl
  have waitedHome := hj.home reach.2.2.1
  obtain ⟨fn, j, b, node, hn1, hb, _, ⟨k, hn2, _⟩, results, _⟩ := hj
  refine still_keys (st := st) (lentKept reach run).lentIn old mem hstr hid
    (StackOrder.joining_store hend hs hc hx hp hm .refl (StackOrder.result_plain reach) h)
    (FrozenSteps.handles_step reach run h) ?_ fun held => ?_
  · intro y hy g' hg' q key _
    refine joining_same hend hs hc hx hp hm (shape.2.2 st mem).redirect ?_ ?_ h
    · intro i hi x hx' hxi d hd
      refine .other fun root => ?_
      have hsa : strandAt m.strands i = some x := by
        rw [← hxi]
        exact strand?_of_nodup shape.1 hx'
      rcases results with ⟨_, none_⟩ | ⟨name, i0, z, _, hids, hz, hres⟩
      · have hn := none_ i hi
        rw [hsa] at hn
        simp [hd] at hn
      · obtain rfl : i = i0 := by
          rw [hids] at hi
          exact List.mem_singleton.mp hi
        obtain rfl := Option.some.inj (hsa.symm.trans hz)
        rw [hres] at hd
        rw [← Option.some.inj hd] at root
        exact key_off_top reach run hend mem hfr hy hg' key name root.symm
    · intro i hi x root
      have near := (key_place reach run hend hy hg' key).1
      rw [root] at near
      have own : y.id = i :=
        (ExitHistory.frame_ids reach hend hy g' hg').symm.trans (near.1.symm.trans (waitedHome i hi))
      have found : m.strand? i = some y := by
        rw [← own]
        exact strand_of reach hy
      have none := (shape.2.2 y hy).done (ended i hi y found)
      rw [none] at hg'
      cases hg'
  · rw [hfr] at held
    rw [hfr']
    exact held.head rfl fun _ key => key.moved (f' := { g with point := next }) rfl hn1 hb hn2

/-- A guard and the effect of an atomic statement write nothing. -/
theorem atomic_keys (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m) {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted R.env = false) (hp : st.pending = [])
    (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest)
    (hwait : AtomicWait R.prog R.nodeOf g next) (h : stepStrand R.code R.env m s = .next m₂ e) : KeysHeld R m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have store : m₂.store = m.store := StackOrder.atomic_store hend hs hc hx hp hm h
  obtain ⟨st', hstr, hid, _, hcase⟩ :=
    atomic_out hend hs hc hx hp hm hfr h
  refine still_keys (st := st) (lentKept reach run).lentIn old mem hstr hid (by rw [store]; exact .refl)
    (.of_all fun _ => by rw [store]) (fun _ _ _ _ _ _ _ => .of_eq store) fun held => ?_
  rcases hcase with ⟨_, hfr', _⟩ | ⟨_, _, hfr', _⟩
  · rw [hfr']
    exact held
  · obtain ⟨fn, j, b, node, hn1, hb, _, ⟨k, hn2, _⟩, _⟩ := hwait
    rw [hfr] at held
    rw [hfr']
    exact held.head rfl fun _ key => key.moved (f' := { g with point := next }) rfl hn1 hb hn2

/-- A strand that takes the outcome of its host call keeps the key sets. -/
theorem resume_keys (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m) {g : Frame P}
    {rest : List (Frame P)} {k : Nat} {dest : Place} {writes : List Place} {produced : Option Held}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted R.env = false) (hp : st.pending = []) (hfr : st.frames = g :: rest)
    (hm : st.mode = .host k dest writes g.point produced) (h : stepStrand R.code R.env m s = .next m₂ e) :
    KeysHeld R m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have red := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem).redirect
  obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem hm
  have all := written_keys reach run old hend mem (StackOrder.Plain.resume .refl hend hs hc hx hp hm vals given h)
    (HostPlaces.resume_written hend hs hc hx hp hm red h) (waiting_off reach run mem hm)
    (fun q hq => OtherRoots.host_readable reach mem hm q hq (FrozenSteps.waiting_unfrozen reach run mem hm q hq))
  have own := all st mem
  rw [hfr] at own
  exact set_keys_one (st := st) (HostPlaces.resume_strands hend hs hc hx hp hm hfr h) rfl (fun y hy _ => all y hy)
    (own.head (f' := { g with point := g.point }) rfl fun _ key => key)

/-- The host's production of an outcome keeps the key sets. -/
theorem production_keys {m' : Machine P} (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m)
    (step : stepAt R.code R.env m (.host s) = some m') : KeysHeld R m' := by
  obtain ⟨st, k, dest, writes, next, live, hs, mem, _, _, mode, strands⟩ := HostCalls.produced_strands step
  have red := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem).redirect
  have plain : StackOrder.Plain m.store m'.store := .production .refl step fun _ _ _ _ _ found eq =>
    (HostCalls.supplied_waiting reach.1 reach.2.2.1 (List.mem_of_find?_eq_some found) eq).1
  have all := written_keys reach run old live mem plain (HostPlaces.production_written step hs mode red)
    (waiting_off reach run mem mode)
    (fun q hq => OtherRoots.host_readable reach mem mode q hq (FrozenSteps.waiting_unfrozen reach run mem mode q hq))
  exact set_keys_one (st := st) strands rfl (fun y hy _ => all y hy) (all st mem)

end Waits

/-! ## Every machine of an agreed run -/

/-- A step of a strand keeps the key sets of every frame's arguments. -/
theorem step_keys (reach : R.Reached m) (run : R.AgreedRun m) (old : KeysHeld R m)
    {s : StrandId} {m₂ : Machine P} {e : List Effect} (hss : stepStrand R.code R.env m s = .next m₂ e)
    (later : m₂.statementsLive)
    (homes : ∀ x ∈ m₂.strands, R.order.home x.id = x.id) : KeysHeld R m₂ := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    exact pending_keys reach run old hend hs hp hss
      (FrozenSteps.handles_step reach run (by rw [stepStrand_pending hend hs hcomp hexh hp]; exact hss)) later
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, _, hwait⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have running : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
          have S : Hold.RowStep R m st f callers store ctl M1 fn j b node :=
            ⟨row_ran reach (hold_inv reach) running res hfr hM1s hM1t hM1c, rf⟩
          exact control_keys reach run old running hfr res S
            (HostCalls.supplied_counts (funext hM1c) (HostCalls.supplied_at reach.1 running hcomp hex)) hss homes
    · exact joining_keys reach run old hend hs hcomp hexh hp hmode hfr hjoin hss
    · exact atomic_keys reach run old hend hs hcomp hexh hp hmode hfr hwait hss
    · exact resume_keys reach run old hend hs hcomp hexh hp hfr hmode hss

/-- At every machine of an agreed run the key sets each frame's arguments
depend on are live, and no place a frame writes on its return covers one of a
frame below it. -/
theorem keysOnArrival (reach : R.ReachedWith (fun _ => True) m) (live : m.statementsLive)
    (past : ∀ u, R.StrictlyBefore m u → R.Reached u) (run : R.AgreedRun m) :
    KeysHeld R m := by
  induction run with
  | start _ _ =>
    intro y hy
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    refine StackKeys.none.push ?_ fun _ h => (by cases h)
    rintro v ⟨fn, j, b, pt, body, p, _, saved⟩
    have he : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
    change R.nodeOf (Code.entry R.code) = some (fn, j) at pt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans pt))
    cases targets : v.targets with
    | none =>
      cases v with
      | owned w =>
        exact Anchors.live_owned w
      | ref | range => cases targets
    | some ts =>
    obtain ⟨_, arg, _⟩ := StartState.reference saved targets
    have args := (StartState.realized reach.1).args b body
    obtain ⟨y, t, par, named⟩ := StartState.reference_names reach.1 body arg (by rw [targets]; rfl)
    obtain ⟨w, one, two, _⟩ := entry_pair args.names args.copies par
    have nd := (Code.entryStart_formed (P := P) R.code).args
    have same : v = w := by
      have found := EntryStart.lookup_of_mem nd arg
      rcases named with eq | eq
      · rw [eq, EntryStart.lookup_of_mem nd one] at found
        exact (Option.some.inj found).symm
      · rw [eq, EntryStart.lookup_of_mem nd two] at found
        exact (Option.some.inj found).symm
    subst same
    exact args.values.selectors y t par v one
  | @step m m' src run step _ _ _ old =>
    have here : R.Reached m := past m ⟨reaches_of_agreed run, m', src, step, .refl _⟩
    have prev : KeysHeld R m := old here.bare here.statementsLive (by
      rintro u ⟨hu, v, src', next, rest⟩
      exact here.passed hu next rest)
    have goes := step
    have carry : ∀ {x y : Machine P}, y.strands = x.strands → y.store = x.store → KeysHeld R x → KeysHeld R y := by
      intro x y hs ht held z hz
      rw [hs] at hz
      rw [ht]
      exact held z hz
    cases here.2.2.1.steps goes with
    | @shift s _ sh =>
      have kept : ∀ y ∈ m.strands, StackKeys R m'.store y.frames := fun y hy =>
        (prev y hy).keep (lentKept here run).lentIn
          (fun g hg x w ts saved _ => by rwa [sh.bindings here.2.2.1 hy hg (entryName x)] at saved)
          (.of_all fun _ => sh.root fun _ _ _ e => nomatch e)
          fun g hg q key _ => .same (sh.root fun t changes x root => by
            have near := (key_place here run sh.live hy hg key).1
            rw [root] at near
            have own := ExitHistory.frame_ids here sh.live hy g hg
            have id : y.id = s := own.symm.trans (near.1.symm.trans changes.1)
            obtain rfl : sh.st = y := Option.some.inj (sh.found.symm.trans (id ▸ strand_of here hy))
            rw [sh.frames] at hg
            exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (accessible.le near) (changes.2.1 g hg)))
      intro y hy
      rcases sh.mem hy with rfl | ⟨before, _⟩
      · have own := kept sh.st (List.mem_of_find?_eq_some sh.found)
        rw [sh.frames] at own
        refine own.head (f' := { sh.f with point := sh.pt, origin := sh.origin }) rfl ?_
        rintro q ⟨fn, j, b, point, rest⟩
        exact ⟨fn, j, b, sh.node.symm.trans point, rest⟩
      · exact kept y before
    | honest step => ?_
    cases src with
    | strand s =>
      have taken : stepBy R.code R.env m s = some m' := step
      obtain ⟨u, e, hu⟩ := stepBy_next taken
      have eq : m' = commit u e := by
        have next := taken
        unfold stepBy at next
        simp only [hu] at next
        split at next
        · exact (Option.some.inj next).symm
        · cases next
      have next : R.At m' := here.2.2.1.tail goes
      rw [eq] at next live ⊢
      exact carry (x := u) rfl rfl (step_keys here run prev hu live fun _ hx => next.home hx)
    | host s => exact production_keys here run prev step
    | terminate =>
      obtain ⟨_, _, _, hs, _, _, ht, _⟩ := stepAt_terminate step
      exact carry hs ht prev

theorem keysHeld (reach : R.Reached m) (run : R.AgreedRun m) : KeysHeld R m := by
  refine keysOnArrival reach.bare reach.statementsLive ?_ run
  rintro u ⟨hu, v, src, step, rest⟩
  exact reach.passed hu step rest

open CallAccess in
/-- Obtain the route at each actual's own cut. Recorded selectors
remain backed at the call. For a separate caller activation, a later
whole-binding move cannot affect any candidate caller handle. -/
theorem call_positions {d : RowDone C P Ty} {entry resume : P} {args : List (String × Held)}
    {dests : List Place} {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} {cb : Body Ty}
    (ctl : d.ctl = .call entry args dests resume) (last : d.node.evs.getLast? = some e)
    (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb)
    (outside : d.f.act ≠ ([], 0)) :
    ArgumentPositions d.R.tc d.store (d.R.rootTy d.st.frames d.store) cb args := by
  obtain ⟨⟨_, bind⟩, call⟩ := d.checkedCall ctl last callee body
  obtain ⟨_, _, _, _, cut, _⟩ := d.sharedBeforeLast last
  intro x t param v mem z sel frozen
  obtain ⟨n, atParam⟩ := List.mem_iff_getElem?.mp param
  obtain ⟨v', mem', i, p, rfl, actual, declared, arg, _⟩ := call.atParam bind atParam
  have same := Option.some.inj ((bind.lookup mem').symm.trans (bind.lookup mem))
  subst v'
  obtain ⟨now, y, snapshot, source, placed⟩ := d.toRowWhole.referenceSource last callee body actual atParam
  have eval := call.evaluation (d := d) last callee cut i snapshot
    (rt := d.typesIn now (d.captures d.node.evs.dropLast) p) fun _ => d.toRowRun.typesIn_of
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  have eq := ((call.origin actual declared arg).replay (d := d) cut eval law source arg).1
  have sameSel : y = z := Option.some.inj (eq.symm.trans sel)
  subst z
  change y.storage.root.isFrozen = true at frozen
  obtain ⟨o, root⟩ : ∃ o, y.storage.root = .frozen o := by
    cases hr : y.storage.root <;> simp [hr, Root.isFrozen] at frozen
    exact ⟨_, rfl⟩
  let c := d.captures d.node.evs.dropLast
  obtain ⟨q, member, k, a, head, replay⟩ := RowFormedStep.replay_position
    (hs := RowEdit.writtenHeads d.context (d.R.val d.m d.f) d.m.store now d.f.act c.refs c.selectors p)
    (RowDone.contentsAt (d := d) snapshot eval.first.within) placed root
  refine ⟨q, k, a, position_after_actual (callBeginsNothing (d := d) last callee) eval
    ⟨head, replay⟩ ?_⟩
  unfold RowEdit.writtenHeads at member
  rcases List.mem_append.mp member with ordinary | caller
  · have keys := actual_selectors eval law cut (call.origin actual declared arg) (arg.formed.trans sel)
    have selected : q ∈ v.selectors := by
      rw [arg.keys]
      rw [← keys]
      exact ordinary
    have stMem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
    obtain ⟨_, stack⟩ := d.running.2.2.2.2.2
    have live := passed_live d (fun _ => (keysHeld d.reached d.history d.st stMem).sound
      (by rw [stack]; exact List.mem_cons_self)) ctl x v mem
    have backed := Anchors.backed_of live selected
    intro missing
    cases hp : q.path <;> simp [Store.get?, hp, missing, selectorBacked] at backed
  · split at caller
    case isFalse => cases caller
    obtain ⟨⟨r, h⟩, _, atPath⟩ := List.mem_flatMap.mp caller
    have root : ∃ name, q.root = .binding ([], 0) name := by
      split at atPath
      · obtain ⟨path, _, rfl⟩ := List.mem_map.mp atPath
        exact ⟨_, rfl⟩
      · cases atPath
    obtain ⟨name, root⟩ := root
    have sameRoot : d.store.root? q.root = now.root? q.root := by
      refine eval.last.forward (fun u => u.root? q.root = now.root? q.root) rfl ?_
      intro step lo _ old
      rcases call.writtenMove (d := d) last callee step (Nat.le_trans (Nat.le_add_right _ _) lo) with
        same | ⟨n, _, _, binding, put⟩
      · rw [← same]
        exact old
      rw [binding] at put
      have set : step.before.setRoot (.binding d.f.act n) none = step.after := Option.some.inj put
      rw [← set, Store.root?_setRoot_other _ _ (show q.root ≠ .binding d.f.act n from
        fun eq => outside (Root.binding.inj (eq.symm.trans root)).1)]
      exact old
    rw [sameRoot]
    intro missing
    unfold RowEdit.handleHead at head
    cases hp : q.path <;> simp [Store.get?, hp, missing] at head

/-- A caller lending a handle occupies a distinct activation, regardless
of the depth of the call or the entry parameter that supplied the loan. -/
theorem lent_call_positions {d : RowDone C P Ty} {entry resume : P} {args : List (String × Held)}
    {dests : List Place} {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} {cb : Body Ty}
    (ctl : d.ctl = .call entry args dests resume) (last : d.node.evs.getLast? = some e)
    (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb)
    (caller : (Code.entryStart (P := P) d.R.code).caller ≠ []) :
    ArgumentPositions d.R.tc d.store (d.R.rootTy d.st.frames d.store) cb args := by
  obtain ⟨_, stack⟩ := d.running.2.2.2.2.2
  have top : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
  exact call_positions (d := d) ctl last callee body fun eq =>
    StackOrder.callerAct_apart d.reached (List.mem_of_find?_eq_some d.running.2.2.1) top ⟨eq, caller⟩

/-- On entry to a row the key sets each reference parameter was passed with are
held [PRE-1]. The row keeps them (`RowShape.entry_keys_kept`), so they are held
at each of its boundaries, which `RowFormedStep` asks. -/
theorem entryKeySetsHeld (d : RowContext C P Ty) : EntryKeySetsHeld d.toInput d.m.store := by
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  exact entry_sets d.toInput (fun _ => (keysHeld d.reached d.history d.st mem).sound (by rw [stack]; exact List.mem_cons_self))
    (lentKept d.reached d.history).lentIn.closed

end EntryKeys

open RowBoundary

/-- At each event boundary each valid reference has a selection, whose slots
the descriptors count as filled. -/
theorem rowBoundarySelected : RowBoundarySelected := by
  intro C P Ty _ _ d pre s prior cut
  refine ⟨fun t ht out filled => entryOccupancyKept C P Ty d pre s prior cut t ht out filled,
    fun h mem valid => ?_⟩
  obtain ⟨w, selected, held, filled, whole⟩ :=
    (boundary_sound d.toRowContext (EntryKeys.entryKeySetsHeld d.toRowContext) (RowShape.endShaped d) _ pre s prior
      rfl cut).holds cut mem valid
  exact ⟨w, selected, filled, inner_entry d.toRowContext.toInput cut mem valid selected, held.1, whole⟩

/-- The last boundary is the row's end, where the binding alone decides what
a selection holds. -/
theorem rowSelectedOccupied : RowSelectedOccupied := by
  intro C P Ty _ _ d h w mem valid selected _ entries q hq qualifies _ _
  have final : h ∈ (d.captures d.node.evs).input.holders := by
    rw [(d.toRowRun.capturePositions d.node.evs).2.2.1, ← d.output_after]
    exact mem
  obtain ⟨w', selected', _, filled, _⟩ :=
    (boundary_sound d.toRowContext (EntryKeys.entryKeySetsHeld d.toRowContext) (RowShape.endShaped d) _ _ _ _ rfl
      d.finalBoundary).holds d.finalBoundary final valid
  have held : w.held = w'.held := Option.some.inj (selected.root.symm.trans selected'.root)
  have targets : w.targets = w'.targets := by
    have places := selected.places
    rw [held, selected'.places] at places
    exact (Option.some.inj places).symm
  exact .inr (filled q (by rw [← targets]; exact hq) qualifies)

/-- What a last binding selects is counted filled. -/
theorem rowBindingOccupied : RowBindingOccupied :=
  RowOccupied.rowBindingOccupied_of_boundaries fun _ _ _ _ _ d pre s prior cut =>
    ⟨(boundary_sound d.toRowContext (EntryKeys.entryKeySetsHeld d.toRowContext) (RowShape.endShaped d) _ pre s prior
      rfl cut).occupied cut, entryInnerFilled d.toRowContext.toInput cut⟩

/-- A prefix ending at an event boundary also supplies existence. Its end
can be an inner boundary, even when the rest of the row stops. -/
theorem RowContext.formedPlacesPresent {C P Ty : Type} [Code C P] [DecidableEq Ty]
    (d : RowContext C P Ty) (last : EndShaped d.toInput) (x : RowAccess d.toRowRun) :
    FormedPlacesPresentAt d x := by
  obtain ⟨pre, e, sa, post, left, right, events, inside, count⟩ := x.positions.1
  obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨e :: post, events.symm⟩
  have B := boundary_sound d (EntryKeys.entryKeySetsHeld d) last _ pre s prior rfl cut
  have next := RowShares.accesses_event d.toRowRun pre e
  have len := congrArg List.length inside
  simp only [List.length_append, List.length_cons] at len
  exact RowFormedStep.rowFormedStep C P Ty d pre e post s prior events cut B.shaped
    (entry_keys d.toInput (EntryKeys.entryKeySetsHeld d) cut)
    (B.fits (EntryKeys.entryKeySetsHeld d) events cut) (B.occupied cut) x (by omega) (by omega)

/-- A reference can be formed to each place a formation selects, and these
places fit outside the activation. -/
theorem rowFormedPlacesPresent : RowFormedPlacesPresent := by
  intro C P Ty _ _ d x
  exact d.toRowContext.formedPlacesPresent (RowShape.endShaped d) x

/-- The last binding of a surviving reference gives its selection. -/
theorem rowLastBinding : RowLastBinding :=
  RowLastBinding.rowLastBinding_of rowSharingInduction rowFormedPlacesPresent

/-- What a valid reference selects at a row's end fits. -/
theorem rowHeldFit : RowHeldFit :=
  RowHeldFit.rowHeldFit_of_occupied rowSelectedOccupied rowOuterEntryOccupied rowEntriesTyped
    openStateRootTyped rowBoundarySelected

end Kernel
