module

public import Whitefoot.Attempts
public import Whitefoot.OwnProofs.CallHistory
public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.Narrowing
public import Whitefoot.OwnProofs.OpenBelow
public import Whitefoot.OwnProofs.WriteSource

/-!
# A state a frame writes for its callers is a writable handle's

A frame writes the state of an atomic statement its callers have open in two
ways: through what the `writes` entries of its row select, and through a
destination an update saved for its result. The analysis accepts neither
where the statement names a read-only handle (`readOnlyStatesKept`)
[SHARE-2, EFF-5], but it judges each call by itself, at the locations of the
caller's own body. The induction of `FrameSteps.lean` carries the judgment
through a chain of calls (`writableTracking`): where a frame can write a
state in one of the two ways, a frame below it has a statement open whose
handle is not read-only.

At a call, a written place that selects a state is under one of the caller's
own written entries, and then the caller had the fact, or one of its locations
is rooted at the binding of the statement the caller has open
(`StateLanding.place_targets`), and there the premise judges it
(`state_source`).

The written entries are read at the last records of the bindings they select
from, for the bindings that still hold a reference. A step beside the frame
keeps both, and at the end of a row they are what the store holds
(`records_within`, `within_records`).
-/

@[expose] public section


namespace Kernel
namespace WritableStates

open ExitFacts ExitHistory StateLanding StateRuns FrameSteps

section Records

variable {Ty : Type} {S S' : ObjId → Prop} {u v : Store} {t t' : History} {act : ActId} {b : Body Ty}

/-- `S` holds of the object whose state the place lies in. -/
def StateIn (S : ObjId → Prop) (q : Place) : Prop :=
  ∀ o, q.root = .state o → S o

/-- `S` holds where a `writes` entry of the body selects a place in a state,
from the last record of an entry target that still holds a reference. -/
def Records (S : ObjId → Prop) (u : Store) (t : History) (act : ActId) (b : Body Ty) : Prop :=
  ∀ e ∈ b.row, e.cat = .writes → (∃ r, RootPoints u act (entryName e.path.param) r) →
    ∀ k ts base, lastBind t (.binding act (entryName e.path.param)) = some (k, ts, base) →
      ∀ q ∈ ovPlaces (rowSels e.path.steps (recordSel ts base.base)), StateIn S q

theorem Records.keep (k : FrameSteps.Holds u t v t' act) (h : Records S u t act b) : Records S v t' act b :=
  fun e he hw ⟨r, p⟩ i ts base last =>
    h e he hw ⟨r, k.1 _ r p⟩ i ts base ((k.2 _).symm.trans last)

theorem Records.mono (sub : ∀ o, S o → S' o) (h : Records S u t act b) : Records S' u t act b :=
  fun e he hw point k ts base last q hq o root => sub o (h e he hw point k ts base last q hq o root)

theorem record_sel {h : Held} {ts : List Place} (ht : h.targets = some ts) : recordSel ts h.base = h.sel? := by
  cases h <;> cases ht <;> rfl

/-- A row path selects in a state only from a selection in that state. -/
theorem row_uses {q : Place} {o : ObjId} (root : q.root = .state o) : ∀ (steps : List RowStep) (z : Sel),
    q ∈ ovPlaces (rowSels steps (some z)) → SelUses z o
  | [], .one p, h => by
    obtain rfl : q = p := ov_mem_one.mp h
    exact root
  | [], .elems _ _, h => .inr ⟨q, ov_mem_elems.mp h, root⟩
  | s :: ss, .one p, h => row_uses root ss (.one (p.below [s.part])) h
  | _ :: ss, .elems _ _, h => by
    have h : q ∈ ovPlaces (rowSels ss none) := h
    rw [rowSels_none] at h
    exact absurd h ov_mem_none

/-- A reference selects a root, an empty range its base's. -/
theorem held_points {x : String} {h : Held} {ts : List Place} (get : u.root? (.binding act x) = some h)
    (ht : h.targets = some ts) : ∃ r, RootPoints u act x r := by
  cases h with
  | owned w => cases ht
  | ref q ks => exact ⟨q.root, _, _, get, rfl, .inl (.inl ⟨q, List.mem_singleton_self q, rfl⟩)⟩
  | range q es ks => exact ⟨q.root, _, _, get, rfl, .inl (.inr ⟨q, rfl, rfl⟩)⟩

theorem records_within (log : Logged u t) (h : Records S u t act b) :
    CallScope.Within (StateIn S) b act u := by
  intro e he hw held get q hq
  obtain ⟨ts, ht⟩ := CallScope.has_targets hq
  obtain ⟨k, _, last, _⟩ := log _ held ts get ht
  refine ⟨q, h e he hw (held_points get ht) k ts held.support last q ?_, ov_covers_refl q⟩
  change q ∈ ovPlaces (rowSels e.path.steps (recordSel ts held.base))
  rw [record_sel ht]
  exact hq

theorem within_records (log : Logged u t) (h : CallScope.Within (StateIn S) b act u) : Records S u t act b := by
  rintro e he hw ⟨r, held, ts', get, ht, _⟩ k ts base last q hq o root
  obtain ⟨_, _, logged, _⟩ := log _ held ts' get ht
  have same := last.symm.trans logged
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨_, rfl, rfl⟩ := same
  change q ∈ ovPlaces (rowSels e.path.steps (recordSel ts held.base)) at hq
  rw [record_sel ht] at hq
  obtain ⟨p, hp, cover⟩ := h e he hw held get q hq
  exact hp o ((ov_covers_iff.mp cover).1.symm.trans root)

/-- What an entry selects from the binding of its entry target. -/
theorem Records.entry (log : Logged u t) (h : Records S u t act b) {e : RowEntry} (he : e ∈ b.row)
    (hw : e.cat = .writes) {z q : Place} (hz : z ∈ heldRowPlaces e.path (u.root? (.binding act (entryName e.path.param))))
    (cover : z.covers q = true) {o : ObjId} (root : q.root = .state o) : S o := by
  cases hr : u.root? (.binding act (entryName e.path.param)) with
  | none => simp [hr, heldRowPlaces, rowSels_none] at hz
  | some held =>
    rw [hr] at hz
    have hz' : z ∈ ovPlaces (rowSels e.path.steps held.sel?) := by
      cases hs : rowSels e.path.steps held.sel? with
      | none => simp [heldRowPlaces, hs] at hz
      | some y => simpa [heldRowPlaces, ovPlaces, hs] using hz
    obtain ⟨p, hp, over⟩ := records_within log h e he hw held hr z hz'
    exact hp o ((ov_covers_iff.mp over).1.symm.trans ((ov_covers_iff.mp cover).1.symm.trans root))

end Records

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The frame has a statement open whose handle is not read-only. -/
def Writable (R : SeqRun C P Ty) (g : Frame P) : Prop :=
  ∃ fn j b x, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ labelAt b j = some (some x) ∧
    b.readsOnly R.tc x = false

/-- The frame has a statement open whose handle is not read-only and whose
target is `o`. A statement writes its target's state alone, whatever other
states it holds [SHARE-2]. -/
def WritableAt (R : SeqRun C P Ty) (t : History) (g : Frame P) (o : ObjId) : Prop :=
  ∃ fn j b x, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ labelAt b j = some (some x) ∧
    b.readsOnly R.tc x = false ∧ bindsTo t g.act x o

omit [Code C P] [DecidableEq Ty] in
theorem WritableAt.writable {R : SeqRun C P Ty} {t : History} {g : Frame P} {o : ObjId}
    (h : WritableAt R t g o) : Writable R g :=
  have ⟨fn, j, b, x, point, body, label, write, _⟩ := h
  ⟨fn, j, b, x, point, body, label, write⟩

omit [Code C P] [DecidableEq Ty] in
theorem WritableAt.keep {R : SeqRun C P Ty} {t t' : History} {g : Frame P} {o : ObjId} (q : Quiet g.act t t')
    (h : WritableAt R t g o) : WritableAt R t' g o :=
  have ⟨fn, j, b, x, point, body, label, write, k, support, last⟩ := h
  ⟨fn, j, b, x, point, body, label, write, k, support, (q _).trans last⟩

omit [DecidableEq Ty] in
/-- A binding of the open statement that is not read-only is its target's. -/
theorem open_written {tc : TypeCells Ty} {b : Body Ty} {j : Nat} {x : String} (h : isOpen b j x)
    (write : b.readsOnly tc x = false) : labelAt b j = some (some x) := by
  obtain ⟨t, label, mem⟩ := h
  rcases Body.mem_statementBinders.mp mem with rfl | ⟨node, hn, h, g, he, q, beside⟩
  · exact label
  · exfalso
    have read : b.readsOnly tc x = true := by
      unfold Body.readsOnly
      refine List.any_eq_true.mpr ⟨node, hn, List.any_eq_true.mpr ⟨_, he, ?_⟩⟩
      exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨(x, q), beside, beq_self_eq_true x⟩))
    rw [write] at read
    cases read

/-- The target of the statement a frame has open is the first object its strand
holds, the one the strand may write (`StrandReach.writeHolding`). -/
theorem WritableAt.first {R : SeqRun C P Ty} {K : Machine P → Prop} {m : Machine P} {s : StrandId} {st : Strand P}
    {g : Frame P} {o : ObjId} (reach : R.ReachedWith K m) (live : m.ended = none) (at_ : m.strand? s = some st)
    (hg : g ∈ st.frames) (h : WritableAt R m.trace g o) : st.holding.head? = some o := by
  obtain ⟨fn, j, b, x, point, body, label, _, k, support, last⟩ := h
  obtain ⟨younger, older, split⟩ := List.append_of_mem hg
  have holds := (atomicStackHolds C P Ty R m s st reach live at_).1
  rw [split] at holds
  obtain ⟨o', head, root⟩ := (OpenStates.holding_split younger holds point body label).1.target
  obtain ⟨_, _, logged, _⟩ := recordedAt reach _ _ _ root rfl
  rw [last] at logged
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Place.mk.injEq, Root.state.injEq] at logged
  rw [logged.2.1.1.1]
  exact head

omit [Code C P] [DecidableEq Ty] in
/-- A strand that is not read-only writes the first object it holds. -/
theorem first_written {st : Strand P} {o : ObjId} (head : st.holding.head? = some o) (free : st.readOnly = false) :
    o ∈ st.writes := by
  cases eq : st.holding with
  | nil =>
    rw [eq] at head
    cases head
  | cons i rest =>
    rw [eq] at head
    cases head
    simp [Strand.writes, Strand.reach, StrandReach.writeHolding, eq, free]

/-! ## Where a row that calls writes a state -/

section Row

variable (d : RowWhole C P Ty)

/-- Where `readOnlyStatesKept` accepts a write at the location. -/
def Keeps (l : Loc Ty) : Bool :=
  match l.root with
  | .state x => !d.b.readsOnly d.R.tc x
  | _ => true

/-- A state a row that calls writes at an accepted location is one that the
row's own entries write, or that of the target of the statement open at the
node, whose handle is not read-only. -/
theorem state_source (same : CallScope.EntriesFrom d.m.store d.store d.f.act)
    (plain : ∀ y p g, Ev.atomicBegin y p g ∉ d.node.evs) {S : ObjId → Prop}
    (input : Records S d.m.store d.m.trace d.f.act d.b)
    {l : Loc Ty} {q : Place} {o : ObjId} {locs : List (Loc Ty)}
    (under : underRow d.context.tc d.context.proves d.b.row true l = true)
    (stored : l.stored d.R.tc (d.R.val d.m d.f) d.store d.f.act q = true)
    (binder : ∀ y, l.known.root = .state y → y ∈ d.b.atomicBinders) (root : q.root = .state o)
    (kept : locs.all (Keeps d) = true)
    (origin : entryRecords (after d) d.f.act d.b o ∨ ∃ x, isOpen d.b d.j x ∧
      bindsHeld d.m.trace d.st.holding d.f.act x o ∧ Joins.Has (fun l => l.root = .state x) locs) :
    S o ∨ WritableAt d.R d.m.trace d.f o := by
  have nd : l.known.hasDeref = false := by
    have h := under
    unfold underRow at h
    simpa using (Bool.and_eq_true_iff.mp h).1
  rcases WriteSource.location_source d.toRowRun under stored (CallScope.entry_selection d same nd stored) with
    ⟨e, mem, writes, z, hz, cover⟩ | ⟨y, _, root'⟩ | ⟨y, o', known, root', ks, bound⟩
  · exact .inl (input.entry (recordedAt d.reached) mem writes hz cover root)
  · cases root'.symm.trans root
  · rcases origin with named | ⟨x, opened, binds, l', hl, rl⟩
    · obtain rfl : o' = o := by
        have eq := root'.symm.trans root
        cases eq
        rfl
      have start := WriteSource.binder_start d.toRowRun (binder y known) plain d.finalBoundary bound
      exact (OpenBelow.binder_unnamed d.reached d.running d.point d.body (binder y known)
        ⟨_, [⟨.state o', []⟩], start, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩
        (StateHeld.ordinary_names d (.inl named))).elim
    · have ok := List.all_eq_true.mp kept l' hl
      unfold Keeps at ok
      rw [rl] at ok
      have write : d.b.readsOnly d.R.tc x = false := by simpa using ok
      exact .inr ⟨d.fn, d.j, d.b, x, d.point, d.body, open_written opened write, write, binds.2⟩

/-- The event passes arguments to a function of the program: it is a call, a
self-tail call or an update. -/
def Calls (e : Ev Ty) : Prop :=
  (∃ f args ws dest tail, e = .call f args ws dest tail) ∨ ∃ q f args ws, e = .update q f args ws

omit [DecidableEq Ty] in
theorem Calls.of_callee {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} (callee : e.callee = some (fa, ws)) :
    Calls e := by
  rcases Ev.callee_some callee with ⟨args, dest, rfl⟩ | ⟨q, args, rfl⟩
  · exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact .inr ⟨_, _, _, _, rfl⟩

/-- What the row check says of a reference argument of an event of the node. -/
theorem argument_facts {pre post : List (Ev Ty)} {e : Ev Ty} (he : d.node.evs = pre ++ e :: post)
    (calls : Calls e) {p : RPlace Ty} (mem : p ∈ e.refArgs) :
    .deref ∉ (writtenSteps d.context p).2 ∧ p ∈ e.places ∧
      (holderOf d.context p).all (fun r =>
        ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true := by
  have reference : ∀ args : List (Arg Ty), p ∈ args.filterMap (fun
      | .ref p => some p
      | .own _ => none) → Arg.ref p ∈ args := by
    intro args h
    obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp h
    cases a with
    | own => cases eq
    | ref p' =>
      cases eq
      exact ha
  rcases calls with ⟨fa, args, ws, dest, tail, rfl⟩ | ⟨q, fa, args, ws, rfl⟩
  · have arg := reference args mem
    exact ⟨d.refArg_noDeref he (.inl ⟨fa, args, ws, dest, tail, rfl, arg⟩), RowOperands.ref_place arg,
      arg_valid d (call_clean d he) arg⟩
  · have arg := reference args mem
    exact ⟨d.refArg_noDeref he (.inr ⟨q, fa, args, ws, rfl, arg⟩),
      List.mem_cons_of_mem _ (List.mem_append_right ws (List.mem_filterMap.mpr ⟨_, arg, rfl⟩)),
      arg_valid d (update_clean d he) arg⟩

omit [DecidableEq Ty] in
/-- Neither a call nor an update binds a reference variable. -/
theorem call_quiet {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} (callee : e.callee = some (fa, ws)) :
    ∀ y ∈ [e], refWrites y = [] := by
  intro y hy
  rw [List.mem_singleton.mp hy]
  rcases Ev.callee_some callee with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- The state a location of a place the event names is rooted at is a
statement's of the body. -/
theorem location_binder {pre post : List (Ev Ty)} {e : Ev Ty} (he : d.node.evs = pre ++ e :: post) {p : RPlace Ty}
    (mem : p ∈ e.places) {l : Loc Ty} (hl : l ∈ resolve (d.captures pre).input p) (steps : List (StepR Ty)) :
    ∀ y, (l.extend steps).known.root = .state y → y ∈ d.b.atomicBinders := by
  intro y known
  have good := RowBinding.state_good (d := d.toRowRun) (pre := pre) ⟨e :: post, he.symm⟩
  have state : RowBinding.StateRoot d.b l.root := good.resolve_root (p := p)
    (fun name eq => (RowOperands.place_not_state d.toRowRun (by rw [he]; simp) mem name eq).elim) hl
  refine state y ?_
  rw [← LiveTargets.root_extend l steps, ← Joins.known_root]
  exact known

/-- What the program's checks of written places say of an event of a node: the
row covers each written path of its callee and an update's target, and neither
lies in the state of a read-only handle. -/
theorem written_checks (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    {pre post : List (Ev Ty)} {e : Ev Ty} (he : d.node.evs = pre ++ e :: post) :
    (∀ sub ws, e.calledRow d.R.prog = some (sub, ws) → ∀ i w, (i, RowCat.writes, w) ∈ sub →
      (∀ l ∈ resolve (d.captures pre).input w, underRow d.context.tc d.context.proves d.b.row true l = true) ∧
        (resolve (d.captures pre).input w).all (Keeps d) = true) ∧
    ∀ p fa args ws, e = .update p fa args ws →
      (∀ l ∈ resolve (d.captures pre).input p, underRow d.context.tc d.context.proves d.b.row true l = true) ∧
        (resolve (d.captures pre).input p).all (Keeps d) = true := by
  obtain ⟨_, _, _, _, _, covered, _⟩ := d.reached.1
  have rows := RowOwners.evs_check _ (Bool.and_eq_true_iff.mp covered).2 d.body d.atNode
    (Realized.ins_of_stateAt d.body d.state) he
  have only := RowOwners.evs_check _ readOnly d.body d.atNode (Realized.ins_of_stateAt d.body d.state) he
  rw [(d.capturePositions pre).2.2.1]
  have rows' := Bool.and_eq_true_iff.mp rows
  have only' := Bool.and_eq_true_iff.mp only
  refine ⟨fun sub ws row i w mem => ?_, fun p fa args ws eq => ?_⟩
  · have under := (Bool.and_eq_true_iff.mp rows'.1).2
    have keeps := (Bool.and_eq_true_iff.mp only'.1).2
    simp only [row] at under keeps
    refine ⟨fun l hl => ?_, ?_⟩
    · have one := List.all_eq_true.mp under (i, .writes, w) mem
      exact List.all_eq_true.mp one l hl
    · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp keeps (i, .writes, w) mem) with bad | ok
      · exact absurd bad (by change ¬(RowCat.writes != RowCat.writes) = true; decide)
      · exact ok
  · subst eq
    exact ⟨fun l hl => List.all_eq_true.mp rows'.2 l hl, only'.2⟩

variable {callers : List (Frame P)}

/-- The place a row sends an update's result to lies in a state that the row's
own entries write, or that of the statement open at the node, whose handle is
not read-only. -/
theorem pending_source (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (frames : d.st.frames = d.f :: callers) (same : CallScope.EntriesFrom d.m.store d.store d.f.act)
    (plain : ∀ y p g, Ev.atomicBegin y p g ∉ d.node.evs) {S : ObjId → Prop}
    (input : Records S d.m.store d.m.trace d.f.act d.b) {q : Place} (hq : q ∈ d.ctl.pendingDest)
    (saved : ∀ p fa actual ws, d.node.evs.getLast? = some (.update p fa actual ws) →
      resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one q)) {o : ObjId}
    (root : q.root = .state o) :
    S o ∨ WritableAt d.R d.m.trace d.f o := by
  rcases RowOwners.pending_shape (StateHeld.ordinary_control d) hq with
    ⟨_, _, _, _, eq⟩ | ⟨p, fa, actual, ws, last, _, hit⟩
  · rw [eq] at root
    cases root
  have he := StructuralRow.split_last last
  have tin := StateHeld.tracked_in atomicStackHolds d.reached d.running frames _ _ _ _ d.point d.body d.state
  obtain ⟨_, target⟩ := written_checks d readOnly he
  obtain ⟨under, keeps⟩ := target p fa actual ws rfl
  obtain ⟨l, hl, both⟩ := List.any_eq_true.mp hit
  have hl' : l ∈ resolve (d.captures d.node.evs.dropLast).input p := by
    rw [(d.capturePositions _).2.2.1]
    exact hl
  have origin := place_targets d tin he (call_quiet (ws := ws) rfl)
    (step := selStep d.R.tc (d.R.val d.m d.f) d.store) (fun _ _ _ h => h)
    (StateHeld.target_noDeref d (Ev.mem_of_getLast? last)) List.mem_cons_self (StateHeld.target_valid d he)
    (saved p fa actual ws last) (show SelUses (.one q) o from root)
  refine state_source d same plain input (under l hl')
    (Bool.and_eq_true_iff.mp both).2 (fun y known => ?_) root keeps origin
  have whole : l.extend [] = l := by cases l <;> simp [Loc.extend, RPlace.extend]
  exact location_binder d he List.mem_cons_self hl' [] y (by rw [whole]; exact known)

/-- A place in a state that a `writes` entry of the function a node calls
selects from an argument whose location crosses no measure is one that the
row's own entries write, or lies in the state of the statement open at the
node, whose handle is not read-only. -/
theorem argument_source (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (frames : d.st.frames = d.f :: callers) (same : CallScope.EntriesFrom d.m.store d.store d.f.act)
    (plain : ∀ y p g, Ev.atomicBegin y p g ∉ d.node.evs) {S : ObjId → Prop}
    (input : Records S d.m.store d.m.trace d.f.act d.b) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (calls : Calls e) (quiet : ∀ y ∈ e :: post, refWrites y = [])
    {ws : List (RPlace Ty)} {sub : List (Nat × RowCat × RPlace Ty)} (row : e.calledRow d.R.prog = some (sub, ws)) {r : RowEntry} {i : Nat}
    {p : RPlace Ty} (written : (i, RowCat.writes, r.path.subst p) ∈ sub) (arg : p ∈ e.refArgs) {h : Held}
    {ts : List Place} {l : Loc Ty} {sel : Sel} (ht : h.targets = some ts)
    (hl : l ∈ resolve (d.captures pre).input p)
    (holds : argLocHolds d.R.tc (d.R.val d.m d.f) d.store d.f.act l ts h.base = true)
    (through : l.throughMeasure = false ∧ l.throughContent = false) (hsel : h.sel? = some sel)
    (formed : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some sel) :
    ∀ q ∈ ovPlaces (rowSels r.path.steps h.sel?), ∀ o, q.root = .state o →
      S o ∨ WritableAt d.R d.m.trace d.f o := by
  intro q hq o root
  have tin := StateHeld.tracked_in atomicStackHolds d.reached d.running frames _ _ _ _ d.point d.body d.state
  obtain ⟨paths, _⟩ := written_checks d readOnly he
  obtain ⟨under, keeps⟩ := paths sub ws row i _ written
  obtain ⟨nd, place, valid⟩ := argument_facts d he calls arg
  have stored := FirstEvent.extend_stored ht holds through.1 through.2 hq
  have uses : SelUses sel o := by
    have hq' := hq
    rw [hsel] at hq'
    cases sels : rowSels r.path.steps (some sel) with
    | none =>
      rw [sels] at hq'
      exact absurd hq' ov_mem_none
    | some y =>
      rw [sels] at hq'
      have walk := (fold_rowSteps (tc := d.R.tc) (val := d.R.val d.m d.f) (st := d.store) r.path.steps
        (some sel)).trans (rowReach_of_sels sels)
      refine RowOperands.fold_uses (tc := d.R.tc) (val := d.R.val d.m d.f) (st := d.store)
        (step := selStep d.R.tc (d.R.val d.m d.f) d.store) (fun _ _ _ h => h)
        (r.path.steps.map RowStep.toStepR) sel y ?_ walk ?_
      · intro m
        obtain ⟨s, _, eq⟩ := List.mem_map.mp m
        cases s <;> cases eq
      · cases y with
        | one q' =>
          rw [ov_mem_one] at hq'
          subst hq'
          exact root
        | elems b es => exact .inr ⟨q, ov_mem_elems.mp hq', root⟩
  have origin := place_targets d tin he quiet
    (step := formationStep d.R.tc (d.R.val d.m d.f) d.store) (fun _ _ _ h => RowOperands.formation_sel h)
    nd place valid formed uses
  refine state_source d same plain input (under _ (CallScope.resolve_subst hl r.path)) stored
    (location_binder d he place hl _) root keeps ?_
  rcases origin with named | ⟨x, opened, binds, l₁, hl₁, rl⟩
  · exact .inl named
  · exact .inr ⟨x, opened, binds, _, CallScope.resolve_subst hl₁ r.path, by
      show (l₁.extend _).root = .state x
      rw [LiveTargets.root_extend]
      exact rl⟩

/-- A row that calls keeps its entry targets, and begins no statement. -/
theorem call_keeps {entry n : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests n) : CallScope.EntriesFrom d.m.store d.store d.f.act ∧
      ∀ y p g, Ev.atomicBegin y p g ∉ d.node.evs := by
  refine ⟨CallScope.EntriesFrom.row d.reached d.running d.ran _, fun y p g begins => ?_⟩
  cases (StateHeld.call_edge d ctl).2 _ begins

/-- The place an update saves for its result lies in a state that the row's
own entries write, or that of the statement open at the node, whose handle is
not read-only. -/
theorem target_source (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (frames : d.st.frames = d.f :: callers) {entry n : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests n) {S : ObjId → Prop} (input : Records S d.m.store d.m.trace d.f.act d.b)
    {q : Place} (hq : q ∈ dests) {o : ObjId} (root : q.root = .state o) :
    S o ∨ WritableAt d.R d.m.trace d.f o := by
  obtain ⟨same, plain⟩ := call_keeps d ctl
  refine pending_source d readOnly frames same plain input (by rw [ctl]; exact hq) (fun p fa actual ws last => ?_) root
  have cm := (stepLeaves_parts d.stepChecks.2).callArgsMatch
  rw [ctl] at cm
  simp only [callArgsMatch, last, Bool.and_eq_true] at cm
  have taken := cm.1.1
  split at taken
  · have matched := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp taken).1).2
    unfold updateMatches at matched
    split at matched
    · rename_i q' res
      have saved : dests = [q'] := beq_iff_eq.mp (Bool.and_eq_true_iff.mp matched).1
      rw [saved] at hq
      obtain rfl := List.mem_singleton.mp hq
      exact res
    · contradiction
  · contradiction

/-- A place in a state that a `writes` entry of the callee selects at its
entry is one that the caller's own entries write, or lies in the state of the
statement open at the call, whose handle is not read-only. -/
theorem written_source (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (frames : d.st.frames = d.f :: callers) {entry n : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests n) {S : ObjId → Prop} (input : Records S d.m.store d.m.trace d.f.act d.b)
    {callee : Nat} {cb : Body Ty} (enter : d.R.nodeOf entry = some (callee, 0)) (body : d.R.prog[callee]? = some cb)
    {r : RowEntry} (hr : r ∈ cb.row) (hw : r.cat = .writes) :
    ∃ h ts, (entryName r.path.param, h) ∈ args ∧ h.targets = some ts ∧
      ∀ q ∈ ovPlaces (rowSels r.path.steps h.sel?), ∀ o, q.root = .state o →
        S o ∨ WritableAt d.R d.m.trace d.f o := by
  obtain ⟨same, plain⟩ := call_keeps d ctl
  have res := d.ran
  rw [ctl] at res
  obtain ⟨_, fa, e, ws, _, _, enter', last, hcallee, _⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode (by rw [← ctl]; exact StateHeld.ordinary_control d)
  obtain ⟨cb', hcb, _, _, _, a, state, all⟩ :=
    call_writes d.reached.1 d.running d.point res d.body d.atNode last hcallee
  obtain rfl : fa = callee := (Prod.mk.inj (Option.some.inj (enter'.symm.trans enter))).1
  obtain rfl : cb' = cb := Option.some.inj (hcb.symm.trans body)
  obtain rfl : a = d.input := Option.some.inj (state.symm.trans d.state)
  obtain ⟨h, p, sel, sub, i, mem, hsel, formed, row, written, arg,
    ⟨as, off, k, t, passes, actual, param⟩, ts, ht, l, hl, holds⟩ := all r hr hw
  -- The judgment refuses a location that crosses a measure at a written parameter.
  have through : l.throughMeasure = false :=
    passes.noMeasure_at (measuresUnwritten_of_accepted d.reached.1.1 d.body d.atNode
      (Realized.ins_of_stateAt d.body d.state) (StructuralRow.split_last last)) actual param
      (List.any_eq_true.mpr ⟨r, hr, by simp [hw]⟩) hl
  have outside : l.throughContent = false :=
    passes.noContent_at (frozenUnwritten_of_accepted d.reached.1.1 d.body d.atNode
      (Realized.ins_of_stateAt d.body d.state) (StructuralRow.split_last last)) actual param
      (List.any_eq_true.mpr ⟨r, hr, by simp [hw]⟩) hl
  have hl' : l ∈ resolve (d.captures d.node.evs.dropLast).input p := by
    rw [(d.capturePositions _).2.2.1]
    exact hl
  exact ⟨h, ts, mem, ht, argument_source d readOnly frames same plain input (StructuralRow.split_last last)
    (.of_callee hcallee) (call_quiet hcallee) row written arg ht hl' holds ⟨through, outside⟩ hsel formed⟩

/-- The node of a self-tail transfer has no statement open. -/
theorem tail_closed {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (ctl : d.ctl = .tail entry args rel) (x : String) : labelAt d.b d.j ≠ some (some x) := by
  intro label
  have control := StateHeld.ordinary_control d
  rw [ctl] at control
  have none_ := Guards.open_label_noTail (closed_of_formed d.reached.1.2.1 d.body) d.atNode label d.binding_formed
  rw [(controlMatches_tail control).1] at none_
  cases none_

/-- A place in a state that a `writes` entry of the function selects at the
entry of the activation a self-tail transfer begins is one that the entries of
the activation it replaces write [FN-10, EFF-5]. -/
theorem tail_written_source (readOnly : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (frames : d.st.frames = d.f :: callers) {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ctl : d.ctl = .tail entry args rel) {S : ObjId → Prop}
    (input : Records S d.m.store d.m.trace d.f.act d.b) {r : RowEntry} (hr : r ∈ d.b.row)
    (hw : r.cat = .writes) :
    ∃ h ts, (entryName r.path.param, h) ∈ args ∧ h.targets = some ts ∧
      ∀ q ∈ ovPlaces (rowSels r.path.steps h.sel?), ∀ o, q.root = .state o → S o := by
  have res := d.ran
  rw [ctl] at res
  have same : CallScope.EntriesFrom d.m.store d.store d.f.act := .row d.reached d.running res _
  obtain ⟨a, st, eargs, state, first, all⟩ := tail_writes d.reached.1 d.running d.point res d.body d.atNode
  obtain rfl : a = d.input := Option.some.inj (state.symm.trans d.state)
  obtain ⟨pre, ws, dest, post, events, rfl, exits⟩ := tail_split d first
  have quiet : ∀ y ∈ Ev.call d.fn eargs ws dest true :: post, refWrites y = [] := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · have exit := exits y hy
      cases y <;> first | rfl | cases exit
  have control := StateHeld.ordinary_control d
  rw [ctl] at control
  have plain : ∀ y p g, Ev.atomicBegin y p g ∉ d.node.evs := by
    intro y p g mem
    have only := alone d mem rfl
    have tails := (controlMatches_tail control).1
    rw [only] at tails
    cases tails
  obtain ⟨h, p, sel, i, t, mem, hsel, formed, written, passed, param, ts, ht, l, hl, holds⟩ := all r hr
  rw [hw] at written
  have passes : PassesArgs d.R.prog (.call d.fn eargs ws dest true) d.b eargs 0 :=
    .inl ⟨d.fn, ws, dest, true, rfl, rfl, d.body⟩
  have writes : d.b.writesParam r.path.param = true := List.any_eq_true.mpr ⟨r, hr, by simp [hw]⟩
  have here := hl
  rw [(d.capturePositions pre).2.2.1] at here
  have through : l.throughMeasure = false ∧ l.throughContent = false := ⟨passes.noMeasure_at
    (measuresUnwritten_of_accepted d.reached.1.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state) events)
    passed (by simpa using param) writes here, passes.noContent_at
    (frozenUnwritten_of_accepted d.reached.1.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state) events)
    passed (by simpa using param) writes here⟩
  refine ⟨h, ts, mem, ht, fun q hq o root => ?_⟩
  rcases argument_source d readOnly frames same plain input events (.inl ⟨_, _, _, _, _, rfl⟩) quiet
      (show (Ev.call d.fn eargs ws dest true).calledRow d.R.prog = some (substRow d.b eargs 0, ws) by
        simp [Ev.calledRow, d.body])
      written (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? passed, rfl⟩) ht hl holds through hsel formed
      q hq o root with found | ⟨fn, j, b, x, point, body, label, _⟩
  · exact found
  · rw [d.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    obtain rfl := Option.some.inj (d.body.symm.trans body)
    exact absurd label (tail_closed d ctl x)

/-- The statement open at a call is open where the caller resumes. -/
theorem resumes_writable {entry n : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests n) {o : ObjId} (open_ : WritableAt d.R d.m.trace d.f o) :
    WritableAt d.R (after d) { d.f with point := n } o := by
  obtain ⟨⟨k, point, edge⟩, plain⟩ := StateHeld.call_edge d ctl
  obtain ⟨fn, j, b, x, here, body, label, write, binds⟩ := open_
  rw [d.point] at here
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj here)
  rw [d.body] at body
  cases body
  have nb : ∀ y p gs, Ev.atomicBegin y p gs ∉ d.node.evs := by
    intro y p gs mem
    cases plain _ mem
  have binder := label_binder d.b (d.j + 1) d.j (Nat.lt_succ_self _) label
  refine ⟨d.fn, k, d.b, x, point, d.body, label_step d edge label nb ?_, write,
    (binds_kept d binder (none_begun nb x) (held := [o]) ⟨List.mem_singleton_self _, binds⟩).2⟩
  intro y mem
  cases plain _ mem

end Row

/-! ## The instance -/

/-- A frame of `rest` has a statement open whose handle is not read-only and
whose target is `o`. -/
abbrev Above (R : SeqRun C P Ty) (t : History) (rest : List (Frame P)) (o : ObjId) : Prop :=
  ∃ x ∈ rest, WritableAt R t x o

omit [Code C P] [DecidableEq Ty] in
theorem Above.keep {R : SeqRun C P Ty} {t t' : History} {rest : List (Frame P)}
    (q : ∀ x ∈ rest, Quiet x.act t t') (o : ObjId) : Above R t rest o → Above R t' rest o
  | ⟨x, hx, open_⟩ => ⟨x, hx, open_.keep (q x hx)⟩

/-- Where the frame can write a state, through its written entries or a saved
destination, a frame of `rest` has a statement open whose handle is not
read-only and whose target has that state. -/
def Kept (R : SeqRun C P Ty) (u : Store) (t : History) (g : Frame P) (rest : List (Frame P)) : Prop :=
  (∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → Records (Above R t rest) u t g.act b) ∧
    ∀ q ∈ g.dests, StateIn (Above R t rest) q

variable {R : SeqRun C P Ty} {m N : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {callers : List (Frame P)} {u : Store} {es : List RowEvent}

/-- A row records no binding of a frame below its own. -/
private theorem below_quiet {K : Machine P → Prop} {ctl : Control P} (reach : R.ReachedWith K m)
    (run : R.Running m s st f) (stack : st.frames = f :: callers) (res : R.result m st f = .ok u es ctl) :
    ∀ x ∈ callers, Quiet x.act m.trace (m.afterRow s u es).trace := by
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [stack] at order
  intro x hx
  exact row_quiet reach run res s fun eq =>
    Nat.ne_of_lt ((List.pairwise_cons.mp order).1 x hx).2 (congrArg R.order.rank eq)

/-- The frame a call begins has the fact. -/
private theorem call_kept (readOnly : readOnlyStatesKept R.tc R.pr R.prog = true) {entry n : P}
    {args : List (String × Held)} {dests : List Place} (reach : R.Reached m)
    (run : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u es (.call entry args dests n)) (input : Kept R m.store m.trace f callers)
    (reachN : R.ReachedOver False R.SourceFacts N) (hN : N.store = bindArgs u (f.origin, (m.counts f.origin).acts) args)
    (quiet : ∀ x ∈ f :: callers, Quiet x.act (m.afterRow s u es).trace N.trace) :
    Kept R N.store N.trace
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin }
      ({ f with point := n } :: callers) := by
  obtain ⟨fn, j, b, _, rf⟩ := Hold.row_facts_outside reach run res
  obtain ⟨node, a, o', atNode, state, out⟩ :=
    ExitOthers.row_node reach run res rf.point rf.body
  let d : RowWhole C P Ty := StepRow.whole
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := o'
      store := u, events := es, ctl := .call entry args dests n, runs := reach.bare, running := run
      point := rf.point, body := rf.body, atNode, state, out, result := res }
  have own := input.1 fn j b rf.point rf.body
  have lift : ∀ {o}, (Above R m.trace callers o ∨ WritableAt R m.trace f o) →
      Above R N.trace ({ f with point := n } :: callers) o := by
    rintro o (⟨x, hx, write⟩ | write)
    · exact ⟨x, List.mem_cons_of_mem _ hx,
        (write.keep (below_quiet reach run stack res x hx)).keep (quiet x (List.mem_cons_of_mem _ hx))⟩
    · exact ⟨_, List.mem_cons_self, (resumes_writable d rfl write).keep (quiet f List.mem_cons_self)⟩
  refine ⟨?_, fun q hq o root => lift (target_source d readOnly stack rfl own hq root)⟩
  intro fn' j' cb pt hb
  obtain ⟨callee, cb', hcb, hentry, names, nodup, _⟩ := call_entries reach.1 run res
  change R.nodeOf entry = some (fn', j') at pt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hentry.symm.trans pt))
  obtain rfl : cb' = cb := Option.some.inj (hcb.symm.trans hb)
  refine within_records (recordedAt reachN) ?_
  intro e he hw held get q hq
  refine ⟨q, fun o root => ?_, ov_covers_refl q⟩
  change N.store.root? (.binding (f.origin, (m.counts f.origin).acts) (entryName e.path.param)) = some held at get
  rw [hN] at get
  obtain ⟨h, ts, mem, _, written⟩ := written_source d readOnly stack rfl own hentry hcb he hw
  rw [Kernel.bindArgs_root nodup mem] at get
  cases get
  exact lift (written q hq o root)

/-- The frame a self-tail transfer begins has the fact: its entries select
through the replaced activation's, and it keeps that activation's destinations. -/
private theorem tail_kept (readOnly : readOnlyStatesKept R.tc R.pr R.prog = true) {entry : P}
    {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} (reach : R.Reached m)
    (run : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u es (.tail entry args rel)) (input : Kept R m.store m.trace f callers)
    (reachN : R.ReachedOver False R.SourceFacts N) (hN : N.store = bindArgs u (f.origin, (m.counts f.origin).acts) args)
    (kept : ∀ g ∈ callers, FrameSteps.Holds m.store m.trace N.store N.trace g.act) :
    Kept R N.store N.trace
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests, origin := f.origin }
      callers := by
  obtain ⟨fn, j, b, _, rf⟩ := Hold.row_facts_outside reach run res
  obtain ⟨node, a, o', atNode, state, out⟩ :=
    ExitOthers.row_node reach run res rf.point rf.body
  let d : RowWhole C P Ty := StepRow.whole
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := o'
      store := u, events := es, ctl := .tail entry args rel, runs := reach.bare, running := run
      point := rf.point, body := rf.body, atNode, state, out, result := res }
  have lift := Above.keep (R := R) (rest := callers) fun g hg => (kept g hg).2
  refine ⟨?_, fun q hq o root => lift o (input.2 q hq o root)⟩
  intro fn' j' cb pt hb
  obtain ⟨callee, cb', hcb, hentry, names, nodup, _⟩ := tail_entries reach.1 run res
  change R.nodeOf entry = some (fn', j') at pt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hentry.symm.trans pt))
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (rf.edge.2.symm.trans hentry))
  obtain rfl : b = cb := Option.some.inj (rf.body.symm.trans hb)
  refine within_records (recordedAt reachN) ?_
  intro e he hw held get q hq
  refine ⟨q, fun o root => ?_, ov_covers_refl q⟩
  change N.store.root? (.binding (f.origin, (m.counts f.origin).acts) (entryName e.path.param)) = some held at get
  rw [hN] at get
  obtain ⟨h, ts, mem, _, written⟩ :=
    tail_written_source d readOnly stack rfl (input.1 fn j b rf.point rf.body) he hw
  rw [Kernel.bindArgs_root nodup mem] at get
  cases get
  exact lift o (written q hq o root)

/-- The fact as one of the induction over a run. It reads the points of the
frames below and no holding. -/
def writableTracking (R : SeqRun C P Ty) (readOnly : readOnlyStatesKept R.tc R.pr R.prog = true) :
    FrameSteps.Tracking R R.SourceFacts where
  At u t _ g rest := Kept R u t g rest
  Wait _ _ _ _ _ := True
  Closed _ := True
  keep hk k :=
    have lift := Above.keep (R := R) fun x hx => (hk x (List.mem_cons_of_mem _ hx)).2
    ⟨fun fn j b pt hb => ((k.1 fn j b pt hb).keep (hk _ List.mem_cons_self)).mono lift,
      fun q hq o root => lift o (k.2 q hq o root)⟩
  keepWait _ _ := trivial
  children _ k := k
  childrenWait _ _ := trivial
  move _ _ at_ here k := ⟨fun fn' j' b' pt hb => k.1 fn' j' b' (at_.trans (here.symm.trans pt)) hb, k.2⟩
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial _ := by
    refine ⟨fun _ _ _ _ _ e _ _ _ k ts base last q hq o root => ?_, fun _ hq => absurd hq List.not_mem_nil⟩
    obtain ⟨_, v, _, arg, ht, rfl⟩ := StartState.last_argument last
    have hq : q ∈ ovPlaces (rowSels e.path.steps (recordSel ts v.base)) := hq
    rw [record_sel ht] at hq
    cases hz : v.sel? with
    | none =>
      rw [hz, rowSels_none] at hq
      exact absurd hq ov_mem_none
    | some z =>
      rw [hz] at hq
      obtain ⟨us, hu, uses⟩ := RowOperands.held_uses hz (row_uses root e.path.steps z hq)
      exact absurd (.inl uses) (start_uses_none (Machine.start_arg (record := true) arg) hu o)
  landing {m s st f callers u es ctl} reach run stack res idle input := by
    have lift := Above.keep (R := R) (below_quiet reach run stack res)
    rcases Hold.row_facts_cases reach run res with ⟨fn, j, b, node, rf⟩ | library
    rotate_left
    · refine FrameSteps.Lands.library (library.control res) fun n mem =>
        ⟨fun fn j b point => ?_, fun q hq o root => lift o (input.2 q hq o root)⟩
      change R.nodeOf n = some (fn, j) at point
      rw [(library.stays _ _ _ res n mem).1] at point
      cases point
    have kept : Records (Above R (m.afterRow s u es).trace callers) u (m.afterRow s u es).trace f.act b :=
      Records.mono lift <| within_records (recordedAfter reach run res)
        (CallScope.Within.row (records_within (recordedAt reach) (input.1 fn j b rf.point rf.body))
          reach run res)
    have go : ∀ n, (∃ k, R.nodeOf n = some (fn, k)) →
        Kept R u (m.afterRow s u es).trace { f with point := n } callers := by
      rintro n ⟨k, hk⟩
      refine ⟨fun fn' j' b' pt hb => ?_, fun q hq o root => lift o (input.2 q hq o root)⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans pt))
      obtain rfl : b = b' := Option.some.inj (rf.body.symm.trans hb)
      exact kept
    have to : ∀ {n}, Strands.EdgeTo R.nodeOf fn node n →
        Kept R u (m.afterRow s u es).trace { f with point := n } callers :=
      fun ⟨k, hk, _⟩ => go _ ⟨k, hk⟩
    have edge := rf.edge
    cases ctl
    case goto => exact to edge.2
    case scopeExit => exact to edge.2
    case call => exact to edge.2.2
    case ret => exact True.intro
    case tail => exact True.intro
    case create kind walk value dest n => exact to edge.2
    case start => exact to edge.2.2
    case join => exact ⟨to edge.2, trivial⟩
    case joinOne => exact ⟨to edge.2, trivial⟩
    case share => exact to edge.2
    case close => exact to edge.2
    case input => exact to edge.2
    case host => exact to edge.2
    case endExecution => exact True.intro
    case atomicBegin => exact ⟨to edge.1, trivial⟩
    case atomicEnd => exact to edge.1
    all_goals exact edge.elim
  call reach run stack res input reachN hN _ quiet := by exact call_kept readOnly reach run stack res input reachN hN quiet
  tail reach run stack res input reachN hN _ kept := by exact tail_kept readOnly reach run stack res input reachN hN kept
  start {m s st f callers u es entry n args dest walk N} reach run stack res _ _ _ passed := by
    refine ⟨fun _ _ _ _ _ _ _ _ _ k ts base last => ?_, fun _ hq => absurd hq List.not_mem_nil⟩
    obtain ⟨v, mem, ht, _⟩ := passed _ k ts base last
    have owned := (StateHeld.row_leaves atomicStackHolds reach run stack res).starts entry args dest n walk rfl _ mem
    rw [show v.targets = none from owned] at ht
    cases ht

/-- Where a running frame saved a destination in a state, a frame below it has
a statement open whose handle is not read-only and whose target has the state. -/
theorem dest_writable (readOnly : readOnlyStatesKept R.tc R.pr R.prog = true) (reach : R.Reached m)
    (run : R.Running m s st f) (stack : st.frames = f :: callers) {q : Place} (hq : q ∈ f.dests)
    {o : ObjId} (root : q.root = .state o) : ∃ x ∈ callers, WritableAt R m.trace x o := by
  have ready := FrameSteps.ready (writableTracking R readOnly) reach run.2.1
    (List.mem_of_find?_eq_some run.2.2.1)
  have all := ready.running run.2.2.2.2.1
  rw [stack] at all
  simp only [FrameSteps.Stack] at all
  exact (show Kept R m.store m.trace f callers from all.1.2.2).2 q hq o root

end WritableStates
end Kernel
