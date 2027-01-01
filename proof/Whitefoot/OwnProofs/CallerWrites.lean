module

public import Whitefoot.OwnProofs.CallWrites
public import Whitefoot.OwnProofs.CallerShaped
public import Whitefoot.StartTyped

/-!
# What a run writes in the storage of the entry's caller

A binding of the entry's caller is run by no frame, so a run reaches it only
through the references the start passes. Every write of the run there lies
under a place the `writes` entries of the entry's row select through those
references (`startWrites`), and no event ends such a binding
(`caller_events`). This holds of the rows of the entry and of every call below
it, of the values their returns, the host and the steps a strand owes put
there, and after self-tail calls of the entry and the ends of the activations
they replace.

The entry's frame is at the bottom of the root context's stack, or a self-tail
call put another activation of the same function there, which may write no more
(`entry_live`, from `CallScope.Live`). What a frame above it writes in the
caller's storage lies under what the frame below it may write (`writes_down`),
as each waiting frame's view allows (`WaitingWrites.Waits`). A return and a
host call write places which the row that made the call saved
(`saved_bound`, `host_bound`), so the row at that earlier machine bounds them.
-/

@[expose] public section


namespace Kernel
namespace CallerWrites

open StateHeld Strands StrandLocal OtherStrands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
  {ctl : Control P} {b : Body Ty} {x : String} {p : Place}

/-- The place is one the entry's row may write through the arguments of the
start. -/
abbrev Chosen (R : SeqRun C P Ty) (b : Body Ty) (w : Place) : Prop :=
  w ∈ startWrites b (Code.entryStart (P := P) R.code)

/-- The entry's activation `a`, at the bottom of the root context's stack. -/
abbrev bottom (a : ActId) : CallScope.Call := ⟨[], 0, a, 0⟩

/-- The bindings of the entry's caller. -/
def Outside (r : Root) : Prop := ∃ x, r = callerRoot x

/-- What an event does in the storage of the entry's caller: it writes only
under a place the entry's row may write, and ends no binding there. -/
structure Bounded (R : SeqRun C P Ty) (b : Body Ty) (e : Event) : Prop where
  writes : ∀ a, e.kind = .access a → a.kind ≠ .read → ∀ x, a.place.root = callerRoot x →
    CallScope.Under (Chosen R b) a.place
  stays : ∀ rs, e.kind = .scopeEnd rs → ∀ x, callerRoot x ∉ rs

omit [DecidableEq Ty] in
theorem Bounded.of_apart {e : Event} (h : EvApart Outside e) : Bounded R b e where
  writes a kind ne x root := (h.2.1 a kind ne ⟨x, root⟩).elim
  stays rs kind x mem := h.2.2.1 rs kind _ mem ⟨x, rfl⟩

omit [DecidableEq Ty] in
theorem Bounded.of_only {ps : List Place} {e : Event} (h : Quiet.OnlyAt Outside ps e)
    (bound : ∀ q ∈ ps, ∀ x, q.root = callerRoot x → CallScope.Under (Chosen R b) q) : Bounded R b e := by
  rcases h with apart | ⟨q, mem, kind⟩
  · exact .of_apart apart
  · refine ⟨fun a is _ x root => ?_, fun rs is => by rw [kind] at is; cases is⟩
    rw [kind] at is
    cases is
    exact bound q mem x root

/-! ## The entry's frame -/

private theorem lookup_mem {k : String} {v : Held} : ∀ {l : List (String × Held)}, (l.map Prod.fst).Nodup →
    (k, v) ∈ l → l.lookup k = some v
  | [], _, mem => by cases mem
  | (k', v') :: l, unique, mem => by
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
      simp only [List.lookup, beq_self_eq_true]
    · have ne : (k == k') = false :=
        beq_eq_false_iff_ne.mpr fun eq => fresh (List.mem_map.mpr ⟨(k, v), mem, eq⟩)
      simp only [List.lookup, ne]
      exact lookup_mem unique mem

/-- What the entry's row selects from its entry bindings at the start is what
it selects through the arguments. -/
theorem start_within (reach : R.Reached (Machine.start R.code)) (body : R.prog[0]? = some b) :
    CallScope.Within (Chosen R b) b (Code.entryStart (P := P) R.code).act (Machine.start R.code : Machine P).store := by
  intro e he write h get q hq
  have real := (StartState.realized reach.1).args b body
  have form := reach.1.2.1
  simp only [programFormed, Bool.and_eq_true] at form
  obtain ⟨t, param⟩ := rowParameter form.2.1 (List.mem_of_getElem? body) he
  obtain ⟨v, arg, copy, _⟩ := entry_pair real.names real.copies param
  have names := (Code.entryStart_formed (P := P) R.code).args
  rw [StartState.store_eq, bindArgs_lookup _ _ _ names copy] at get
  obtain rfl := Option.some.inj get
  refine ⟨q, ?_, ov_covers_refl q⟩
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  show q ∈ if e.cat == .writes then
    heldRowPlaces e.path ((Code.entryStart (P := P) R.code).args.lookup e.path.param) else []
  rw [ite_eq_left (by rw [write]; rfl), lookup_mem names arg]
  exact CallScope.held_places hq

/-- At every machine of a run the frame at the bottom of the root context's
stack is one of the entry's function, and may write no more than the entry
might at the start. -/
theorem entry_live (reach : R.Reached m) (body : R.prog[0]? = some b) :
    CallScope.Live (bottom (Code.entryStart (P := P) R.code).act) R (Chosen R b) b m := by
  have run := allAgree_of_agreeing returnAgrees R m reach
  induction run with
  | start _ _ =>
    refine ⟨(Code.entryStart (P := P) R.code).act, start_within reach body, ?_, ?_⟩
    · exact ⟨_, rfl, [], StartState.frame R.code, [], rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), rfl,
        0, reach.1.2.2.2.2.2.2.2.2.2.1⟩
    · intro y hy ne
      obtain rfl := List.mem_singleton.mp hy
      exact (ne rfl).elim
  | @step u v src before goes _ _ _ ih =>
    have here : R.At u := OpenStates.reaches_of_agreed before
    have was : R.Reached u := reach.before here goes
    have live := ih was
    have deep : CallScope.Deep (bottom (Code.entryStart (P := P) R.code).act) v.strands := by
      intro y hy
      have fit := ReturnPlaces.callerFit reach (allAgree_of_agreeing returnAgrees R v reach) y (strandAt_some hy).1
      exact List.length_pos_iff.mpr (fit.framed (strandAt_some hy).2)
    cases here.steps goes with
    | shift sh => exact CallScope.shiftStep here live sh deep
    | honest step =>
      cases src with
      | strand s =>
        have byStep : stepBy R.code R.env u s = some v := step
        obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit byStep
        subst eq
        exact CallScope.strandStep (u := n) was body live taken deep
      | host s => exact CallScope.hostStep was live step deep
      | terminate =>
        obtain ⟨_, _, _, strands, _, _, store, _⟩ := stepAt_terminate step
        unfold CallScope.Live CallScope.Fixed at live ⊢
        rw [strands, store]
        exact live

/-! ## The rows -/

/-- A place of the caller's storage that a frame of the root context may write
lies under one the entry may write: down the stack, each frame's writes there
are covered by what the frame below it may write. -/
theorem writes_down (reach : R.Reached m) (lent : CallerAct R ([], 0)) {a : ActId}
    (within : CallScope.Within (Chosen R b) b a m.store) (body : R.prog[0]? = some b) {frames : List (Frame P)}
    {g : Frame P} (act : g.act = a) (point : ∃ j, R.nodeOf g.point = some (0, j)) :
    ∀ (above : List (Frame P)) {holes : List Place} {f : Frame P} {rest : List (Frame P)},
      f :: rest = above ++ [g] → (∀ k ∈ f :: rest, ¬ CallerAct R k.act) →
      R.SuspendedAgree m frames holes f rest → ∀ {q p : Place}, WaitingWrites.Writes R m id f q →
      q.covers p = true → ∀ {x}, p.root = callerRoot x → CallScope.Under (Chosen R b) p := by
  intro above
  induction above with
  | nil =>
    intro holes f rest shape _ _ q p writes cover x _
    obtain ⟨rfl, rfl⟩ := List.cons.inj shape
    obtain ⟨j, point⟩ := point
    obtain ⟨fn', b', point', body', mem⟩ := writes
    simp only [NodeMap.functionAt, point] at point'
    obtain rfl := Option.some.inj point'
    obtain rfl := Option.some.inj (body.symm.trans body')
    have mem : q ∈ writeEntryPlaces m.store b f.act := mem
    obtain ⟨e, he, write, held, root, sel⟩ := writeEntry_iff.mp mem
    rw [act] at root
    obtain ⟨c, hc, over⟩ := within e he write held root q sel
    exact ⟨c, hc, ov_covers_trans over cover⟩
  | cons k above ih =>
    intro holes f rest shape apart agrees q p writes cover x root
    obtain ⟨rfl, tail⟩ := List.cons.inj shape
    cases rest with
    | nil => simp at tail
    | cons y rest =>
      obtain ⟨_, waits, _, agrees⟩ := agrees
      obtain ⟨fn', r, b', state, wait⟩ := WaitingWrites.waits_of reach waits
      have cov := (wait.allows q writes).1
      have here : q.root = .binding ([], 0) x := (ov_covers_iff.mp cover).1.symm.trans root
      unfold coverHeld at cov
      rcases Bool.or_eq_true_iff.mp cov with own | covered
      · simp only [here, beq_iff_eq] at own
        exact (apart y (by simp) (own ▸ lent)).elim
      · obtain ⟨q', hq', over⟩ := List.any_eq_true.mp covered
        exact ih tail (fun z hz => apart z (List.mem_cons_of_mem _ hz)) agrees
          ⟨fn', b', (by simp [NodeMap.functionAt, wait.point]), wait.body, hq'⟩ (ov_covers_trans over cover) root

/-- A binding of the entry's caller is none of a frame's. -/
theorem outer (reach : R.Reached m) (lent : CallerAct R ([], 0)) (mem : st ∈ m.strands) {g : Frame P}
    (hg : g ∈ st.frames) (x : String) : ¬ Outside (.binding g.act x) := by
  rintro ⟨y, eq⟩
  exact ReturnPlaces.outer_binding reach mem hg (.inr ⟨_, y, rfl, lent⟩) x eq.symm

/-- A place of the caller's storage that a row of the root context writes, or
saves for its control, lies under one the entry may write. -/
theorem origin_bound (d : RowDone C P Ty) (root : d.strand = []) (lent : CallerAct d.R ([], 0))
    (body : d.R.prog[0]? = some b) (stack : d.st.frames = d.f :: callers)
    (origin : WriteSource.Origin d.toRowRun p) (at_ : p.root = callerRoot x) :
    CallScope.Under (Chosen d.R b) p := by
  have reach : d.R.Reached d.m := d.toRowContext.reached
  have found := d.running.2.2.1
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some found
  rcases origin with ⟨e, he, writes, q, selected, cover⟩ | ⟨y, own⟩ | ⟨_, _, _, state, _⟩
  · obtain ⟨z, hz, over⟩ := WaitingWrites.entry_writes (d := d) (view := id) ⟨e, he, writes, q, selected, cover⟩
    obtain ⟨a, within, ⟨y, hy, above, g, below, shape, size, _, _, act, point⟩, _⟩ := entry_live reach body
    rw [root] at found
    obtain rfl := Option.some.inj (found.symm.trans hy)
    obtain rfl := List.length_eq_zero_iff.mp size
    rw [stack] at shape
    exact writes_down reach lent within body act point above shape
      (fun k hk => StackOrder.callerAct_apart reach mem (by rw [stack]; exact hk))
      (SharesKept.agrees_top d.history.agree d.running stack d.point d.body d.state).2 hz over at_
  · exact (outer reach lent mem (by rw [stack]; exact List.mem_cons_self) y ⟨x, own.symm.trans at_⟩).elim
  · rw [state] at at_
    cases at_

/-- So does what the row changes there. -/
theorem row_bound (d : RowDone C P Ty) (root : d.strand = []) (lent : CallerAct d.R ([], 0))
    (body : d.R.prog[0]? = some b) (stack : d.st.frames = d.f :: callers) {a : Access}
    (mem : a ∈ RowEvent.accesses d.events) (ne : a.kind ≠ .read) (at_ : a.place.root = callerRoot x) :
    CallScope.Under (Chosen d.R b) a.place := by
  obtain ⟨y, rfl⟩ := SelectionKept.access_of d.toRowRun mem
  by_cases take : y.access.kind = .consume ∧ y.access.updateTarget = false
  · rcases WriteSource.consume_origin d.toRowContext.toInput y take.1 take.2 with
      ⟨z, own⟩ | ⟨pre, op, dest, post, s, prior, events, boundary, k, i, place⟩
    · exact origin_bound d root lent body stack (.own z own) at_
    · rw [place] at at_ ⊢
      obtain ⟨c, hc, over⟩ := origin_bound d root lent body stack
        (WriteSource.take_origin d.toRowContext.toInput events boundary k) (x := x) at_
      obtain ⟨same, path⟩ := ov_covers_iff.mp over
      exact ⟨c, hc, ov_covers_iff.mpr ⟨same, path.trans ⟨[Layout.slots, i], rfl⟩⟩⟩
  · exact origin_bound d root lent body stack
      (WriteSource.write_origin d.toRowContext.toInput y (by simpa [Access.writes] using ne)
        (Access.off_word fun _ eq => by rw [eq] at at_; cases at_)) at_

/-- The places a frame of the root context saved for its return were saved by
the row that called it. -/
theorem saved_bound (reach : R.Reached m) (live : m.ended = none) (lent : CallerAct R ([], 0))
    (body : R.prog[0]? = some b) (found : m.strand? [] = some st) {g : Frame P} {rest : List (Frame P)}
    (stack : st.frames = f :: g :: rest) {d : Place} (hd : d ∈ f.dests) (at_ : d.root = callerRoot x) :
    CallScope.Under (Chosen R b) d := by
  have below := reach.stack live found
  rw [stack, StackBelow] at below
  obtain ⟨_, _, saved, _⟩ := below
  obtain ⟨m₀, s₀, st₀, f₀, store₀, evs₀, entry, args, reach₀, run₀, act, res₀, _, _⟩ := saved
  obtain ⟨callers₀, stack₀⟩ := run₀.2.2.2.2.2
  have home₀ := ExitHistory.frame_ids reach₀ run₀.2.1 (List.mem_of_find?_eq_some run₀.2.2.1) f₀
    (by rw [stack₀]; exact List.mem_cons_self)
  have home := ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some found) g (by rw [stack]; simp)
  obtain rfl : s₀ = [] := by
    rw [← ExitOthers.strand_id run₀.2.2.1, ← home₀, act, home, ExitOthers.strand_id found]
  obtain ⟨fn, j, cb, node, a, out, here⟩ := SharesKept.at_of reach₀ run₀ res₀
  let ran := SharesKept.contextOf reach₀ (allAgree_of_agreeing returnAgrees R m₀ reach₀) run₀ stack₀ res₀ here
  exact origin_bound ran rfl lent body stack₀ (RowEdits.dest_origin ran hd) at_

/-- The places a host call of the root context names are ones its row may
write. -/
theorem named_bound (reach : R.Reached m) (history : R.AgreedRun m) (lent : CallerAct R ([], 0))
    (body : R.prog[0]? = some b) (run : R.Running m [] st f) (stack : st.frames = f :: callers) {name : String}
    {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : P}
    (res : R.result m st f = .ok store evs (.host name args waits dest writes next)) :
    ∀ q ∈ dest :: writes, ∀ x, q.root = callerRoot x → CallScope.Under (Chosen R b) q := by
  intro q hq x at_
  obtain ⟨fn, j, cb, node, a, out, here⟩ := SharesKept.at_of reach run res
  let ran := SharesKept.contextOf reach history run stack res here
  obtain ⟨h⟩ := HostPlaces.host_call ran (show ran.ctl = .host name args waits dest writes next from rfl)
  rcases h.source hq with ⟨e, mem, writes, z, selected, cover⟩ | ⟨y, root, _⟩ | ⟨o, root, _⟩
  · exact origin_bound ran rfl lent body stack (.entry e mem writes z selected cover) at_
  · exact origin_bound ran rfl lent body stack (.own y root) at_
  · rw [root] at at_
    cases at_

/-- The same while the root context waits for the host, from the row that made
the call. -/
theorem host_bound (reach : R.Reached m) (lent : CallerAct R ([], 0)) (body : R.prog[0]? = some b)
    (found : m.strand? [] = some st) {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : st.mode = .host k dest writes next produced) :
    ∀ q ∈ dest :: writes, ∀ x, q.root = callerRoot x → CallScope.Under (Chosen R b) q := by
  obtain ⟨m₀, m₁, s₀, st₀, f₀, callers₀, store₀, evs₀, name, args, d, ws, n, out, made, step, path, eq, _⟩ :=
    HostCalls.hostCall_made reach.1 reach.2.2.1 (List.mem_of_find?_eq_some found) ⟨_, _, _, _, _, mode⟩
  subst eq
  have same : (Mode.host (m₀.counts f₀.origin).hostCalls d ws n out : Mode P) = .host k dest writes next produced :=
    mode
  cases same
  have reach₀ : R.Reached m₀ := reach.passed made.running.1.1 step path
  have home : st₀.id = [] := by
    have named := ExitOthers.strand_id found
    exact named
  obtain rfl : s₀ = [] := (ExitOthers.strand_id made.running.2.2.1).symm.trans home
  exact named_bound reach₀ (allAgree_of_agreeing returnAgrees R m₀ reach₀) lent body made.running made.frames made.row

/-! ## The steps -/

/-- A step a strand owes says nothing of the caller's bindings: it ends an
object's life, releases the state of an object whose life has ended or a
binding of a frame's activation or of one a transfer replaced, or ends such an
activation. -/
theorem owed_apart (h : R.StepFrom m s st m') (lent : CallerAct R ([], 0)) {o : Pending} {tail : List Pending}
    (pending : st.pending = o :: tail) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart Outside e := by
  obtain ⟨reach, agree, found, step, _⟩ := id h
  obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit step
  have live := (stepStrand_next_shape taken).1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have run := allAgree_of_agreeing returnAgrees R m reach
  have home : R.order.home [] = [] := reach.2.2.1.root
  have finished : ∀ (a : ActId) z, R.order.home a.1 = s → st.frames = [] → ¬ Outside (.binding a z) := by
    rintro a z ours none_ ⟨y, eq⟩
    have origin : a.1 = [] := congrArg Prod.fst (Root.binding.inj eq).1
    rw [origin, home] at ours
    exact (ReturnPlaces.callerFit reach run st mem).framed ((ExitOthers.strand_id found).trans ours.symm) none_
  have replaced : ∀ (a : ActId) z, Pending.drop a ∈ st.pending → ExitFacts.replaced R.order st.frames a →
      ¬ Outside (.binding a z) := by
    rintro a z owed left ⟨y, eq⟩
    exact StackOrder.callerAct_not_replaced reach mem owed left ((Root.binding.inj eq).1 ▸ lent)
  have object : ∀ (k : ObjKind) o, ¬ Outside (k.root o) := by
    rintro k o ⟨y, eq⟩
    cases k <;> cases eq
  have origin := pendingHeadOrigin C P Ty R m s st o tail reach live found pending
  cases o with
  | endOfLife o' recv =>
    obtain ⟨m₁, pend, ended, eq⟩ := ConsumeKeeps.endOfLife_step_shape step found pending
    cases recv with
    | none =>
      obtain ⟨new, grows, inert⟩ := (ConsumeKeeps.endOfLife_shape ended).1.trace agree.1
      exact ⟨new, by rw [eq]; exact grows, fun e he =>
        OwedRetire.evApart_of_harmless (d := .frozen o') (.inl (inert e he)) (object .frozen o')⟩
    | some d =>
      have due : ExitFacts.lifeReceiver R st.frames (some d) tail := origin
      rcases due with none_ | ⟨f, callers, _, to, stack, _, x, _, _, _, _, _, rfl, _⟩
      · cases none_
      obtain rfl := Option.some.inj to
      obtain ⟨ob, _, _, _, _, _, traced⟩ := ConsumeKeeps.life_shape ended
      obtain ⟨evs, a, grows, kinds⟩ := traced agree.1
      refine ⟨evs ++ [⟨s, .access { kind := .write, place := Place.binding f.act x }, a, false⟩], ?_, fun e he => ?_⟩
      · rw [show m'.trace = m₁.trace by rw [eq]; rfl, grows]
        apply Array.ext'
        simp
      rcases List.mem_append.mp he with he | he
      · have kind := List.mem_map_of_mem (f := fun e : Event => e.kind) he
        rw [kinds] at kind
        simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
        refine OwedRetire.evApart_of_harmless (d := ob.kind.root o') ?_ (object _ _)
        rcases kind with kind | kind
        · exact .inl (by rw [kind]; trivial)
        · exact .inr (by rw [kind]; exact ⟨rfl, rfl, rfl⟩)
      · rw [List.mem_singleton.mp he]
        refine ⟨fun _ _ _ e => (by cases e), fun w e _ => ?_, fun _ e => (by cases e),
          fun _ e => (by cases e), fun _ e => (by cases e)⟩
        have e : EvKind.access { kind := .write, place := Place.binding f.act x } = .access w := e
        cases e
        exact outer reach lent mem (by rw [stack]; exact List.mem_cons_self) x
  | release q walk =>
    obtain ⟨_, _, _, released, eq⟩ := ConsumeKeeps.release_step_shape step found pending
    obtain ⟨_, _, ext, _⟩ := ConsumeKeeps.release_shape released
    obtain ⟨new, grows, harmless⟩ := ext.trace agree.1
    refine ⟨new, by rw [eq]; exact grows, fun e he => OwedRetire.evApart_of_harmless (harmless e he) ?_⟩
    rcases origin with ⟨k, o', rfl⟩ | ⟨f, callers, stack, z, root, _⟩ | ⟨a, none_, ours, rfl, _⟩ |
      ⟨a, x, left, _, root, _, _, _, last⟩
    · exact object k o'
    · rw [root]
      exact outer reach lent mem (by rw [stack]; exact List.mem_cons_self) z
    · exact finished a _ ours none_
    · rw [root]
      exact replaced a x (by rw [pending]; exact List.mem_cons_of_mem _ (List.mem_of_getLast? last)) left
  | drop a =>
    obtain ⟨_, _, _, _, _, eq⟩ := OwedRetire.drop_step_shape step found pending
    obtain ⟨new, grows, ends⟩ := ExitSeparate.emit_new m s (activationEnd m a) agree.1
    refine ⟨new, by rw [eq]; exact grows, fun e he => ?_⟩
    obtain ⟨roots, kind, named⟩ := OwedRetire.activationEnd_own (ends e he)
    refine ExitOthers.evApart_scopeEnd kind fun z hz => ?_
    obtain ⟨name, rfl⟩ := named z hz
    rcases origin.1 with none_ | left
    · exact finished a name origin.2.1 none_
    · exact replaced a name (by rw [pending]; exact List.mem_cons_self) left

/-- The control of a row, but for a return to a waiting frame and for a host
call, names no binding of the caller. -/
private theorem control_unread (h : R.StepFrom m s st m') (lent : CallerAct R ([], 0)) (pending : st.pending = [])
    (mode : st.mode = .run) (stack : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl)
    (goes : ∀ r, ctl = .ret r → callers = [])
    (calls : ∀ name args waits d ws next, ctl ≠ .host name args waits d ws next) :
    Quiet.Unread Outside (m.afterRow s store evs) f callers ctl := by
  obtain ⟨reach, _, found, _, _⟩ := id h
  have run := SharesKept.running_of h pending mode stack
  obtain ⟨_, passed, given, handed, _⟩ := OtherStrands.row_keeps h run stack res
  have own : ∀ x, ¬ Outside (.binding f.act x) :=
    outer reach lent (List.mem_of_find?_eq_some found) (by rw [stack]; exact List.mem_cons_self)
  obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of reach run res
  have control := here.control
  constructor
  · exact fun _ _ => own
  · exact fun _ _ _ _ x _ => own x
  · rintro x ⟨y, eq⟩
    rw [Machine.afterRow_counts] at eq
    exact Nat.ne_of_gt (reach.2.2.1.inv.first f.origin) (congrArg Prod.snd (Root.binding.inj eq).1)
  · rintro entry args dest n walk _ x ⟨y, eq⟩
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) (congrArg Prod.fst (Root.binding.inj eq).1)
  · rintro kind ⟨y, eq⟩
    cases kind <;> cases eq
  · rintro kind walk v d n rfl
    obtain ⟨x, _, _, _, rfl, _⟩ := WaitingCreate.destination reach run res
    exact own x
  · rintro o d n rfl
    obtain ⟨x, p, last, rfl⟩ := OtherStrands.share_own control
    exact own x
  · rintro handle dest n rfl
    obtain ⟨_, y, last, eq, _⟩ := controlMatches_close control
    exact ⟨y, eq, own y⟩
  · exact fun r eq some_ => (some_ (goes r eq)).elim
  · exact passed
  · exact given
  · exact handed
  · rintro d n rfl
    obtain ⟨x, _, last, rfl, _⟩ := controlMatches_input control
    exact own x
  · exact fun name args waits d ws next eq => (calls name args waits d ws next eq).elim

/-- A step of the root context that owes nothing writes in the caller's
storage only under what the entry may write, and ends no binding there. -/
theorem own_bounded (h : R.StepFrom m [] st m') (lent : CallerAct R ([], 0)) (body : R.prog[0]? = some b)
    (pending : st.pending = []) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, Bounded R b e := by
  obtain ⟨reach, _, found, step, _, history, _⟩ := id h
  obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (found.symm.trans found')
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  have recording := ExitHistory.recording reach
  have calm : Quiet Outside m n →
      ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, Bounded R b e := by
    intro quiet
    obtain ⟨new, grows, apart⟩ := quiet.events
    exact ⟨new, by rw [eq]; exact grows, fun e he => .of_apart (apart e he).1⟩
  rcases shape.mode with mode | ⟨f, below, ids, nx, stack, join, joins⟩ |
      ⟨f, below, o', hd', seen', nx, stack, atomic, _, _⟩ | ⟨f, below, k, dest, writes, produced, stack, host⟩
  · obtain ⟨f, callers, store, evs, ctl, stack, res⟩ := row_of_stepFrom h pending mode
    have run := SharesKept.running_of h pending mode stack
    obtain ⟨n', e', control, eq'⟩ := rowStep_of_stepFrom h pending mode stack res
    obtain ⟨fn, j, cb, node, a, out, here⟩ := SharesKept.at_of reach run res
    have kind := controlMatches_realizable here.control
    have quiet : Quiet Outside (m.afterRow [] store evs) (m.afterRow [] store evs) :=
      .refl ((Machine.afterRow_record _ _ _ _).trans recording)
    have own : ∀ x, ¬ Outside (.binding f.act x) :=
      outer reach lent mem (by rw [stack]; exact List.mem_cons_self)
    obtain ⟨first, grows, rows⟩ := ExitSeparate.afterRow_new m [] store evs recording
    have row : ∀ e ∈ first, Bounded R b e := by
      intro e he
      obtain ⟨ev, mem, kind⟩ := rows e he
      refine ⟨fun x is ne y root => ?_, fun rs is => by rw [kind] at is; cases ev <;> cases is⟩
      have mem : x ∈ RowEvent.accesses evs := by
        rw [kind] at is
        cases ev with
        | access y v =>
          cases is
          exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩
        | refBind => cases is
      exact row_bound (SharesKept.contextOf reach history run stack res here) rfl lent body stack mem ne root
    have joined : (∃ new : List Event, n'.trace = (m.afterRow [] store evs).trace ++ new.toArray ∧
        ∀ e ∈ new, Bounded R b e) →
        ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, Bounded R b e := by
      rintro ⟨second, more, rest⟩
      refine ⟨first ++ second, ?_, fun e he => ?_⟩
      · rw [eq']
        show n'.trace = _
        rw [more, grows, Array.append_assoc]
        simp
      · exact (List.mem_append.mp he).elim (row e) (rest e)
    apply joined
    have vals := HostCalls.supplied_counts (funext (Machine.afterRow_counts m [] store evs))
      (HostCalls.supplied_at reach.1 run going res)
    by_cases returns : ∃ r, ctl = .ret r ∧ callers ≠ []
    · obtain ⟨r, rfl, some_⟩ := returns
      cases callers with
      | nil => exact (some_ rfl).elim
      | cons z zs =>
        obtain ⟨u, ended, new, after, writes⟩ := quiet.returned_writes
          (st := { st with steps := st.steps + 1, frames := f :: z :: zs }) shape.redirect own control
        obtain ⟨old, before, apart⟩ := ended.events
        refine ⟨old ++ new, by rw [after, before, Array.append_assoc]; simp, fun e he => ?_⟩
        rcases List.mem_append.mp he with he | he
        · exact .of_apart (apart e he).1
        · obtain ⟨d, hd, kind⟩ := writes e he
          exact .of_only (.inr ⟨d, hd, kind⟩) fun q hq x at_ => saved_bound reach live lent body found stack hq at_
    by_cases completes : ∃ next, ctl = .atomicEnd next
    · obtain ⟨next, rfl⟩ := completes
      simp only [applyControl] at control
      split at control
      · rename_i done
        cases control
        obtain ⟨new, after, apart⟩ := Quiet.completed_events (Z := Outside) quiet.record
          (fun o _ => by rintro ⟨_, no⟩; cases no) done
        exact ⟨new, after, fun e he => .of_apart (apart e he)⟩
      · cases control
    by_cases calls : ∃ name args waits d ws next, ctl = .host name args waits d ws next
    · obtain ⟨name, args, waits, d, ws, next, rfl⟩ := calls
      obtain ⟨new, after, all⟩ := (Quiet.Adds.host (Z := Outside)
        (st := { st with steps := st.steps + 1, frames := f :: callers }) quiet.record shape.redirect vals
        control).events
      exact ⟨new, after, fun e he => .of_only (all e he) (named_bound reach history lent body run stack res)⟩
    have un := control_unread h lent pending mode stack res
      (fun r eq => Classical.byContradiction fun some_ => returns ⟨r, eq, some_⟩)
      fun name args waits d ws next eq => calls ⟨name, args, waits, d, ws, next, eq⟩
    obtain ⟨new, after, apart⟩ := (quiet.control
      (st := { st with steps := st.steps + 1, frames := f :: callers }) kind shape.redirect un vals
      (fun next eq => (completes ⟨next, eq⟩).elim) control).events
    exact ⟨new, after, fun e he => .of_apart (apart e he).1⟩
  · refine calm (OtherStrands.joining_apart reach found join pending joins (fun x _ => ?_) ?_ taken)
    · exact outer reach lent mem (by rw [stack]; exact List.mem_cons_self) x
    · rintro i hi x ⟨y, named⟩
      have eq : i = [] := congrArg Prod.fst (Root.binding.inj named).1
      have done := Hold.joining_done live found going supplied pending join taken
      have waits := List.find?_eq_none.mp (show ids.find? _ = none from done) i hi
      rw [eq] at waits
      simp only [found] at waits
      have completed : st.completed = true := by simpa using waits
      rw [going] at completed
      cases completed
  · refine calm ?_
    simp only [stepStrand, live, found, going, supplied, pending, atomic, Bool.false_eq_true, ↓reduceIte] at taken
    exact (Quiet.refl recording).guarded taken
  · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem host
    obtain ⟨v, m₁, out, wrote, rfl⟩ := HostCalls.resume_step live found going supplied pending host taken
    have plain : v.targets = none := by
      rcases given with none' | some'
      · rw [none'] at out
        cases out
      · rw [some'] at out
        cases out
        exact (HostCalls.host_pairs (at' := st.reached) vals).1
    obtain ⟨new, after, all⟩ :=
      (Quiet.Adds.resumed (Z := Outside) (writes := []) recording shape.redirect plain wrote).events
    refine ⟨new, by rw [eq]; exact after, fun e he => .of_only (all e he) fun q hq => ?_⟩
    obtain rfl := List.mem_singleton.mp hq
    exact host_bound reach lent body found host _ List.mem_cons_self

/-- The root context has a frame, and reads the caller's bindings. -/
private theorem root_context (reach : R.Reached m) :
    ∃ y, m.strand? [] = some y ∧ y.frames ≠ [] := by
  obtain ⟨b, body⟩ : ∃ b, R.prog[0]? = some b := by
    obtain ⟨b, body, _⟩ := reach.2.2.2.2.2
    exact ⟨b, body⟩
  obtain ⟨_, _, ⟨y, there, above, g, below, frames, _⟩, _⟩ := entry_live reach body
  exact ⟨y, there, by rw [frames]; simp⟩

private theorem readable {holding : List ObjId} (reach : R.Reached m) {e : Event}
    (h : EvApart (Readable R.order.home [] holding) e) : EvApart Outside e := by
  have reads : ∀ {r}, Outside r → Readable R.order.home [] holding r := by
    rintro r ⟨x, rfl⟩
    exact reach.2.2.1.root
  exact ⟨fun r ts b kind out => h.1 r ts b kind (reads out), fun a kind ne out => h.2.1 a kind ne (reads out),
    fun rs kind r hr out => h.2.2.1 rs kind r hr (reads out),
    fun o kind out => h.2.2.2.1 o kind (reads out),
    fun b kind r hr out => h.2.2.2.2 b kind r hr (reads out)⟩

/-- Each event of one step is bounded so. -/
theorem step_bounded (after : R.Reached m') {src : StepSource} (here : R.At m) (goes : R.Goes m src m')
    (lent : CallerAct R ([], 0)) (body : R.prog[0]? = some b) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, Bounded R b e := by
  have reach : R.Reached m := after.before here goes
  have run := allAgree_of_agreeing returnAgrees R m reach
  have recording := ExitHistory.recording reach
  obtain ⟨y, there, busy⟩ := root_context reach
  cases here.steps goes with
  | shift sh =>
    obtain ⟨new, grows, apart⟩ := (OtherStrands.shift_quiet_of (Z := Outside) here sh (by
      rintro t changes x ⟨z, eq⟩
      have none_ : t.1 = [] := congrArg Prod.fst (Root.binding.inj eq).1
      rcases changes.2.2 with rfl | ⟨rfl, gone⟩
      · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) none_
      · have none_ : sh.f.origin = [] := none_
        have home := gone.home
        rw [none_, here.root] at home
        exact gone.member (none_.trans home))).events
    exact ⟨new, grows, fun e he => .of_apart (apart e he).1⟩
  | honest step =>
    cases src with
    | strand s =>
      have byStep : stepBy R.code R.env m s = some m' := step
      obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
      obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
      have h : R.StepFrom m s st m' :=
        ⟨reach, run.agree, found, byStep, run.share, run, after.edge here goes, goes⟩
      cases pending : st.pending with
      | cons o tail =>
        obtain ⟨new, grows, apart⟩ := owed_apart h lent pending
        exact ⟨new, grows, fun e he => .of_apart (apart e he)⟩
      | nil =>
        by_cases root : [] = s
        · subst root
          exact own_bounded h lent body pending
        · obtain ⟨new, grows, apart⟩ := (OtherStrands.step_quiet h pending root there busy).events
          exact ⟨new, grows, fun e he => .of_apart (readable reach (apart e he).1)⟩
    | host s =>
      by_cases root : [] = s
      · subst root
        obtain ⟨st, k, dest, writes, next, n, _, found, _, mode, made, rfl⟩ := stepAt_host step
        have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
        obtain ⟨vals, _⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode
        have straight := ((reached_strands reach.1 reach.2.2.1).2.2 st mem).redirect
        obtain ⟨new, grows, all⟩ := (Quiet.Adds.produced (Z := Outside) (dest := dest) recording straight
          (HostCalls.host_pairs vals).2 made).events
        exact ⟨new, grows, fun e he => .of_only (all e he) (host_bound reach lent body found mode)⟩
      · obtain ⟨new, grows, apart⟩ := (OtherStrands.production_quiet reach recording step root there).events
        exact ⟨new, grows, fun e he => .of_apart (readable reach (apart e he).1)⟩
    | terminate =>
      obtain ⟨status, _, _, _, _, _, _, trace⟩ := stepAt_terminate step
      refine ⟨[_], trace recording, fun e he => ?_⟩
      rw [List.mem_singleton.mp he]
      constructor <;> intros <;> contradiction

/-- Every write a run makes in the storage of the entry's caller lies under a
place the entry's row may write through the arguments of the start, and no
event of the run ends a binding there. The run may make self-tail calls and
owe the ends of the activations they replace. -/
theorem caller_events (reach : R.Reached m) (body : R.prog[0]? = some b) (lent : CallerAct R ([], 0)) :
    ∃ new : List Event, m.trace = (Machine.start R.code : Machine P).trace ++ new.toArray ∧
      ∀ e ∈ new, Bounded R b e := by
  have run := allAgree_of_agreeing returnAgrees R m reach
  induction run with
  | start _ _ => exact ⟨[], by simp, fun _ h => nomatch h⟩
  | @step u v src before goes _ _ _ ih =>
    have here : R.At u := OpenStates.reaches_of_agreed before
    obtain ⟨first, grows, old⟩ := ih (reach.before here goes)
    obtain ⟨second, more, new⟩ := step_bounded reach here goes lent body
    exact ⟨first ++ second, by rw [more, grows, Array.append_assoc]; simp,
      fun e he => (List.mem_append.mp he).elim (old e) (new e)⟩

end CallerWrites
end Kernel
