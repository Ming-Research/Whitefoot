module

public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.OwnProofs.CallerShaped
public import Whitefoot.OwnProofs.HostPlaces
public import Whitefoot.OwnProofs.OtherRoots
public import Whitefoot.OwnProofs.UpdateReturn
public import Whitefoot.OwnProofs.PlaceConditions

/-!
# The places outside every frame that frames write on their return

A call of an atomic update may leave a hole in the state of the object its
strand holds: the update consumes its target, or reads it where its type has
copy, and the return of the frame it called writes the result there [OP-12].
A reference parameter of the entry likewise gives such a call a place in the
storage of the entry's caller, which no frame runs either (`Outer`,
`CallerShaped.lean`).
At every machine of an agreed run each such place holds nothing whose release
does work, and lies apart from the places the frames above it write on their
own returns (`Vacant`, `returnPlaces`). So a return to such a place
overwrites no handle (`return_quiet`), and the result it writes stays out of
the places older frames still wait for.

The places are found empty at their call (`RowOwners.dest_holds`). A later row
of the same strand writes no place that overlaps one of them
(`outer_apart`), since the waiting check separates what the frame above may
write from the places it returns to; the same separation puts a new call's
place apart from the older ones (`call_apart`). No other strand writes a state
the strand holds, or a binding of a strand's activations. The places a host
call names, for its outcome and for what the host writes, are apart from them
too (`call_clear`), and stay so while the strand waits for the host
(`waiting_clear`).
-/

@[expose] public section


namespace Kernel
namespace ReturnPlaces

open ExitFacts BinderSet Pr Strands ControlSame Hold OpenStates

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-- What a stack keeps of the places its frames write on their return: a place
outside every frame is quiet and apart from the places of the frames above it, and the
frame the strand began with returns to none. -/
structure Vacant (R : SeqRun C P Ty) (s : Store) (frames : List (Frame P)) : Prop where
  quiet : ∀ k ∈ frames, ∀ q ∈ k.dests, Outer R q.root → Quiet s q
  apart : frames.Pairwise fun above g => ∀ d ∈ above.dests, ∀ q ∈ g.dests, Outer R q.root →
    d.overlaps q = false
  bottom : ∀ k, frames.getLast? = some k → k.dests = []

theorem quiet_same {s s' : Store} {q : Place} (same : RootKept.Same q.root s s') (h : Quiet s q) : Quiet s' q := by
  intro v value
  rw [StateProof.get?_of_same_root q same] at value
  exact h v value

omit [DecidableEq Ty] in
theorem vacant_same {s s' : Store} {frames : List (Frame P)}
    (same : ∀ k ∈ frames, ∀ q ∈ k.dests, Outer R q.root → RootKept.Same q.root s s')
    (h : Vacant R s frames) : Vacant R s' frames where
  quiet k hk q hq out := quiet_same (same k hk q hq out) (h.quiet k hk q hq out)
  apart := h.apart
  bottom := h.bottom

omit [DecidableEq Ty] in
theorem vacant_nil (s : Store) : Vacant R s [] where
  quiet _ hk := by cases hk
  apart := .nil
  bottom _ h := by cases h

omit [DecidableEq Ty] in
/-- Another frame for the head, of the same saved places. -/
theorem vacant_head {s : Store} {f f' : Frame P} {callers : List (Frame P)} (dests : f'.dests = f.dests)
    (h : Vacant R s (f :: callers)) : Vacant R s (f' :: callers) where
  quiet k hk q hq := by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h.quiet f List.mem_cons_self q (dests ▸ hq)
    · exact h.quiet k (List.mem_cons_of_mem _ hk) q hq
  apart := by
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h.apart
    refine List.pairwise_cons.mpr ⟨fun g hg d hd => head g hg d (dests ▸ hd), tail⟩
  bottom k last := by
    cases callers with
    | nil =>
      obtain rfl : f' = k := by simpa using last
      rw [dests]
      exact h.bottom f rfl
    | cons g rest =>
      rw [List.getLast?_cons_cons] at last
      exact h.bottom k (by rw [List.getLast?_cons_cons]; exact last)

omit [DecidableEq Ty] in
/-- A frame that returns to a place has a caller. -/
theorem caller_of {s : Store} {frames : List (Frame P)} (h : Vacant R s frames) {k : Frame P} (hk : k ∈ frames)
    {q : Place} (hq : q ∈ k.dests) : ∃ younger g rest, frames = younger ++ k :: g :: rest := by
  obtain ⟨younger, older, split⟩ := List.append_of_mem hk
  cases older with
  | nil =>
    have none_ := h.bottom k (by rw [split]; simp)
    rw [none_] at hq
    cases hq
  | cons g rest => exact ⟨younger, g, rest, split⟩

/-! ## A row -/

/-- No write of the row overlaps a place outside every frame that a frame of the
stack writes on its return, and a frame below that one has the state such a
place is in open. -/
theorem outer_apart (d : RowDone C P Ty) {callers younger rest : List (Frame P)} {above g : Frame P}
    (stack : d.st.frames = d.f :: callers) (split : d.st.frames = younger ++ above :: g :: rest) {q : Place}
    (hq : q ∈ above.dests) (out : Outer d.R q.root) : (WaitingKept.limits d).apart q ∧
      ∀ o, q.root = .state o → ∃ x ∈ callers, StateHeld.Opened d.R x := by
  have waiting := (OpenStates.running_agrees d.history d.running stack).2
  have suffix : (above :: g :: rest) <:+ d.st.frames := ⟨younger, split.symm⟩
  obtain ⟨_, _, b, _, here, _⟩ := UpdateReturn.callers_here stack waiting suffix
  obtain ⟨_, _, _, _, _, _, position⟩ :=
    pending_of_suspended callers [] d.f waiting younger above g rest (stack.symm.trans split) q hq
  have foot := WaitingWrites.dest_foot d.reached d.running suffix hq (pending_unfrozen position) (Bool.and_eq_true_iff.mp position).1
  have below : ∀ o, q.root = .state o → ∃ x ∈ callers, StateHeld.Opened d.R x := by
    intro o root
    have there := foot
    rw [root] at there
    obtain ⟨x, hx, opened⟩ := there
    exact ⟨x, here.low x hx, opened⟩
  refine ⟨?_, below⟩
  have prot : q ∈ protectedDest d.R.tc b g.act above.dests := by
    by_cases h : q ∈ protectedDest d.R.tc b g.act above.dests
    · exact h
    · obtain ⟨x, u, rfl, _⟩ := WaitingKept.unprotected hq h
      exact (outer_binding d.reached (List.mem_of_find?_eq_some d.running.2.2.1)
        (suffix.subset (List.mem_cons_of_mem _ List.mem_cons_self)) out x rfl).elim
  refine ⟨here.outside foot, fun p entry _ => ?_⟩
  rcases here.apart p entry with ⟨w, hw, cover⟩ | off
  · have no := List.all_eq_true.mp (here.waits.allows w hw).2.2 q prot
    have no := ov_apart_of_covers (by simpa using no) (ov_covers_refl q) cover
    unfold Place.overlaps at no ⊢
    rw [Bool.or_comm]
    exact no
  · exact ov_overlaps_of_root fun same => off (by rw [same]; exact foot)

/-- The place a call returns to is apart from a place outside every frame that
no write of its row overlaps. -/
theorem call_apart (d : RowDone C P Ty) {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests resume) {q z : Place} (hq : q ∈ dests)
    (away : (WaitingKept.limits d).apart z) (out : Outer d.R z.root) : q.overlaps z = false := by
  by_cases same : q.root = z.root
  case neg => exact ov_overlaps_of_root same
  have own : ∀ y, z.root ≠ .binding d.f.act y := by
    obtain ⟨_, _, _, _, _, callers, stack⟩ := d.running
    exact outer_binding d.reached (List.mem_of_find?_eq_some d.running.2.2.1)
      (by rw [stack]; exact List.mem_cons_self) out
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  rcases RowOwners.pending_shape acts.2 (q := q) (by rw [ctl]; exact hq) with
    ⟨_, y, _, _, rfl⟩ | ⟨p, f', args', ws, last, _, hit⟩
  · exact (own y same.symm).elim
  obtain ⟨l, hl, both⟩ := List.any_eq_true.mp hit
  have stored := (Bool.and_eq_true_iff.mp both).2
  obtain ⟨_, _, _, _, _, covered, _⟩ := d.reached.1
  have all := RowOwners.evs_check _ (Bool.and_eq_true_iff.mp covered).2 d.body d.atNode
    (Realized.ins_of_stateAt d.body d.state) (StructuralRow.split_last last)
  have under : underRow d.context.tc d.context.proves d.context.body.row true l = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 l hl
  have nd : l.known.hasDeref = false := by
    have h := under
    unfold underRow at h
    simpa using (Bool.and_eq_true_iff.mp h).1
  have kept : CallScope.EntriesFrom d.m.store d.store d.f.act :=
    CallScope.EntriesFrom.row d.reached d.running d.ran _
  have entries : ∀ name, l.known.root = .refParam name →
      rootSel d.store d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
    intro name root
    obtain ⟨r, hr, _⟩ := storedRoot nd stored
    rw [root] at hr
    cases held : d.store.root? (.binding d.f.act (entryName name)) with
    | none =>
      simp only [rootSel, held] at hr
      exact absurd hr ov_reach_none
    | some v =>
      cases v with
      | owned v =>
        simp only [rootSel, held] at hr
        exact absurd hr ov_reach_none
      | ref x => simp only [rootSel, held, kept name _ _ held rfl]
      | range x es => simp only [rootSel, held, kept name _ _ held rfl]
  rcases WriteSource.location_source d.toRowRun under stored entries with
    ⟨e, mem, writes, w, hw, cover⟩ | ⟨y, _, root⟩ | ⟨y, o', known, root, ks, bound⟩
  · exact away.2 q ⟨e, mem, writes, w, hw, cover⟩ fun c h => by
      rw [same] at h
      rcases out with ⟨_, eq⟩ | ⟨_, _, eq, _⟩ <;> (rw [h] at eq; cases eq)
  · exact (own _ (same.symm.trans root)).elim
  · exfalso
    have good := RowBinding.state_good (d := d.toRowRun) (List.dropLast_prefix d.node.evs)
    rw [(d.toRowRun.capturePositions d.node.evs.dropLast).2.2.1] at good
    have binder : y ∈ d.b.atomicBinders :=
      good.resolve_root (p := p) (fun z eq =>
        (RowOperands.place_not_state d.toRowRun (Ev.mem_of_getLast? last) (by simp [Ev.places]) z eq).elim) hl y
        ((Joins.known_root l).symm.trans known)
    have noBegin : ∀ (z : String) (p : RPlace Ty) (g : AtomicHead Ty), Ev.atomicBegin z p g ∉ d.node.evs := by
      intro z p' g mem
      rw [d.toRowRun.atomic_only mem] at last
      cases last
    exact away.1.statement y binder o' ks (WriteSource.binder_start d.toRowRun binder noBegin d.finalBoundary bound)
      (same.symm.trans root)

section Row

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

omit [DecidableEq Ty] in
/-- A row whose writes are apart from a place keeps what it holds. -/
theorem value_kept (res : R.result m st f = .ok store evs ctl) {q : Place}
    (apart : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → a.place.overlaps q = false) :
    store.get? q = m.store.get? q := by
  refine execRow_induction st.reach (Code.rowAt R.code f.point f.act) m.store store evs ctl res
    (fun t _ => t.get? q = m.store.get? q) rfl ?_
  intro row t acc a added next v _ move run ih
  have mem : a ∈ RowEvent.accesses evs := by
    obtain ⟨more, eq⟩ := own_execRow_extends _ next v (acc ++ added) store evs ctl run
    have one : RowEvent.accesses added = [a] := move.one_access
    rw [eq]
    unfold RowEvent.accesses at one ⊢
    rw [List.filterMap_append, List.filterMap_append, one]
    simp
  rcases move.storeEffect with ⟨rfl, _⟩ | ⟨w, put, written, _⟩
  · exact ih
  · exact (StateProof.get?_put_apart put (apart a mem written)).trans ih

/-- No write of a row of a library body overlaps a place outside every frame
that a frame of the stack writes on its return. -/
theorem library_apart (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (library : R.SuppliedRow m st f)
    (res : R.result m st f = .ok store evs ctl) {younger rest : List (Frame P)} {above g : Frame P}
    (split : st.frames = younger ++ above :: g :: rest) {q : Place} (hq : q ∈ above.dests) (out : Outer R q.root)
    {a : Access} (mem : a ∈ RowEvent.accesses evs) (written : a.kind ≠ .read) : a.place.overlaps q = false := by
  have strand := List.mem_of_find?_eq_some running.2.2.1
  have suffix : (above :: g :: rest) <:+ st.frames := ⟨younger, split.symm⟩
  have low : (above :: g :: rest) <:+ (f :: callers) := by
    rw [← stack]
    exact suffix
  rcases library.under res mem written with ⟨x, root⟩ | ⟨fn, b, at_, body, w, hw, cover⟩
  · exact ov_overlaps_of_root fun same =>
      outer_binding reach strand (by rw [stack]; exact List.mem_cons_self) out x (same.symm.trans root)
  have waiting := (OpenStates.running_agrees run running stack).2
  have order := WaitingWrites.order_of reach running.2.1 running.2.2.1
  obtain ⟨_, _, _, _, _, _, position⟩ :=
    pending_of_suspended callers [] f waiting younger above g rest (stack.symm.trans split) q hq
  have foot := WaitingWrites.dest_foot reach running suffix hq (pending_unfrozen position) (Bool.and_eq_true_iff.mp position).1
  obtain ⟨⟨_, _, body', _, waits⟩, place⟩ := WaitingWrites.stack_below (p := a.place) reach callers [] f waiting
    (by rw [← stack]; exact order) (.inl ⟨w, ⟨fn, b, at_, body, hw⟩, cover⟩) low
  have prot : q ∈ protectedDest R.tc body' g.act above.dests := by
    by_cases h : q ∈ protectedDest R.tc body' g.act above.dests
    · exact h
    · obtain ⟨x, u, rfl, _⟩ := WaitingKept.unprotected hq h
      exact (outer_binding reach strand (suffix.subset (List.mem_cons_of_mem _ List.mem_cons_self)) out x rfl).elim
  rcases place with ⟨w, hw, cover⟩ | off
  · have no := List.all_eq_true.mp (waits.allows w hw).2.2 q prot
    have no := ov_apart_of_covers (by simpa using no) (ov_covers_refl q) cover
    unfold Place.overlaps at no ⊢
    rw [Bool.or_comm]
    exact no
  · exact ov_overlaps_of_root fun same => off (by rw [same]; exact foot)

/-- After a row the places outside every frame that the frames of its strand write on
their return are still quiet, and a call's own places are apart from them. -/
theorem row_vacant (reach : R.Reached m) (run : R.AgreedRun m) (old : Vacant R m.store st.frames)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) :
    Vacant R store st.frames ∧
      ∀ entry args dests resume, ctl = .call entry args dests resume → ∀ d ∈ dests,
        (Outer R d.root → Quiet store d) ∧
        ∀ k ∈ st.frames, ∀ q ∈ k.dests, Outer R q.root → d.overlaps q = false := by
  rcases row_facts_cases reach running res with ⟨fn, j, b, node, rf⟩ | library
  case inr =>
    refine ⟨⟨fun k hk q hq out => ?_, old.apart, old.bottom⟩, fun entry args dests resume eq => ?_⟩
    · intro v value
      obtain ⟨younger, g, rest, split⟩ := caller_of old hk hq
      rw [value_kept res fun a mem written =>
        library_apart reach run running stack library res split hq out mem written] at value
      exact old.quiet k hk q hq out v value
    · have control := library.control res
      rw [eq] at control
      exact (Bool.false_ne_true control).elim
  have exec := res
  unfold Realized.result at exec
  obtain ⟨agrees, _⟩ := OpenStates.running_agrees run running stack
  obtain ⟨fn', j', b', a, point, body, state, agree⟩ := agrees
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
  have away : ∀ k ∈ st.frames, ∀ q ∈ k.dests, Outer R q.root → (WaitingKept.limits d).apart q := by
    intro k hk q hq out
    obtain ⟨younger, g, rest, split⟩ := caller_of old hk hq
    exact (outer_apart d stack split hq out).1
  refine ⟨⟨fun k hk q hq out => ?_, old.apart, old.bottom⟩, ?_⟩
  · intro v value
    have value : d.store.get? q = some v := value
    rw [(WaitingKept.chain d).value (away k hk q hq out)] at value
    exact old.quiet k hk q hq out v value
  · intro entry args dests resume eq z hz
    refine ⟨fun out v value => ?_, fun k hk q hq out => call_apart d eq hz (away k hk q hq out) out⟩
    have hz' : z ∈ d.ctl.pendingDest := by
      show z ∈ ctl.pendingDest
      rw [eq]
      exact hz
    have value : d.store.get? z = some v := value
    rcases RowOwners.dest_holds d hz' with ⟨y, own⟩ | empty | ⟨_, _, copied⟩
    · exact (outer_binding reach (List.mem_of_find?_eq_some running.2.2.1)
        (by rw [stack]; exact List.mem_cons_self) out y (congrArg Place.root own)).elim
    · rw [empty] at value
      cases value
    · cases v with
      | ref | range => rfl
      | owned v => exact (copied.value v value).2

omit [DecidableEq Ty] in
/-- A root outside every frame that frames write on their return is in no
frozen value. -/
theorem Outer.unfrozen {r : Root} (out : Outer R r) : r.isFrozen = false := by
  rcases out with ⟨o, rfl⟩ | ⟨a, x, rfl, _⟩ <;> rfl

/-- A strand reads each place outside frozen values a frame of it writes on its return. -/
theorem dest_read (reach : R.Reached m) (live : m.ended = none) {y : Strand P} (hy : y ∈ m.strands) {k : Frame P}
    (hk : k ∈ y.frames) {q : Place} (hq : q ∈ k.dests) (nf : q.root.isFrozen = false) :
    StrandLocal.Readable R.order.home y.id y.holding q.root :=
  ExitOthers.dests_readable stateRootsHeld reach live
    (strand?_of_nodup (reached_inv1 reach.1 reach.2.2.1).1.1 hy) k hk q hq nf

/-- Two strands read no root outside every frame both. -/
theorem read_apart (reach : R.Reached m) {y z : Strand P} (hy : y ∈ m.strands) (hz : z ∈ m.strands)
    (ne : y.id ≠ z.id) {r : Root} (out : Outer R r) (ry : StrandLocal.Readable R.order.home y.id y.holding r)
    (rz : StrandLocal.Readable R.order.home z.id z.holding r) : False := by
  have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
  rcases out with ⟨o, rfl⟩ | ⟨a, x, rfl, _⟩
  · exact holdingsDisjoint reach ne (strand?_of_nodup nd hz) (strand?_of_nodup nd hy) o rz ry
  · exact ne ((show R.order.home a.1 = y.id from ry).symm.trans rz)

end Row

/-! ## The control of a row -/

/-- Writes to places apart from `q` keep what it holds. -/
theorem writePairs_get {s : StrandId} {holding : List ObjId} {q : Place} :
    ∀ (ws : List (Place × Held)) {m m' : Machine P}, writePairs m s holding ws = .ok m' →
      (∀ w ∈ ws, w.1.overlaps q = false) → m'.store.get? q = m.store.get? q
  | [], _, _, h, _ => by
    simp only [writePairs] at h
    cases h
    rfl
  | (p, v) :: ws, m, m', h, away => by
    simp only [writePairs] at h
    split at h
    · rename_i n written
      exact (writePairs_get ws h fun w hw => away w (List.mem_cons_of_mem _ hw)).trans
        (StateProof.get?_put_apart (StoreSame.lifecycleWrite_put written) (away _ List.mem_cons_self))
    · cases h

/-- Every strand keeps its return places. -/
def AllVacant (R : SeqRun C P Ty) (m : Machine P) : Prop := ∀ y ∈ m.strands, Vacant R m.store y.frames

section Controls

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {M1 m₂ : Machine P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
  {env : Env} {accs : List Access} {eff e : List Effect}

/-- The control of a row, but for a host call, writes a root outside every frame that some strand
reads only as a return to a place in it. -/
theorem control_outer (reach : R.Reached m) (S : Hold.RowRan R m st f callers u ctl M1)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e)
    (own : ctl.sends = false → ∀ q ∈ ctl.pendingDest, ∃ y, q = Place.binding f.act y)
    (noHost : ∀ name args waits d ws n, ctl ≠ .host name args waits d ws n)
    {r : Root} {y : Strand P} (hy : y ∈ m.strands) (read : StrandLocal.Readable R.order.home y.id y.holding r)
    (out : Outer R r) (ret : ∀ rs, ctl = .ret rs → ∀ d ∈ f.dests, d.root ≠ r) : RootKept.Same r u m₂.store := by
  rcases out with ⟨o, rfl⟩ | ⟨a, x, rfl, outer⟩
  · exact control_apart reach S hss own noHost hy read ret
  · exact control_caller reach S hss own noHost outer ret

theorem set_vacant {st' : Strand P} {extra : List (Strand P)} (reach : R.Reached m) (live : m.ended = none)
    (old : AllVacant R m) (hs : m₂.strands = setL (m.strands ++ extra) st') (id : st'.id = st.id)
    (added : ∀ y ∈ extra, Vacant R m₂.store y.frames)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → ∀ r, StrandLocal.Readable R.order.home y.id y.holding r →
      Outer R r → RootKept.Same r m.store m₂.store)
    (own : Vacant R m₂.store st'.frames) : AllVacant R m₂ := by
  intro y hy
  rw [hs] at hy
  rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', ne⟩
  · exact own
  · rcases List.mem_append.mp hy' with h | h
    · exact vacant_same (fun k hk q hq out => others y h (by rw [← id]; exact ne) (List.ne_nil_of_mem hk) q.root
        (dest_read reach live h hk hq out.unfrozen) out) (old y h)
    · exact added y h

theorem set_vacant_one {st' : Strand P} (reach : R.Reached m) (live : m.ended = none) (old : AllVacant R m)
    (hs : m₂.strands = setL m.strands st') (id : st'.id = st.id)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → ∀ r, StrandLocal.Readable R.order.home y.id y.holding r →
      Outer R r → RootKept.Same r m.store m₂.store)
    (own : Vacant R m₂.store st'.frames) : AllVacant R m₂ :=
  set_vacant (extra := []) reach live old (by rw [List.append_nil]; exact hs) id (fun _ h => by cases h) others own

/-- A return leaves the places older frames wait for quiet: it writes apart
from them. -/
theorem return_vacant (reach : R.Reached m) {g : Frame P} {rest : List (Frame P)} {r : List Owned}
    (S : Hold.RowRan R m st f (g :: rest) u (.ret r) M1)
    (hss : applyControl env M1 { st with frames := f :: g :: rest, steps := st.steps + 1 } f (g :: rest) (.ret r)
      accs eff = .next m₂ e)
    (base : Vacant R u (f :: g :: rest)) : Vacant R m₂.store (g :: rest) := by
  obtain ⟨y, wrote, rfl, _⟩ := applyControl_ret_cons hss
  have dropped : (((M1.emit st.id (activationEnd M1 f.act)).dropActivation f.act).store) =
      u.dropActivation f.act := by rw [Machine.dropActivation_store, Machine.emit_store, S.hM1]
  obtain ⟨head, tail⟩ := List.pairwise_cons.mp base.apart
  have top : f ∈ st.frames := by
    rw [S.hfr]
    exact List.mem_cons_self
  refine ⟨fun k hk q hq out => ?_, tail, fun k last => base.bottom k (by rw [List.getLast?_cons_cons]; exact last)⟩
  rw [setStrand_store]
  intro v value
  rw [writePairs_get _ wrote ?_, dropped, StateProof.get?_of_same_root q
    (show (u.dropActivation f.act).root? q.root = u.root? q.root from
      RootKept.dropActivation_same _ _ (outer_binding reach S.hmem top out))] at value
  · exact base.quiet k (List.mem_cons_of_mem _ hk) q hq out v value
  · rintro ⟨p, w⟩ hw
    split at hw
    · obtain ⟨d, hd, eq⟩ := List.mem_map.mp (List.of_mem_zip hw).1
      rw [Strand.reached_nil (st := { st with frames := f :: g :: rest, steps := st.steps + 1 }) S.hred] at eq
      rw [← eq]
      exact head k hk d hd q hq out
    · cases hw

/-- Places a host call names are apart from each place outside every frame that
a frame of the stack, with one below it, writes on its return. -/
def Clear (R : SeqRun C P Ty) (ps : List Place) (frames : List (Frame P)) : Prop :=
  ∀ (younger : List (Frame P)) (above g : Frame P) (rest : List (Frame P)), frames = younger ++ above :: g :: rest →
    ∀ p ∈ ps, ∀ z ∈ above.dests, Outer R z.root → p.overlaps z = false

omit [DecidableEq Ty] in
theorem clear_head {ps : List Place} {x x' : Frame P} {below : List (Frame P)} (dests : x'.dests = x.dests)
    (h : Clear R ps (x :: below)) : Clear R ps (x' :: below) := by
  intro younger above g rest split p hp z hz
  cases younger with
  | nil =>
    obtain ⟨same, tail⟩ := List.cons.inj split
    rw [← same, dests] at hz
    exact h [] x g rest (congrArg (x :: ·) tail) p hp z hz
  | cons y ys =>
    obtain ⟨_, tail⟩ := List.cons.inj split
    exact h (x :: ys) above g rest (congrArg (x :: ·) tail) p hp z hz

omit [DecidableEq Ty] in
/-- Writes at such places keep what a stack keeps of the places it returns
to. -/
theorem vacant_written {ps : List Place} {t t' : Store} {frames : List (Frame P)}
    (wrote : HostPlaces.Written ps t t') (clear : Clear R ps frames) (h : Vacant R t frames) :
    Vacant R t' frames where
  quiet k hk q hq out := by
    obtain ⟨younger, g, rest, split⟩ := caller_of h hk hq
    intro v value
    rw [wrote.value fun p hp => clear younger k g rest split p hp q hq out] at value
    exact h.quiet k hk q hq out v value
  apart := h.apart
  bottom := h.bottom

/-- The places a host call names are such places of its strand's stack. -/
theorem call_clear {name : String} {args : List Owned} {waits : Bool} {d : Place} {ws : List Place} {n : P}
    (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs (.host name args waits d ws n)) :
    Clear R (d :: ws) st.frames :=
  HostPlaces.with_call (Q := fun R _ _ x _ => Clear R (d :: ws) x.frames)
    (fun row stack h younger above g rest split p hp z hz out => by
      obtain ⟨away, low⟩ := outer_apart row stack split hz out
      refine HostPlaces.source_off row stack (h.source hp) away (fun c eq => ?_)
        (outer_binding row.reached (List.mem_of_find?_eq_some row.running.2.2.1)
          (by rw [stack]; exact List.mem_cons_self) out) low
      rcases out with ⟨_, at_⟩ | ⟨_, _, at_, _⟩ <;> (rw [eq] at at_; cases at_))
    reach run running stack res

/-- They are while the strand waits for the host. -/
theorem waiting_clear {m : Machine P} (reach : R.Reached m) (run : R.AgreedRun m) {x : Strand P}
    (hx : x ∈ m.strands) {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : x.mode = .host k dest writes next produced) : Clear R (dest :: writes) x.frames := by
  refine OtherRoots.waiting
    (Q := fun _ x => ∀ k dest writes next produced, x.mode = .host k dest writes next produced →
      Clear R (dest :: writes) x.frames) ?_ ?_ ?_ reach run x hx ⟨_, _, _, _, _, mode⟩ k dest writes next produced mode
  · intro m m₁ s st f callers store evs name args dest writes next here now _ _ made _ k' dest' writes' next' p' eq
    have same : (Mode.host (m.counts f.origin).hostCalls dest writes next none : Mode P) =
        .host k' dest' writes' next' p' := eq
    cases same
    have clear := call_clear here now made.running made.frames made.row
    rw [made.frames] at clear
    exact clear_head (x := f) (x' := { f with point := next }) rfl clear
  · intro _ _ _ _ _ _ _ _ _ old
    exact old
  · intro _ _ x k dest writes next _ _ _ _ mode old k' dest' writes' next' p' eq
    have same : (Mode.host k dest writes next (some (R.env.inputs.hostOutcome x.origin k)) : Mode P) =
        .host k' dest' writes' next' p' := eq
    cases same
    exact old _ _ _ _ _ mode

/-- Writes at places one strand reads keep the roots outside every frame that
the others read. -/
theorem others_written (reach : R.Reached m) {ps : List Place} {t t' : Store}
    (wrote : HostPlaces.Written ps t t') {x y : Strand P} (hx : x ∈ m.strands) (hy : y ∈ m.strands) (ne : y.id ≠ x.id)
    (read : ∀ p ∈ ps, p.root.isFrozen = false → StrandLocal.Readable R.order.home x.id x.holding p.root) :
    ∀ r, StrandLocal.Readable R.order.home y.id y.holding r → Outer R r → RootKept.Same r t t' :=
  fun r mine out => wrote.same fun p hp _ root => by
    have right := read p hp (by rw [root]; exact out.unfrozen)
    rw [root] at right
    exact read_apart reach hy hx ne out mine right

/-- A call to the host keeps the places the frames of each strand return to. -/
theorem host_vacant {name : String} {args : List Owned} {waits : Bool} {d : Place} {ws : List Place} {n : P}
    (reach : R.Reached m) (run : R.AgreedRun m) (old : AllVacant R m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u evs (.host name args waits d ws n))
    (S : Hold.RowRan R m st f callers u (.host name args waits d ws n) M1)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.host name args waits d ws n) accs eff = .next m₂ e) : AllVacant R m₂ := by
  have live := running.2.1
  have wrote : HostPlaces.Written (d :: ws) u m₂.store := by
    rw [← S.hM1]
    exact HostPlaces.call_written hss S.hred
  have ids := ExitHistory.frame_ids reach live S.hmem f (by rw [stack]; exact List.mem_cons_self)
  have read : ∀ q ∈ d :: ws, q.root.isFrozen = false → StrandLocal.Readable R.order.home st.id st.holding q.root := fun q hq nf =>
    OtherRoots.readable_of nf (StackOrder.hostPlaces reach running res q hq)
      (StateHeld.host_held atomicStackHolds reach running stack res q hq) ids
  have others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → ∀ r, StrandLocal.Readable R.order.home y.id y.holding r →
      Outer R r → RootKept.Same r m.store m₂.store :=
    fun y hy ne _ r mine out => (row_other reach run running stack res hy ne mine).trans
      (others_written reach wrote S.hmem hy ne read r mine out)
  have base := vacant_written wrote (call_clear reach run running stack res)
    (row_vacant reach run (old st S.hmem) running stack res).1
  rw [stack] at base
  obtain ⟨mode, h2, _⟩ := ctlHost_strands hss
  rw [S.hM1s] at h2
  exact set_vacant_one (st := st) reach live old h2 rfl others
    (vacant_head (f := f) (f' := { f with point := n }) rfl base)

/-- A row and its control keep the places the frames of each strand return to. -/
theorem control_vacant (reach : R.Reached m) (run : R.AgreedRun m) (old : AllVacant R m)
    (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs ctl)
    (S : Hold.RowRan R m st f callers u ctl M1)
    (vals : HostCalls.supplied env M1 f.origin ctl)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e) : AllVacant R m₂ := by
  by_cases calls : ∃ name args waits d ws n, ctl = .host name args waits d ws n
  · obtain ⟨name, args, waits, d, ws, n, rfl⟩ := calls
    exact host_vacant reach run old running stack res S hss
  have noHost : ∀ name args waits d ws n, ctl ≠ .host name args waits d ws n :=
    fun name args waits d ws n eq => calls ⟨name, args, waits, d, ws, n, eq⟩
  obtain ⟨base, calls⟩ := row_vacant reach run (old st S.hmem) running stack res
  rw [stack] at base
  have live := running.2.1
  have own := dest_own (ctl := ctl) reach running res
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  have others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → ∀ r, StrandLocal.Readable R.order.home y.id y.holding r →
      Outer R r → RootKept.Same r m.store m₂.store := by
    intro y hy ne _ r read out
    refine (row_other reach run running stack res hy ne read).trans (control_outer reach S hss own noHost hy read out ?_)
    rintro _ _ d hd rfl
    exact read_apart reach hy S.hmem ne out read (dest_read reach live S.hmem top hd out.unfrozen)
  have kept : (∀ r, ctl ≠ .ret r) → Vacant R m₂.store (f :: callers) := by
    intro other
    refine vacant_same (fun k hk q hq out => ?_) base
    exact control_outer reach S hss own noHost S.hmem (dest_read reach live S.hmem (by rw [stack]; exact hk) hq out.unfrozen) out
      fun r eq => (other r eq).elim
  cases ctl with
  | goto n =>
    have h2 := goto_strands hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others
      (vacant_head (f := f) (f' := { f with point := n }) rfl (kept fun _ h => nomatch h))
  | scopeExit es rs n =>
    have h2 := scopeExit_out hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others
      (vacant_head (f := f) (f' := { f with point := n }) rfl (kept fun _ h => nomatch h))
  | create kind w v dest n =>
    have h2 := ctlCreate_strands hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others
      (vacant_head (f := f) (f' := { f with point := n }) rfl (kept fun _ h => nomatch h))
  | share o dest n =>
    have h2 := ctlShare_strands hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others
      (vacant_head (f := f) (f' := { f with point := n }) rfl (kept fun _ h => nomatch h))
  | close handle dest n =>
    obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others
      (vacant_head (f := f) (f' := { f with point := n }) rfl (kept fun _ h => nomatch h))
  | join n =>
    have h2 := join_strands hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others
      (vacant_head (f := f) (f' := { f with children := [] }) rfl (kept fun _ h => nomatch h))
  | joinOne dest n =>
    obtain ⟨i, _, _, _, _, h2⟩ := joinOne_strands hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others
      (vacant_head (f := f) (f' := { f with children := f.children.filter (· != i) }) rfl (kept fun _ h => nomatch h))
  | atomicBegin o hd n =>
    obtain ⟨_, h2⟩ := ctlAtomicBegin_strands hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others (kept fun _ h => nomatch h)
  | atomicEnd n =>
    obtain ⟨_, h2⟩ := ctlAtomicEnd_strands hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others
      (vacant_head (f := f) (f' := { f with point := n }) rfl (kept fun _ h => nomatch h))
  | start entry args dest n walk =>
    obtain ⟨started, h2, _, frames, _⟩ := start_strands hss
    rw [S.hM1s] at h2
    refine set_vacant (st := st) (extra := [started]) reach live old h2 rfl (fun y hy => ?_) others
      (vacant_head (f := f) (f' := { f with point := n, children := f.children ++ [started.id] }) rfl
        (kept fun _ h => nomatch h))
    rw [List.mem_singleton.mp hy, frames]
    refine ⟨fun k hk q hq => ?_, by simp, fun k last => ?_⟩
    · rw [List.mem_singleton.mp hk] at hq
      cases hq
    · obtain rfl := Option.some.inj last
      rfl
  | call entry args dests resume =>
    have h2 := call_strands hss
    rw [S.hM1s] at h2
    have here := kept fun _ h => nomatch h
    have outside : ∀ r, Outer R r → RootKept.Same r u m₂.store := by
      rintro r (⟨o, rfl⟩ | ⟨a, x, rfl, outer⟩)
      · rw [← S.hM1]
        exact call_same hss fun _ h => nomatch h
      · exact control_caller reach S hss own noHost outer fun _ h => nomatch h
    have below := vacant_head (f := f) (f' := { f with point := resume }) rfl here
    refine set_vacant_one (st := st) reach live old h2 rfl others ⟨fun k hk q hq out => ?_, ?_, fun k last => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact quiet_same (outside _ out) ((calls entry args dests resume rfl q hq).1 out)
      · exact below.quiet k hk q hq out
    · refine List.pairwise_cons.mpr ⟨fun k hk d hd q hq out => ?_, below.apart⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (calls entry args dests resume rfl d hd).2 f top q hq out
      · exact (calls entry args dests resume rfl d hd).2 k (by rw [stack]; exact List.mem_cons_of_mem _ hk) q hq out
    · rw [List.getLast?_cons_cons] at last
      exact below.bottom k last
  | ret r =>
    cases callers with
    | nil =>
      rcases ret_strands hss with h2 | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, eq, _⟩
      · rw [S.hM1s] at h2
        intro y hy
        rw [h2] at hy
        by_cases same : y.id = st.id
        · rw [strand_eq_of_id reach hy S.hmem same, stack]
          have none_ := base.bottom f rfl
          refine ⟨fun k hk q hq => ?_, by simp, base.bottom⟩
          rw [List.mem_singleton.mp hk, none_] at hq
          cases hq
        · exact vacant_same (fun k hk q hq out => others y hy same (List.ne_nil_of_mem hk) q.root
            (dest_read reach live hy hk hq out.unfrozen) out)
            (old y hy)
      · rw [S.hM1s] at h2
        exact set_vacant_one (st := st) reach live old h2 rfl others (vacant_nil _)
      · rw [S.hM1s] at h2
        exact set_vacant_one (st := st) reach live old h2 rfl others (vacant_nil _)
      · cases eq
    | cons g rest =>
      obtain ⟨y, wrote, eq, _⟩ := applyControl_ret_cons hss
      have h2 := congrArg Machine.strands eq
      rw [setStrand_strands, writePairs_strands wrote, Machine.dropActivation_strands, Machine.emit_strands,
        S.hM1s] at h2
      exact set_vacant_one (st := st) reach live old h2 rfl others (return_vacant reach S hss base)
  | input dest n =>
    have h2 := ctlInput_strands hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others
      (vacant_head (f := f) (f' := { f with point := n }) rfl (kept fun _ h => nomatch h))
  | host name args waits d ws n => exact (noHost name args waits d ws n rfl).elim
  | endExecution name args status dest =>
    have h2 := ctlEnd_strands hss
    rw [S.hM1s] at h2
    intro y hy
    rw [h2] at hy
    by_cases same : y.id = st.id
    · rw [strand_eq_of_id reach hy S.hmem same, stack]
      exact kept fun _ h => nomatch h
    · exact vacant_same (fun k hk q hq out => others y hy same (List.ne_nil_of_mem hk) q.root
            (dest_read reach live hy hk hq out.unfrozen) out) (old y hy)
  | tail entry args rel =>
    have h2 := tail_strands hss
    rw [S.hM1s] at h2
    exact set_vacant_one (st := st) reach live old h2 rfl others
      (vacant_head (f := f) (f' :=
        { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests := f.dests, origin := f.origin }) rfl
        (kept fun _ h => nomatch h))
  | _ => exact (Bool.false_ne_true S.admitted).elim

end Controls

/-! ## Every machine of an agreed run -/

/-- A strand that takes the outcome of its host call keeps the places the
frames of each strand return to. -/
theorem resume_vacant (reach : R.Reached m) (run : R.AgreedRun m) (old : AllVacant R m) {s : StrandId}
    {st : Strand P} {m₂ : Machine P} {e : List Effect} {g : Frame P}
    {rest : List (Frame P)} {k : Nat} {dest : Place} {writes : List Place} {produced : Option Held}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted R.env = false) (hp : st.pending = []) (hfr : st.frames = g :: rest)
    (hm : st.mode = .host k dest writes g.point produced) (h : stepStrand R.code R.env m s = .next m₂ e) :
    AllVacant R m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have red := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem).redirect
  have wrote := HostPlaces.resume_written hend hs hc hx hp hm red h
  have base := vacant_written wrote (waiting_clear reach run mem hm) (old st mem)
  rw [hfr] at base
  exact set_vacant_one (st := st) reach hend old (HostPlaces.resume_strands hend hs hc hx hp hm hfr h) rfl
    (fun y hy ne _ => others_written reach wrote mem hy ne (OtherRoots.host_readable reach mem hm))
    (vacant_head (f := g) (f' := { g with point := g.point }) rfl base)

/-- The host's production of an outcome keeps the places the frames of each
strand return to. -/
theorem production_vacant {m' : Machine P} {s : StrandId} (reach : R.Reached m) (run : R.AgreedRun m)
    (old : AllVacant R m) (step : stepAt R.code R.env m (.host s) = some m') : AllVacant R m' := by
  obtain ⟨st, k, dest, writes, next, live, hs, mem, _, _, mode, strands⟩ := HostCalls.produced_strands step
  have red := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem).redirect
  have wrote := HostPlaces.production_written step hs mode red
  exact set_vacant_one (st := st) reach live old strands rfl
    (fun y hy ne _ => others_written reach wrote mem hy ne (OtherRoots.host_readable reach mem mode))
    (vacant_written wrote (waiting_clear reach run mem mode) (old st mem))

/-- A step of a strand keeps the places the frames of each strand return to. -/
theorem step_vacant (reach : R.Reached m) (run : R.AgreedRun m) (old : AllVacant R m) {s : StrandId}
    {m₂ : Machine P} {e : List Effect} (hss : stepStrand R.code R.env m s = .next m₂ e)
    (later : m₂.statementsLive) : AllVacant R m₂ := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem
  have still : ∀ {st' : Strand P}, m₂.strands = setL m.strands st' → st'.id = st.id →
      (∀ y ∈ m.strands, y.frames ≠ [] → ∀ r, StrandLocal.Readable R.order.home y.id y.holding r → Outer R r →
        RootKept.Same r m.store m₂.store) →
      Vacant R m₂.store st'.frames → AllVacant R m₂ :=
    fun strands id same own =>
      set_vacant_one (st := st) reach hend old strands id (fun y hy _ => same y hy) own
  have mine : (∀ y ∈ m.strands, y.frames ≠ [] → ∀ r, StrandLocal.Readable R.order.home y.id y.holding r →
      Outer R r → RootKept.Same r m.store m₂.store) → Vacant R m₂.store st.frames := fun same =>
    vacant_same (fun k hk q hq out => same st mem (List.ne_nil_of_mem hk) q.root
      (dest_read reach hend mem hk hq out.unfrozen) out) (old st mem)
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    obtain ⟨⟨st', strands, id, frames, _⟩, states⟩ := pending_states reach hend hs hp hss later
    have same : ∀ y ∈ m.strands, y.frames ≠ [] → ∀ r, StrandLocal.Readable R.order.home y.id y.holding r →
        Outer R r → RootKept.Same r m.store m₂.store := by
      intro y hy far r read out
      rcases out with ⟨o, rfl⟩ | ⟨a, x, rfl, outer⟩
      · exact states y hy o read
      · refine pending_caller reach hend hs hp hss outer ?_
        have root : y.id = [] := (show R.order.home a.1 = y.id from read).symm.trans
          ((congrArg (fun a : ActId => R.order.home a.1) outer.1).trans reach.2.2.1.root)
        by_cases eq : y.id = st.id
        · rw [← strand_eq_of_id reach hy mem eq]
          exact .inl far
        · exact .inr fun none_ => eq (by rw [root, ExitOthers.strand_id hs, none_])
    exact still strands id same (by rw [frames]; exact mine same)
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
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
          replace hss := reach.plain running hfr hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          have S : Hold.RowRan R m st f callers store ctl M1 :=
            row_ran reach (hold_inv reach) running res hfr hM1s hM1t hM1c
          exact control_vacant reach run old running hfr res S
            (HostCalls.supplied_counts (funext hM1c) (HostCalls.supplied_at reach.1 running hcomp hex)) hss
    · have same : ∀ y ∈ m.strands, y.frames ≠ [] → ∀ r, StrandLocal.Readable R.order.home y.id y.holding r → Outer R r →
          RootKept.Same r m.store m₂.store := fun _ hy here _ read out =>
        joining_outer reach hend hs hcomp hexh hp hmode hfr hjoin hss out hy here read
      obtain ⟨st', strands, id, _, _, _, frames, _⟩ := joining_out hend hs hcomp hexh hp hmode hfr hss
      have own := mine same
      rw [hfr] at own
      exact still strands id same
        (by rw [frames]; exact vacant_head (f := g) (f' := { g with point := next }) rfl own)
    · have store := StackOrder.atomic_store hend hs hcomp hexh hp hmode hss
      have own := mine fun _ _ _ _ _ _ => .of_eq store
      obtain ⟨st', strands, id, _, cases_⟩ :=
        atomic_out hend hs hcomp hexh hp hmode hfr hss
      refine still strands id (fun _ _ _ _ _ _ => .of_eq store) ?_
      rcases cases_ with ⟨_, frames, _⟩ | ⟨_, _, frames, _⟩
      · rw [frames]
        exact own
      · rw [hfr] at own
        rw [frames]
        exact vacant_head (f := g) (f' := { g with point := next }) rfl own
    · exact resume_vacant reach run old hend hs hcomp hexh hp hfr hmode hss

omit [DecidableEq Ty] in
/-- A shift changes no root outside every frame. -/
theorem outer_shift (here : R.At m) {m' : Machine P} {s : StrandId} (sh : R.Shift m s m') {r : Root}
    (out : Outer R r) : RootKept.Same r m.store m'.store := by
  rcases out with ⟨o, rfl⟩ | ⟨a, x, rfl, rfl, _⟩
  · exact sh.root fun _ _ _ e => nomatch e
  · exact shift_caller here sh x

/-- At every machine of an agreed run the places outside every frame that frames
write on their return are quiet and apart from those of the frames above. -/
theorem returnPlaces (reach : R.Reached m) (run : R.AgreedRun m) : AllVacant R m := by
  induction run with
  | start _ _ =>
    intro y hy
    rw [List.mem_singleton.mp (show y ∈ [_] from hy)]
    refine ⟨fun k hk q hq => ?_, by simp, fun k last => ?_⟩
    · rw [List.mem_singleton.mp hk] at hq
      cases hq
    · obtain rfl := Option.some.inj last
      rfl
  | @step m m' src run step _ _ _ old =>
    have here : R.Reached m := reach.before (reaches_of_agreed run) step
    have goes := step
    have carry : ∀ {x y : Machine P}, y.strands = x.strands → y.store = x.store → AllVacant R x → AllVacant R y := by
      intro x y hs ht all z hz
      rw [hs] at hz
      rw [ht]
      exact all z hz
    cases here.2.2.1.steps goes with
    | shift sh =>
      intro y hy
      have kept : ∀ {frames : List (Frame P)}, Vacant R m.store frames → Vacant R m'.store frames := fun h =>
        vacant_same (fun _ _ _ _ out => outer_shift here.2.2.1 sh out) h
      rcases sh.mem hy with rfl | ⟨before, _⟩
      · have own := old here sh.st (List.mem_of_find?_eq_some sh.found)
        rw [sh.frames] at own
        exact kept (vacant_head (f := sh.f) (f' := { sh.f with point := sh.pt, origin := sh.origin }) rfl own)
      · exact kept (old here y before)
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
      rw [eq] at reach ⊢
      exact carry (x := u) rfl rfl (step_vacant here run (old here) hu reach.statementsLive)
    | host s => exact production_vacant here run (old here) step
    | terminate =>
      obtain ⟨_, _, _, hs, _, _, ht, _⟩ := stepAt_terminate step
      exact carry hs ht (old here)

/-- After the row of a return the places of the frame outside every frame hold
nothing the return's write would lose. -/
theorem return_quiet (reach : R.Reached m) (run : R.AgreedRun m) {s : StrandId} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {q : Place} (hq : q ∈ f.dests)
    (out : Outer R q.root) : Quiet store q :=
  (row_vacant reach run (returnPlaces reach run st (List.mem_of_find?_eq_some running.2.2.1)) running stack res).1.quiet
    f (by rw [stack]; exact List.mem_cons_self) q hq out

end ReturnPlaces
end Kernel
