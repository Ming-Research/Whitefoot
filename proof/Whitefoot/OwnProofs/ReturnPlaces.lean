import Whitefoot.OwnProofs.OpenStateShaped
import Whitefoot.OwnProofs.UpdateReturn

/-!
# The places outside every frame that frames write on their return

A call of an atomic update may leave a hole in the state of the object its
strand holds: the update consumes its target, or reads it where its type has
copy, and the return of the frame it called writes the result there [OP-12].
A reference parameter of the entry likewise gives such a call a place in the
storage of the entry's caller, which no frame runs either (`Outer`).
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
the strand holds, or a binding of a strand's activations.
-/

namespace Kernel
namespace ReturnPlaces

open ExitFacts BinderSet Pr Strands ControlSame Hold OpenStates

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}

/-- The place holds nothing whose release does work. -/
def Quiet (s : Store) (p : Place) : Prop :=
  ∀ h, s.get? p = some h → h.releaseWork = false

/-- A root in no frame's binding: an object's state, or a binding of the
entry's caller. -/
def Outer (R : Realized C P Ty) (r : Root) : Prop :=
  (∃ o, r = .state o) ∨ ∃ a x, r = .binding a x ∧ CallerAct R a

theorem outer_binding (reach : R.Reached m) {y : Strand P} (hy : y ∈ m.strands) {g : Frame P}
    (hg : g ∈ y.frames) {r : Root} (out : Outer R r) (x : String) : r ≠ .binding g.act x := by
  rintro rfl
  rcases out with ⟨_, eq⟩ | ⟨_, _, eq, outer⟩
  · cases eq
  · obtain ⟨rfl, _⟩ := Root.binding.inj eq
    exact StackOrder.callerAct_apart reach hy hg outer

/-- What a stack keeps of the places its frames write on their return: a place
outside every frame is quiet and apart from the places of the frames above it, and the
frame the strand began with returns to none. -/
structure Vacant (R : Realized C P Ty) (s : Store) (frames : List (Frame P)) : Prop where
  quiet : ∀ k ∈ frames, ∀ q ∈ k.dests, Outer R q.root → Quiet s q
  apart : frames.Pairwise fun above g => ∀ d ∈ above.dests, ∀ q ∈ g.dests, Outer R q.root →
    d.overlaps q = false
  bottom : ∀ k, frames.getLast? = some k → k.dests = []

theorem quiet_same {s s' : Store} {q : Place} (same : RootKept.Same q.root s s') (h : Quiet s q) : Quiet s' q := by
  intro v value
  rw [StateProof.get?_of_same_root q same] at value
  exact h v value

theorem vacant_same {s s' : Store} {frames : List (Frame P)}
    (same : ∀ k ∈ frames, ∀ q ∈ k.dests, Outer R q.root → RootKept.Same q.root s s')
    (h : Vacant R s frames) : Vacant R s' frames where
  quiet k hk q hq out := quiet_same (same k hk q hq out) (h.quiet k hk q hq out)
  apart := h.apart
  bottom := h.bottom

theorem vacant_nil (s : Store) : Vacant R s [] where
  quiet _ hk := by cases hk
  apart := .nil
  bottom _ h := by cases h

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
stack writes on its return. -/
theorem outer_apart (d : RowContext C P Ty) {callers younger rest : List (Frame P)} {above g : Frame P}
    (stack : d.st.frames = d.f :: callers) (split : d.st.frames = younger ++ above :: g :: rest) {q : Place}
    (hq : q ∈ above.dests) (out : Outer d.R q.root) : (WaitingKept.limits d).apart q := by
  have waiting := (OpenStates.running_agrees d.history d.running stack).2
  have suffix : (above :: g :: rest) <:+ d.st.frames := ⟨younger, split.symm⟩
  obtain ⟨_, _, b, _, here, _⟩ := UpdateReturn.callers_here stack waiting suffix
  obtain ⟨_, _, _, _, _, _, _, position⟩ :=
    pending_of_suspended callers [] d.f waiting younger above g rest (stack.symm.trans split) q hq
  have foot := WaitingWrites.dest_foot d.reached d.running suffix hq (Bool.and_eq_true_iff.mp position).1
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
theorem call_apart (d : RowContext C P Ty) {entry resume : P} {args : List (String × Held)} {dests : List Place}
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
  obtain ⟨l, hl, here⟩ := List.any_eq_true.mp hit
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
    CallScope.EntriesFrom.calls d.reached d.running (by rw [← ctl]; exact d.result)
  have entries : ∀ name, l.known.root = .refParam name →
      rootSel d.store d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
    intro name root
    obtain ⟨r, hr, _⟩ := rootCovers nd here
    rw [root] at hr
    cases held : d.store.root? (.binding d.f.act (entryName name)) with
    | none =>
      simp only [rootSel, held] at hr
      exact absurd hr ov_mem_none
    | some v =>
      cases v with
      | owned v =>
        simp only [rootSel, held] at hr
        exact absurd hr ov_mem_none
      | ref x => simp only [rootSel, held, kept name _ _ held rfl]
      | range x es => simp only [rootSel, held, kept name _ _ held rfl]
  rcases WriteSource.location_source d.toRowRun under here entries with
    ⟨e, mem, writes, w, hw, cover⟩ | ⟨y, _, root⟩ | ⟨y, o', known, root, ks, bound⟩
  · exact away.2 q ⟨e, mem, writes, w, hw, cover⟩ fun c h => by
      rw [same] at h
      rcases out with ⟨_, eq⟩ | ⟨_, _, eq, _⟩ <;> (rw [h] at eq; cases eq)
  · exact (own _ (same.symm.trans root)).elim
  · exfalso
    have good := RowBinding.state_good (d := d) (List.dropLast_prefix d.node.evs)
    rw [(d.toRowRun.capturePositions d.node.evs.dropLast).2.2.1] at good
    have binder : y ∈ d.b.atomicBinders :=
      good.resolve_root (p := p) (fun z eq =>
        (RowTail.place_not_state d.toRowRun (Ev.mem_of_getLast? last) (by simp [Ev.places]) z eq).elim) hl y
        ((Joins.known_root l).symm.trans known)
    have noBegin : ∀ (p : RPlace Ty) (g : List (RPlace Ty)), Ev.atomicBegin y p g ∉ d.node.evs := by
      intro p' g mem
      rw [d.toRowRun.atomic_only mem] at last
      cases last
    exact away.1.statement y binder o' ks (WriteSource.binder_start d.toRowRun binder noBegin d.finalBoundary bound)
      (same.symm.trans root)

section Row

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

/-- After a row the places outside every frame that the frames of its strand write on
their return are still quiet, and a call's own places are apart from them. -/
theorem row_vacant (reach : R.Reached m) (run : R.AgreedRun m) (old : Vacant R m.store st.frames)
    (running : RunningFrame R.code R.env m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) :
    Vacant R store st.frames ∧
      ∀ entry args dests resume, ctl = .call entry args dests resume → ∀ d ∈ dests,
        (Outer R d.root → Quiet store d) ∧
        ∀ k ∈ st.frames, ∀ q ∈ k.dests, Outer R q.root → d.overlaps q = false := by
  obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
  have exec := res
  unfold Realized.result at exec
  cases kind : node.transfers with
  | true =>
    obtain ⟨whole, empty⟩ := BinderSet.transfer_whole reach running res rf.point rf.body rf.hn kind
    refine ⟨vacant_same (fun k _ q _ out => ?_) old, ?_⟩
    · refine RootKept.execRow_same _ _ exec q.root fun a ha write root => ?_
      obtain ⟨y, place, _⟩ := whole a ha write
      rw [place] at root
      exact outer_binding reach (List.mem_of_find?_eq_some running.2.2.1)
        (by rw [stack]; exact List.mem_cons_self) out y root.symm
    · intro entry args dests resume eq d hd
      subst eq
      have empty : dests = [] := empty
      rw [empty] at hd
      cases hd
  | false =>
    obtain ⟨agrees, _⟩ := OpenStates.running_agrees run running stack
    obtain ⟨fn', j', b', a, point, body, state, agree⟩ := agrees
    rw [rf.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    rw [rf.body] at body
    obtain rfl := Option.some.inj body
    have pass := (Joins.final_pass reach.1.1 reach.1.2.1 rf.body).choose_spec
    let d : RowContext C P Ty :=
      { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
        store, events := evs, ctl, reached := reach, running, point := rf.point, body := rf.body
        atNode := rf.hn, ordinary := kind, state
        out := Realized.outAt_of (R := R) rf.body (pass.atNode (List.getElem?_eq_some_iff.mp rf.hn).1).after, result := res
        agrees := agree, shared := Realized.shares_of_running run.share running rf.point rf.body state
        history := run }
    have away : ∀ k ∈ st.frames, ∀ q ∈ k.dests, Outer R q.root → (WaitingKept.limits d).apart q := by
      intro k hk q hq out
      obtain ⟨younger, g, rest, split⟩ := caller_of old hk hq
      exact outer_apart d stack split hq out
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
      rcases RowOwners.dest_holds d hz' with ⟨y, own⟩ | empty | ⟨u, prim, shape⟩
      · exact (outer_binding reach (List.mem_of_find?_eq_some running.2.2.1)
          (by rw [stack]; exact List.mem_cons_self) out y (congrArg Place.root own)).elim
      · rw [empty] at value
        cases value
      · cases v with
        | ref | range => rfl
        | owned v => exact RowOwners.primitive_quiet (RowEdits.lawful d.toRowRun) prim (shape v value)

/-- A strand reads each place a frame of it writes on its return. -/
theorem dest_read (reach : R.Reached m) (live : m.ended = none) {y : Strand P} (hy : y ∈ m.strands) {k : Frame P}
    (hk : k ∈ y.frames) {q : Place} (hq : q ∈ k.dests) : StrandLocal.Readable y.id y.holding q.root :=
  ExitOthers.dests_readable stateRootsHeld reach live
    (strand?_of_nodup (reached_inv1 reach.1 reach.2.2.1).1.1 hy) k hk q hq

/-- Two strands read no root outside every frame both. -/
theorem read_apart (reach : R.Reached m) {y z : Strand P} (hy : y ∈ m.strands) (hz : z ∈ m.strands)
    (ne : y.id ≠ z.id) {r : Root} (out : Outer R r) (ry : StrandLocal.Readable y.id y.holding r)
    (rz : StrandLocal.Readable z.id z.holding r) : False := by
  have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
  rcases out with ⟨o, rfl⟩ | ⟨a, x, rfl, _⟩
  · exact holdingsDisjoint reach ne (strand?_of_nodup nd hz) (strand?_of_nodup nd hy) o rz ry
  · exact ne ((show a.1 = y.id from ry).symm.trans rz)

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
def AllVacant (R : Realized C P Ty) (m : Machine P) : Prop := ∀ y ∈ m.strands, Vacant R m.store y.frames

section Controls

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {M1 m₂ : Machine P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
  {env : Env} {accs : List Access} {eff e : List Effect}

/-- The control of a row writes a binding of the entry's caller only as a
return to a place in it. -/
theorem control_caller (reach : R.Reached m) (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e)
    (own : (∀ entry args dests n, ctl ≠ .call entry args dests n) →
      ∀ q ∈ ctl.pendingDest, ∃ y, q = Place.binding f.act y)
    {a : ActId} {x : String} (outer : CallerAct R a)
    (ret : ∀ r, ctl = .ret r → ∀ d ∈ f.dests, d.root ≠ .binding a x) :
    RootKept.Same (.binding a x) u m₂.store := by
  have away : ∀ y, Root.binding a x ≠ .binding f.act y :=
    outer_binding reach S.hmem (by rw [S.hfr]; exact List.mem_cons_self) (.inr ⟨a, x, rfl, outer⟩)
  have off : ∀ q ∈ ctl.pendingDest, (∀ entry args dests n, ctl ≠ .call entry args dests n) →
      q.root ≠ .binding a x := by
    intro q hq other root
    obtain ⟨y, rfl⟩ := own other q hq
    exact away y root.symm
  have first := (FrameStep.inv_reaches reach.2.2.1 (FrameStep.inv_start R.code)).first
  rw [← S.hM1]
  cases ctl with
  | goto n => exact .of_eq (goto_store hss)
  | scopeExit es rs n => exact .of_eq (scopeExit_store hss)
  | join n => exact .of_eq (join_store hss)
  | joinOne dest n => exact .of_eq (joinOne_store hss)
  | atomicBegin o' hd n => exact .of_eq (atomicBegin_store hss)
  | atomicEnd n => exact .of_eq (atomicEnd_store hss)
  | call entry args dests resume =>
    refine call_same hss fun y eq => ?_
    have number := congrArg Prod.snd ((Root.binding.inj eq).1.symm.trans outer.1)
    have pos := first f.origin
    rw [← S.hM1c] at pos
    exact Nat.ne_of_gt pos number
  | start entry args dest n walk =>
    refine start_same hss fun y eq => ?_
    have id := congrArg Prod.fst ((Root.binding.inj eq).1.symm.trans outer.1)
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) id
  | ret r => exact ret_same hss S.hred away fun d hd => .other (ret r rfl d hd)
  | share o' dest n =>
    exact share_ctl_same hss S.hred (.other (off dest List.mem_cons_self fun _ _ _ _ h => nomatch h))
  | create kind w v dest n =>
    cases kind with
    | shared =>
      exact create_ctl_same hss (fun same => nomatch same) S.hred
        (.other (off dest List.mem_cons_self fun _ _ _ _ h => nomatch h))
    | _ => exact False.elim S.rf.edge
  | _ => exact False.elim S.rf.edge

/-- The control of a row writes a root outside every frame that some strand
reads only as a return to a place in it. -/
theorem control_outer (reach : R.Reached m) (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e)
    (own : (∀ entry args dests n, ctl ≠ .call entry args dests n) →
      ∀ q ∈ ctl.pendingDest, ∃ y, q = Place.binding f.act y)
    {r : Root} {y : Strand P} (hy : y ∈ m.strands) (read : StrandLocal.Readable y.id y.holding r)
    (out : Outer R r) (ret : ∀ rs, ctl = .ret rs → ∀ d ∈ f.dests, d.root ≠ r) : RootKept.Same r u m₂.store := by
  rcases out with ⟨o, rfl⟩ | ⟨a, x, rfl, outer⟩
  · exact control_apart reach S hss own hy read ret
  · exact control_caller reach S hss own outer ret

theorem set_vacant {st' : Strand P} {extra : List (Strand P)} (reach : R.Reached m) (live : m.ended = none)
    (old : AllVacant R m) (hs : m₂.strands = setL (m.strands ++ extra) st') (id : st'.id = st.id)
    (added : ∀ y ∈ extra, Vacant R m₂.store y.frames)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → ∀ r, StrandLocal.Readable y.id y.holding r →
      Outer R r → RootKept.Same r m.store m₂.store)
    (own : Vacant R m₂.store st'.frames) : AllVacant R m₂ := by
  intro y hy
  rw [hs] at hy
  rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', ne⟩
  · exact own
  · rcases List.mem_append.mp hy' with h | h
    · exact vacant_same (fun k hk q hq out => others y h (by rw [← id]; exact ne) (List.ne_nil_of_mem hk) q.root
        (dest_read reach live h hk hq) out) (old y h)
    · exact added y h

theorem set_vacant_one {st' : Strand P} (reach : R.Reached m) (live : m.ended = none) (old : AllVacant R m)
    (hs : m₂.strands = setL m.strands st') (id : st'.id = st.id)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → ∀ r, StrandLocal.Readable y.id y.holding r →
      Outer R r → RootKept.Same r m.store m₂.store)
    (own : Vacant R m₂.store st'.frames) : AllVacant R m₂ :=
  set_vacant (extra := []) reach live old (by rw [List.append_nil]; exact hs) id (fun _ h => by cases h) others own

/-- A return leaves the places older frames wait for quiet: it writes apart
from them. -/
theorem return_vacant (reach : R.Reached m) {g : Frame P} {rest : List (Frame P)} {r : List Owned}
    (S : Hold.RowStep R m st f (g :: rest) u (.ret r) M1 fn j b node)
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

/-- A row and its control keep the places the frames of each strand return to. -/
theorem control_vacant (reach : R.Reached m) (run : R.AgreedRun m) (old : AllVacant R m)
    (running : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs ctl)
    (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e) : AllVacant R m₂ := by
  obtain ⟨base, calls⟩ := row_vacant reach run (old st S.hmem) running stack res
  rw [stack] at base
  have live := running.2.1
  have own := dest_own (ctl := ctl) reach running res
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  have others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → ∀ r, StrandLocal.Readable y.id y.holding r →
      Outer R r → RootKept.Same r m.store m₂.store := by
    intro y hy ne _ r read out
    refine (row_other reach run running stack res hy ne read).trans (control_outer reach S hss own hy read out ?_)
    rintro _ _ d hd rfl
    exact read_apart reach hy S.hmem ne out read (dest_read reach live S.hmem top hd)
  have kept : (∀ r, ctl ≠ .ret r) → Vacant R m₂.store (f :: callers) := by
    intro other
    refine vacant_same (fun k hk q hq out => ?_) base
    exact control_outer reach S hss own S.hmem (dest_read reach live S.hmem (by rw [stack]; exact hk) hq) out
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
    cases kind with
    | shared =>
      have h2 := ctlCreate_strands hss
      rw [S.hM1s] at h2
      exact set_vacant_one (st := st) reach live old h2 rfl others
        (vacant_head (f := f) (f' := { f with point := n }) rfl (kept fun _ h => nomatch h))
    | _ => exact False.elim S.rf.edge
  | share o dest n =>
    have h2 := ctlShare_strands hss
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
      · exact control_caller reach S hss own outer fun _ h => nomatch h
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
        · exact vacant_same (fun k hk q hq out => others y hy same (List.ne_nil_of_mem hk) q.root (dest_read reach live hy hk hq) out)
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
  | _ => exact False.elim S.rf.edge

end Controls

/-! ## Every machine of an agreed run -/

/-- A step a strand owes writes no binding of the entry's caller while the
strand has a frame, and none ever where the strand is a started one. -/
theorem pending_caller (reach : R.Reached m) (live : m.ended = none) {s : StrandId} {st : Strand P}
    {m₂ : Machine P} {e : List Effect} {p : Pending} {rest : List Pending} (hs : m.strand? s = some st)
    (hp : st.pending = p :: rest)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m₂ e)
    {a : ActId} {x : String} (outer : CallerAct R a) (here : st.frames ≠ [] ∨ s ≠ []) :
    RootKept.Same (.binding a x) m.store m₂.store := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have origin := pendingHeadOrigin C P Ty R m s st p rest reach live hs hp
  have apart : ∀ a' : ActId, st.frames = [] → a'.1 = s → ∀ y, Root.binding a x ≠ .binding a' y := by
    intro a' none_ id y eq
    rcases here with here | here
    · exact here none_
    · rw [← (Root.binding.inj eq).1, outer.1] at id
      exact here id.symm
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      show RootKept.Same (.binding a x) m.store m₃.store
      refine StoreSame.release_same hr (.other fun root => ?_)
      rcases origin with ⟨k, o', rfl⟩ | ⟨f, callers, frames, y, bound, _⟩ | ⟨a', none_, id, rfl, _⟩
      · cases k <;> cases root
      · exact outer_binding reach mem (by rw [frames]; exact List.mem_cons_self) (.inr ⟨a, x, rfl, outer⟩) y
          (root.symm.trans bound)
      · exact apart a' none_ id _ root.symm
  | endOfLife o recv =>
    obtain rfl : recv = none := origin
    cases hr : endOfLife m st.id o none with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      show RootKept.Same (.binding a x) m.store m₃.store
      exact .of_eq (StoreSame.endOfLife_none_store hr)
  | drop act =>
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · cases hss
      show RootKept.Same (.binding a x) m.store
        ((m.emit st.id (activationEnd m act)).dropActivation act).store
      rw [Machine.dropActivation_store, Machine.emit_store]
      exact RootKept.dropActivation_same _ _ (apart act origin.1 origin.2.1)

/-- A join writes the joined strands' results to bindings of the waiting frame,
so to no root outside every frame, and a strand it ends has no frame left. -/
theorem joining_outer (reach : R.Reached m) {s : StrandId} {st : Strand P} {m₂ : Machine P} {e : List Effect}
    {ids : List StrandId} {next : P} {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted R.env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next) (hfr : st.frames = g :: rest)
    (hj : Joining R.tc R.prog R.nodeOf m.strands g ids next)
    (h : stepStrand R.code R.env m s = .next m₂ e) {r : Root} (out : Outer R r) {y : Strand P}
    (hy : y ∈ m.strands) (here : y.frames ≠ []) (read : StrandLocal.Readable y.id y.holding r) :
    RootKept.Same r m.store m₂.store := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have away := outer_binding reach mem (by rw [hfr]; exact List.mem_cons_self) out
  have shape := (reached_inv1 reach.1 reach.2.2.1).1
  have red : st.redirect = [] := (shape.2.2 st mem).redirect
  obtain ⟨fn, j, b, node, hn1, hb, hnode, _, results, joined⟩ := hj
  refine joining_same hend hs hc hx hp hm red ?_ ?_ h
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
      exact away _ root.symm
  · rintro i hi n rfl
    have id : i = y.id := read
    have waited : ids.find? (fun i => match m.strand? i with | some x => !x.completed | none => false) = none :=
      joining_done hend hs hc hx hp hm h
    have one := List.find?_eq_none.mp waited i hi
    have found : m.strand? i = some y := by
      rw [id]
      exact strand?_of_nodup shape.1 hy
    simp only [found] at one
    cases done : y.completed
    · simp [done] at one
    · exact here ((shape.2.2 y hy).done done)

/-- A step of a strand keeps the places the frames of each strand return to. -/
theorem step_vacant (reach : R.Reached m) (run : R.AgreedRun m) (old : AllVacant R m) {s : StrandId}
    {m₂ : Machine P} {e : List Effect} (hss : stepStrand R.code R.env m s = .next m₂ e) : AllVacant R m₂ := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem
  have still : ∀ {st' : Strand P}, m₂.strands = setL m.strands st' → st'.id = st.id →
      (∀ y ∈ m.strands, y.frames ≠ [] → ∀ r, StrandLocal.Readable y.id y.holding r → Outer R r →
        RootKept.Same r m.store m₂.store) →
      Vacant R m₂.store st'.frames → AllVacant R m₂ :=
    fun strands id same own =>
      set_vacant_one (st := st) reach hend old strands id (fun y hy _ => same y hy) own
  have mine : (∀ y ∈ m.strands, y.frames ≠ [] → ∀ r, StrandLocal.Readable y.id y.holding r →
      Outer R r → RootKept.Same r m.store m₂.store) → Vacant R m₂.store st.frames := fun same =>
    vacant_same (fun k hk q hq out => same st mem (List.ne_nil_of_mem hk) q.root
      (dest_read reach hend mem hk hq) out) (old st mem)
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    obtain ⟨⟨st', strands, id, frames, _⟩, states⟩ := pending_states reach hend hs hp hss
    have same : ∀ y ∈ m.strands, y.frames ≠ [] → ∀ r, StrandLocal.Readable y.id y.holding r →
        Outer R r → RootKept.Same r m.store m₂.store := by
      intro y hy far r read out
      rcases out with ⟨o, rfl⟩ | ⟨a, x, rfl, outer⟩
      · exact states y hy o read
      · refine pending_caller reach hend hs hp hss outer ?_
        have root : y.id = [] := (show a.1 = y.id from read).symm.trans (congrArg Prod.fst outer.1)
        by_cases eq : y.id = st.id
        · rw [← strand_eq_of_id reach hy mem eq]
          exact .inl far
        · exact .inr fun none_ => eq (by rw [root, ExitOthers.strand_id hs, none_])
    exact still strands id same (by rw [frames]; exact mine same)
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        have running : RunningFrame R.code R.env m s st f :=
          ⟨reach.2.2.1, hend, hs, hp, hmode, callers, hfr⟩
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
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
            ⟨mem, hfr, hmode, shape.redirect, hp, rf,
              fun a x hpr => row_roots reach (hold_inv reach) running res rf hfr hpr, hM1s, hM1t, hM1c⟩
          exact control_vacant reach run old running hfr res S hss
    · have same : ∀ y ∈ m.strands, y.frames ≠ [] → ∀ r, StrandLocal.Readable y.id y.holding r → Outer R r →
          RootKept.Same r m.store m₂.store := fun _ hy here _ read out =>
        joining_outer reach hend hs hcomp hexh hp hmode hfr hjoin hss out hy here read
      obtain ⟨st', strands, id, _, _, _, frames⟩ := joining_out hend hs hcomp hexh hp hmode hfr hss
      have own := mine same
      rw [hfr] at own
      exact still strands id same
        (by rw [frames]; exact vacant_head (f := g) (f' := { g with point := next }) rfl own)
    · have store := StackOrder.atomic_store hend hs hcomp hexh hp hmode hss
      have own := mine fun _ _ _ _ _ _ => .of_eq store
      obtain ⟨st', strands, id, _, cases_⟩ := atomic_out hend hs hcomp hexh hp hmode hfr hss
      refine still strands id (fun _ _ _ _ _ _ => .of_eq store) ?_
      rcases cases_ with ⟨_, frames, _⟩ | ⟨_, _, frames, _⟩
      · rw [frames]
        exact own
      · rw [hfr] at own
        rw [frames]
        exact vacant_head (f := g) (f' := { g with point := next }) rfl own

/-- At every machine of an agreed run the places outside every frame that frames
write on their return are quiet and apart from those of the frames above. -/
theorem returnPlaces {m₀ : Machine P} (reach : R.Reached m₀) (run : R.AgreedRun m) : AllVacant R m := by
  induction run with
  | start _ _ =>
    intro y hy
    rw [List.mem_singleton.mp (show y ∈ [_] from hy)]
    refine ⟨fun k hk q hq => ?_, by simp, fun k last => ?_⟩
    · rw [List.mem_singleton.mp hk] at hq
      cases hq
    · obtain rfl := Option.some.inj last
      rfl
  | @step m m' src run step _ _ old =>
    have here : R.Reached m := ⟨reach.1, reach.2.1, reaches_of_agreed run, reach.2.2.2⟩
    have carry : ∀ {x y : Machine P}, y.strands = x.strands → y.store = x.store → AllVacant R x → AllVacant R y := by
      intro x y hs ht all z hz
      rw [hs] at hz
      rw [ht]
      exact all z hz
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
      rw [eq]
      exact carry (x := u) rfl rfl (step_vacant here run old hu)
    | host s => exact (StrandsShape.no_production (reached_strands here.1 here.2.2.1) step).elim
    | terminate =>
      obtain ⟨_, _, _, hs, _, _, ht, _⟩ := stepAt_terminate step
      exact carry hs ht old

/-- After the row of a return the places of the frame outside every frame hold
nothing the return's write would lose. -/
theorem return_quiet (reach : R.Reached m) (run : R.AgreedRun m) {s : StrandId} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (running : RunningFrame R.code R.env m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {q : Place} (hq : q ∈ f.dests)
    (out : Outer R q.root) : Quiet store q :=
  (row_vacant reach run (returnPlaces reach run st (List.mem_of_find?_eq_some running.2.2.1)) running stack res).1.quiet
    f (by rw [stack]; exact List.mem_cons_self) q hq out

end ReturnPlaces
end Kernel
