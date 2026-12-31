module

public import Whitefoot.OwnProofs.HostStops
public import Whitefoot.OwnProofs.Stops
public import Whitefoot.OwnProofs.CountSteps
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.SharesReached
public import Whitefoot.ConcurrencyProof.MemberHandles
public import Whitefoot.OwnProofs.RunStops

/-!
# No strand is stuck at a share or the end of a handle (part L4)

At each machine a realized run reaches, an object's count of handles is the
number the store, the results of strands and the open atomic statements hold
(`StrandCount.Count`). So each step of the group of handles names an object
with a handle that has not ended:

- a release walks the handles of the value its place holds
  (`CountSteps.release_visits`), which the store holds;
- a share reads a handle that its row leaves in the store (`share_names`);
- a close ends the handle its row leaves in the binding it consumes
  (`Receivers.handle_left`), and where that was the last, the end of life it
  owes finds the object's state in the store (`delivery_runs`);
- the completion of an atomic statement ends the handles the statement counts
  as, one of each object its strand holds (`completeStatementOk`).

A count that is not zero also says that the object exists.
-/

@[expose] public section


namespace Kernel
namespace HandleStops

open HandleCount StrandCount CountSteps

section Machines
variable {P : Type} {m : Machine P} {s : StrandId} {why : String}

/-- The write of a lifecycle step is stuck only for the place it writes. -/
theorem write_reason {hs : List ObjId} {d : Place} {v : Held} (h : lifecycleWrite m s hs d v = .error why) :
    why = whyWriteUndefined := by
  unfold lifecycleWrite at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    rfl

end Machines

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m M1 : Machine P}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
  {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {why : String}

/-- A release a strand owes next is defined where its place holds a value and
can be cleared. -/
theorem release_runs (reach : R.Reached m) (count : Count R (fun _ => 0) m) (mem : st ∈ m.strands) {q : Place}
    {walk : Owned → List ObjId} {rest : List Pending} (due : st.pending = .release q walk :: rest) {held : Held}
    (get : m.store.get? q = some held) (put : m.store.put q none = some store) (x : Strand P) :
    ∃ n e, pendingStep m x (.release q walk) = .next n e := by
  have unique : Unique m.store := reach.2.2.1.wellFormed.2.1
  refine releaseRuns get put fun v eq o => ?_
  subst eq
  have bound := walk_count unique get put (release_visits count mem due get) o
  have balance := count.balance o
  omega

omit [Code C P] in
/-- A further handle names an object of which the store holds a handle after
the row. -/
theorem share_names {o : ObjId} {dest : Place} {n : P} {a : AState Ty}
    (J : CountRows.Judged R m f store (.share o dest n) fn j b node a) :
    ∃ q, store.get? q = some (.owned (.handle o)) := by
  have hc := J.control
  unfold controlMatches at hc
  generalize nodeReleases _ a node.evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp hc).2
  split at hk
  · simp only [Bool.and_eq_true, List.any_eq_true] at hk
    obtain ⟨⟨_, l, _, names⟩, _⟩ := hk
    split at names
    · exact ⟨_, eq_of_beq names⟩
    · cases names
  · cases hk

/-- An object of which the store holds a handle after a row exists and has a
handle that has not ended, where the row's control carries none. -/
theorem named_object (T : CountControls.Taken R m st f callers store evs ctl M1 fn j b node none none m) {o : ObjId}
    (none_ : ctl.carriedHandles.count o = 0) {q : Place} (get : store.get? q = some (.owned (.handle o))) :
    ∃ ob, M1.obj? o = some ob ∧ ob.handles ≠ 0 := by
  obtain ⟨w, stored, has⟩ := Store.handleAtRoot get
    (show o ∈ Held.handleList (.owned (.handle o)) from List.mem_singleton.mpr rfl)
  have held : 0 < (storeHandles store).count o :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨_, stored, has⟩)
  have moved : M1.outstanding o + (storeHandles m.store).count o + 0 =
      m.outstanding o + (storeHandles M1.store).count o + ctl.carriedHandles.count o := T.moves.balance o
  rw [T.row.hM1, none_] at moved
  have before := T.count.balance o
  exact counted_object (m := M1) (o := o) (by omega)

omit [Code C P] [DecidableEq Ty] in
/-- A close of a handle that has not ended, from one binding of an activation
that exists to another, is defined. -/
theorem close_runs {a : ActId} {x y : String} {o : ObjId} {s : StrandId} {hs : List ObjId} (there : a ∈ m.store.acts)
    (held : m.store.root? (.binding a y) = some (.owned (.handle o))) (pos : m.outstanding o ≠ 0) :
    ∃ n pend, close m s hs (Place.binding a y) (Place.binding a x) = .ok (n, pend) := by
  have get : m.store.get? (Place.binding a y) = some (.owned (.handle o)) := held
  have put : m.store.put (Place.binding a y) none = some (m.store.setRoot (.binding a y) none) := rfl
  have defined : ({ kind := .consume, place := Place.binding a y } : Access).defined m.store hs = true := by
    simp only [Access.defined, Store.holds, get]
    simp [Store.placeExists, Store.rootExists, Place.binding, Access.admitted, there]
  have admitted : ({ kind := .write, place := Place.binding a x } : Access).admitted hs = true := by
    simp [Place.binding, Access.admitted]
  obtain ⟨n, pend, ended⟩ := endHandleOk
    (m := ({ m with store := m.store.setRoot (.binding a y) none } : Machine P).emit s
      [.access { kind := .consume, place := Place.binding a y }, .close o])
    (o := o) s (by rw [outstanding_emit]; exact pos) (some (Place.binding a x))
  refine ⟨n, pend, ?_⟩
  simp only [Kernel.close, defined, admitted, get, put]
  exact ended

/-- The end of life a close owes delivers: its object is recorded and live, so
the store has its state, and the place it goes to is a whole binding of the
strand's running activation. -/
theorem delivery_runs (reach : R.Reached m) (count : Count R (fun _ => 0) m) (live : m.ended = none)
    (found : m.strand? st.id = some st) {o : ObjId} {d : Place} {rest : List Pending}
    (due : st.pending = .endOfLife o (some d) :: rest) :
    ∃ n pend, endOfLife m st.id o (some d) = .ok (n, pend) := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have first_ : .endOfLife o (some d) ∈ st.pending := by rw [due]; exact List.mem_cons_self
  obtain ⟨ob, look, _, alive⟩ := reach.2.2.1.wellFormed.2.2.2.2.2.2 st mem o _ first_
  have spent : HandleMoves.Spent m o := ((count.queue st mem).items _ first_).2
  obtain ⟨k, there⟩ := count.live o (by simp [life, look, alive]) (count.free spent.2)
  obtain ⟨v, root⟩ := Option.isSome_iff_exists.mp there
  obtain ⟨ob', look', kind⟩ := count.registry.state k o v root
  obtain rfl := Option.some.inj (look.symm.trans look')
  subst kind
  have origin : ExitFacts.lifeReceiver R st.frames (some d) rest :=
    pendingHeadOrigin C P Ty R m st.id st _ _ reach live found due
  obtain ⟨f, callers, x, frames, rfl⟩ := origin.root
  have act : f.act ∈ m.store.acts := reach.2.2.1.frameLive found (f := f)
    (by rw [frames]; exact List.mem_cons_self)
  have get : m.store.get? ⟨ob.kind.root o, []⟩ = some v := root
  have exists_ : m.store.placeExists (Place.binding f.act x) = true := by
    simp [Store.placeExists, Store.rootExists, Place.binding, act]
  have put : (m.store.setRoot (ob.kind.root o) none).put (Place.binding f.act x) (some v.received) =
      some ((m.store.setRoot (ob.kind.root o) none).setRoot (.binding f.act x) (some v.received)) := rfl
  have store : ∀ ks, ((m.setObj o { ob with live := false }).emit st.id ks).store = m.store := fun _ =>
    Machine.emit_store _ _ _
  cases ran : endOfLife m st.id o (some (Place.binding f.act x)) with
  | ok r => exact ⟨r.1, r.2, rfl⟩
  | error e =>
    simp only [endOfLife, look, alive, store, exists_, get, put, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at ran
    cases ran

/-- The control of a completed row is not stuck for a reason of the group of
handles. -/
theorem control_excluded {env : Env} {accs : List Access} {eff : List Effect}
    (T : CountControls.Taken R m st f callers store evs ctl M1 fn j b node none none m)
    {pendingWindows : List (ActId × List WindowExtent)}
    (step : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers ctl accs eff =
      .stop (.stuck why)) {site : StopSite} (hsite : controlSite ctl = some site) :
    siteGroup site why ≠ .handles := by
  intro group
  cases ctl
  case share o dest n =>
    simp only [controlSite] at hsite
    cases hsite
    obtain ⟨_, _, _, _, _, J⟩ := CountRows.judged T.reach T.running T.res
    obtain ⟨q, get⟩ := share_names J
    obtain ⟨ob, found, pos⟩ := named_object T List.count_nil get
    have more : (ob.handles != 0) = true := bne_iff_ne.mpr pos
    simp only [applyControl, share, found, more, ↓reduceIte] at step
    split at step
    · cases step
    · rename_i failed
      cases step
      rw [write_reason failed] at group
      simp [siteGroup] at group
  case close handle dest n =>
    obtain ⟨x, y, o, rfl, rfl, held⟩ := Receivers.close_ready T.reach T.run T.running T.row.hfr T.res
    obtain ⟨ob, found, pos⟩ := named_object T List.count_nil (q := Place.binding f.act y) held
    have acts : store.acts = m.store.acts := by
      have exec := T.res
      unfold Realized.result at exec
      exact (PlaceFrame.rowFrame exec).1
    have there : f.act ∈ M1.store.acts := by
      rw [T.row.hM1, acts]
      exact T.reach.2.2.1.frameLive T.running.2.2.1 T.top
    obtain ⟨n', pend, ran⟩ := close_runs (m := M1) (x := x) (s := st.id)
      (hs := ({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).writes) there
      (by rw [T.row.hM1]; exact held) (by simp only [Machine.outstanding, found]; exact pos)
    simp only [applyControl] at step
    rw [Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows }) T.row.hred,
      Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows }) T.row.hred, ran] at step
    cases step
  case atomicEnd n =>
    have once : st.holding.Nodup :=
      ((reached_strands T.reach.1 T.reach.2.2.1).2.2 st T.row.hmem).holding
    obtain ⟨⟨m', pend⟩, ended⟩ := completeStatementOk (s := st.id) once (fun o ho => (T.count.out T.row.hmem T.moves o ho).1)
    simp only [applyControl, ended] at step
    cases step
  all_goals
    simp only [controlSite] at hsite <;> first
      | (cases hsite; done)
      | (cases hsite; cases group)

end HandleStops

open HandleStops

theorem SeqRun.handleStopsExcluded : SeqRun.HandleStopsExcluded := by
  intro C P Ty _ _ R m s why premises keeps quiet exits starts ⟨step, _, site, hsite, group⟩
  have reach := SeqRun.reached_of_premises premises
  have run : R.AgreedRun m := allAgree_of_agreeing returnAgrees R m reach
  obtain ⟨live, st, found, open_, more⟩ := Stops.stuck_at step
  obtain rfl : st.id = s := ExitOthers.strand_id found
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have count : StrandCount.Count R (fun _ => 0) m := by
    rcases CountSteps.counted keeps quiet exits starts reach run with count | ⟨ended, _⟩
    · exact count
    · rw [live] at ended
      cases ended
  simp only [siteAt, found] at hsite
  cases due : st.pending with
  | cons p rest =>
    rw [stepStrand_pending live found open_ more due] at step
    cases p with
    | release q walk =>
      simp only [due] at hsite
      cases hsite
      cases get : m.store.get? q with
      | none =>
        simp only [pendingStep, release, get] at step
        cases step
        simp [siteGroup] at group
      | some held =>
        cases put : m.store.put q none with
        | none =>
          simp only [pendingStep, release, get, put] at step
          cases step
          simp [siteGroup] at group
        | some store =>
          obtain ⟨n, e, runs⟩ := release_runs reach count mem due get put
            { st with steps := st.steps + 1, pending := rest }
          rw [runs] at step
          cases step
    | endOfLife o r =>
      simp only [due] at hsite
      cases hsite
      have err := Stops.life_stuck step
      cases r with
      | none =>
        simp only [siteGroup] at group
        split at group
        · cases group
        · rename_i out
          apply out
          simp only [endOfLife] at err
          repeat' split at err
          all_goals first
            | (cases err; done)
            | (cases err; decide +kernel)
      | some d =>
        obtain ⟨n, pend, runs⟩ := delivery_runs reach count live found due
        cases err.symm.trans runs
    | drop a =>
      simp only [due] at hsite
      split at hsite <;> cases hsite <;> cases group
  | nil =>
    have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
    rcases shape.mode with mode | ⟨g, _, ids, next, _, mode, _⟩ | ⟨g, _, o, h, seen, next, _, mode, _⟩ |
      ⟨_, _, _, _, _, _, _, mode⟩
    · rw [stepStrand_row live found open_ more due mode] at step
      simp only [due, mode] at hsite
      cases frames : st.frames with
      | nil =>
        simp only [frames] at hsite
        cases hsite
      | cons f callers =>
        simp only [frames] at hsite
        cases ran : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck w =>
          simp only [ran] at hsite
          cases hsite
          cases group
        | ok store evs ctl =>
          simp only [ran] at hsite
          have running : R.Running m st.id st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row ran, reach.2.2.1.calm more⟩, live, found, due, mode, callers, frames⟩
          have same : StatementBindings.Back R m m :=
            ⟨fun y hy c hc => .inl (.self hy hc), fun _ _ h => .inl h⟩
          obtain ⟨fn, j, b, node, T⟩ := CountSteps.row_taken (hist' := none) (keeps m)
            (StrandJoins.reached_joins starts reach) reach run count
            (fun _ h => by cases h) same running frames ran
          have reach_ : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
          unfold rowStep at step
          rw [reach_] at step
          simp only [frames, ran] at step
          exact control_excluded T step hsite group
    · simp only [due, mode, List.isEmpty_nil, ↓reduceIte] at hsite
      cases hsite
      cases group
    · simp only [due, mode] at hsite
      cases hsite
      cases group
    · simp only [due, mode] at hsite
      cases hsite
      cases group

end Kernel
