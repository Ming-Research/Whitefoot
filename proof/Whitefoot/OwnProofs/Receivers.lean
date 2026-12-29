import Whitefoot.OwnProofs.CloseStep
import Whitefoot.OwnProofs.ExitPending
import Whitefoot.OwnProofs.HostPlaces
import Whitefoot.OwnProofs.OtherStrands
import Whitefoot.OwnProofs.StepSharesBinds

/-!
# Part L4: the binding a close's end of life delivers to (#1899)

A close writes a whole `None` to its binding, and where it ended the last
handle its strand owes the end of the object's life, whose step replaces that
value by a `Some` with the state [EXEC-2]. Between the two steps the strand
owes nothing else, and the binding keeps the `None` (`delivery_held`): no other
strand writes a binding of this one (`OtherStrands.other_reads_kept`), and a
strand that owes a step takes no other.
-/

namespace Kernel
namespace Receivers

open Strands

variable {C P Ty : Type} [DecidableEq Ty] {R : Realized C P Ty} {m n : Machine P} {s : StrandId} {st : Strand P}
  {ps qs : List Pending} {e : List Effect}

/-! ## Queues that owe no delivery -/

/-- The queue owes no end of life that delivers a state. -/
def Plain (ps : List Pending) : Prop := ∀ o d, Pending.endOfLife o (some d) ∉ ps

omit [DecidableEq Ty] in
theorem Plain.nil : Plain [] := fun _ _ h => by cases h

theorem Plain.append (left : Plain ps) (right : Plain qs) : Plain (ps ++ qs) := fun o d h =>
  (List.mem_append.mp h).elim (left o d) (right o d)

theorem endHandle_plain {o : ObjId} (h : endHandle m s o none = .ok (n, qs)) : Plain qs := by
  simp only [endHandle, ite_self] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       intro _ _ mem
       simp at mem)

theorem endHandles_plain {os : List ObjId} (h : endHandles m s os = .ok (n, qs)) : Plain qs := by
  induction os generalizing m qs with
  | nil =>
    cases h
    exact Plain.nil
  | cons o os ih =>
    simp only [endHandles] at h
    split at h
    · cases h
    · rename_i y ys hy
      split at h
      · cases h
      · rename_i z zs hz
        cases h
        exact (endHandle_plain hy).append (ih hz)

theorem complete_plain {os : List ObjId} (h : completeStatement m s os = .ok (n, qs)) : Plain qs := by
  induction os generalizing m qs with
  | nil =>
    cases h
    exact Plain.nil
  | cons o os ih =>
    simp only [completeStatement] at h
    split at h
    · cases h
    · rename_i y ys hy
      split at h
      · cases h
      · rename_i z zs hz
        cases h
        exact (endHandle_plain hy).append (ih hz)

theorem release_plain {q : Place} {walk : Owned → List ObjId} (h : Kernel.release walk m s q = .ok (n, qs)) :
    Plain qs := by
  simp only [Kernel.release] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact Plain.nil)
    | exact endHandles_plain h

theorem life_plain {o : ObjId} {r : Option Place} (h : endOfLife m s o r = .ok (n, qs)) : Plain qs := by
  cases r with
  | none =>
    obtain ⟨_, _, _, rfl⟩ := ConsumeKeeps.endOfLife_shape h
    intro _ _ mem
    simp at mem
  | some d =>
    obtain ⟨_, _, _, _, _, rfl, _⟩ := ConsumeKeeps.life_shape h
    exact Plain.nil

/-! ## The strands a step leaves -/

/-- A strand of a machine that replaces one record is one of the machine
before or owes no delivery, where the new record owes none. -/
theorem replaced {xs : List (Strand P)} {X : Strand P} (plain : Plain X.pending) :
    ∀ y ∈ setL xs X, (y ∈ xs ∧ y.id ≠ X.id) ∨ Plain y.pending := by
  intro y hy
  rcases mem_setL hy with ⟨rfl, _⟩ | old
  · exact .inr plain
  · exact .inl old

theorem replaced' {xs : List (Strand P)} {X : Strand P} (plain : Plain X.pending) :
    ∀ y ∈ setL xs X, y ∈ xs ∨ Plain y.pending :=
  fun y hy => (replaced plain y hy).imp_left And.left

/-- A step a strand owes leaves it owing no delivery, where it owed none
later. -/
theorem pending_step {p : Pending} (plain : Plain st.pending) (h : pendingStep m st p = .next n e) :
    ∀ y ∈ n.strands, (y ∈ m.strands ∧ y.id ≠ st.id) ∨ Plain y.pending := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i y ys hy
      cases h
      rw [setStrand_strands, release_strands hy]
      exact replaced ((release_plain hy).append plain)
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i y ys hy
      cases h
      rw [setStrand_strands, endOfLife_strands hy]
      exact replaced ((life_plain hy).append plain)
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      simp only [setStrand_strands, Machine.dropActivation, Machine.dropActivations, Machine.emit_strands]
      exact replaced plain

/-- A row's control other than a close leaves its strand owing no delivery. -/
theorem control_step {env : Env} {f : Frame P} {callers : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff : List Effect} (empty : st.pending = []) (ok : (ctl.realizable || ctl.concurrent) = true)
    (other : ∀ h d k, ctl ≠ .close h d k) (h : applyControl env m st f callers ctl accs eff = .next n e) :
    ∀ y ∈ n.strands, y ∈ m.strands ∨ Plain y.pending := by
  have nothing : Plain st.pending := by
    rw [empty]
    exact Plain.nil
  cases ctl
  case goto => rw [goto_strands h]; exact replaced' nothing
  case scopeExit =>
    rw [Hold.scopeExit_out h]
    refine replaced' (nothing.append ?_)
    intro _ _ mem
    simp at mem
  case tail =>
    rw [tail_strands h]
    refine replaced' ?_
    intro _ _ mem
    simp [empty] at mem
  case call => rw [call_strands h]; exact replaced' nothing
  case ret =>
    rcases ret_strands h with same | ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩
    · rw [same]
      exact fun _ => .inl
    · rw [same]
      exact replaced' nothing
    · rw [same]
      refine replaced' ?_
      intro _ _ mem
      simp at mem
    · rw [same]
      exact replaced' nothing
  case create => rw [ctlCreate_strands h]; exact replaced' nothing
  case start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    simp only [setStrand_strands, Machine.emit_strands, setCounts_strands]
    intro y hy
    rcases mem_setL hy with ⟨rfl, _⟩ | ⟨old, _⟩
    · exact .inr nothing
    · rcases List.mem_append.mp old with old | new
      · exact .inl old
      · rw [List.mem_singleton.mp new]
        exact .inr Plain.nil
  case join => rw [join_strands h]; exact replaced' nothing
  case joinOne =>
    obtain ⟨_, _, _, _, _, same⟩ := joinOne_strands h
    rw [same]
    exact replaced' nothing
  case share => rw [ctlShare_strands h]; exact replaced' nothing
  case close handle dest next => exact (other _ _ _ rfl).elim
  case atomicBegin => rw [(ctlAtomicBegin_strands h).2]; exact replaced' nothing
  case atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · rename_i y ys he
      cases h
      rw [setStrand_strands, OwnStep.complete_strands _ he]
      exact replaced' ((complete_plain he).append nothing)
    · cases h
  case input => rw [ctlInput_strands h]; exact replaced' nothing
  case host =>
    obtain ⟨_, same, _⟩ := ctlHost_strands h
    rw [same]
    exact replaced' nothing
  case endExecution =>
    rw [ctlEnd_strands h]
    exact fun _ => .inl
  all_goals simp [Control.realizable, Control.concurrent] at ok

/-! ## The row of a close -/

variable [Code C P]

/-- The last access of the row of a close is its one write of the result's
binding, after which the store is the row's. -/
theorem close_access (d : RowDone C P Ty) {x y : String} {pre : List (Ev Ty)}
    (split : d.node.evs = pre ++ [.close x y]) :
    ∃ a : RowAccess d.toRowRun, (RowEvent.accesses a.prior).length = (d.captures pre).accesses ∧
      a.access.place = Place.binding d.f.act x ∧ a.after = d.store := by
  have pos := d.toRowRun.capturePositions pre
  have count : (RowEvent.accesses d.events).length = (d.captures pre).accesses + 1 := by
    rw [d.toRowRun.access_count, split, pos.2.2.2 [.close x y], List.length_append, ← pos.2.1]
    rfl
  obtain ⟨a, at_⟩ := d.toRowRun.access_at (d.captures pre).accesses (by rw [count]; exact Nat.lt_succ_self _)
  have ev : a.atEvent pre (.close x y) (RowShape.bindWrite x) := ⟨[], [], [], split, rfl, at_⟩
  refine ⟨a, at_, RowShape.bind_place (d := d.toRowContext) ev rfl, ?_⟩
  have final := RowPrefixReferencesProof.final_snapshot d.toRowContext
  rw [count, ← at_, a.snapshot_after] at final
  exact Option.some.inj final

/-- The row of a close leaves a whole `None` at the binding of its result. -/
theorem close_left (d : RowDone C P Ty) {x y : String} (last : d.node.evs.getLast? = some (.close x y)) :
    d.store.root? (.binding d.f.act x) = some (.owned (.agg false 0 .nil)) := by
  have split := StructuralRow.split_last last
  generalize d.node.evs.dropLast = pre at split
  have held := (d.toRowRun.event_writes split).2
  obtain ⟨a, at_, place, final⟩ := close_access d split
  have both : ((Written.value (some (.owned (.agg false 0 .nil))) : Written Ty).leaves d.R.tc
      (leftAt d.snapshot (RowEvent.accesses d.events) (d.captures pre).accesses) &&
      writesHeld d.R.tc d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + 1) [] []) = true := held
  have here := (Bool.and_eq_true_iff.mp both).1
  rw [← at_, a.left, place] at here
  simp only [Written.leaves, Bool.and_eq_true, beq_iff_eq] at here
  rw [final] at here
  exact here.2

omit [Code C P] in
/-- A binding the analysis lets a moved operand consume is live before it. -/
theorem moved_live {c : Ctx Ty} {a : AState Ty} {y : String} (own : c.body.isOwn y = true)
    (clean : (useLeaves c a [.use (wholeOf y) .move]).2 = []) : y ∈ a.live := by
  have clean : (useLeaf c a (.use (wholeOf y) .move)).2 = [] := by simpa [useLeaves] using clean
  have accept : accessRejection c a (wholeOf y) = none := by
    cases accept : accessRejection c a (wholeOf y) with
    | some r => simp [useLeaf, accept] at clean
    | none => rfl
  have placed := access_placed accept
  simp only [placeRejection] at placed
  split at placed
  · cases placed
  have root : ownRoot c (wholeOf y) = some y := by simp [ownRoot, wholeOf, own]
  have dead : deadUseRejection c a (wholeOf y) = none := by simpa [holderOf, wholeOf] using placed
  simp only [deadUseRejection, root] at dead
  split at dead
  · rename_i live
    exact List.contains_iff_mem.mp live
  · cases dead

/-- The binding a close consumes still holds its handle after the row: the
analysis has it live before the event, where the store holds each live
binding's value at its type, and the event writes the result's binding
alone. -/
theorem handle_left (d : RowDone C P Ty) {x y : String} (last : d.node.evs.getLast? = some (.close x y)) :
    ∃ o, d.store.root? (.binding d.f.act y) = some (.owned (.handle o)) := by
  have clean := accepted_last_event d.reached.1.1 d.toRowWhole.nodeAtNode last
  have typed := typed_last_event d.reached.1.2.2.2.1 d.body d.atNode last
  obtain ⟨th, decl, handle, ne⟩ : ∃ th, d.b.decl? y = some (th, .own) ∧ d.R.tc.handle th = true ∧ x ≠ y := by
    simp only [evTyped] at typed
    split at typed
    · rename_i tx th dx dy
      simp only [Bool.and_eq_true, bne_iff_ne] at typed
      exact ⟨th, dy, typed.1.1.1, typed.1.2⟩
    · cases typed
  have live : y ∈ (stateBeforeLast d.context d.input d.node.evs).live :=
    moved_live (c := d.context) (by show d.b.isOwn y = true; simp [Body.isOwn, decl]) clean
  have split := StructuralRow.split_last last
  unfold stateBeforeLast at live
  generalize d.node.evs.dropLast = pre at split live
  obtain ⟨u, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨[.close x y], split.symm⟩
  have shaped := (RowBoundary.boundary_sound d.toRowContext (EntryKeys.entryKeySetsHeld d.toRowContext)
    (RowShape.endShaped d) _ pre u prior rfl cut).shaped.1
  rw [RowFormedStep.boundaryHoles_nil d.toRowContext (e := .close x y) (post := []) split,
    show (d.captures pre).input = _ from (d.toRowRun.capturePositions pre).2.2.1] at shaped
  unfold liveFit at shaped
  have fit := List.all_eq_true.mp shaped y live
  simp only [decl, holdsFitExcept, exemptUnder, List.filterMap_nil, List.contains_nil, Bool.false_or] at fit
  obtain ⟨o, held⟩ : ∃ o, u.root? (.binding d.f.act y) = some (.owned (.handle o)) := by
    split at fit
    · rename_i v get
      have get : u.root? (.binding d.f.act y) = some (.owned v) := get
      have law := RowEditAccess.lawful d.toRowContext
      have data : d.R.tc.primitive th = false := by
        cases prim : d.R.tc.primitive th with
        | false => rfl
        | true => rw [(law.2.2.2.2.2.1 th prim).1] at handle; cases handle
      cases v with
      | handle o => exact ⟨o, get⟩
      | _ => simp [fitsTyExcept, fitsF, handle, data] at fit
    · cases fit
  obtain ⟨a, at_, place, final⟩ := close_access d split
  have before : a.before = u := by
    have here := a.path.storeBefore (point := d.f.point)
    have there := (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
    rw [← at_] at there
    exact Option.some.inj (here.symm.trans there)
  refine ⟨o, ?_⟩
  rw [← held, ← before, ← final]
  rcases a.advance.storeEffect with ⟨same, _⟩ | ⟨v, put, _, _⟩
  · rw [same]
  · obtain ⟨w, eq, _⟩ := HandleCount.put_root_value put
    rw [eq, place]
    exact Store.root?_setRoot_other _ _ fun eq => ne (Root.binding.inj eq).2.symm

/-- A completed row that ends with a close leaves the handle it consumes in
one binding of its frame, and its result goes to another. -/
theorem close_ready {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {handle dest : Place} {k : P} (reach : R.Reached m) (agreed : R.AgreedRun m)
    (run : RunningFrame R.code R.env m s st f) (hfr : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs (.close handle dest k)) :
    ∃ x y o, handle = Place.binding f.act y ∧ dest = Place.binding f.act x ∧
      store.root? (.binding f.act y) = some (.owned (.handle o)) := by
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of reach run res
  let d : RowDone C P Ty := SharesKept.contextOf reach agreed run hfr res at'
  obtain ⟨x, y, last, from_, to, _⟩ :=
    RowControl.close_event d (handle := handle) (dest := dest) (n := k) rfl
  obtain ⟨o, held⟩ := handle_left d last
  exact ⟨x, y, o, from_, to, held⟩

/-- The step of a close leaves a whole `None` at the binding of its result. -/
theorem close_store {m' : Machine P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {handle dest : Place} {k : P} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (res : R.result m st f = .ok store evs (.close handle dest k)) :
    m'.store.root? dest.root = some (.owned (.agg false 0 .nil)) := by
  have run := SharesKept.running_of h hp hm hfr
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of h.1 run res
  obtain ⟨x, y, last, rfl, rfl, _, ne⟩ := RowControl.close_names h.1 h.2.2.2.2.2.1 run hfr res at'
  let d : RowDone C P Ty := SharesKept.contextOf h.1 h.2.2.2.2.2.1 run hfr res at'
  obtain ⟨_, _, _, _, _, put, _⟩ :=
    RowControl.close_step d (m' := m') h hfr (y := y) (dest := Place.binding d.f.act x) (n := k) rfl
  refine ((ConsumeKeeps.Released.of_put put).root _ fun eq => ne (Root.binding.inj eq).2).trans ?_
  exact close_left d last

/-- No reference the first of the frames holds valid selects a part of the
place `q` or a range under it, or depends on a key set in it. -/
def Clears (R : Realized C P Ty) (u : Store) (frames : List (Frame P)) (q : Place) : Prop :=
  ∀ f callers, frames = f :: callers → ∀ fn j a, R.nodeOf f.point = some (fn, j) → R.stateAt fn j = some a →
    ∀ z ∈ a.holders, z.invalid = none → ∀ held, u.root? (.binding f.act z.name) = some held →
      held.selectsInside q = false ∧ ∀ k ∈ held.selectors, q.covers k = false

/-- The analysis judged the write of a close's result, and ends every reference
to a part of the binding it writes and every one that depends on it. -/
theorem close_clears {m' : Machine P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {handle dest : Place} {k : P} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (res : R.result m st f = .ok store evs (.close handle dest k)) :
    Clears R m'.store ({ f with point := k } :: callers) dest := by
  have reach := h.1
  have run := SharesKept.running_of h hp hm hfr
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of reach run res
  obtain ⟨x, y, last, rfl, rfl, _, _⟩ := RowControl.close_names reach h.2.2.2.2.2.1 run hfr res at'
  have other : ∀ o hd n, Control.close (P := P) (Place.binding f.act y) (Place.binding f.act x) k ≠
      .atomicBegin o hd n := fun _ _ _ eq => by cases eq
  have after := SharesKept.after_row reach h.2.2.2.2.2.1 run hfr res at' (at'.unbegun other)
  let d : RowDone C P Ty := SharesKept.contextOf reach h.2.2.2.2.2.1 run hfr res at'
  obtain ⟨_, _, _, _, _, put, _⟩ :=
    RowControl.close_step d (m' := m') h hfr (y := y) (dest := Place.binding d.f.act x) (n := k) rfl
  have release := ConsumeKeeps.Released.of_put put
  have kept : ∀ n held, m'.store.root? (.binding f.act n) = some held → store.root? (.binding f.act n) = some held := by
    intro n held root
    by_cases eq : Root.binding f.act n = .binding f.act y
    · rw [eq] at root
      obtain ⟨v, stored, empty, _⟩ := ConsumeKeeps.put_shape put
      have gone : m'.store.root? (Place.binding d.f.act y).root = none := by
        rw [stored, Store.root?_setRoot_self, empty rfl]
      cases gone.symm.trans root
    · exact (release.root _ eq).symm.trans root
  have typed := typed_last_event reach.1.2.2.2.1 at'.body at'.atNode last
  obtain ⟨tx, decl⟩ : ∃ tx, b.decl? x = some (tx, .own) := by
    simp only [evTyped] at typed
    split at typed
    · rename_i tx th dx dy
      exact ⟨tx, dx⟩
    · cases typed
  obtain ⟨u, shape⟩ : ∃ u, d.output = (writeEffect d.context u (wholeOf x)).bind x := by
    have last : d.node.evs.getLast? = some (.close x y) := last
    rw [d.output_after, Creation.last_event last, List.foldl_append]
    exact ⟨_, rfl⟩
  obtain ⟨G, shared⟩ := after.frame (at'.no_begin other)
  have outside : passedRefsOutside store f.act = true := (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).1
  have rooted : R.rootTy st.frames store (.binding f.act x) = some tx := by
    rw [hfr]
    simp [Realized.rootTy, stackRootTy, at'.point, at'.body, decl]
  obtain ⟨k', next, edge⟩ : Strands.EdgeTo R.nodeOf fn node k := (RowControl.control_edge d).2
  have edge := RowControl.edge_cases edge
  intro f' callers' same fn' j' a' point state z hz valid held root
  obtain ⟨rfl, rfl⟩ := List.cons.inj same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (next.symm.trans point))
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 at'.body
  have left := at'.left
  simp only [Realized.outAt, Realized.analysis, at'.body, Option.map_some, Option.bind_some] at left
  have tr := Joins.edge_transfer pass reach.1.2.1 at'.body at'.atNode edge left (Realized.ins_of_stateAt at'.body state)
  obtain ⟨g, hg, name, good, _⟩ := tr.refs z hz valid
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
  rw [Holder.atHeader_invalid] at good
  rw [Holder.atHeader_name] at name
  have holder := SharesKept.holder_of_frame shared hw good
  obtain ⟨sel, wit⟩ := holder.1
  have written : w ∈ (writeEffect (ctxAt R.tc (R.pr fn) b j) u (wholeOf x)).holders := by
    have mem : w ∈ d.output.holders := hw
    rw [shape] at mem
    exact mem
  have clear := SharesKept.surviving_clear (c := ctxAt R.tc (R.pr fn) b j) decl written good wit
    (StepShares.output_paths d at'.output w hw sel.loc wit.1.2.2.1).1 after.ranges rooted outside
  have root := kept _ _ root
  rw [← name] at root
  refine ⟨?_, SharesKept.surviving_missed (c := ctxAt R.tc (R.pr fn) b j) (RowEditAccess.lawful d.toRowContext) decl written good holder.2 shared.2.2
    after.ranges rooted outside root⟩
  rw [Option.some.inj (root.symm.trans wit.1.1)]
  exact clear

/-! ## Every machine of an agreed run -/

/-- Only a close can add a delivery. The selected row determines what
the new queue knows of its receiver. -/
theorem delivery_step {m' : Machine P} {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop}
    (real : RealizesOn on over R.code R.env R.tc R.pr R.prog R.nodeOf R.val) (here : on m)
    (reach : Reaches R.code R.env (Machine.start R.code) m) (shapes : StrandsShape R.tc R.prog R.nodeOf m)
    (found : m.strand? s = some st) (step : stepBy R.code R.env m s = some m')
    (post : List (Frame P) → Place → Prop)
    (closedRow : ∀ {f callers store evs handle d k}, RunningFrame R.code R.env m s st f →
      st.frames = f :: callers → R.result m st f = .ok store evs (.close handle d k) →
      post ({ f with point := k } :: callers) d)
    (alone : ∀ o d, .endOfLife o (some d) ∈ st.pending → st.pending = [.endOfLife o (some d)]) :
    ∀ y ∈ m'.strands, (y ∈ m.strands ∧ y.id ≠ s) ∨ Plain y.pending ∨
      ∃ o d, y.pending = [.endOfLife o (some d)] ∧ post y.frames d := by
  obtain ⟨u, e, next, eq⟩ := ConsumeKeeps.stepBy_commit step
  have strands : m'.strands = u.strands := by
    rw [eq]
    rfl
  obtain ⟨live, ⟨st0, found0, going⟩, fuel⟩ := stepStrand_next_shape next
  obtain rfl := Option.some.inj (found.symm.trans found0)
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := shapes.2.2 st mem
  have sid : st.id = s := ExitOthers.strand_id found
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending live found going fuel hp] at next
    intro y hy
    rw [strands] at hy
    refine (pending_step (st := { st with steps := st.steps + 1, pending := rest }) ?_ next y hy).imp
      (fun old => ⟨old.1, fun same => old.2 (same.trans sid.symm)⟩) .inl
    intro o d inside
    have whole := alone o d (by rw [hp]; exact List.mem_cons_of_mem _ inside)
    rw [hp] at whole
    have none_ : rest = [] := (List.cons.inj whole).2
    rw [show ({ st with steps := st.steps + 1, pending := rest } : Strand P).pending = rest from rfl, none_] at inside
    cases inside
  | nil =>
    have nothing : Plain st.pending := by
      rw [hp]
      exact Plain.nil
    have two : (∀ y ∈ u.strands, y ∈ m.strands ∨ Plain y.pending) →
        ∀ y ∈ m'.strands, (y ∈ m.strands ∧ y.id ≠ s) ∨ Plain y.pending ∨
          ∃ o d, y.pending = [.endOfLife o (some d)] ∧
            post y.frames d := by
      intro all y hy
      rw [strands] at hy
      rcases all y hy with old | plain
      · by_cases same : y.id = s
        · have lookup := strand?_of_nodup shapes.1 old
          rw [same, found] at lookup
          rw [Option.some.inj lookup.symm]
          exact .inr (.inl nothing)
        · exact .inl ⟨old, same⟩
      · exact .inr (.inl plain)
    rcases shape.mode with mode | ⟨g, rest, ids, k, hfr, mode, _⟩ |
        ⟨g, rest, o, hd, seen, k, hfr, mode, _, _⟩ |
        ⟨g, rest, k, dest, writes, produced, hfr, mode⟩
    · rw [stepStrand_row live found going fuel hp mode] at next
      unfold rowStep at next
      have hr : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      rw [hr] at next
      cases hfr : st.frames with
      | nil => simp [hfr] at next
      | cons f callers =>
        have run : RunningFrame R.code R.env m s st f := ⟨reach, live, found, hp, mode, callers, hfr⟩
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at next
        | ok store es ctl =>
          simp only [hfr, res] at next
          by_cases closes : ∃ hd d k, ctl = .close hd d k
          · obtain ⟨hd, d, k, rfl⟩ := closes
            obtain ⟨mc, pend, closed, _, same⟩ := ctlClose_strands next
            have quiet : ({ st with steps := st.steps + 1, frames := f :: callers } : Strand P).redirect = [] :=
              shape.redirect
            rw [Strand.reached_nil quiet, Strand.reached_nil quiet] at closed
            intro y hy
            rw [strands, same] at hy
            rcases mem_setL hy with ⟨rfl, _⟩ | ⟨old, ne⟩
            · right
              show Plain (pend ++ st.pending) ∨ ∃ o d, pend ++ st.pending = [.endOfLife o (some d)] ∧
                post ({ f with point := k } :: callers) d
              rw [hp, List.append_nil]
              rcases ExitHistory.close_owes closed with rfl | ⟨o, r, rfl, rfl | rfl⟩
              · exact .inl Plain.nil
              · refine .inl ?_
                intro _ _ mem
                simp at mem
              · exact .inr ⟨o, d, rfl, closedRow run hfr (store := store) (evs := es) res⟩
            · left
              have old : y ∈ (m.afterRow st.id store es).strands := old
              rw [Machine.afterRow_strands] at old
              exact ⟨old, fun same => ne (same.trans sid.symm)⟩
          · obtain ⟨_, _, _, hz⟩ := realizes_at real run (fun _ => here)
            rw [res] at hz
            obtain ⟨_, _, _, _, acts, _⟩ := stepRealizes_ok hz
            simp only [stepActs, Bool.and_eq_true] at acts
            refine two fun y hy => ?_
            have left : y ∈ (m.afterRow st.id store es).strands ∨ Plain y.pending := control_step (st := { st with steps := st.steps + 1, frames := f :: callers }) hp
              (controlMatches_realizable acts.2) (fun hd d k eq => closes ⟨hd, d, k, eq⟩) next y hy
            rw [Machine.afterRow_strands] at left
            exact left
    · obtain ⟨X, same, _, empty, _⟩ := Hold.joining_out live found going fuel hp mode hfr next
      refine two ?_
      rw [same]
      exact replaced' (by rw [empty]; exact Plain.nil)
    · obtain ⟨X, same, _, empty, _⟩ := Hold.atomic_out live found going fuel hp mode hfr
        next
      refine two ?_
      rw [same]
      exact replaced' (by rw [empty]; exact nothing)
    · refine two ?_
      rw [HostPlaces.resume_strands live found going fuel hp mode hfr next]
      exact replaced' nothing

/-- What a step of a strand leaves in each queue: a strand's old one, one that
owes no delivery, or that of a close whose binding holds a `None` that no
reference its frame holds valid selects a part of. -/
theorem step_left {m' : Machine P} (h : R.StepFrom m s st m')
    (alone : ∀ o d, .endOfLife o (some d) ∈ st.pending → st.pending = [.endOfLife o (some d)]) :
    ∀ y ∈ m'.strands, (y ∈ m.strands ∧ y.id ≠ s) ∨ Plain y.pending ∨
      ∃ o d, y.pending = [.endOfLife o (some d)] ∧ m'.store.root? d.root = some (.owned (.agg false 0 .nil)) ∧
        Clears R m'.store y.frames d := by
  refine delivery_step (R := R) h.1.1 (.inr ⟨trivial, rfl⟩) h.1.2.2.1 (reached_strands h.1.1 h.1.2.2.1)
    h.2.2.1 h.2.2.2.1 (fun fs d => m'.store.root? d.root = some (.owned (.agg false 0 .nil)) ∧
      Clears R m'.store fs d) ?_ alone
  intro f callers store evs handle d k run frames res
  exact ⟨close_store h run.2.2.2.1 run.2.2.2.2.1 frames res,
    close_clears h run.2.2.2.1 run.2.2.2.2.1 frames res⟩

/-- A strand that owes an end of life that delivers owes nothing else, and the
place it delivers to holds the whole `None` its close wrote, which no reference
its frame holds valid selects a part of. -/
theorem delivery_held (reach : R.Reached m) (run : R.AgreedRun m) :
    ∀ y ∈ m.strands, ∀ o d, .endOfLife o (some d) ∈ y.pending →
      y.pending = [.endOfLife o (some d)] ∧ m.store.root? d.root = some (.owned (.agg false 0 .nil)) ∧
        Clears R m.store y.frames d := by
  induction run with
  | start _ _ =>
    intro y hy _ _ due
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    cases due
  | @step m m' src run step _ _ _ old =>
    have here : R.Reached m := reach.before (OpenStates.reaches_of_agreed run) step
    have nodup0 := (reached_inv1 here.1 here.2.2.1).1.1
    have kept : ∀ {y : Strand P} {o : ObjId} {d : Place}, m.ended = none → y ∈ m.strands →
        y.pending = [.endOfLife o (some d)] →
        ∃ f callers x, y.frames = f :: callers ∧ d = Place.binding f.act x ∧ f.act.1 = y.id := by
      intro y o d live mem due
      have found := strand?_of_nodup nodup0 mem
      have origin : ExitFacts.lifeReceiver R y.frames (some d) [] :=
        pendingHeadOrigin C P Ty R m y.id y _ _ here live found due
      obtain ⟨f, callers, x, frames, place⟩ := origin.root
      exact ⟨f, callers, x, frames, place,
        ExitHistory.frame_ids here live mem f (by rw [frames]; exact List.mem_cons_self)⟩
    have carry : ∀ {y : Strand P} {d : Place} {o : ObjId}, m.ended = none → y ∈ m.strands →
        y.pending = [.endOfLife o (some d)] → m.store.root? d.root = some (.owned (.agg false 0 .nil)) →
        Clears R m.store y.frames d →
        (∀ r, StrandLocal.Readable y.id y.holding r → m'.store.root? r = m.store.root? r) →
        m'.store.root? d.root = some (.owned (.agg false 0 .nil)) ∧ Clears R m'.store y.frames d := by
      intro y d o live before owes value clears same
      obtain ⟨f, callers, x, frames, rfl, own⟩ := kept live before owes
      refine ⟨(same (.binding f.act x) own).trans value, ?_⟩
      intro f' callers' eq fn j a point state z hz valid held root
      have head : f' = f := (List.cons.inj (eq.symm.trans frames)).1
      subst head
      rw [same (.binding f'.act z.name) own] at root
      exact clears f' callers' eq fn j a point state z hz valid held root
    intro y hy o d due
    cases src with
    | strand s =>
      have taken : stepBy R.code R.env m s = some m' := step
      obtain ⟨u, e, next, _⟩ := ConsumeKeeps.stepBy_commit taken
      obtain ⟨live, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape next
      have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
      have h : R.StepFrom m s st m' := ⟨here, run.agree, found, taken, run.share, run, reach.edge here.2.2.1 taken⟩
      rcases step_left h (fun o d owes => (old here st mem o d owes).1) y hy with ⟨before, ne⟩ | plain | ⟨o', d', owes, value, clears⟩
      · obtain ⟨owes, value, clears⟩ := old here y before o d due
        obtain ⟨f, callers, x, frames, _⟩ := kept live before owes
        refine ⟨owes, carry live before owes value clears ?_⟩
        exact (OtherStrands.other_reads_kept h ne (strand?_of_nodup nodup0 before)
          (by rw [frames]; simp)).root
      · exact (plain o d due).elim
      · rw [owes] at due
        cases List.mem_singleton.mp due
        exact ⟨owes, value, clears⟩
    | host s =>
      obtain ⟨st, k, dest, writes, next, live, found, mem, _, _, mode, strands⟩ := HostCalls.produced_strands step
      have idle := HostCalls.idle here.1 here.2.2.1 mem ⟨_, _, _, _, _, mode⟩
      rw [strands] at hy
      rcases mem_setL hy with ⟨rfl, _⟩ | ⟨before, ne⟩
      · have due : Pending.endOfLife o (some d) ∈ st.pending := due
        rw [idle] at due
        cases due
      · obtain ⟨owes, value, clears⟩ := old here y before o d due
        have ne : y.id ≠ s := fun same => ne (same.trans (ExitOthers.strand_id found).symm)
        refine ⟨owes, carry live before owes value clears ?_⟩
        exact (OtherStrands.same_of_quiet here.2.2.1 step (OtherStrands.production_quiet here run.agree.1 step ne
          (strand?_of_nodup nodup0 before))).root
    | terminate =>
      obtain ⟨_, _, _, strands, _, _, store, _⟩ := stepAt_terminate step
      rw [strands] at hy
      rw [store]
      exact old here y hy o d due

end Receivers
end Kernel
