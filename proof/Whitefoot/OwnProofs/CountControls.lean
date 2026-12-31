module

public import Whitefoot.OwnProofs.CountRows
public import Whitefoot.OwnProofs.StatementBindingsTyped
public import Whitefoot.OwnProofs.ReleaseWalks

/-!
# The controls of a row keep the count of handles

Each control a realized row ends with passes `StrandCount.Count` from the
machine before the row to the machine after its step: the handles the row took
from the store for its control (`CountRows.row_moves`) are where the control
puts them. A creation's are in the new state, a call's and a start's in the
new activation's bindings, and a return's in the places it writes, in the
strand's result for its join, in the binding the strand's own release takes
them from, or in the ordered results of the entry.
-/

@[expose] public section


namespace Kernel
namespace CountControls

open HandleCount HandleMoves StrandJoins ReturnPlaces Strands StrandCount CountRows Hold HandleTypes

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m M1 m₂ : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {env : Env}
  {accs : List Access} {eff e : List Effect} {hist hist' : Option (List (ObjId × ObjKind × Ty))}

/-- A machine that keeps the count of its handles, a row it runs, and the
machine `M1` the row leaves to its control. Where the machine `m₂` of the step
has a list, it goes on from that of `m`, and the handles the control carries
are of the list, at their types. -/
structure Taken (R : SeqRun C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (u : Store) (evs : List RowEvent) (ctl : Control P) (M1 : Machine P) (fn j : Nat) (b : Body Ty)
    (node : Node Ty) (hist hist' : Option (List (ObjId × ObjKind × Ty))) (m₂ : Machine P) : Prop where
  reach : R.Reached m
  run : R.AgreedRun m
  count : Count R (fun _ => 0) m hist
  joins : Joins R m.strands
  running : R.Running m st.id st f
  res : R.result m st f = .ok u evs ctl
  row : Hold.RowStep R m st f callers u ctl M1 fn j b node
  moves : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun o => ctl.carriedHandles.count o) m M1
    (says R hist' m₂.strands)
  objects : ∀ o ob, (o, ob) ∈ M1.objects → o.2 < (m.counts o.1).creations
  trace : m.trace.toList <+: M1.trace.toList
  grows : ∀ H', hist' = some H' → ∃ H, Grows R H H' m st.id
  handed : ∀ H', hist' = some H' → ∀ e ∈ node.evs, ∀ p ∈ handlesCarried R.tc R.prog b e ctl, p ∈ H'

namespace Taken

theorem live (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) : m.ended = none := T.running.2.1

theorem nodup (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) : (m.strands.map Strand.id).Nodup :=
  (reached_inv1 T.reach.1 T.reach.2.2.1).1.1

theorem unique (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) : Unique m.store :=
  T.reach.2.2.1.wellFormed.2.1

theorem kept (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) : Kept m.store u := by
  have exec := T.res
  unfold Realized.result at exec
  exact row_kept _ ⟨T.unique, T.count.active, rfl⟩ exec

theorem top (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) : f ∈ st.frames := by
  rw [T.row.hfr]
  exact List.mem_cons_self

theorem going (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) : st.completed = false := by
  cases h : st.completed with
  | false => rfl
  | true =>
    have none_ := ((reached_inv1 T.reach.1 T.reach.2.2.1).1.2.2 st T.row.hmem).done h
    rw [T.row.hfr] at none_
    cases none_

theorem act (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) : R.order.home f.act.1 = st.id :=
  ExitHistory.frame_ids T.reach T.live T.row.hmem f T.top

theorem act_of (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) {r : Root} {x y : String} {a : ActId}
    (own : r = .binding f.act y) (root : r = .binding a x) : R.order.home a.1 = st.id := by
  rw [← (Root.binding.inj (own.symm.trans root)).1]
  exact T.act

theorem origin (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) : R.order.home f.origin = st.id :=
  (StackOrder.frameOrigin T.reach T.row.hmem f T.top).trans T.act

theorem result (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) : st.result = none :=
  T.joins.unfinished st T.row.hmem T.going

theorem writes (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) {n : Nat} :
    ∀ o ∈ ({ st with frames := f :: callers, steps := n } : Strand P).writes, o ∈ st.holding := fun _ h =>
  ExitSeparate.writeHolding_mem ((reached_strands T.reach.1 T.reach.2.2.1).2.2 st T.row.hmem).within h

theorem kids_eq (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) :
    kids st = f.children ++ callers.flatMap (·.children) := by
  simp [kids, awaited, T.row.hmode, T.row.hfr]

theorem unmarked (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) (o : ObjId) :
    mark st o = if st.holding.contains o then 1 else 0 := by
  simp [mark, T.row.hmode, Mode.begun]

/-- The control writes `v` to a place that owns nothing. -/
theorem write (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) {M M' : Machine P} {d : Place} {v : Held}
    {n : Nat} {c : ObjId → Nat} (mv :
      Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) c m M (says R hist' m₂.strands))
    (ok : lifecycleWrite M st.id ({ st with frames := f :: callers, steps := n } : Strand P).writes d v = .ok M')
    (mine : ∀ a x, d.root = .binding a x → R.order.home a.1 = st.id) (quiet : Quiet M.store d)
    (typed : ∀ t, M.store.put d (some v) = some t → (says R hist' m₂.strands).holds M.store →
      (says R hist' m₂.strands).holds t) :
    Moves R.order.home st.id st.holding [] [] [] (fun o => v.handleList.count o) c m M' (says R hist' m₂.strands) := by
  have put := Moves.write (home := R.order.home) (mv.unique T.unique) ok (T.count.out T.row.hmem mv) T.writes
    (fun a x h _ => mine a x h) typed
  refine (mv.trans put).weaken (fun _ h => h) (fun _ h => h) fun o => ?_
  have none_ := quiet_count quiet o
  show 0 + v.handleList.count o + c o = v.handleList.count o + (c o + heldCount o (M.store.get? d))
  omega

/-- What the frame's function gives a binding is its type after the step. -/
theorem named (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) (back : Whole R st.id m m₂ hist')
    {H : List (ObjId × ObjKind × Ty)} {x : String} {t : Ty} (root : TypedRoot R H m₂.strands (.binding f.act x) t) :
    Named R fn x t :=
  root_named T.reach back.names.1 T.row.hmem T.top T.row.rf.point root

/-- A write of a binding of the running activation keeps the types of the
handles where its value holds only handles of the list at the type its function
gives the binding. -/
theorem binding (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) (back : Whole R st.id m m₂ hist')
    {x : String} {v : Held} (good : ∀ H, hist' = some H → ∀ t, Named R fn x t → GoodHeld R.tc H t v) {s t : Store}
    (put : s.put (Place.binding f.act x) (some v) = some t) (before : (says R hist' m₂.strands).holds s) :
    (says R hist' m₂.strands).holds t :=
  says_put (fun H eq T' root => ⟨T', by simp [RowKept.walk, Place.binding], good H eq T' (T.named back root)⟩) put before

/-- What the program checks of the row's last event. -/
theorem lastTyped (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) {e : Ev Ty}
    (last : node.evs.getLast? = some e) : evTyped R.tc R.prog fn b e = true :=
  (callsTyped_at T.reach.1.2.2.2.1 T.row.rf.body (List.mem_of_getElem? T.row.rf.hn) (List.mem_of_getLast? last)).1

/-- A strand that awaits nothing and keeps the frames below the head joins no
strand it did not join. -/
theorem linked (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) {st' : Strand P}
    (mode : awaited st'.mode = [])
    (frames : ∀ g ∈ st'.frames, g ∈ callers ∨ g.children = [] ∨ g.act = f.act ∧ ∀ i ∈ g.children, i ∈ f.children) :
    ∀ a i, Linked st' a i → Linked st a i := by
  refine fun a i => Linked.back mode fun g hg i hi => ?_
  rcases frames g hg with old | none_ | ⟨act, sub⟩
  · exact ⟨g, by rw [T.row.hfr]; exact List.mem_cons_of_mem _ old, rfl, hi⟩
  · rw [none_] at hi
    cases hi
  · exact ⟨f, T.top, act.symm, sub i hi⟩

/-- A control after which the strand goes on in the same activation. -/
theorem onward (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) {n : P} {k : Nat} {x y : ObjId → Nat}
    (mv : Moves R.order.home st.id st.holding [] [] [] x y m m₂ (says R hist' m₂.strands))
    (strands : m₂.strands = setL m.strands { st with frames := { f with point := n } :: callers, steps := k })
    (sum : ∀ o, x o = y o) (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  refine T.count.same T.live T.nodup mv T.row.hmem rfl (by exact rfl) strands rfl rfl ?_ (fun o => ?_) (fun _ h => h)
    T.row.hpend0 T.row.hpend0 T.going (fun g hg => ?_) (fun i hi => ?_) back
    (T.linked (congrArg awaited T.row.hmode) fun g hg => (List.mem_cons.mp hg).elim
      (fun h => .inr (.inr (by rw [h]; exact ⟨rfl, fun _ h => h⟩))) .inl)
  · rw [T.kids_eq]
    simp [kids, awaited, T.row.hmode]
  · have eq := sum o
    show mark st o + 0 + x o = mark st o + 0 + y o
    omega
  · rw [T.row.hfr] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨g, List.mem_cons_of_mem _ hg, rfl⟩
  · have hi : i ∈ awaited st.mode := hi
    rw [T.row.hmode] at hi
    cases hi

end Taken

theorem goto {n : P} (T : Taken R m st f callers u evs (.goto n) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers (.goto n)
      accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  have strands := goto_strands hss
  rw [T.row.hM1s] at strands
  have mv : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) M1 m₂ (says R hist' m₂.strands) := by
    simp only [applyControl] at hss
    cases hss
    exact .setStrand _ _
  exact T.onward (T.moves.trans mv) strands (fun o => by simp [Control.carriedHandles, Control.handles, Control.passes]) back

/-- A row that creates an object ends in the event that shares it. -/
theorem Taken.creation {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {dest : Place} {n : P}
    (T : Taken R m st f callers u evs (.create k w v dest n) M1 fn j b node hist hist' m₂) :
    ∃ x src t, node.evs.getLast? = some (.share x src t) ∧ dest = Place.binding f.act x ∧
      Creates R m st.id (f.origin, (m.counts f.origin).creations) (k, t) ∧
      (b.decl? x).any (fun d => (R.tc.object d.1).any (·.1 == k)) = true := by
  obtain ⟨fn', j', b', node', a, J⟩ := judged T.reach T.running T.res
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (T.row.rf.point.symm.trans J.point))
  obtain rfl := Option.some.inj (T.row.rf.body.symm.trans J.body)
  obtain rfl := Option.some.inj (T.row.rf.hn.symm.trans J.atNode)
  have hc := J.control
  unfold controlMatches at hc
  generalize nodeReleases _ a node.evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp hc).2
  split at hk
  · rename_i x src t last
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨x, src, t, last, hk.1.2, ⟨st, f, u, evs, w, v, dest, n, fn, j, b, node, x, src, T.running, T.res,
      J.point, J.body, J.atNode, last, rfl⟩, hk.1.1.1.1⟩
  · contradiction

/-- A row that gives a further handle ends in the event that reads the handle,
whose state type the new binding's type names. -/
theorem Taken.further {o : ObjId} {dest : Place} {n : P}
    (T : Taken R m st f callers u evs (.share o dest n) M1 fn j b node hist hist' m₂) :
    ∃ x, dest = Place.binding f.act x ∧
      ∀ H, hist' = some H → ∀ t, Named R fn x t → GoodHeld R.tc H t (.owned (.handle o)) := by
  obtain ⟨fn', j', b', node', a, J⟩ := judged T.reach T.running T.res
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (T.row.rf.point.symm.trans J.point))
  obtain rfl := Option.some.inj (T.row.rf.body.symm.trans J.body)
  obtain rfl := Option.some.inj (T.row.rf.hn.symm.trans J.atNode)
  have hc := J.control
  unfold controlMatches at hc
  generalize nodeReleases _ a node.evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp hc).2
  split at hk
  · rename_i x h last
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    refine ⟨x, hk.1.1, fun H eq t named => ?_⟩
    have typed := T.lastTyped last
    simp only [evTyped] at typed
    split at typed
    · rename_i tx th decl place
      simp only [Bool.and_eq_true] at typed
      obtain ⟨_, kind⟩ := typed
      rw [(named.decl T.row.rf.body decl).1]
      refine goodHeld_handle fun u state => T.handed H eq _ (List.mem_of_getLast? last) _ ?_
      show (o, u) ∈ (((b.placeTy R.tc h).bind R.tc.object).map (o, ·)).toList
      simp [place, (further_object kind).symm.trans state]
    · cases typed
  · contradiction

theorem create {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {dest : Place} {n : P}
    (T : Taken R m st f callers u evs (.create k w v dest n) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.create k w v dest n) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  have strands := ctlCreate_strands hss
  rw [T.row.hM1s] at strands
  obtain ⟨y, own⟩ := OpenStates.dest_own T.reach T.running T.res rfl dest List.mem_cons_self
  have root : dest.root = .binding f.act y := congrArg Place.root own
  have quiet : Quiet u dest := dest_quiet T.reach T.run T.running T.row.hfr T.res List.mem_cons_self
    (x := y) root
  -- the state's type and the handle's are those of the creation
  obtain ⟨x, src, ty, last, dest_, made_, kind_⟩ := T.creation
  have typed := T.lastTyped last
  have state : ∀ t, Named R fn x t → R.tc.object t = some (k, ty) := fun t named => by
    simp only [evTyped] at typed
    split at typed
    · rename_i tx mode decl
      simp only [Bool.and_eq_true, beq_iff_eq] at typed
      rw [(named.decl T.row.rf.body decl).1]
      rw [decl] at kind_
      have content := typed.2.1
      cases object : R.tc.object tx with
      | none => simp [object] at content
      | some p =>
        obtain ⟨k', u⟩ := p
        obtain rfl : k' = k := by simpa [object] using kind_
        obtain rfl : u = ty := by simpa [object] using content
        rfl
    · cases typed
  simp only [applyControl] at hss
  split at hss
  · rename_i M2 made
    rw [T.row.hM1c] at made
    obtain rfl := (StrandStep.next.inj hss).1
    rw [Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows }) T.row.hred] at made
    obtain ⟨ks, wrote⟩ : ∃ ks, lifecycleWrite
        ((created M1 k (f.origin, (m.counts f.origin).creations) w v).emit st.id ks) st.id
        ({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).writes dest
        (.owned (.handle (f.origin, (m.counts f.origin).creations))) = .ok M2 := ⟨_, made⟩
    have fresh : ∀ ob, ((f.origin, (m.counts f.origin).creations), ob) ∉ M1.objects := fun ob mem =>
      Nat.lt_irrefl _ (T.objects _ ob mem)
    have new := T.moves.trans (Moves.create (T.moves.unique T.unique) (T.moves.registry T.count.registry) fresh
      (creation_visits T.reach T.running T.res).1 (creation_visits T.reach T.running T.res).2
      (says_root (r := k.root (f.origin, (m.counts f.origin).creations)) fun H eq t mem => by
        obtain ⟨_, grows⟩ := T.grows H eq
        obtain ⟨_, rfl⟩ := Prod.mk.inj (grows.once _ _ _ (typed_object mem) (grows.made _ _ made_))
        exact fun o u held => T.handed H eq _ (List.mem_of_getLast? last) (o, u) held))
    have before : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0)
        (fun q => [((f.origin, (m.counts f.origin).creations) : ObjId)].count q) m
        ((created M1 k (f.origin, (m.counts f.origin).creations) w v).emit st.id ks) (says R hist' _) :=
      (new.trans (.emit _ _ _)).weaken (fun _ h => h) (fun _ h => h) fun q => by
        simp only [Control.carriedHandles, Control.handles, Control.passes, List.flatMap_nil,
          List.nil_append, List.append_nil]
        omega
    have after := T.write before wrote (fun a x eq => T.act_of root eq) (by
      rw [Machine.emit_store]
      refine quiet_back (fun z hz => ?_) quiet
      have hz : (M1.store.setRoot (k.root _) (some (.owned v))).root? dest.root = some z := hz
      rw [Store.root?_setRoot_other _ _ (by rw [root]; exact fun h => root_binding h.symm), T.row.hM1] at hz
      exact hz) (fun t put before => T.binding back (x := x) (fun H eq t named => by
        obtain ⟨_, grows⟩ := T.grows H eq
        exact goodHeld_handle fun u is => by
          obtain rfl := Option.some.inj ((state t named).symm.trans is)
          exact grows.made _ _ made_) (dest_ ▸ put) before)
    refine T.onward ((after.trans (.setCounts _ _ _)).trans (.setStrand _ _)) strands (fun q => ?_) back
    simp [Held.handleList, Owned.handles]
  · cases hss

theorem share {o : ObjId} {dest : Place} {n : P}
    (T : Taken R m st f callers u evs (.share o dest n) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.share o dest n) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  have strands := ctlShare_strands hss
  rw [T.row.hM1s] at strands
  obtain ⟨y, own⟩ := OpenStates.dest_own T.reach T.running T.res rfl dest List.mem_cons_self
  have root : dest.root = .binding f.act y := congrArg Place.root own
  have quiet : Quiet u dest := dest_quiet T.reach T.run T.running T.row.hfr T.res List.mem_cons_self
    (x := y) root
  obtain ⟨x, dest_, good⟩ := T.further
  simp only [applyControl] at hss
  split at hss
  · rename_i M2 made
    obtain rfl := (StrandStep.next.inj hss).1
    rw [Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows }) T.row.hred] at made
    simp only [Kernel.share] at made
    split at made
    · rename_i ob found
      split at made
      · rename_i some_
        have before : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun q => [o].count q) m
            ((M1.setObj o { ob with handles := ob.handles + 1 }).emit st.id [.share o]) (says R hist' _) :=
          ((T.moves.trans (.more found (by simpa using some_))).trans (.emit _ _ _)).weaken (fun _ h => h)
            (fun _ h => h) fun q => by simp [Control.carriedHandles, Control.handles, Control.passes]
        have after := T.write before made (fun a x eq => T.act_of root eq) (by
          rw [Machine.emit_store]
          show Quiet M1.store dest
          rw [T.row.hM1]
          exact quiet) (fun t put before => T.binding back (x := x) good (dest_ ▸ put) before)
        refine T.onward (after.trans (.setStrand _ _)) strands (fun q => ?_) back
        simp [Held.handleList, Owned.handles]
      · cases made
    · cases made
  · cases hss

/-- A strand that comes to wait at a join. -/
theorem waits (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂) {ids left : List StrandId} {n : P} {k : Nat}
    {x : ObjId → Nat} (mv : Moves R.order.home st.id st.holding [] [] [] x x m m₂ (says R hist' m₂.strands))
    (strands : m₂.strands = setL m.strands { st with
      mode := .joining ids [] n, frames := { f with children := left } :: callers, steps := k })
    (split : (ids ++ left).Perm f.children)
    (wait : ∀ i ∈ ids, ∀ y ∈ m.strands, y.id = i → ∀ d, y.resultTo = some d →
      (∃ a n, d.root = .binding a n ∧ R.order.home a.1 = st.id) ∧ Quiet m₂.store d)
    (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  refine T.count.same T.live T.nodup mv T.row.hmem rfl (by exact rfl) strands rfl rfl ?_ (fun o => ?_) (fun _ h => h)
    T.row.hpend0 T.row.hpend0 T.going (fun g hg => ?_) wait back (fun a i link => ?_)
  rotate_right
  · -- the strands it waits for its frame had started
    rcases link with ⟨g, rest, frames, act, hi⟩ | ⟨g, hg, act, hi⟩
    · have frames : ({ f with children := left } : Frame P) :: callers = g :: rest := frames
      rw [← (List.cons.inj frames).1] at act
      exact .inr ⟨f, T.top, act, split.mem_iff.mp (List.mem_append_left _ hi)⟩
    · have hg : g ∈ ({ f with children := left } : Frame P) :: callers := hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact .inr ⟨f, T.top, act, split.mem_iff.mp (List.mem_append_right _ hi)⟩
      · exact .inr ⟨g, by rw [T.row.hfr]; exact List.mem_cons_of_mem _ hg, act, hi⟩
  · rw [T.kids_eq]
    have := split.append_right (callers.flatMap (·.children))
    simpa [kids, awaited] using this
  · rw [T.unmarked]
    simp [mark, Mode.begun]
  · rw [T.row.hfr] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨g, List.mem_cons_of_mem _ hg, rfl⟩

theorem join {n : P} (T : Taken R m st f callers u evs (.join n) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers (.join n)
      accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  have strands := join_strands hss
  rw [T.row.hM1s] at strands
  have mv : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) M1 m₂ (says R hist' m₂.strands) := by
    simp only [applyControl] at hss
    cases hss
    exact .setStrand _ _
  have free := joins_at T.reach.1 T.running
  have res := T.res
  unfold Realized.result at res
  rw [res] at free
  have free : (f.children.all fun i => ((m.strand? i).bind (·.resultTo)).isNone) = true := free
  refine waits T (x := fun _ => 0) ((T.moves.trans mv).weaken (fun _ h => h) (fun _ h => h) fun o => by
    simp [Control.carriedHandles, Control.handles, Control.passes]) strands (by rw [List.append_nil]) (fun i hi y hy eq d to => ?_) back
  have none_ := List.all_eq_true.mp free i hi
  rw [← eq, strand?_of_nodup T.nodup hy] at none_
  simp [to] at none_

theorem joinOne {dest : Place} {n : P} (T : Taken R m st f callers u evs (.joinOne dest n) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers (.joinOne dest n)
      accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  obtain ⟨i, y, hi, at_, to, strands⟩ := joinOne_strands hss
  rw [T.row.hM1s] at strands at_
  obtain ⟨x, own⟩ := OpenStates.dest_own T.reach T.running T.res rfl dest List.mem_cons_self
  have root : dest.root = .binding f.act x := congrArg Place.root own
  have quiet : Quiet u dest := dest_quiet T.reach T.run T.running T.row.hfr T.res List.mem_cons_self
    (x := x) root
  have store := ControlSame.joinOne_store hss
  have mv : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) M1 m₂ (says R hist' m₂.strands) := by
    simp only [applyControl] at hss
    split at hss
    · cases hss
      exact .setStrand _ _
    · cases hss
  have once : f.children.Nodup := by
    have sub : f.children.Sublist (claimed m.strands) :=
      (by rw [T.kids_eq]; exact List.sublist_append_left _ _ : f.children.Sublist (kids st)).trans
        (List.sublist_flatten_of_mem (List.mem_map_of_mem T.row.hmem))
    exact sub.nodup T.joins.once
  have one : ([i] ++ f.children.filter (· != i)).Perm f.children := by
    rw [← once.erase_eq_filter i]
    exact (List.perm_cons_erase hi).symm
  refine waits T (x := fun _ => 0) ((T.moves.trans mv).weaken (fun _ h => h) (fun _ h => h) fun o => by
    simp [Control.carriedHandles, Control.handles, Control.passes]) strands one (fun i' hi' z hz eq d to' => ?_) back
  obtain ⟨hy, yid⟩ := strandAt_some at_
  have same : z = y := strand_eq_of_id T.reach hz hy (eq.trans ((List.mem_singleton.mp hi').trans yid.symm))
  rw [same, to] at to'
  obtain rfl := Option.some.inj to'
  refine ⟨⟨f.act, x, root, T.act⟩, ?_⟩
  rw [store, T.row.hM1]
  exact quiet

theorem atomicBegin {o : ObjId} {hd : Atomic} {n : P}
    (T : Taken R m st f callers u evs (.atomicBegin o hd n) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.atomicBegin o hd n) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  obtain ⟨free, strands⟩ := ctlAtomicBegin_strands hss
  have free : st.holding = [] := free
  rw [T.row.hM1s] at strands
  have mv : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun q => (hd.held o).count q) M1 m₂
      (says R hist' m₂.strands) := by
    simp only [applyControl] at hss
    split at hss
    · cases hss
    · split at hss
      · rename_i M2 began
        cases hss
        exact ((Moves.begun began).trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun q => by simp
      · cases hss
  refine T.count.same T.live T.nodup (T.moves.trans mv) T.row.hmem rfl (by exact rfl) strands rfl rfl ?_ (fun q => ?_)
    (fun _ h => h) T.row.hpend0 T.row.hpend0 T.going (fun g hg => ?_) (fun i hi => by cases hi) back
    (T.linked rfl fun g hg => (List.mem_cons.mp hg).elim
      (fun h => .inr (.inr (by rw [h]; exact ⟨rfl, fun _ h => h⟩))) .inl)
  · rw [T.kids_eq]
    simp [kids, awaited]
  · rw [T.unmarked]
    have one := nodup_count (hd.held_nodup o) q
    simp [mark, Mode.begun, free, Control.carriedHandles, Control.handles, Control.passes, one]
  · rw [T.row.hfr] at hg
    exact ⟨g, hg, rfl⟩

omit [Code C P] [DecidableEq Ty] in
theorem fit_state {tc : TypeCells Ty} {t : Store} {ty : Ty} {o : ObjId} {v : Owned}
    (h : holdsFitExcept tc t ty ⟨.state o, []⟩ [] = true) (root : t.root? (.state o) = some (.owned v)) :
    fitsTy tc ty v = true := by
  have get : t.get? ⟨.state o, []⟩ = some (.owned v) := root
  unfold holdsFitExcept at h
  simp only [exemptUnder, List.filterMap_nil, get, List.contains_nil, Bool.false_or] at h
  exact h

omit [Code C P] [DecidableEq Ty] in
theorem state_there {tc : TypeCells Ty} {t : Store} {ty : Ty} {o : ObjId}
    (h : holdsFitExcept tc t ty ⟨.state o, []⟩ [] = true) : (t.root? (.state o)).isSome = true := by
  cases root : t.root? (.state o) with
  | some _ => rfl
  | none =>
    have get : t.get? ⟨.state o, []⟩ = none := root
    unfold holdsFitExcept at h
    simp [exemptUnder, get] at h

/-- The bindings of the statement a strand's row completes name the objects the
strand holds, and no others. -/
theorem ended_statement {n : P} (T : Taken R m st f callers u evs (.atomicEnd n) M1 fn j b node hist hist' m₂) :
    ∃ x, ExitFacts.NamesAll m.store f.act x (b.statementBinders x) st.holding ∧
      b.hasAtomic = true ∧ (b.opensOnEntry[j]?).bind id = some (some x) := by
  obtain ⟨hedge, xe, hlast⟩ := T.row.rf.edge
  obtain ⟨k, hk, hedge⟩ := hedge
  have sh0 := (hold_inv T.reach).sh st T.row.hmem
  rw [T.row.hfr] at sh0
  have ha : b.hasAtomic = true := Hold.hasAtomic_of_end T.row.rf.hn hlast
  obtain ⟨l, hl⟩ := label_of_sh sh0 T.row.rf.point T.row.rf.body ha
  have hel := end_labels T.row.rf.closed T.row.rf.edges ha T.row.rf.hn hl T.row.rf.steps hlast hedge
  rw [hel.1] at hl
  exact ⟨xe, ((Pr.sh_cons_open T.row.rf.point T.row.rf.body ha hl).mp sh0).1, ha, hl⟩

theorem atomicEnd {n : P} (T : Taken R m st f callers u evs (.atomicEnd n) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.atomicEnd n) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') : Count R (fun _ => 0) m₂ hist' := by
  obtain ⟨xe, _, ha, hl⟩ := ended_statement T
  have once : st.holding.Nodup := ((reached_inv1 T.reach.1 T.reach.2.2.1).1.2.2 st T.row.hmem).holding
  have store := (ControlSame.atomicEnd_store hss).trans T.row.hM1
  -- each state the strand held has the type its creation gave the walk of
  have fits : ∀ q ∈ st.holding, ∃ t, m.walk? q = some (releaseWalk R.tc t) ∧ (u.root? (.state q)).isSome = true ∧
      ∀ v, u.root? (.state q) = some (.owned v) → fitsTy R.tc t v = true := by
    intro q hq
    obtain ⟨t, named, all⟩ := OpenStates.row_fit T.reach T.run T.run.fits T.running T.row.hfr T.res
      [] f callers (by rw [T.row.hfr]; rfl) ⟨b, xe, fn, j, T.row.rf.point, T.row.rf.body, ha, hl⟩ q hq
    obtain ⟨t', same, walk⟩ := T.count.binders q _ named.names
    obtain rfl := (Prod.mk.inj (Option.some.inj same)).1
    exact ⟨t, walk, state_there all, fun v root => fit_state all root⟩
  obtain ⟨pend, M2, st', ends, eq, def_⟩ : ∃ (pend : List Pending) (M2 : Machine P) (st' : Strand P),
      Ends M1 M2 st.holding pend ∧ m₂ = M2.setStrand st' ∧
      st' = { st with
        frames := { f with point := n } :: callers, steps := st.steps + 1, windows := pendingWindows, holding := [], readOnly := false
        pending := pend ++ st.pending } := by
    simp only [applyControl] at hss
    split at hss
    · rename_i M2 pend done
      cases hss
      exact ⟨pend, M2, _, complete_ends done, rfl, rfl⟩
    · cases hss
  have owes : st'.pending = pend := by
    rw [def_]
    show pend ++ st.pending = pend
    rw [T.row.hpend0, List.append_nil]
  have mode : st'.mode = .run := by
    rw [def_]
    exact T.row.hmode
  have holding : st'.holding = [] := by rw [def_]
  have id : st'.id = st.id := by rw [def_]
  have mv : Moves R.order.home st.id st.holding [] [] pend (fun q => st.holding.count q) (fun _ => 0) m m₂ (says R hist' m₂.strands) := by
    have row := T.moves
    generalize says R hist' m₂.strands = Θ at row ⊢
    rw [eq]
    exact ((row.trans (.ends ends)).trans (.setStrand _ _)).weaken (fun _ h => h)
      (fun _ h => by simpa using h) fun q => by simp [Control.carriedHandles, Control.handles, Control.passes]
  refine T.count.one T.live T.nodup mv T.row.hmem rfl id
    (by rw [eq, setStrand_strands, ends.strands, T.row.hM1s]) (by rw [def_]) (fun q => ?_)
    (fun q hq _ => ?_) ⟨?_, fun p hp => ?_⟩ (fun p hp => by rw [owes]; exact hp)
    (fun q _ owes => (owes.not_empty T.row.hpend0).elim) (fun x _ _ c => ?_)
    (fun i hi => by rw [mode] at hi; cases hi) (.none (by rw [owes]; exact statesOf_ends ends.lifes)) back
    (T.linked (congrArg awaited mode) fun g hg => by
      rw [def_] at hg
      exact (List.mem_cons.mp hg).elim (fun h => .inr (.inr (by rw [h]; exact ⟨rfl, fun _ h => h⟩))) .inl)
    (fun _ _ _ h => .inl (by rw [def_] at h; exact h)) (fun _ _ o' d mem => by
      obtain ⟨_, eq⟩ := ends.unreceived _ (owes ▸ mem)
      cases eq) (fun q hq => by rw [holding] at hq; cases hq)
  · have all := hands_keep T.nodup T.row.hmem id (by
      rw [T.kids_eq, def_]
      simp [kids, awaited, T.row.hmode]) (by rw [def_]) q
    have clear : mark st' q = 0 := by simp [mark, mode, holding, Mode.begun]
    have had : mark st q = st.holding.count q := by rw [T.unmarked, nodup_count once]
    show _ + 0 + st.holding.count q = _ + 0 + 0
    omega
  · obtain ⟨t, walk, fits⟩ := fits q hq
    refine ⟨⟨.shared, by rw [store]; exact fits.1⟩, fun k w v hw root => ?_⟩
    rw [mv.walks q _ walk] at hw
    obtain rfl := Option.some.inj hw
    rw [store] at root
    obtain rfl := (T.moves.registry T.count.registry).shared (k := k)
      (T.moves.shared (T.count.shared st T.row.hmem q hq))
      (by rw [T.row.hM1]; exact root)
    exact ReleaseWalks.releaseWalk_perm (cells_lawful T.reach) (fits.2 v root)
  · rw [owes, ← List.append_nil pend]
    exact ready_ends ends.lifes trivial
  · rw [owes] at hp
    obtain ⟨q, rfl⟩ := ends.unreceived p hp
    rw [eq]
    exact ⟨fun some_ => (some_ rfl).elim, ends.done q none hp⟩
  · rcases c with ⟨g, hg, act⟩ | c | ⟨c, _⟩
    · left
      rw [def_]
      rw [T.row.hfr] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨_, List.mem_cons_self, act⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, act⟩
    · rw [T.row.hpend0] at c
      cases c
    · rw [T.going] at c
      cases c

/-- A close ends its handle. Where that was the last one of a shared object, it
leaves its strand owing an end of life that delivers the state, an object of
the type its result is an option of. -/
theorem close {handle dest : Place} {n : P}
    (T : Taken R m st f callers u evs (.close handle dest n) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.close handle dest n) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  obtain ⟨fn', j', b', node', x, y, _, point, body, atNode, last, rfl, rfl, _⟩ :=
    ExitHistory.close_handle T.reach T.running T.res
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (T.row.rf.point.symm.trans point))
  obtain rfl := Option.some.inj (T.row.rf.body.symm.trans body)
  obtain rfl := Option.some.inj (T.row.rf.hn.symm.trans atNode)
  obtain ⟨tx, th, t, result_, handle_, names, state, result⟩ : ∃ tx th t, b.decl? x = some (tx, .own) ∧
      b.decl? y = some (th, .own) ∧ R.tc.handle th = true ∧ R.tc.state th = some t ∧
      closeResult R.tc tx t = true := by
    have typed := T.lastTyped last
    simp only [evTyped] at typed
    split at typed
    · rename_i tx th dx dy
      simp only [Bool.and_eq_true] at typed
      cases state : R.tc.state th with
      | none => simp [state] at typed
      | some t => exact ⟨tx, th, t, dx, dy, typed.1.1.1, state, by simpa [state] using typed.2⟩
    · cases typed
  obtain ⟨M, pend, closed, eq⟩ : ∃ M pend, Kernel.close M1 st.id
        ({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).writes
        (Place.binding f.act y) (Place.binding f.act x) = .ok (M, pend) ∧
      m₂ = M.setStrand { st with
        frames := { f with point := n } :: callers, steps := st.steps + 1, windows := pendingWindows, pending := pend } := by
    simp only [applyControl] at hss
    split at hss
    · rename_i M pend closed
      cases hss
      rw [Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows }) T.row.hred,
        Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows }) T.row.hred] at closed
      refine ⟨M, pend, closed, ?_⟩
      show M.setStrand { st with
        frames := { f with point := n } :: callers, steps := st.steps + 1, windows := pendingWindows, pending := pend ++ st.pending } = _
      rw [T.row.hpend0, List.append_nil]
    · cases hss
  simp only [Kernel.close] at closed
  split at closed
  rotate_left
  · cases closed
  · cases closed
  rename_i o t' _ _ get put
  have ends := one_end closed
  have here : M1.store.root? (.binding f.act y) = some (.owned (.handle o)) := get
  have strands : m₂.strands = setL m.strands { st with
      frames := { f with point := n } :: callers, steps := st.steps + 1, windows := pendingWindows, pending := pend } := by
    rw [eq, setStrand_strands, ends.strands, Machine.emit_strands]
    exact congrArg (setL · _) T.row.hM1s
  have mv : Moves R.order.home st.id st.holding [] [] pend (fun _ => 0) (fun _ => 0) m m₂ (says R hist' m₂.strands) := by
    have row := T.moves
    generalize says R hist' m₂.strands = Θ at row ⊢
    rw [eq]
    refine ((((row.trans (.put (gone := []) (row.unique T.unique) put (T.count.out T.row.hmem row)
      (.inl ⟨f.act, y, rfl, T.act, row.active T.count.active _ _ _ here⟩) fun _ h => nomatch h)).trans
      (.emit _ _ _)).trans (.ends ends)).trans (.setStrand _ _)).weaken (fun _ h => h)
      (fun _ h => by simpa using h) fun q => ?_
    have one : heldCount q (M1.store.get? (Place.binding f.act y)) = [o].count q := by
      rw [get]
      rfl
    show 0 + 0 + 0 + [o].count q + 0 + 0 =
      0 + (0 + heldCount q (M1.store.get? (Place.binding f.act y)) + 0 + 0 + 0)
    omega
  refine T.count.one T.live T.nodup mv T.row.hmem rfl (by exact rfl) strands rfl (fun q => ?_)
    (fun _ h no => (no h).elim) ⟨?_, fun p hp => ?_⟩ (fun _ h => h)
    (fun q _ owes => (owes.not_empty T.row.hpend0).elim) (fun x _ _ c => ?_) (fun i hi => ?_)
    (.none (statesOf_ends ends.lifes)) back
    (T.linked (congrArg awaited T.row.hmode) fun g hg => (List.mem_cons.mp hg).elim
      (fun h => .inr (.inr (by rw [h]; exact ⟨rfl, fun _ h => h⟩))) .inl) (fun _ _ _ h => .inl h)
    (fun H listed o' d due => ?_)
  · rw [hands_plain T.nodup T.row.hmem (by exact rfl)
      (by rw [T.kids_eq]; simp [kids, awaited, T.row.hmode]) (by exact rfl) (by exact fun _ => rfl) q]
  · show StrandCount.Ready (Edged R m₂) R.order.home st.id m₂.store pend
    rw [← List.append_nil pend]
    exact ready_ends ends.lifes trivial
  · have hp : p ∈ pend := hp
    obtain ⟨q, _, is⟩ := ends.only p hp
    rw [eq]
    rcases is with rfl | ⟨rfl, there⟩
    · exact ⟨fun some_ => (some_ rfl).elim, ends.done q _ hp⟩
    · exact ⟨fun _ => there, ends.done q _ hp⟩
  · rcases c with ⟨g, hg, act⟩ | c | ⟨c, _⟩
    · rw [T.row.hfr] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact .inl ⟨_, List.mem_cons_self, act⟩
      · exact .inl ⟨g, List.mem_cons_of_mem _ hg, act⟩
    · rw [T.row.hpend0] at c
      cases c
    · rw [T.going] at c
      cases c
  · have hi : i ∈ awaited st.mode := hi
    rw [T.row.hmode] at hi
    cases hi
  · -- the handle was of an object of the list, at the type of the binding it was read from
    have due : Pending.endOfLife o' (some d) ∈ pend := due
    obtain ⟨k, next, _⟩ : EdgeTo R.nodeOf fn node n := T.row.rf.edge.2
    obtain ⟨q, mem, is⟩ := ends.only _ due
    obtain rfl := List.mem_singleton.mp mem
    rcases is with is | ⟨is, _⟩
    · cases is
    cases is
    refine ⟨_, _, x, fn, k, b, tx, t, rfl, rfl, next, T.row.rf.body, result_, result, ?_⟩
    have root : TypedRoot R H m₂.strands (.binding f.act y) th := by
      refine .inl ⟨{ st with frames := { f with point := n } :: callers, steps := st.steps + 1, windows := pendingWindows, pending := pend }, ?_,
        _, List.mem_cons_self, rfl, fn, k, next, ⟨b, T.row.rf.body, handle_⟩⟩
      rw [strands]
      exact List.mem_map.mpr ⟨st, T.row.hmem, by simp⟩
    exact (T.moves.typed back.before H listed _ _ root).root here _ (.shared, t)
      (show (_, .shared, t) ∈ typedHandles R.tc th (.handle _) from
        mem_typed.mpr ⟨[], th, by simp [Owned.at?], by simp [typeAtPath], names, TypeCells.object_of_state state⟩)

theorem scopeExit {es : List String} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (exits : R.ExitsWalkTheirTypeAt m) (T : Taken R m st f callers u evs (.scopeExit es rs n) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.scopeExit es rs n) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  have strands := scopeExit_out hss
  have store := (ControlSame.scopeExit_store hss).trans T.row.hM1
  rw [T.row.hM1s] at strands
  have mv : Moves R.order.home st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) M1 m₂ (says R hist' m₂.strands) := by
    simp only [applyControl] at hss
    split at hss
    · cases hss
      split
      · exact .setStrand _ _
      · exact ((Moves.emit _ _ _).trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun _ => by simp
    · cases hss
  have places := ScopeOwn.exit_places T.reach T.running T.res rfl
  have owes : st.pending ++ (rs.map fun (p, w) =>
      (({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).reached p, w)).map
        (fun (p, w) => Pending.release p w) = rs.map fun (p, w) => Pending.release p w := by
    rw [T.row.hpend0, List.nil_append, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    show Pending.release (({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).reached x.1) x.2 = _
    rw [Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows }) T.row.hred]
  obtain ⟨fn', j', b', node', a, J⟩ := judged T.reach T.running T.res
  refine T.count.one T.live T.nodup (T.moves.trans mv) T.row.hmem rfl (by exact rfl) strands rfl (fun q => ?_)
    (fun _ h no => (no h).elim) ⟨?_, fun p hp => ?_⟩ (fun _ h => by cases h)
    (fun q _ owes => (owes.not_empty T.row.hpend0).elim) (fun x _ _ c => ?_) (fun i hi => ?_)
    (.none (by
      refine (congrArg StrandCount.statesOf owes).trans (statesOf_none fun p hp => ?_)
      obtain ⟨⟨⟨r, path⟩, w⟩, hpw, rfl⟩ := List.mem_map.mp hp
      obtain ⟨x, root⟩ := places _ hpw
      have root : r = .binding f.act x := root
      subst root
      cases path <;> rfl)) back
    (T.linked (congrArg awaited T.row.hmode) fun g hg => (List.mem_cons.mp hg).elim
      (fun h => .inr (.inr (by rw [h]; exact ⟨rfl, fun _ h => h⟩))) .inl) (fun _ _ _ h => .inl h)
    (fun _ _ o d due => by
      have due := (congrArg (Pending.endOfLife o (some d) ∈ ·) owes).mp due
      obtain ⟨_, _, eq⟩ := List.mem_map.mp due
      cases eq)
  · rw [hands_plain T.nodup T.row.hmem (by exact rfl)
      (by rw [T.kids_eq]; simp [kids, awaited, T.row.hmode]) (by exact rfl) (by exact fun _ => rfl) q]
    simp [Control.carriedHandles, Control.handles, Control.passes]
  · have ready : StrandCount.Ready (Edged R m₂) R.order.home st.id u (rs.map fun (p, w) => Pending.release p w) := by
      refine ready_exit (fun pw hpw => ?_) (fun edge => ?_) fun k q w hk v hv => ?_
      · obtain ⟨x, root⟩ := places pw hpw
        exact ⟨f.act, x, root, T.act⟩
      · obtain ⟨frames, inputs, free, _⟩ := back.early edge
        have runs : R.runs m st f fn' j' := ⟨T.reach.premises (ExitHistory.recording T.reach) free, ⟨st.id, T.running⟩, J.point⟩
        exact ⟨occupiedReleases_of_framesAgree frames C P Ty R m st f fn' j' runs inputs u evs _ rs T.res rfl,
          releasesOrdered C P Ty R m st f fn' j' runs inputs u evs _ rs T.res rfl⟩
      · exact (exits st.id st f fn' j' b' node' a u evs _ rs T.running J.point J.body J.atNode J.state T.res rfl
          k q w hk).2 v hv
    rw [← owes, ← store] at ready
    exact ready
  · have hp : p ∈ rs.map fun (p, w) => Pending.release p w := by
      rw [← owes]
      exact hp
    obtain ⟨pw, hpw, rfl⟩ := List.mem_map.mp hp
    obtain ⟨x, root⟩ := places pw hpw
    exact .inl ⟨f.act, x, root⟩
  · rcases c with ⟨g, hg, act⟩ | c | ⟨c, _⟩
    · rw [T.row.hfr] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact .inl ⟨_, List.mem_cons_self, act⟩
      · exact .inl ⟨g, List.mem_cons_of_mem _ hg, act⟩
    · rw [T.row.hpend0] at c
      cases c
    · rw [T.going] at c
      cases c
  · have hi : i ∈ awaited st.mode := hi
    rw [T.row.hmode] at hi
    cases hi

/-- The arguments a call, a start or a self-tail transfer binds in its new activation `a` hold only
passed handles, at the types the callee's function gives its bindings. -/
theorem Taken.arguments {entry : P} {args : List (String × Held)} {a : ActId}
    (T : Taken R m st f callers u evs ctl M1 fn j b node hist hist' m₂)
    (is : (∃ dests n, ctl = .call entry args dests n) ∨ (∃ dest n w, ctl = .start entry args dest n w) ∨
      ∃ rel, ctl = .tail entry args rel)
    (fresh : a ∉ m.store.acts) (inner : a ≠ ([], 0))
    (frames : ∀ y ∈ m₂.strands, ∀ g ∈ y.frames, g.act = a →
      g.point = entry ∨ ∃ y ∈ m.strands, ∃ g ∈ y.frames, g.act = a) :
    ∀ H, hist' = some H → ∀ x v, (x, v) ∈ args → ∀ t, TypedRoot R H m₂.strands (.binding a x) t →
      GoodHeld R.tc H t v := by
  intro H eq x v mem t root
  rcases root with ⟨z, hz, c, hc, act, fn₀, k, point, named⟩ | outer
  rotate_left
  · simp [NodeMap.callerTy, inner] at outer
  rcases frames z hz c hc act with here | ⟨y, hy, g, hg, act⟩
  · obtain ⟨g, e, at_, names, last, same⟩ : ∃ g e, R.nodeOf entry = some (g, 0) ∧
        args.map Prod.fst = ((R.prog[g]?).map Body.boundNames).getD [] ∧ e ∈ node.evs ∧
        handlesCarried R.tc R.prog b e ctl = handlesPassed R.tc R.prog g args := by
      obtain ⟨fn', j', b', node', a, J⟩ := judged T.reach T.running T.res
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (T.row.rf.point.symm.trans J.point))
      obtain rfl := Option.some.inj (T.row.rf.body.symm.trans J.body)
      obtain rfl := Option.some.inj (T.row.rf.hn.symm.trans J.atNode)
      have hc := J.control
      rcases is with ⟨dests, n, rfl⟩ | ⟨dest, n, w, rfl⟩ | ⟨rel, rfl⟩
      rotate_right
      · obtain ⟨some_, entered, names, _⟩ := controlMatches_tail hc
        obtain ⟨e, mem, tail⟩ := List.any_eq_true.mp some_
        cases e with
        | call g given ws d kind =>
          have here : kind = true := by
            cases kind with
            | true => rfl
            | false => simp [Ev.isTailCall] at tail
          subst kind
          have typed := (callsTyped_at T.reach.1.2.2.2.1 T.row.rf.body (List.mem_of_getElem? T.row.rf.hn) mem).1
          have own : g = fn := by
            simp only [evTyped] at typed
            split at typed
            · simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp typed).1).2
            · cases typed
          subst g
          refine ⟨fn, _, entered, ?_, mem, rfl⟩
          rw [T.row.rf.body]
          exact names
        | _ => cases tail
      all_goals
        unfold controlMatches at hc
        generalize nodeReleases _ a node.evs = pair at hc
        obtain ⟨rels, ends⟩ := pair
      · have hk := (Bool.and_eq_true_iff.mp hc).2
        split at hk
        · rename_i g _ _ _ last
          simp only [Bool.and_eq_true, beq_iff_eq] at hk
          exact ⟨g, _, hk.1.1.1, hk.1.1.2, Ev.mem_of_getLast? last, rfl⟩
        · rename_i _ g _ _ last
          simp only [Bool.and_eq_true, beq_iff_eq] at hk
          exact ⟨g, _, hk.1.1.1, hk.1.1.2, Ev.mem_of_getLast? last, rfl⟩
        · contradiction
      · have hk := (Bool.and_eq_true_iff.mp hc).2
        split at hk
        · rename_i g _ _ last
          simp only [Bool.and_eq_true, beq_iff_eq] at hk
          exact ⟨g, _, hk.1.1.1, hk.1.1.2.1, Ev.mem_of_getLast? last, rfl⟩
        · contradiction
    rw [here, at_] at point
    rw [← (Prod.mk.inj (Option.some.inj point)).1] at named
    obtain ⟨_, _, _, _, _, _, _, _, formed, _⟩ := T.reach.1
    exact passed_good formed names (fun p hp => T.handed H eq e last p (same ▸ hp)) mem named
  · have found := strand?_of_nodup T.nodup hy
    exact absurd (act ▸ T.reach.2.2.1.frameLive found hg) fresh

theorem call {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (T : Taken R m st f callers u evs (.call entry args dests resume) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.call entry args dests resume) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  have strands := call_strands hss
  rw [T.row.hM1s] at strands
  have names := argument_names T.reach T.running T.res (args := args) (.inl ⟨_, _, _, rfl⟩)
  have fresh : (f.origin, (M1.counts f.origin).acts) ∉ M1.store.acts := by
    intro mem
    rcases T.moves.acts _ mem with mem | mem
    · have less := T.reach.2.2.1.placed.2.2.number _ mem
      rw [T.row.hM1c] at less
      exact Nat.lt_irrefl _ less
    · cases mem
  have good := T.arguments (args := args) (entry := entry) (a := (f.origin, (M1.counts f.origin).acts))
    (.inl ⟨_, _, rfl⟩) (fun mem => fresh (by rw [T.row.hM1, T.kept.acts]; exact mem)) (fun eq => by
      -- the origin has run an activation, so the callee's is not the first there
      have some_ := T.reach.2.2.1.inv.first f.origin
      rw [← T.row.hM1c] at some_
      exact Nat.ne_of_gt some_ (Prod.mk.inj eq).2) (fun y hy g hg act => by
      rw [strands] at hy
      rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy, _⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inl rfl
        · rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr ⟨st, T.row.hmem, f, T.top, act⟩
          · exact .inr ⟨st, T.row.hmem, g, by rw [T.row.hfr]; exact List.mem_cons_of_mem _ hg, act⟩
      · exact .inr ⟨y, hy, g, hg, act⟩)
  have mv : Moves R.order.home st.id st.holding [] [(f.origin, (M1.counts f.origin).acts)] []
      (fun o => (args.flatMap fun x => x.2.handleList).count o) (fun _ => 0) M1 m₂ (says R hist' m₂.strands) := by
    have bound := Moves.args (home := R.order.home) (s := st.id) (args := args) (T.moves.unique T.unique)
      (T.moves.active T.count.active) fresh
      names (T.count.out T.row.hmem T.moves) (says_args (T.moves.active T.count.active) fresh names good)
    generalize says R hist' m₂.strands = Θ at bound ⊢
    simp only [applyControl] at hss
    cases hss
    exact (((bound.trans (.emit _ _ _)).trans (.setCounts _ _ _)).trans (.setStrand _ _)).weaken
      (fun _ h => by simpa using h) (fun _ h => h) fun _ => by simp
  have nil : m.strands ++ [] = m.strands := List.append_nil _
  have strands' := strands
  rw [← nil] at strands'
  have moves := T.moves
  rw [Control.carried_call] at moves
  refine T.count.next (extra := []) T.live (moves.trans mv) T.row.hmem rfl (by exact rfl) strands'
    (by rw [nil]; exact T.nodup) rfl (fun _ h => by cases h) (fun q => ?_) (fun _ h no => (no h).elim)
    (.empty T.row.hpend0) (fun _ h => by cases h) (fun q _ owes => (owes.not_empty T.row.hpend0).elim)
    (fun x hx => ?_) (fun x hx ne => ?_) (fun x _ _ c => ?_) (fun i hi => ?_) (.empty T.row.hpend0) back
    ⟨fun _ h => (nomatch h), fun a i link => .inl (by
      refine T.linked ?_ ?_ a i link
      · exact congrArg awaited T.row.hmode
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact .inr (.inl rfl)
        · exact (List.mem_cons.mp hg).elim (fun h => .inr (.inr (by rw [h]; exact ⟨rfl, fun _ h => h⟩))) .inl)⟩ (fun _ _ _ h => .inl h)
    (fun _ _ => .empty T.row.hpend0)
  · rw [strands, hands_plain T.nodup T.row.hmem (by exact rfl)
      (by rw [T.kids_eq]; simp [kids, awaited, T.row.hmode]) (by exact rfl) (by exact fun _ => rfl) q]
    simp
  · rw [List.nil_append] at hx
    rw [List.mem_singleton.mp hx]
    exact .inl T.origin
  · rw [List.nil_append] at hx
    rw [List.mem_singleton.mp hx] at ne
    exact (ne T.origin).elim
  · refine .inr ?_
    rcases c with (⟨g, hg, act⟩ | c | ⟨c, _⟩) | c
    · rw [T.row.hfr] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, act⟩
      · exact .inl ⟨g, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg), act⟩
    · rw [T.row.hpend0] at c
      cases c
    · rw [T.going] at c
      cases c
    · rw [List.nil_append] at c
      exact .inl ⟨_, List.mem_cons_self, (List.mem_singleton.mp c).symm⟩
  · have hi : i ∈ awaited st.mode := hi
    rw [T.row.hmode] at hi
    cases hi

/-- A self-tail transfer hands the handles of its arguments to the activation
it enters, and owes the releases and the drop of the one it replaces. -/
theorem tail {entry : P} {args : List (String × Held)} {rs : List (Place × (Owned → List ObjId))}
    (exits : R.ExitsWalkTheirTypeAt m) (T : Taken R m st f callers u evs (.tail entry args rs) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.tail entry args rs) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  have strands := tail_strands hss
  have store := tail_store hss
  have childless := tail_joined hss
  rw [T.row.hM1s] at strands
  have names := argument_names T.reach T.running T.res (args := args) (.inr (.inr ⟨_, _, rfl⟩))
  have fresh : (f.origin, (M1.counts f.origin).acts) ∉ M1.store.acts := by
    intro mem
    rcases T.moves.acts _ mem with mem | mem
    · have less := T.reach.2.2.1.placed.2.2.number _ mem
      rw [T.row.hM1c] at less
      exact Nat.lt_irrefl _ less
    · cases mem
  have newer : f.act ≠ (f.origin, (M1.counts f.origin).acts) := by
    intro same
    refine fresh ?_
    rw [← same, T.row.hM1, T.kept.acts]
    exact T.reach.2.2.1.frameLive (strand?_of_nodup T.nodup T.row.hmem) T.top
  have good := T.arguments (args := args) (entry := entry) (a := (f.origin, (M1.counts f.origin).acts))
    (.inr (.inr ⟨_, rfl⟩)) (fun mem => fresh (by rw [T.row.hM1, T.kept.acts]; exact mem)) (fun eq => by
      -- the origin has run an activation, so the new one is not the first there
      have some_ := T.reach.2.2.1.inv.first f.origin
      rw [← T.row.hM1c] at some_
      exact Nat.ne_of_gt some_ (Prod.mk.inj eq).2) (fun y hy g hg act => by
      rw [strands] at hy
      rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy, _⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inl rfl
        · exact .inr ⟨st, T.row.hmem, g, by rw [T.row.hfr]; exact List.mem_cons_of_mem _ hg, act⟩
      · exact .inr ⟨y, hy, g, hg, act⟩)
  have mv : Moves R.order.home st.id st.holding [] [(f.origin, (M1.counts f.origin).acts)] []
      (fun o => (args.flatMap fun x => x.2.handleList).count o) (fun _ => 0) M1 m₂ (says R hist' m₂.strands) := by
    have bound := Moves.args (home := R.order.home) (s := st.id) (args := args) (T.moves.unique T.unique) (T.moves.active T.count.active) fresh
      names (T.count.out T.row.hmem T.moves) (says_args (T.moves.active T.count.active) fresh names good)
    generalize says R hist' m₂.strands = Θ at bound ⊢
    simp only [applyControl] at hss
    split at hss
    · cases hss
    split at hss
    · cases hss
    cases hss
    exact (((bound.trans (.emit _ _ _)).trans (.setCounts _ _ _)).trans (.setStrand _ _)).weaken
      (fun _ h => by simpa using h) (fun _ h => h) fun _ => by simp
  have places := ScopeOwn.exit_places T.reach T.running T.res rfl
  have owes : st.pending ++ (rs.map fun x =>
      (({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).reached x.1, x.2)).map
        (fun x => Pending.release x.1 x.2) ++ [Pending.drop f.act] =
      (rs.map fun (p, w) => Pending.release p w) ++ [.drop f.act] := by
    rw [T.row.hpend0, List.nil_append, List.map_map]
    refine congrArg (· ++ [Pending.drop f.act]) (List.map_congr_left fun x _ => ?_)
    show Pending.release (({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).reached x.1) x.2 = _
    rw [Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows }) T.row.hred]
  have left : ∀ p ∈ st.pending ++ (rs.map fun x =>
      (({ st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } : Strand P).reached x.1, x.2)).map
        (fun x => Pending.release x.1 x.2) ++ [Pending.drop f.act],
      p = .drop f.act ∨ ∃ q w x, p = .release q w ∧ q.root = .binding f.act x := by
    intro p hp
    rw [owes] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨pw, hpw, rfl⟩ := List.mem_map.mp hp
      obtain ⟨x, root⟩ := places pw hpw
      exact .inr ⟨pw.1, pw.2, x, rfl, root⟩
    · exact .inl (List.mem_singleton.mp hp)
  obtain ⟨fn', j', b', node', a, J⟩ := judged T.reach T.running T.res
  have ready : StrandCount.Ready (Edged R m₂) R.order.home st.id u ((rs.map fun (p, w) => Pending.release p w) ++ [.drop f.act]) := by
    have runs : Edged R m₂ → R.runs m st f fn' j' := fun edge =>
      ⟨T.reach.premises (ExitHistory.recording T.reach) (back.early edge).2.2.1,
        ⟨st.id, T.running⟩, J.point⟩
    refine ready_tail T.act (fun pw hpw => ?_) (fun edge => ?_) (fun k q w hk v hv => ?_) fun edge x v root owns => ?_
    · obtain ⟨x, root⟩ := places pw hpw
      exact ⟨f.act, x, root, T.act⟩
    · obtain ⟨frames, inputs, _⟩ := back.early edge
      exact ⟨occupiedReleases_of_framesAgree frames C P Ty R m st f fn' j' (runs edge) inputs u evs _ rs T.res rfl,
        releasesOrdered C P Ty R m st f fn' j' (runs edge) inputs u evs _ rs T.res rfl⟩
    · exact (exits st.id st f fn' j' b' node' a u evs _ rs T.running J.point J.body J.atNode J.state T.res rfl
        k q w hk).2 v hv
    · cases v with
      | owned v =>
        exact (edge.2.2.2 m (runs edge).1 st f fn' j' (runs edge) u evs _ T.res).2.2 _ _ _ rfl x v root owns
      | _ => cases owns
  have nil : m.strands ++ [] = m.strands := List.append_nil _
  have strands' := strands
  rw [← nil] at strands'
  have moves := T.moves
  rw [Control.carried_tail] at moves
  refine T.count.next (extra := []) T.live (moves.trans mv) T.row.hmem rfl (by exact rfl) strands'
    (by rw [nil]; exact T.nodup) rfl (fun _ h => by cases h) (fun q => ?_) (fun _ h no => (no h).elim)
    ⟨?_, fun p hp => ?_⟩ (fun _ h => by cases h) (fun q _ owes => (owes.not_empty T.row.hpend0).elim)
    (fun x hx => ?_) (fun x hx ne => ?_) (fun x _ _ c => ?_) (fun i hi => ?_)
    (.none (statesOf_none fun p hp => ?_)) back
    ⟨fun _ h => (nomatch h), fun a i link => .inl (by
      refine T.linked ?_ ?_ a i link
      · exact congrArg awaited T.row.hmode
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact .inr (.inl rfl)
        · exact .inl hg)⟩ (fun _ _ _ h => .inl h)
    (fun _ _ _ _ mem => by
      rcases left _ mem with eq | ⟨_, _, _, eq, _⟩ <;> cases eq)
  · rw [strands, hands_plain T.nodup T.row.hmem (by exact rfl)
      (by rw [T.kids_eq, childless]; simp [kids, awaited, T.row.hmode]) (by exact rfl) (by exact fun _ => rfl) q]
    simp
  · rw [← owes] at ready
    refine ready_among id ready fun a x _ named => ?_
    have same : a = f.act := by
      rcases named with mem | ⟨p, w, y, mem, root⟩
      · rcases left _ mem with eq | ⟨_, _, _, eq, _⟩
        · exact Pending.drop.inj eq
        · cases eq
      · rcases left _ mem with eq | ⟨q, w', y', eq, own⟩
        · cases eq
        · rw [(Pending.release.inj eq).1, own] at root
          exact (Root.binding.inj root).1.symm
    have other := bindArgs_other M1.store (f.origin, (M1.counts f.origin).acts) args (.binding a x)
      fun y eq => newer (same.symm.trans (Root.binding.inj eq).1)
    rw [store, other, T.row.hM1]
  · rcases left p hp with rfl | ⟨q, w, x, rfl, root⟩
    · trivial
    · exact .inl ⟨f.act, x, root⟩
  · rw [List.nil_append] at hx
    rw [List.mem_singleton.mp hx]
    exact .inl T.origin
  · rw [List.nil_append] at hx
    rw [List.mem_singleton.mp hx] at ne
    exact (ne T.origin).elim
  · refine .inr ?_
    rcases c with (⟨g, hg, act⟩ | c | ⟨c, _⟩) | c
    · rw [T.row.hfr] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact .inr (.inl (by rw [← act]; exact List.mem_append_right _ List.mem_cons_self))
      · exact .inl ⟨g, List.mem_cons_of_mem _ hg, act⟩
    · rw [T.row.hpend0] at c
      cases c
    · rw [T.going] at c
      cases c
    · rw [List.nil_append] at c
      exact .inl ⟨_, List.mem_cons_self, (List.mem_singleton.mp c).symm⟩
  · have hi : i ∈ awaited st.mode := hi
    rw [T.row.hmode] at hi
    cases hi
  · rcases left p hp with rfl | ⟨⟨r, path⟩, w, x, rfl, root⟩
    · rfl
    · have root : r = .binding f.act x := root
      subst root
      cases path <;> rfl

theorem start {entry n : P} {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)}
    (T : Taken R m st f callers u evs (.start entry args dest n walk) M1 fn j b node hist hist' m₂)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.start entry args dest n walk) accs eff = .next m₂ e) (back : Whole R st.id m m₂ hist') :
    Count R (fun _ => 0) m₂ hist' := by
  have strands := start_full hss
  have home := started_home hss back.homes
  rw [T.row.hM1s, T.row.hM1c] at strands
  rw [T.row.hM1c] at home
  have names := argument_names T.reach T.running T.res (args := args) (.inr (.inl ⟨_, _, _, _, rfl⟩))
  have apart : ∀ y ∈ m.strands, y.id ≠ f.origin ++ [(m.counts f.origin).started] := fun y hy =>
    id_ne_started T.reach hy f.origin
  have fresh : (f.origin ++ [(m.counts f.origin).started], 0) ∉ M1.store.acts := by
    intro mem
    rcases T.moves.acts _ mem with mem | mem
    · exact Nat.lt_irrefl _ (T.reach.2.2.1.placed.2.2.child _ _ mem)
    · cases mem
  have good := T.arguments (args := args) (entry := entry) (a := (f.origin ++ [(m.counts f.origin).started], 0))
    (.inr (.inl ⟨_, _, _, rfl⟩)) (fun mem => fresh (by rw [T.row.hM1, T.kept.acts]; exact mem))
    (fun eq => List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) (Prod.mk.inj eq).1) (fun y hy g hg act => by
      rw [strands] at hy
      rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy, _⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inr ⟨st, T.row.hmem, f, T.top, act⟩
        · exact .inr ⟨st, T.row.hmem, g, by rw [T.row.hfr]; exact List.mem_cons_of_mem _ hg, act⟩
      · rcases List.mem_append.mp hy with hy | hy
        · exact .inr ⟨y, hy, g, hg, act⟩
        · rw [List.mem_singleton.mp hy] at hg
          exact .inl (by rw [List.mem_singleton.mp hg]))
  have mv : Moves R.order.home st.id st.holding [] [(f.origin ++ [(m.counts f.origin).started], 0)] []
      (fun o => (args.flatMap fun x => x.2.handleList).count o) (fun _ => 0) M1 m₂ (says R hist' m₂.strands) := by
    have bound := Moves.args (home := R.order.home) (s := st.id) (args := args) (T.moves.unique T.unique)
      (T.moves.active T.count.active) fresh
      names (T.count.out T.row.hmem T.moves) (says_args (T.moves.active T.count.active) fresh names good)
    generalize says R hist' m₂.strands = Θ at bound ⊢
    simp only [applyControl] at hss
    cases hss
    rw [T.row.hM1c]
    exact ((((bound.trans (.setStrands _ _)).trans (.setCounts _ _ _)).trans (.emit _ _ _)).trans
      (.setStrand _ _)).weaken
      (fun _ h => by simpa using h) (fun _ h => h) fun _ => by simp
  obtain ⟨child, born⟩ : ∃ i, i = f.origin ++ [(m.counts f.origin).started] := ⟨_, rfl⟩
  rw [← born] at strands home apart fresh mv
  have nd : ((m.strands ++ [({ id := child, frames := [{ point := entry, act := (child, 0), origin := child }]
                               resultTo := dest, resultRelease := walk } : Strand P)]).map Strand.id).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨T.nodup, by simp, fun a ha b hb eq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact apart y hy (eq.trans (List.mem_singleton.mp hb))
  have unclaimed : child ∉ claimed m.strands := fun h => by
    obtain ⟨y, hy, eq⟩ := claimed_strand T.reach h
    exact apart y hy eq
  have moves := T.moves
  rw [Control.carried_start] at moves
  refine T.count.next T.live (moves.trans mv) T.row.hmem rfl (by exact rfl) strands nd rfl (fun S hS => ?_) (fun q => ?_)
    (fun _ h no => (no h).elim) (.empty T.row.hpend0) (fun _ h => by cases h)
    (fun q _ owes => (owes.not_empty T.row.hpend0).elim) (fun x hx => ?_) (fun x hx ne => ?_) (fun x _ eq c => ?_)
    (fun i hi => ?_) (.empty T.row.hpend0) back ⟨fun S hS => ?_, fun a i link => ?_⟩ (fun _ _ _ h => .inl h)
    (fun _ _ => .empty T.row.hpend0)
  rotate_right 2
  · rw [List.mem_singleton.mp hS]
    refine ⟨rfl, rfl, fun a i link => ?_⟩
    rcases link with ⟨_, _, _, _, hi⟩ | ⟨g, hg, _, hi⟩
    · cases hi
    · rw [List.mem_singleton.mp hg] at hi
      cases hi
  · by_cases new : i = child
    · exact .inr fun y hy eq => apart y hy (eq.trans new)
    · left
      rcases link with ⟨_, _, _, _, hi⟩ | ⟨g, hg, act, hi⟩
      · have hi : i ∈ awaited st.mode := hi
        rw [T.row.hmode] at hi
        cases hi
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inr ⟨f, T.top, act, (List.mem_append.mp hi).resolve_right fun h => new (List.mem_singleton.mp h)⟩
        · exact .inr ⟨g, by rw [T.row.hfr]; exact List.mem_cons_of_mem _ hg, act, hi⟩
  · rw [List.mem_singleton.mp hS]
    refine ⟨rfl, rfl, unclaimed, fun h => ?_⟩
    have h : child ∈ awaited st.mode := h
    rw [T.row.hmode] at h
    cases h
  · obtain ⟨l, r, split, set⟩ := split_set nd (List.mem_append_left _ T.row.hmem) (st' := { st with
      frames := { f with point := n, children := f.children ++ [child] } :: callers, steps := st.steps + 1, windows := pendingWindows }) rfl
    have moved : ∀ i, i ≠ child → (i ∈ claimed m.strands ↔ i ∈ claimed (l ++ { st with
        frames := { f with point := n, children := f.children ++ [child] } :: callers, steps := st.steps + 1, windows := pendingWindows } :: r)) := by
      intro i ne
      have same : i ∈ claimed m.strands ↔ i ∈ claimed (l ++ st :: r) := by
        rw [← split, claimed_append]
        simp [claimed, kids, awaited]
      rw [same]
      simp only [claimed_append, claimed_cons, List.mem_append, T.kids_eq]
      simp [kids, awaited, T.row.hmode, ne]
    have all := hands_set nd T.row.hmem (st' := { st with
      frames := { f with point := n, children := f.children ++ [child] } :: callers, steps := st.steps + 1, windows := pendingWindows }) rfl
      (fun S hS => by rw [List.mem_singleton.mp hS]; exact ⟨rfl, rfl, rfl⟩)
      (fun y hy _ => by rw [set]; exact moved y.id (apart y hy)) q
    have e1 : ∀ c, part c st q = mark st q := fun c => by simp [part, T.result, heldCount]
    have e2 : ∀ c, part c ({ st with
        frames := { f with point := n, children := f.children ++ [child] } :: callers
        steps := st.steps + 1, windows := pendingWindows } : Strand P) q = mark st q := fun c => e1 c
    rw [e1, e2] at all
    have all : hands m₂.strands q + mark st q = hands m.strands q + mark st q := by
      rw [strands]
      exact all
    show _ + 0 + (0 + (args.flatMap fun x => x.2.handleList).count q) =
      _ + 0 + ((args.flatMap fun x => x.2.handleList).count q + 0)
    omega
  · rw [List.nil_append] at hx
    rw [List.mem_singleton.mp hx]
    exact .inr fun y hy eq => apart y hy (eq.symm.trans home)
  · rw [List.nil_append] at hx
    rw [List.mem_singleton.mp hx]
    exact ⟨_, List.mem_cons_self, home, _, List.mem_cons_self, rfl⟩
  · refine .inr ?_
    rcases c with (⟨g, hg, act⟩ | c | ⟨c, _⟩) | c
    · rw [T.row.hfr] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact .inl ⟨_, List.mem_cons_self, act⟩
      · exact .inl ⟨g, List.mem_cons_of_mem _ hg, act⟩
    · rw [T.row.hpend0] at c
      cases c
    · rw [T.going] at c
      cases c
    · rw [List.nil_append] at c
      rw [List.mem_singleton.mp c] at eq
      exact (apart st T.row.hmem (eq.symm.trans home)).elim
  · have hi : i ∈ awaited st.mode := hi
    rw [T.row.hmode] at hi
    cases hi

end CountControls
end Kernel
