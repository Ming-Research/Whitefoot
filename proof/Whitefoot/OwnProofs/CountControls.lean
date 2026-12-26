import Whitefoot.OwnProofs.CountRows
import Whitefoot.OwnProofs.StatementBindingsTyped
import Whitefoot.OwnProofs.ReleaseWalks

/-!
# The controls of a row keep the count of handles

Each control a realized row ends with passes `StrandCount.Count` from the
machine before the row to the machine after its step: the handles the row took
from the store for its control (`CountRows.row_moves`) are where the control
puts them. A creation's are in the new state, a call's and a start's in the
new activation's bindings, and a return's in the places it writes, in the
strand's result for its join, in the binding the strand's own release takes
them from, or in the status of the execution the entry's return ends.
-/

namespace Kernel
namespace CountControls

open HandleCount HandleMoves StrandJoins ReturnPlaces Strands StrandCount CountRows Hold

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m M1 m₂ : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {env : Env}
  {accs : List Access} {eff e : List Effect}

/-- A machine that keeps the count of its handles, a row it runs, and the
machine `M1` the row leaves to its control. -/
structure Taken (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (u : Store) (evs : List RowEvent) (ctl : Control P) (M1 : Machine P) (fn j : Nat) (b : Body Ty)
    (node : Node Ty) : Prop where
  reach : R.Reached m
  run : R.AgreedRun m
  count : Count R (fun _ => 0) m
  joins : Joins R m.strands
  running : RunningFrame R.code R.env m st.id st f
  res : R.result m st f = .ok u evs ctl
  row : Hold.RowStep R m st f callers u ctl M1 fn j b node
  moves : Moves st.id st.holding [] [] [] (fun _ => 0) (fun o => ctl.carriedHandles.count o) m M1
  objects : ∀ o ob, (o, ob) ∈ M1.objects → o.2 < (m.counts o.1).creations
  trace : m.trace.toList <+: M1.trace.toList

namespace Taken

theorem live (T : Taken R m st f callers u evs ctl M1 fn j b node) : m.ended = none := T.running.2.1

theorem nodup (T : Taken R m st f callers u evs ctl M1 fn j b node) : (m.strands.map Strand.id).Nodup :=
  (reached_inv1 T.reach.1 T.reach.2.2.1).1.1

theorem unique (T : Taken R m st f callers u evs ctl M1 fn j b node) : Unique m.store :=
  (reachableWellFormed C P R.code R.env m T.reach.2.2.1).2.1

theorem top (T : Taken R m st f callers u evs ctl M1 fn j b node) : f ∈ st.frames := by
  rw [T.row.hfr]
  exact List.mem_cons_self

theorem going (T : Taken R m st f callers u evs ctl M1 fn j b node) : st.completed = false := by
  cases h : st.completed with
  | false => rfl
  | true =>
    have none_ := ((reached_inv1 T.reach.1 T.reach.2.2.1).1.2.2 st T.row.hmem).done h
    rw [T.row.hfr] at none_
    cases none_

theorem act (T : Taken R m st f callers u evs ctl M1 fn j b node) : f.act.1 = st.id :=
  ExitHistory.frame_ids T.reach T.live T.row.hmem f T.top

theorem act_of (T : Taken R m st f callers u evs ctl M1 fn j b node) {r : Root} {x y : String} {a : ActId}
    (own : r = .binding f.act y) (root : r = .binding a x) : a.1 = st.id := by
  rw [← (Root.binding.inj (own.symm.trans root)).1]
  exact T.act

theorem origin (T : Taken R m st f callers u evs ctl M1 fn j b node) : f.origin = st.id :=
  ((reached_inv1 T.reach.1 T.reach.2.2.1).2 st T.row.hmem f T.top).2

theorem result (T : Taken R m st f callers u evs ctl M1 fn j b node) : st.result = none :=
  T.joins.unfinished st T.row.hmem T.going

theorem writes (T : Taken R m st f callers u evs ctl M1 fn j b node) {n : Nat} :
    ∀ o ∈ ({ st with frames := f :: callers, steps := n } : Strand P).writes, o ∈ st.holding := fun _ h =>
  ExitSeparate.writeHolding_mem ((reached_strands T.reach.1 T.reach.2.2.1).2.2 st T.row.hmem).within h

theorem kids_eq (T : Taken R m st f callers u evs ctl M1 fn j b node) :
    kids st = f.children ++ callers.flatMap (·.children) := by
  simp [kids, awaited, T.row.hmode, T.row.hfr]

theorem unmarked (T : Taken R m st f callers u evs ctl M1 fn j b node) (o : ObjId) :
    mark st o = if st.holding.contains o then 1 else 0 := by
  simp [mark, T.row.hmode, Mode.begun]

/-- The control writes `v` to a place that owns nothing. -/
theorem write (T : Taken R m st f callers u evs ctl M1 fn j b node) {M M' : Machine P} {d : Place} {v : Held}
    {n : Nat} {c : ObjId → Nat} (mv : Moves st.id st.holding [] [] [] (fun _ => 0) c m M)
    (ok : lifecycleWrite M st.id ({ st with frames := f :: callers, steps := n } : Strand P).writes d v = .ok M')
    (mine : ∀ a x, d.root = .binding a x → a.1 = st.id) (quiet : Quiet M.store d) :
    Moves st.id st.holding [] [] [] (fun o => v.handleList.count o) c m M' := by
  have put := Moves.write (mv.unique T.unique) ok (T.count.out T.row.hmem mv) T.writes fun a x h _ => mine a x h
  refine (mv.trans put).weaken (fun _ h => h) (fun _ h => h) fun o => ?_
  have none_ := quiet_count quiet o
  show 0 + v.handleList.count o + c o = v.handleList.count o + (c o + heldCount o (M.store.get? d))
  omega

/-- A control after which the strand goes on in the same activation. -/
theorem onward (T : Taken R m st f callers u evs ctl M1 fn j b node) {n : P} {k : Nat} {x y : ObjId → Nat}
    (mv : Moves st.id st.holding [] [] [] x y m m₂)
    (strands : m₂.strands = setL m.strands { st with frames := { f with point := n } :: callers, steps := k })
    (sum : ∀ o, x o = y o) (back : Whole R st.id m m₂) : Count R (fun _ => 0) m₂ := by
  refine T.count.same T.live T.nodup mv T.row.hmem rfl (by exact rfl) strands rfl rfl ?_ (fun o => ?_) (fun _ h => h) T.row.hpend0
    T.row.hpend0 T.going (fun g hg => ?_) (fun i hi => ?_) back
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

theorem goto {n : P} (T : Taken R m st f callers u evs (.goto n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers (.goto n)
      accs eff = .next m₂ e) (back : Whole R st.id m m₂) : Count R (fun _ => 0) m₂ := by
  have strands := goto_strands hss
  rw [T.row.hM1s] at strands
  have mv : Moves st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) M1 m₂ := by
    simp only [applyControl] at hss
    cases hss
    exact .setStrand _ _
  exact T.onward (T.moves.trans mv) strands (fun o => by simp [Control.carriedHandles]) back

theorem create {w : Owned → List ObjId} {v : Owned} {dest : Place} {n : P}
    (T : Taken R m st f callers u evs (.create .shared w v dest n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.create .shared w v dest n) accs eff = .next m₂ e) (back : Whole R st.id m m₂) :
    Count R (fun _ => 0) m₂ := by
  have strands := ctlCreate_strands hss
  rw [T.row.hM1s] at strands
  obtain ⟨y, own⟩ := OpenStates.dest_own T.reach T.running T.res (fun _ _ _ _ h => nomatch h) dest List.mem_cons_self
  have root : dest.root = .binding f.act y := congrArg Place.root own
  have quiet : Quiet u dest := dest_quiet T.reach T.run T.running T.row.hfr T.res List.mem_cons_self
    (x := y) root
  simp only [applyControl] at hss
  split at hss
  · rename_i M2 made
    cases hss
    rw [Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1 }) T.row.hred] at made
    obtain ⟨ks, wrote⟩ : ∃ ks, lifecycleWrite
        ((created M1 (f.origin, (M1.counts f.origin).creations) w v).emit st.id ks) st.id
        ({ st with frames := f :: callers, steps := st.steps + 1 } : Strand P).writes dest
        (.owned (.handle (f.origin, (M1.counts f.origin).creations))) = .ok M2 := ⟨_, made⟩
    have fresh : ∀ ob, ((f.origin, (M1.counts f.origin).creations), ob) ∉ M1.objects := by
      intro ob mem
      have less := T.objects _ ob mem
      rw [T.row.hM1c] at less
      exact Nat.lt_irrefl _ less
    have new := Moves.create (s := st.id) (hs := st.holding) (T.moves.unique T.unique)
      (T.moves.registry T.count.registry) fresh (creation_visits T.reach T.running T.res)
    have before : Moves st.id st.holding [] [] [] (fun _ => 0)
        (fun q => [((f.origin, (M1.counts f.origin).creations) : ObjId)].count q) m
        ((created M1 (f.origin, (M1.counts f.origin).creations) w v).emit st.id ks) :=
      ((T.moves.trans new).trans (.emit _ _ _)).weaken (fun _ h => h) (fun _ h => h) fun q => by
        show 0 + v.handles.count q + 0 + _ = 0 + (v.handles.count q + _ + 0)
        omega
    have after := T.write before wrote (fun a x eq => T.act_of root eq) (by
      rw [Machine.emit_store]
      refine quiet_back (fun z hz => ?_) quiet
      have hz : (M1.store.setRoot (.state _) (some (.owned v))).root? dest.root = some z := hz
      rw [Store.root?_setRoot_other _ _ (by rw [root]; exact fun h => nomatch h), T.row.hM1] at hz
      exact hz)
    refine T.onward ((after.trans (.setCounts _ _ _)).trans (.setStrand _ _)) strands (fun q => ?_) back
    simp [Held.handleList, Owned.handles]
  · cases hss

theorem share {o : ObjId} {dest : Place} {n : P}
    (T : Taken R m st f callers u evs (.share o dest n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.share o dest n) accs eff = .next m₂ e) (back : Whole R st.id m m₂) :
    Count R (fun _ => 0) m₂ := by
  have strands := ctlShare_strands hss
  rw [T.row.hM1s] at strands
  obtain ⟨y, own⟩ := OpenStates.dest_own T.reach T.running T.res (fun _ _ _ _ h => nomatch h) dest List.mem_cons_self
  have root : dest.root = .binding f.act y := congrArg Place.root own
  have quiet : Quiet u dest := dest_quiet T.reach T.run T.running T.row.hfr T.res List.mem_cons_self
    (x := y) root
  simp only [applyControl] at hss
  split at hss
  · rename_i M2 made
    cases hss
    rw [Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1 }) T.row.hred] at made
    simp only [Kernel.share] at made
    split at made
    · rename_i ob found
      split at made
      · rename_i some_
        have before : Moves st.id st.holding [] [] [] (fun _ => 0) (fun q => [o].count q) m
            ((M1.setObj o { ob with handles := ob.handles + 1 }).emit st.id [.share o]) :=
          ((T.moves.trans (.more found (by simpa using some_))).trans (.emit _ _ _)).weaken (fun _ h => h)
            (fun _ h => h) fun q => by simp [Control.carriedHandles]
        have after := T.write before made (fun a x eq => T.act_of root eq) (by
          rw [Machine.emit_store]
          show Quiet M1.store dest
          rw [T.row.hM1]
          exact quiet)
        refine T.onward (after.trans (.setStrand _ _)) strands (fun q => ?_) back
        simp [Held.handleList, Owned.handles]
      · cases made
    · cases made
  · cases hss

/-- A strand that comes to wait at a join. -/
theorem waits (T : Taken R m st f callers u evs ctl M1 fn j b node) {ids left : List StrandId} {n : P} {k : Nat}
    {x : ObjId → Nat} (mv : Moves st.id st.holding [] [] [] x x m m₂)
    (strands : m₂.strands = setL m.strands { st with
      mode := .joining ids [] n, frames := { f with children := left } :: callers, steps := k })
    (split : (ids ++ left).Perm f.children)
    (wait : ∀ i ∈ ids, ∀ y ∈ m.strands, y.id = i → ∀ d, y.resultTo = some d →
      (∃ a n, d.root = .binding a n ∧ a.1 = st.id) ∧ Quiet m₂.store d)
    (back : Whole R st.id m m₂) : Count R (fun _ => 0) m₂ := by
  refine T.count.same T.live T.nodup mv T.row.hmem rfl (by exact rfl) strands rfl rfl ?_ (fun o => ?_) (fun _ h => h) T.row.hpend0
    T.row.hpend0 T.going (fun g hg => ?_) wait back
  · rw [T.kids_eq]
    have := split.append_right (callers.flatMap (·.children))
    simpa [kids, awaited] using this
  · rw [T.unmarked]
    simp [mark, Mode.begun]
  · rw [T.row.hfr] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨g, List.mem_cons_of_mem _ hg, rfl⟩

theorem join {n : P} (T : Taken R m st f callers u evs (.join n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers (.join n)
      accs eff = .next m₂ e) (back : Whole R st.id m m₂) : Count R (fun _ => 0) m₂ := by
  have strands := join_strands hss
  rw [T.row.hM1s] at strands
  have mv : Moves st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) M1 m₂ := by
    simp only [applyControl] at hss
    cases hss
    exact .setStrand _ _
  have free := joins_at T.reach.1 T.running
  have res := T.res
  unfold Realized.result at res
  rw [res] at free
  have free : (f.children.all fun i => ((m.strand? i).bind (·.resultTo)).isNone) = true := free
  refine waits T (x := fun _ => 0) ((T.moves.trans mv).weaken (fun _ h => h) (fun _ h => h) fun o => by
    simp [Control.carriedHandles]) strands (by rw [List.append_nil]) (fun i hi y hy eq d to => ?_) back
  have none_ := List.all_eq_true.mp free i hi
  rw [← eq, strand?_of_nodup T.nodup hy] at none_
  simp [to] at none_

theorem joinOne {dest : Place} {n : P} (T : Taken R m st f callers u evs (.joinOne dest n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers (.joinOne dest n)
      accs eff = .next m₂ e) (back : Whole R st.id m m₂) : Count R (fun _ => 0) m₂ := by
  obtain ⟨i, y, hi, at_, to, strands⟩ := joinOne_strands hss
  rw [T.row.hM1s] at strands at_
  obtain ⟨x, own⟩ := OpenStates.dest_own T.reach T.running T.res (fun _ _ _ _ h => nomatch h) dest List.mem_cons_self
  have root : dest.root = .binding f.act x := congrArg Place.root own
  have quiet : Quiet u dest := dest_quiet T.reach T.run T.running T.row.hfr T.res List.mem_cons_self
    (x := x) root
  have store := ControlSame.joinOne_store hss
  have mv : Moves st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) M1 m₂ := by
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
    simp [Control.carriedHandles]) strands one (fun i' hi' z hz eq d to' => ?_) back
  obtain ⟨hy, yid⟩ := strandAt_some at_
  have same : z = y := strand_eq_of_id T.reach hz hy (eq.trans ((List.mem_singleton.mp hi').trans yid.symm))
  rw [same, to] at to'
  obtain rfl := Option.some.inj to'
  refine ⟨⟨f.act, x, root, T.act⟩, ?_⟩
  rw [store, T.row.hM1]
  exact quiet

theorem atomicBegin {o : ObjId} {hd : Atomic} {n : P}
    (T : Taken R m st f callers u evs (.atomicBegin o hd n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.atomicBegin o hd n) accs eff = .next m₂ e) (back : Whole R st.id m m₂) :
    Count R (fun _ => 0) m₂ := by
  obtain ⟨free, strands⟩ := ctlAtomicBegin_strands hss
  have free : st.holding = [] := free
  rw [T.row.hM1s] at strands
  have mv : Moves st.id st.holding [] [] [] (fun _ => 0) (fun q => [o].count q) M1 m₂ := by
    simp only [applyControl] at hss
    split at hss
    · cases hss
    · split at hss
      · rename_i M2 began
        cases hss
        rw [begins_alone T.reach.1 T.running T.res] at began
        simp only [beginStatements] at began
        split at began
        · cases began
        rename_i first
        cases began
        simp only [beginStatement] at first
        split at first
        · rename_i ob found
          split at first
          · rename_i some_
            cases first
            exact (((Moves.more found (by simpa using some_)).trans (.emit _ _ _)).trans (.setStrand _ _)).weaken
              (fun _ h => h) (fun _ h => h) fun q => by simp
          · cases first
        · cases first
      · cases hss
  refine T.count.same T.live T.nodup (T.moves.trans mv) T.row.hmem rfl (by exact rfl) strands rfl rfl ?_ (fun q => ?_)
    (fun _ h => h) T.row.hpend0 T.row.hpend0 T.going (fun g hg => ?_) (fun i hi => by cases hi) back
  · rw [T.kids_eq]
    simp [kids, awaited]
  · rw [T.unmarked]
    simp [mark, Mode.begun, begins_alone T.reach.1 T.running T.res, free, Control.carriedHandles,
      List.count_singleton]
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

omit [Code C P] [DecidableEq Ty] in
theorem complete_one {M M' : Machine P} {o : ObjId} {pend : List Pending}
    (h : completeStatement M s [o] = .ok (M', pend)) : Ends (M.emit s [.atomicEnd o]) M' [o] pend := by
  simp only [completeStatement] at h
  split at h
  · cases h
  · rename_i ended
    cases h
    simpa using one_end ended

/-- A strand whose row completes an atomic statement holds the statement's
object and no other, and the binding of the statement references its state. -/
theorem ended_statement {n : P} (T : Taken R m st f callers u evs (.atomicEnd n) M1 fn j b node) :
    ∃ o x, st.holding = [o] ∧ m.store.root? (.binding f.act x) = some (.ref ⟨.state o, []⟩) ∧
      b.hasAtomic = true ∧ (b.opensOnEntry[j]?).bind id = some (some x) := by
  obtain ⟨hedge, xe, hlast⟩ := T.row.rf.edge
  obtain ⟨k, hk, hedge⟩ := hedge
  have sh0 := (hold_inv T.reach).sh st T.row.hmem
  rw [T.row.hfr] at sh0
  have ha : b.hasAtomic = true := Hold.hasAtomic_of_end T.row.rf.hn hlast
  obtain ⟨l, hl⟩ := label_of_sh sh0 T.row.rf.point T.row.rf.body ha
  have hel := end_labels T.row.rf.closed T.row.rf.edges ha T.row.rf.hn hl T.row.rf.steps hlast hedge
  rw [hel.1] at hl
  obtain ⟨o, holds, hroot, _⟩ := (Pr.sh_cons_open T.row.rf.point T.row.rf.body ha hl).mp sh0
  exact ⟨o, xe, holds, hroot, ha, hl⟩

theorem atomicEnd {n : P} (T : Taken R m st f callers u evs (.atomicEnd n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.atomicEnd n) accs eff = .next m₂ e) (back : Whole R st.id m m₂) : Count R (fun _ => 0) m₂ := by
  obtain ⟨o, xe, holds, hroot, ha, hl⟩ := ended_statement T
  -- the state the strand held has the type its creation gave the walk of
  have binder : xe ∈ b.atomicBinders :=
    BinderSet.label_binder j (List.getElem?_eq_some_iff.mp T.row.rf.hn).1 xe hl
  obtain ⟨t, decl, walk⟩ := T.count.binders o _
    ⟨f, b, xe, ⟨st, T.row.hmem, T.top, fn, j, T.row.rf.point, T.row.rf.body, binder⟩, hroot, rfl⟩
  have store := (ControlSame.atomicEnd_store hss).trans T.row.hM1
  have fits : (u.root? (.state o)).isSome = true ∧
      ∀ v, u.root? (.state o) = some (.owned v) → fitsTy R.tc t v = true := by
    have all := OpenStates.row_fit T.reach T.run (OpenStates.openFit T.reach T.run) T.running T.row.hfr T.res
      [] f callers (by rw [T.row.hfr]; rfl) t ⟨fn, j, b, xe, T.row.rf.point, T.row.rf.body, ha, hl, decl⟩ o
      (by rw [holds]; exact List.mem_cons_self)
    exact ⟨state_there all, fun v root => fit_state all root⟩
  obtain ⟨pend, M2, st', ends, eq, def_⟩ : ∃ (pend : List Pending) (M2 : Machine P) (st' : Strand P),
      Ends (M1.emit st.id [.atomicEnd o]) M2 [o] pend ∧ m₂ = M2.setStrand st' ∧
      st' = { st with
        frames := { f with point := n } :: callers, steps := st.steps + 1, holding := [], readOnly := false
        pending := pend ++ st.pending } := by
    simp only [applyControl] at hss
    split at hss
    · rename_i M2 pend done
      cases hss
      exact ⟨pend, M2, _, complete_one (by rw [← holds]; exact done), rfl, rfl⟩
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
  have mv : Moves st.id st.holding [] [] pend (fun q => [o].count q) (fun _ => 0) m m₂ := by
    rw [eq]
    exact (((T.moves.trans (.emit _ _ _)).trans (.ends ends)).trans (.setStrand _ _)).weaken (fun _ h => h)
      (fun _ h => by simpa using h) fun q => by simp [Control.carriedHandles]
  refine T.count.one T.live T.nodup mv T.row.hmem rfl id
    (by rw [eq, setStrand_strands, ends.strands, Machine.emit_strands, T.row.hM1s]) (by rw [def_]) (fun q => ?_)
    (fun q hq _ => ?_) ⟨?_, fun p hp => ?_⟩ (fun p hp => by rw [owes]; exact hp)
    (fun q _ owes => (owes.not_empty T.row.hpend0).elim) (fun x _ _ c => ?_)
    (fun i hi => by rw [mode] at hi; cases hi) (.none (by rw [owes]; exact statesOf_ends ends.only)) back
  · have all := hands_keep T.nodup T.row.hmem id (by
      rw [T.kids_eq, def_]
      simp [kids, awaited, T.row.hmode]) (by rw [def_]) q
    have clear : mark st' q = 0 := by simp [mark, mode, holding, Mode.begun]
    have had : mark st q = [o].count q := by
      rw [T.unmarked, holds]
      by_cases same : q = o
      · subst same
        simp
      · simp [same, Ne.symm same]
    show _ + 0 + [o].count q = _ + 0 + 0
    omega
  · rw [holds] at hq
    obtain rfl := List.mem_singleton.mp hq
    refine ⟨by rw [store]; exact fits.1, fun w v hw root => ?_⟩
    rw [mv.walks q _ walk] at hw
    obtain rfl := Option.some.inj hw
    rw [store] at root
    exact ReleaseWalks.releaseWalk_perm (cells_lawful T.reach) (fits.2 v root)
  · rw [owes, ← List.append_nil pend]
    exact ready_ends ends.only trivial
  · rw [owes] at hp
    obtain ⟨q, rfl⟩ := ends.only p hp
    rw [eq]
    exact ⟨rfl, ends.done q none hp⟩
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

theorem scopeExit {es : List String} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (exits : ExitsWalkTheirType R) (T : Taken R m st f callers u evs (.scopeExit es rs n) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.scopeExit es rs n) accs eff = .next m₂ e) (back : Whole R st.id m m₂) :
    Count R (fun _ => 0) m₂ := by
  have strands := scopeExit_out hss
  have store := (ControlSame.scopeExit_store hss).trans T.row.hM1
  rw [T.row.hM1s] at strands
  have mv : Moves st.id st.holding [] [] [] (fun _ => 0) (fun _ => 0) M1 m₂ := by
    simp only [applyControl] at hss
    split at hss
    · cases hss
      split
      · exact .setStrand _ _
      · exact ((Moves.emit _ _ _).trans (.setStrand _ _)).weaken (fun _ h => h) (fun _ h => h) fun _ => by simp
    · cases hss
  have places := ExitHistory.scope_places T.reach T.running T.res
  have owes : st.pending ++ (rs.map fun (p, w) =>
      (({ st with frames := f :: callers, steps := st.steps + 1 } : Strand P).reached p, w)).map
        (fun (p, w) => Pending.release p w) = rs.map fun (p, w) => Pending.release p w := by
    rw [T.row.hpend0, List.nil_append, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    show Pending.release (({ st with frames := f :: callers, steps := st.steps + 1 } : Strand P).reached x.1) x.2 = _
    rw [Strand.reached_nil (st := { st with frames := f :: callers, steps := st.steps + 1 }) T.row.hred]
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
  · rw [hands_plain T.nodup T.row.hmem (by exact rfl)
      (by rw [T.kids_eq]; simp [kids, awaited, T.row.hmode]) (by exact rfl) (by exact fun _ => rfl) q]
    simp [Control.carriedHandles]
  · have ready : StrandCount.Ready (Edged R m₂) st.id u (rs.map fun (p, w) => Pending.release p w) := by
      refine ready_exit (fun pw hpw => ?_) (fun edge => ?_) fun k q w hk v hv => ?_
      · obtain ⟨x, root⟩ := places pw hpw
        exact ⟨f.act, x, root, T.act⟩
      · obtain ⟨frames, inputs, free⟩ := back.early edge
        have runs : R.runs m st f fn' j' := ⟨⟨T.reach.1, T.reach.2.1, T.reach.2.2.1, ExitHistory.recording T.reach,
          free, T.reach.2.2.2⟩, ⟨st.id, T.running⟩, J.point⟩
        exact ⟨occupiedReleases_of_framesAgree frames C P Ty R m st f fn' j' runs inputs u evs es rs n T.res,
          releasesOrdered C P Ty R m st f fn' j' runs inputs u evs es rs n T.res⟩
      · exact (exits m st.id st f fn' j' b' node' a u evs es rs n T.running J.point J.body J.atNode J.state T.res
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

theorem call {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (T : Taken R m st f callers u evs (.call entry args dests resume) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.call entry args dests resume) accs eff = .next m₂ e) (back : Whole R st.id m m₂) :
    Count R (fun _ => 0) m₂ := by
  have strands := call_strands hss
  rw [T.row.hM1s] at strands
  have names := argument_names T.reach T.running T.res (args := args) (.inl ⟨_, _, _, rfl⟩)
  have fresh : (f.origin, (M1.counts f.origin).acts) ∉ M1.store.acts := by
    intro mem
    rcases T.moves.acts _ mem with mem | mem
    · have less := (PlaceFrame.reached T.reach.2.2.1).2.2.number _ mem
      rw [T.row.hM1c] at less
      exact Nat.lt_irrefl _ less
    · cases mem
  have mv : Moves st.id st.holding [] [(f.origin, (M1.counts f.origin).acts)] []
      (fun o => (args.flatMap fun x => x.2.handleList).count o) (fun _ => 0) M1 m₂ := by
    have bound := Moves.args (s := st.id) (args := args) (T.moves.unique T.unique) (T.moves.active T.count.active) fresh
      names (T.count.out T.row.hmem T.moves)
    simp only [applyControl] at hss
    cases hss
    exact (((bound.trans (.emit _ _ _)).trans (.setCounts _ _ _)).trans (.setStrand _ _)).weaken
      (fun _ h => by simpa using h) (fun _ h => h) fun _ => by simp
  have nil : m.strands ++ [] = m.strands := List.append_nil _
  have strands' := strands
  rw [← nil] at strands'
  refine T.count.next (extra := []) T.live (T.moves.trans mv) T.row.hmem rfl (by exact rfl) strands'
    (by rw [nil]; exact T.nodup) rfl (fun _ h => by cases h) (fun q => ?_) (fun _ h no => (no h).elim)
    (.empty T.row.hpend0) (fun _ h => by cases h) (fun q _ owes => (owes.not_empty T.row.hpend0).elim)
    (fun x hx => ?_) (fun x hx ne => ?_) (fun x _ _ c => ?_) (fun i hi => ?_) (.empty T.row.hpend0) back
  · rw [strands, hands_plain T.nodup T.row.hmem (by exact rfl)
      (by rw [T.kids_eq]; simp [kids, awaited, T.row.hmode]) (by exact rfl) (by exact fun _ => rfl) q]
    simp [Control.carriedHandles]
  · rw [List.nil_append] at hx
    rw [List.mem_singleton.mp hx]
    exact .inl T.origin
  · rw [List.nil_append] at hx
    rw [List.mem_singleton.mp hx] at ne
    exact (ne T.origin).elim
  · rcases c with (⟨g, hg, act⟩ | c | ⟨c, _⟩) | c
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

theorem start {entry n : P} {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)}
    (T : Taken R m st f callers u evs (.start entry args dest n walk) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
      (.start entry args dest n walk) accs eff = .next m₂ e) (back : Whole R st.id m m₂) :
    Count R (fun _ => 0) m₂ := by
  have strands := start_full hss
  rw [T.row.hM1s, T.row.hM1c] at strands
  have names := argument_names T.reach T.running T.res (args := args) (.inr ⟨_, _, _, _, rfl⟩)
  have apart : ∀ y ∈ m.strands, y.id ≠ f.origin ++ [(m.counts f.origin).started] := fun y hy =>
    id_ne_started T.reach hy f.origin
  have fresh : (f.origin ++ [(m.counts f.origin).started], 0) ∉ M1.store.acts := by
    intro mem
    rcases T.moves.acts _ mem with mem | mem
    · exact Nat.lt_irrefl _ ((PlaceFrame.reached T.reach.2.2.1).2.2.child _ _ mem)
    · cases mem
  have mv : Moves st.id st.holding [] [(f.origin ++ [(m.counts f.origin).started], 0)] []
      (fun o => (args.flatMap fun x => x.2.handleList).count o) (fun _ => 0) M1 m₂ := by
    have bound := Moves.args (s := st.id) (args := args) (T.moves.unique T.unique) (T.moves.active T.count.active) fresh
      names (T.count.out T.row.hmem T.moves)
    simp only [applyControl] at hss
    cases hss
    rw [T.row.hM1c]
    exact ((((bound.trans (.setStrands _ _)).trans (.setCounts _ _ _)).trans (.emit _ _ _)).trans
      (.setStrand _ _)).weaken
      (fun _ h => by simpa using h) (fun _ h => h) fun _ => by simp
  obtain ⟨child, born⟩ : ∃ i, i = f.origin ++ [(m.counts f.origin).started] := ⟨_, rfl⟩
  rw [← born] at strands apart fresh mv
  have nd : ((m.strands ++ [({ id := child, frames := [{ point := entry, act := (child, 0), origin := child }]
                               resultTo := dest, resultRelease := walk } : Strand P)]).map Strand.id).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨T.nodup, by simp, fun a ha b hb eq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact apart y hy (eq.trans (List.mem_singleton.mp hb))
  have unclaimed : child ∉ claimed m.strands := fun h => by
    obtain ⟨y, hy, eq⟩ := claimed_strand T.reach h
    exact apart y hy eq
  refine T.count.next T.live (T.moves.trans mv) T.row.hmem rfl (by exact rfl) strands nd rfl (fun S hS => ?_) (fun q => ?_)
    (fun _ h no => (no h).elim) (.empty T.row.hpend0) (fun _ h => by cases h)
    (fun q _ owes => (owes.not_empty T.row.hpend0).elim) (fun x hx => ?_) (fun x hx ne => ?_) (fun x _ eq c => ?_)
    (fun i hi => ?_) (.empty T.row.hpend0) back
  · rw [List.mem_singleton.mp hS]
    refine ⟨rfl, rfl, unclaimed, fun h => ?_⟩
    have h : child ∈ awaited st.mode := h
    rw [T.row.hmode] at h
    cases h
  · obtain ⟨l, r, split, set⟩ := split_set nd (List.mem_append_left _ T.row.hmem) (st' := { st with
      frames := { f with point := n, children := f.children ++ [child] } :: callers, steps := st.steps + 1 }) rfl
    have moved : ∀ i, i ≠ child → (i ∈ claimed m.strands ↔ i ∈ claimed (l ++ { st with
        frames := { f with point := n, children := f.children ++ [child] } :: callers, steps := st.steps + 1 } :: r)) := by
      intro i ne
      have same : i ∈ claimed m.strands ↔ i ∈ claimed (l ++ st :: r) := by
        rw [← split, claimed_append]
        simp [claimed, kids, awaited]
      rw [same]
      simp only [claimed_append, claimed_cons, List.mem_append, T.kids_eq]
      simp [kids, awaited, T.row.hmode, ne]
    have all := hands_set nd T.row.hmem (st' := { st with
      frames := { f with point := n, children := f.children ++ [child] } :: callers, steps := st.steps + 1 }) rfl
      (fun S hS => by rw [List.mem_singleton.mp hS]; exact ⟨rfl, rfl, rfl⟩)
      (fun y hy _ => by rw [set]; exact moved y.id (apart y hy)) q
    have e1 : ∀ c, part c st q = mark st q := fun c => by simp [part, T.result, heldCount]
    have e2 : ∀ c, part c ({ st with
        frames := { f with point := n, children := f.children ++ [child] } :: callers
        steps := st.steps + 1 } : Strand P) q = mark st q := fun c => e1 c
    rw [e1, e2] at all
    have all : hands m₂.strands q + mark st q = hands m.strands q + mark st q := by
      rw [strands]
      exact all
    show _ + 0 + (0 + (args.flatMap fun x => x.2.handleList).count q) =
      _ + 0 + ((args.flatMap fun x => x.2.handleList).count q + 0)
    omega
  · rw [List.nil_append] at hx
    rw [List.mem_singleton.mp hx]
    exact .inr fun y hy eq => apart y hy eq.symm
  · rw [List.nil_append] at hx
    rw [List.mem_singleton.mp hx]
    exact ⟨_, List.mem_cons_self, rfl, _, List.mem_cons_self, rfl⟩
  · rcases c with (⟨g, hg, act⟩ | c | ⟨c, _⟩) | c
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
      exact (apart st T.row.hmem eq.symm).elim
  · have hi : i ∈ awaited st.mode := hi
    rw [T.row.hmode] at hi
    cases hi

end CountControls
end Kernel
