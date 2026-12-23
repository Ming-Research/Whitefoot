import Whitefoot.OwnProofs.SavedKeys
import Whitefoot.OwnProofs.StepSharesBinds
import Whitefoot.OwnProofs.Suspended
import Whitefoot.OwnProofs.OpenBelow

/-!
# The shared targets across a return

A return drops the running activation and writes its result, if a place
receives one, where the caller's call saved it. No reference of a frame that
waits names a root of the dropped activation, and none selects something
strictly inside the place the result goes to: the frames that wait keep the
places saved for results ready (`Realized.PendingHeld`), and
`suspendedFramesAgree` carries that over the callee's last row. The stack is
one frame shorter, and a root the frames below name has the same type without
that frame: a binding of it is no root they name, and where it holds the state
of a statement it opened they name no state at all (`callers_stateless`). The
place covers no key set their references depend on (`SavedKeys.callers_clear`).

The last return of a strand leaves it no frame. It drops the activation or
writes the discarded result in it, which no other strand reads.
-/

namespace Kernel
namespace StepShares

open RowShares SharesKept

/-! ## The stores a return leaves -/

/-- Dropping an activation keeps every other root. -/
theorem dropped_other (s : Store) {act : ActId} {r : Root} (h : ∀ x, r ≠ .binding act x) :
    (s.dropActivation act).root? r = s.root? r := by
  simp only [Store.dropActivation, Store.root?]
  rw [own_find?_filter_of_keeps]
  rintro ⟨r', v⟩ hy
  have e : r' = r := by simpa using hy
  cases r with
  | binding a x =>
    have ne : a ≠ act := fun eq => h x (by rw [eq])
    subst e
    simpa using ne
  | _ => subst e; rfl

/-- Putting an owned value keeps the range references well formed. -/
theorem put_ranges {s t : Store} {p : Place} {v : Owned} (wf : rangesWellFormed s = true)
    (put : s.put p (some (.owned v)) = some t) : rangesWellFormed t = true := by
  obtain ⟨w, set, below⟩ := put_shape put
  obtain ⟨u, owned⟩ : ∃ u, w = some (.owned u) := by
    obtain ⟨root, path⟩ := p
    cases path with
    | nil =>
      refine ⟨v, ?_⟩
      have there : t.root? root = some (.owned v) := by
        rw [Store.put_root] at put
        rw [← Option.some.inj put]
        exact Store.root?_setRoot_self _ _ _
      rw [set] at there
      exact (Store.root?_setRoot_self s root w).symm.trans there
    | cons i path => exact (below (by simp)).2
  rw [set, owned]
  refine List.all_eq_true.mpr fun z hz => ?_
  rcases List.mem_cons.mp hz with rfl | hz
  · rfl
  · exact List.all_eq_true.mp wf z (List.mem_filter.mp hz).1

/-- The change of a store is one of an activation's own bindings, and keeps
its range references well formed. -/
structure Local (act : ActId) (s u : Store) : Prop where
  other : ∀ r, (∀ x, r ≠ .binding act x) → u.root? r = s.root? r
  ranges : rangesWellFormed s = true → rangesWellFormed u = true

variable {P : Type}

/-- A lifecycle write that succeeds puts at a place of no constant. -/
theorem written_fixed {m1 m2 : Machine P} {s : StrandId} {holding : List ObjId} {d : Place} {v : Held}
    (h : lifecycleWrite m1 s holding d v = .ok m2) : ∀ c, d.root ≠ .constant c := by
  simp only [lifecycleWrite] at h
  split at h
  · rename_i _ defined _
    intro c eq
    have no : d.root.isConstant = false := ConstantsKept.Access.defined_not_constant defined (by simp)
    rw [eq] at no
    cases no
  · cases h

theorem written_local {m1 m2 : Machine P} {s : StrandId} {holding : List ObjId} {act : ActId} {x : String}
    {v : Owned} (h : lifecycleWrite m1 s holding (Place.binding act x) (.owned v) = .ok m2) :
    Local act m1.store m2.store := by
  have put := StoreSame.lifecycleWrite_put h
  refine ⟨fun r away => ?_, fun wf => put_ranges wf put⟩
  rw [Place.binding, Store.put_root] at put
  rw [← Option.some.inj put]
  exact Store.root?_setRoot_other _ _ (away x)

theorem last_local (m1 : Machine P) (s : StrandId) (act : ActId) :
    Local act m1.store (m1.lastReturn s act).store := by
  rcases Machine.lastReturn_cases m1 s act with ⟨_, eq⟩ | ⟨_, eq⟩
  · rw [eq]
    exact ⟨fun _ _ => rfl, id⟩
  · rw [eq, Machine.dropActivation_store, Machine.emit_store]
    exact ⟨fun _ away => dropped_other _ away, dropped_ranges⟩

/-- A strand's last return that does not end the machine leaves the strand no
frame and changes only its activation's bindings. -/
theorem last_return {env : Env} {m1 m2 : Machine P} {st : Strand P} {f : Frame P} {r : List Owned}
    {accs : List Access} {eff e : List Effect}
    (h : applyControl env m1 st f [] (.ret r) accs eff = .next m2 e) (live : m2.ended = none) :
    ∃ X : Strand P, m2.strands = Strands.setL m1.strands X ∧ X.id = st.id ∧ X.frames = [] ∧
      Local f.act m1.store m2.store := by
  simp only [applyControl] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       rw [emit_ended] at live
       cases live
       done)
    | (rename_i wrote
       cases h
       have own := written_local (act := f.act) wrote
       exact ⟨_, (Strands.setStrand_strands _ _).trans
         (congrArg (fun xs => Strands.setL xs _) (lifecycleWrite_strands wrote)), rfl, rfl, own⟩)
    | (cases h
       exact ⟨_, (Strands.setStrand_strands _ _).trans
         (congrArg (fun xs => Strands.setL xs _) (Machine.lastReturn_strands _ _ _)), rfl, rfl,
         last_local _ _ _⟩)

/-- A return to a caller drops the activation, writes the one result where
the frame saved a place for it, and leaves the callers. -/
theorem return_store {env : Env} {m1 m2 : Machine P} {st : Strand P} {f g : Frame P} {rest : List (Frame P)}
    {r : List Owned} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m1 st f (g :: rest) (.ret r) accs eff = .next m2 e) (short : r.length ≤ 1)
    (straight : st.redirect = []) :
    m2.strands = Strands.setL m1.strands { st with frames := g :: rest } ∧
      (m2.store = m1.store.dropActivation f.act ∨ ∃ d v, d ∈ f.dests ∧ (∀ c, d.root ≠ .constant c) ∧
        (m1.store.dropActivation f.act).put d (some (.owned v)) = some m2.store) := by
  obtain ⟨y, wrote, rfl, _, lengths⟩ := applyControl_ret_cons h
  have base : ((m1.emit st.id (activationEnd m1 f.act)).dropActivation f.act).store =
      m1.store.dropActivation f.act := by
    rw [Machine.dropActivation_store, Machine.emit_store]
  have strands := writePairs_strands wrote
  rw [Machine.dropActivation_strands, Machine.emit_strands] at strands
  refine ⟨(Strands.setStrand_strands _ _).trans (congrArg (fun xs => Strands.setL xs _) strands), ?_⟩
  show y.store = _ ∨ ∃ d v, d ∈ f.dests ∧ (∀ c, d.root ≠ .constant c) ∧
    (m1.store.dropActivation f.act).put d (some (.owned v)) = some y.store
  cases dests : f.dests with
  | nil =>
    rw [dests] at wrote
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, writePairs] at wrote
    cases wrote
    exact .inl base
  | cons d ds =>
    have len : r.length = ds.length + 1 := by
      have eq := lengths (by rw [dests]; simp)
      rw [dests] at eq
      exact eq
    rw [dests] at wrote
    have ds0 : ds = [] := List.length_eq_zero_iff.mp (by omega)
    subst ds0
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (show r.length = 1 from len)
    simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, Strand.reached_nil straight, writePairs] at wrote
    split at wrote
    · rename_i one written
      cases wrote
      have put := StoreSame.lifecycleWrite_put written
      rw [base] at put
      exact .inr ⟨d, v, List.mem_cons_self, written_fixed written, put⟩
    · cases wrote

/-! ## What the callers of a returning frame name -/

variable {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
  {ctl : Control P}

/-- A return's node ends with its return, of at most one value. -/
theorem ret_last {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Valuation} {a : AState Ty} {node : Node Ty} {act : ActId} {r : List Owned}
    (control : controlMatches c fn prog nodeOf val a node.evs store act (.ret r) = true) :
    (∃ z q, node.evs.getLast? = some (.ret z q)) ∧ r.length ≤ 1 := by
  unfold controlMatches at control
  generalize nodeReleases c a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  replace control := (Bool.and_eq_true_iff.mp control).2
  split at control
  · rename_i z q last
    refine ⟨⟨z, q, last⟩, ?_⟩
    rw [eq_of_beq control]
    cases z <;> simp
  · cases control

/-- Each frame of a stack that keeps a tracked fact keeps it over frames of
the stack. -/
theorem stack_at {T : FrameSteps.Tracking R} {u : Store} {t : History} {h : List ObjId} {i : StrandId} :
    ∀ {fs : List (Frame P)}, FrameSteps.Stack T u t h i fs →
      ∀ g ∈ fs, ∃ rest, (∀ x ∈ rest, x ∈ fs) ∧ T.At u t h g rest
  | [], _ => fun g hg => by cases hg
  | x :: rest, k => by
    simp only [FrameSteps.Stack] at k
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨rest, fun y hy => List.mem_cons_of_mem _ hy, k.1.2.2⟩
    · obtain ⟨below, sub, at'⟩ := stack_at k.2 g hg
      exact ⟨below, fun y hy => List.mem_cons_of_mem _ (sub y hy), at'⟩

/-- While the running frame holds a reference in the binding of a statement,
the frames below it name no state: none has a statement open, and a frame
names a state only from its own open statement or from one open below it. -/
theorem callers_stateless (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) {fn j : Nat} {b : Body Ty} (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) {y : String} (hy : y ∈ b.atomicBinders) {r : Root}
    (sel : ExitHistory.RootPoints m.store f.act y r) {g : Frame P} (hg : g ∈ callers) {o : ObjId} :
    ¬ Named R m.store g (.state o) := by
  rintro ⟨x, held, ts, root, targets, at', fn', j', b', a', point', body', state, reads⟩
  have closed := OpenBelow.callers_closed reach run stack point body hy sel
  have mem : g ∈ st.frames := by rw [stack]; exact List.mem_cons_of_mem _ hg
  have origin := frameStateOrigins atomicStackHolds C P Ty R m s st reach run.2.1 run.2.2.1 g mem fn' j' b' a'
    point' body' state o (by
      rcases reads with ⟨z, hz, valid, rfl⟩ | ⟨i, y, t, param, rfl⟩
      · exact .inl ⟨z, hz, valid, held, ts, root, targets, at'⟩
      · exact .inr ⟨i, y, t, param, held, ts, root, targets, at'⟩)
  rcases origin with ⟨x, label, _⟩ | records
  · exact closed g hg ⟨fn', j', b', x, point', body', label⟩
  · have ready := FrameSteps.ready (StateHeld.heldTracking atomicStackHolds R) reach run.2.1
      (List.mem_of_find?_eq_some run.2.2.1)
    have all := ready.running run.2.2.2.2.1
    rw [stack] at all
    simp only [FrameSteps.Stack] at all
    obtain ⟨rest, sub, k⟩ := stack_at all.2 g hg
    obtain ⟨_, w, hw, opened⟩ := (show StateHeld.NamesHeld R m.trace st.holding g rest from k) o (.inl records)
    exact closed w (sub w hw) opened

/-- A root a caller names has the type in the callers' stack that it has with
the running frame above, at the machine of the step. -/
theorem shorter_types (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) {fn j : Nat} {b : Body Ty} (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) {g : Frame P} (hg : g ∈ callers) {r : Root} (named : Named R m.store g r) :
    R.rootTy callers m.store r = R.rootTy st.frames m.store r := by
  have mem : g ∈ st.frames := by rw [stack]; exact List.mem_cons_of_mem _ hg
  have acc := (named_at reach run.2.1 run.2.2.1 mem named).1
  have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some run.2.2.1)
  rw [stack] at order
  have lower := ((List.pairwise_cons.mp order).1 g hg).2
  rw [stack]
  cases r with
  | binding a x =>
    have ne : (f.act == a) = false := by
      refine beq_false_of_ne fun eq => ?_
      have le : a.2 ≤ g.act.2 := acc.2
      rw [← eq] at le
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lower le)
    simp only [Realized.rootTy, stackRootTy, List.find?_cons, ne]
  | state o =>
    have no : (b.atomicBinders.find? fun x => m.store.root? (.binding f.act x) == some (.ref ⟨.state o, []⟩)) =
        none := by
      refine List.find?_eq_none.mpr fun y hy is => ?_
      exact callers_stateless reach run stack point body hy
        ⟨_, _, beq_iff_eq.mp is, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ hg named
    simp only [Realized.rootTy, stackRootTy, List.findSome?_cons, point, Option.bind_some, body, no,
      Option.bind_none]
  | _ => rfl

omit [Code C P] in
/-- Every frame below keeps the places the frames above it save clear of what
its valid references select. -/
theorem pending_clear {N : Machine P} {frames : List (Frame P)} {d : Place} :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), d ∈ holes ++ above.dests →
      R.SuspendedAgree N frames holes above rest → ∀ g ∈ rest, ∃ fn j b a,
        R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
          ∀ z ∈ a.holders, z.invalid = none → ∀ x, N.store.root? (.binding g.act z.name) = some x →
            x.selectsInside d = false
  | [], _, _, _, _ => fun g hg => by cases hg
  | h :: rest, holes, above, mem, agree => by
    simp only [Realized.SuspendedAgree] at agree
    obtain ⟨_, _, ⟨⟨fn, j, b, a, point, body, state, clear⟩, _⟩, below⟩ := agree
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · refine ⟨fn, j, b, a, point, body, state, fun z hz valid x root => ?_⟩
      have is := List.all_eq_true.mp (clear z hz valid x root) d mem
      simpa using is
    · exact pending_clear rest _ h (List.mem_append_left _ mem) below g hg

/-- The first frame of an activation in a stack of distinct activations. -/
theorem find_frame : ∀ {fs : List (Frame P)}, fs.Pairwise (fun f g => g.act.1 = f.act.1 ∧ g.act.2 < f.act.2) →
    ∀ g ∈ fs, fs.find? (·.act == g.act) = some g
  | [], _, g, hg => by cases hg
  | x :: xs, order, g, hg => by
    obtain ⟨first, order⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · have lt := (first g hg).2
      have ne : (x.act == g.act) = false := by
        refine beq_false_of_ne fun eq => ?_
        rw [eq] at lt
        exact Nat.lt_irrefl _ lt
      simp only [List.find?_cons, ne]
      exact find_frame order g hg

omit [Code C P] [DecidableEq Ty] in
/-- A binding of a stack's frame has a type where its function declares it to
own a value. -/
theorem own_declared {fs : List (Frame P)} {u : Store} {fn j : Nat}
    (order : fs.Pairwise (fun f g => g.act.1 = f.act.1 ∧ g.act.2 < f.act.2)) {g : Frame P} (hg : g ∈ fs)
    {x : String} {T : Ty} (typed : R.rootTy fs u (.binding g.act x) = some T) {b : Body Ty}
    (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b) : b.decl? x = some (T, .own) := by
  simp only [Realized.rootTy, stackRootTy, find_frame order g hg, point, Option.bind_some, body] at typed
  split at typed
  · rename_i t decl
    cases typed
    exact decl
  · cases typed

omit [Code C P] in
theorem typed_some {tc : TypeCells Ty} {rt : Root → Option Ty} {u : Store} {T : Ty} {q : Place}
    (fixed : ∀ c, q.root ≠ .constant c) (typed : typedAt tc u rt T q = true) : ∃ t, rt q.root = some t := by
  obtain ⟨root, path⟩ := q
  cases root with
  | constant c => exact (fixed c rfl).elim
  | _ =>
    simp only [typedAt] at typed
    split at typed
    · rename_i t eq
      exact ⟨t, eq⟩
    · cases typed

/-! ## The step -/

/-- A row that returns. -/
theorem _root_.Kernel.returnShares : ReturnShares := by
  intro C P Ty _ _ R m m' s st f callers store evs r hfrom hp hm hfr hres ended
  suffices all : R.AllShare m' from all ended
  have reach := hfrom.1
  have live := live_of hfrom
  have hs := hfrom.2.2.1
  have shares := hfrom.2.2.2.2.1
  have run := running_of hfrom hp hm hfr
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have sid : st.id = s := ExitOthers.strand_id hs
  have straight : st.redirect = [] := (exitStackOrigins C P Ty R m s st reach live hs).1
  have top : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have fid : f.act.1 = s := (ExitHistory.frame_ids reach live mem f top).trans sid
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of reach run hres
  obtain ⟨⟨z0, q0, last⟩, short⟩ := ret_last (c := ctxAt R.tc (R.pr fn) b j) at'.control
  have ordinary := ordinary_of reach at' fun callee i eq => by rw [last] at eq; cases eq
  have after := after_row reach hfrom.2.2.2.2.2 run hfr hres at' ordinary
    (at'.unbegun fun _ _ _ eq => by cases eq)
  have noBegin : ∀ y p q, Ev.atomicBegin y p q ∉ node.evs := by
    intro y p q begins
    have only : node.evs = [Ev.atomicBegin y p q] :=
      (contextOf reach hfrom.2.2.2.2.2 run hfr hres at' ordinary).toRowRun.atomic_only begins
    rw [only] at last
    cases last
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  have away : ∀ t (o : Strand P), t ≠ s → ∀ q, StrandLocal.Readable t o.holding q → ∀ x, q ≠ .binding f.act x := by
    intro t o ne q reads x eq
    subst eq
    have mine : f.act.1 = t := reads
    exact ne (mine.symm.trans fid)
  cases callers with
  | nil =>
    obtain ⟨X, strands, id, stack, own⟩ := last_return step ended
    rw [Machine.afterRow_strands] at strands
    rw [Machine.afterRow_store] at own
    have strands : (commit m1 e).strands = Strands.setL m.strands X := strands
    have own : Local f.act store (commit m1 e).store := own
    refine allShare_step hfrom strands (id.trans sid) (own.ranges after.ranges) (fun t o ne ho _ q reads => ?_)
      fun g hg => ?_
    · exact (own.other q (away t o ne q reads)).trans ((row_unread reach hfrom.2.1 run hfr hres ne ho).root q reads)
    · rw [stack] at hg
      cases hg
  | cons g rest =>
    obtain ⟨strands, stores⟩ := return_store step short straight
    rw [Machine.afterRow_strands] at strands
    rw [Machine.afterRow_store] at stores
    obtain ⟨u, dropEq⟩ : ∃ u, u = store.dropActivation f.act := ⟨_, rfl⟩
    rw [← dropEq] at stores
    have stores : (commit m1 e).store = u ∨ ∃ d v, d ∈ f.dests ∧ (∀ c, d.root ≠ .constant c) ∧
      u.put d (some (.owned v)) = some (commit m1 e).store := stores
    obtain ⟨X, strands, id, stack⟩ : ∃ X : Strand P,
        (commit m1 e).strands = Strands.setL m.strands X ∧ X.id = s ∧ X.frames = g :: rest :=
      ⟨_, strands, sid, rfl⟩
    have order := StackOrder.activationOrder reach mem
    rw [hfr] at order
    obtain ⟨first, order⟩ := List.pairwise_cons.mp order
    have sub : ∀ h ∈ g :: rest, h ∈ st.frames := fun h hh => by rw [hfr]; exact List.mem_cons_of_mem _ hh
    have other : ∀ q, (∀ x, q ≠ .binding f.act x) → u.root? q = store.root? q := fun q no => by
      rw [dropEq]
      exact dropped_other store no
    have below : ∀ h ∈ g :: rest, ∀ q, ExitFacts.accessible h.act q → ∀ x, q ≠ .binding f.act x := by
      intro h hh q acc x eq
      subst eq
      have le : f.act.2 ≤ h.act.2 := acc.2
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (first h hh).2 le)
    have bindings : ∀ h ∈ g :: rest, ∀ n, u.root? (.binding h.act n) = store.root? (.binding h.act n) :=
      fun h hh n => other _ (below h hh _ ⟨rfl, Nat.le_refl _⟩)
    have typesTop : R.rootTy st.frames store = R.rootTy st.frames m.store :=
      WaitingKept.types_kept reach run hres at'.point at'.body at'.atNode (fun _ h => h) fun _ _ _ => noBegin
    have typesLow : R.rootTy (g :: rest) store = R.rootTy (g :: rest) m.store :=
      WaitingKept.types_kept reach run hres at'.point at'.body at'.atNode sub fun _ _ _ => noBegin
    have typesDrop : R.rootTy (g :: rest) u = R.rootTy (g :: rest) store := rootTy_same bindings
    have wf : rangesWellFormed u = true := by rw [dropEq]; exact dropped_ranges after.ranges
    have keeps : ∀ h ∈ g :: rest, Keeps R (R.val m h) u (g :: rest) h := by
      intro h hh
      have back : ∀ q, Named R store h q → Named R m.store h q := fun _ => named_back live shares hs hfr after hh
      refine Keeps.kept reach after.ranges (.of_same (bindings h hh)) (fun q named => ?_) (fun q named _ => ?_)
        (after.keeps h hh)
      · exact other q (below h hh q (named_at reach live hs (sub h hh) (back q named)).1)
      · rw [typesDrop, typesLow, typesTop]
        exact shorter_types reach run hfr at'.point at'.body hh (back q named)
    have idle : ∀ h ∈ g :: rest, Idle u h.act := fun h hh =>
      ((after.before h hh).kept (after.refs h hh)).kept (.of_same (bindings h hh))
    -- what every caller keeps in the store after the step
    obtain ⟨final, lands⟩ : rangesWellFormed (commit m1 e).store = true ∧
        ∀ h ∈ g :: rest, Keeps R (R.val m h) (commit m1 e).store (g :: rest) h := by
      rcases stores with same | ⟨d, v, saved, fixed, put⟩
      · rw [same]
        exact ⟨wf, keeps⟩
      have agree : R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f (g :: rest) := by
        have ha := hfrom.2.1.2 live s st hs
        rw [hp, hfr] at ha
        rw [hfr]
        exact ha
      have waits := suspendedFramesAgree C P Ty R m s st f (g :: rest) store evs (.ret r) reach run hfr agree.1
        agree.2 hfrom.2.2.2.2.2 hres
      have pending := waits
      simp only [Realized.SuspendedAgree] at pending
      obtain ⟨_, _, ⟨_, ready⟩, _⟩ := pending
      obtain ⟨_, _, _, T, _, _, _, position⟩ := ready d saved
      rw [Machine.afterRow_store] at position
      have far := StackOrder.destsBelow reach mem f top d saved
      have typed : typedAt R.tc u (R.rootTy (g :: rest) u) T d = true := by
        rw [typesDrop, CallFill.typed_root (other d.root far.2)]
        exact (Bool.and_eq_true_iff.mp position).1
      obtain ⟨D, declared⟩ := typed_some fixed typed
      have types : R.rootTy (g :: rest) (commit m1 e).store = R.rootTy (g :: rest) u := by
        refine RowShares.stackRootTy_put put ?_
        intro _ h hh c hc n hn same
        rw [same] at declared
        obtain ⟨⟨i, k⟩, point, body⟩ := Option.bind_eq_some_iff.mp hc
        have body : R.prog[i]? = some c := body
        have own := own_declared order hh declared point body
        obtain ⟨t, ref⟩ := Guards.binder_ref reach.1.2.2.2.1 body hn
        rw [own] at ref
        cases ref
      refine ⟨put_ranges wf put, fun h hh => ?_⟩
      have law : LawfulCells R.tc := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := reach.1
        exact law
      obtain ⟨⟨i, k, c, x, _, point, body, state, _⟩, _⟩ := keeps h hh
      refine (keeps h hh).put reach law wf put (fun y eq => by cases eq; rfl) fixed typed types ?_ ?_ ?_ (idle h hh)
      · intro n held ts root targets eq
        rw [eq] at declared
        have own := own_declared order hh declared point body
        have ready := FrameSteps.ready (ReferenceNames.nameTracking R) reach live mem
        obtain ⟨_, names⟩ := (ready.running hm).mem h (sub h hh)
        have names : ReferenceNames.NamesAt R m.store h := names
        have ne : h.act ≠ f.act := fun same => by
          have lt := (first h hh).2
          rw [same] at lt
          exact Nat.lt_irrefl _ lt
        have now : ReferenceNames.Names u h.act c := by
          rintro y q ⟨held, ts, root, targets, sel⟩
          have root : u.root? (.binding h.act y) = some held := root
          rw [bindings h hh] at root
          exact names i k c point body y q (ExitHistory.other_row reach run hres ne y q ⟨held, ts, root, targets, sel⟩)
        exact own_free reach body own now n held ts root targets rfl
      · intro y held reads root
        obtain ⟨i', k', c', x', point', body', state', reads⟩ := reads
        rcases reads with ⟨z, hz, valid, rfl⟩ | ⟨n, _, _, _, rfl⟩
        · obtain ⟨i2, k2, c2, x2, point2, body2, state2, clear⟩ :=
            pending_clear (d := d) (g :: rest) [] f (by simpa using saved) waits h hh
          have point2 : R.nodeOf h.point = some (i2, k2) := point2
          rw [point'] at point2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point2)
          have body2 : R.prog[i']? = some c2 := body2
          rw [body'] at body2
          obtain rfl := Option.some.inj body2
          have state2 : R.stateAt i' k' = some x2 := state2
          rw [state'] at state2
          obtain rfl := Option.some.inj state2
          refine clear z hz valid held ?_
          rw [Machine.afterRow_store, ← bindings h hh]
          exact root
        · have plain := idle h hh n held root
          cases held with
          | owned _ => rfl
          | ref _ => cases plain
          | range _ _ => cases plain
      · intro y held reads root key hk _
        obtain ⟨i', k', c', x', point', body', state', reads⟩ := reads
        obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector hk
        rcases reads with ⟨z, hz, valid, rfl⟩ | ⟨n, _, _, _, rfl⟩
        · have ne : h.act ≠ f.act := fun same => by
            have lt := (first h hh).2
            rw [same] at lt
            exact Nat.lt_irrefl _ lt
          rw [bindings h hh] at root
          exact SavedKeys.callers_clear reach hfrom.2.2.2.2.2 live hs hfr h hh key
            ⟨i', k', c', x', z, held, point', body', state', hz, valid,
              SavedKeys.RefsFrom.row reach run hres ne _ held ts root targets, hk⟩ d saved
        · rw [idle h hh n held root] at targets
          cases targets
    have own := own_strand hfrom strands id
    refine allShare_step hfrom strands id final (fun t o ne ho _ q reads => ?_) fun h hh => ?_
    · have before := (row_unread reach hfrom.2.1 run hfr hres ne ho).root q reads
      have dropped := other q (away t o ne q reads)
      rcases stores with same | ⟨d, v, saved, fixed, put⟩
      · rw [same]
        exact dropped.trans before
      · obtain ⟨w, set, _⟩ := put_shape put
        have clear : q ≠ d.root := by
          intro eq
          have acc := (StackOrder.destsBelow reach mem f top d saved).1
          have held := (stateRootsHeld C P Ty R m s st reach live hs f top).1 d saved
          rw [← eq] at acc held
          cases q with
          | binding a x =>
            have mine : a.1 = t := reads
            exact ne (mine.symm.trans (acc.1.trans fid))
          | state i =>
            obtain ⟨_, _, apart⟩ := atomicStackHolds C P Ty R m s st reach live hs
            exact apart t o ne ho i held reads
          | constant c => exact fixed c eq.symm
          | frozen _ => exact acc
          | word _ => exact acc
        rw [set, Store.root?_setRoot_other _ _ clear]
        exact dropped.trans before
    · rw [stack] at hh ⊢
      have keep := lands h hh
      rcases List.mem_cons.mp hh with eq | hr
      · rw [eq] at keep ⊢
        have carry := (capturesKept_of_realizes reach.1 m (commit m1 e) s s s st X g g reach.2.2.1 hfrom.2.2.2.1 hs
          (sub g List.mem_cons_self) own rfl).1 rest stack
        rw [stack] at carry
        exact keep.land reach final (.inl carry)
      · have waiting := waiting_lands hfrom hfr own stack hh hr final (by rw [stack]; exact keep)
        rw [stack] at waiting
        exact waiting

end StepShares
end Kernel
