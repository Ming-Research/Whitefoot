import Whitefoot.OwnProofs.SavedKeys
import Whitefoot.OwnProofs.StepSharesBinds
import Whitefoot.OwnProofs.Suspended
import Whitefoot.OwnProofs.OpenBelow

/-!
# The shared targets across a return

A return drops the running activation and writes its results, if places
receive them, where the caller's call saved them. No reference of a frame that
waits names a root of the dropped activation (`ended_low`), and none selects
something strictly inside a place a result goes to: the frames that wait keep the
places saved for results ready (`SeqRun.PendingHeld`), and
`suspendedFramesAgree` carries that over the callee's last row. The stack is
one frame shorter, and a root the frames below name has the same type without
that frame: a binding of it is no root they name, and where it holds the state
of a statement it opened they name no state at all (`callers_stateless`). Such
a place covers no key set their references depend on
(`SavedKeys.callers_clear`). The places have distinct roots, so each result is
written where the ones before it changed nothing (`low_puts`).

The last return of a strand leaves it no frame. It drops the activation or
writes the discarded result in it, which no other strand reads.
-/

namespace Kernel
namespace StepShares

open RowShares SharesKept

/-! ## The stores a return leaves -/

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
    exact ⟨fun _ away => RootKept.dropActivation_same _ _ away, RootKept.dropActivation_ranges _⟩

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

/-- The values of `ps` put one after the other in the places they come with,
none of them a constant, take store `s` to `t`. -/
def Puts : Store → List (Place × Held) → Store → Prop
  | s, [], t => t = s
  | s, (d, x) :: ps, t => ∃ u, (∀ c, d.root ≠ .constant c) ∧ s.put d (some x) = some u ∧ Puts u ps t

theorem writePairs_puts {s : StrandId} {holding : List ObjId} : ∀ (ps : List (Place × Held)) {m1 m2 : Machine P},
    writePairs m1 s holding ps = .ok m2 → Puts m1.store ps m2.store
  | [], _, _, wrote => by
    simp only [writePairs, Except.ok.injEq] at wrote
    rw [← wrote]
    exact rfl
  | (d, x) :: ps, m1, m2, wrote => by
    simp only [writePairs] at wrote
    split at wrote
    · rename_i one
      show ∃ u, (∀ c, d.root ≠ .constant c) ∧ m1.store.put d (some x) = some u ∧ Puts u ps m2.store
      exact ⟨_, written_fixed one, StoreSame.lifecycleWrite_put one, writePairs_puts ps wrote⟩
    · cases wrote

theorem puts_fixed : ∀ (ps : List (Place × Held)) {s t : Store}, Puts s ps t → ∀ p ∈ ps, ∀ c, p.1.root ≠ .constant c
  | [], _, _, _ => fun _ hp => by cases hp
  | _ :: ps, _, _, all => fun p hp => by
    obtain ⟨_, fixed, _, puts⟩ := all
    rcases List.mem_cons.mp hp with rfl | hp
    · exact fixed
    · exact puts_fixed ps puts p hp

/-- The writes a return makes for a strand whose reads are not redirected. -/
theorem return_pairs {st : Strand P} (straight : st.redirect = []) (ds : List Place) (r : List Owned) :
    (if !ds.isEmpty then (ds.map st.reached).zip (r.map Held.owned) else []) = ds.zip (r.map Held.owned) := by
  have same : ds.map st.reached = ds :=
    (List.map_congr_left fun q _ => Strand.reached_nil (st := st) straight q).trans (List.map_id _)
  rw [same]
  cases ds <;> simp

/-- A return to a caller drops the activation, writes the results where the
frame saved places for them, and leaves the callers. -/
theorem return_store {env : Env} {m1 m2 : Machine P} {st : Strand P} {f g : Frame P} {rest : List (Frame P)}
    {r : List Owned} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m1 st f (g :: rest) (.ret r) accs eff = .next m2 e) (straight : st.redirect = []) :
    m2.strands = Strands.setL m1.strands { st with frames := g :: rest } ∧
      Puts (m1.store.dropActivation f.act) (f.dests.zip (r.map Held.owned)) m2.store := by
  obtain ⟨y, wrote, rfl, _, _⟩ := applyControl_ret_cons h
  have strands := writePairs_strands wrote
  rw [Machine.dropActivation_strands, Machine.emit_strands] at strands
  refine ⟨(Strands.setStrand_strands _ _).trans (congrArg (fun xs => Strands.setL xs _) strands), ?_⟩
  rw [return_pairs straight] at wrote
  have puts := writePairs_puts _ wrote
  rw [Machine.dropActivation_store, Machine.emit_store] at puts
  exact puts

/-! ## What the callers of a returning frame name -/

variable {C Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
  {ctl : Control P}

/-- A return's node ends with its return. -/
theorem ret_last {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Valuation} {a : AState Ty} {node : Node Ty} {act : ActId} {r : List Owned}
    (control : controlMatches c fn prog nodeOf val a node.evs store act (.ret r) = true) :
    ∃ z q, node.evs.getLast? = some (.ret z q) := by
  unfold controlMatches at control
  generalize nodeReleases c a node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  replace control := (Bool.and_eq_true_iff.mp control).2
  split at control
  · rename_i z q last
    exact ⟨z, q, last⟩
  · cases control

/-- Each frame of a stack that keeps a tracked fact keeps it over frames of
the stack. -/
theorem stack_at {K : Machine P → Prop} {T : FrameSteps.Tracking R K} {u : Store} {t : History} {h : List ObjId} {i : StrandId} :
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
theorem callers_stateless (reach : R.Reached m) (run : R.Running m s st f)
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
theorem shorter_types (reach : R.Reached m) (run : R.Running m s st f)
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
      have le : R.order.rank a ≤ R.order.rank g.act := ExitFacts.accessible.le acc
      rw [← eq] at le
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lower le)
    simp only [SeqRun.rootTy, stackRootTy, List.find?_cons, ne]
  | state o =>
    have no : (b.atomicBinders.find? fun x => m.store.root? (.binding f.act x) == some (.ref ⟨.state o, []⟩)) =
        none := by
      refine List.find?_eq_none.mpr fun y hy is => ?_
      exact callers_stateless reach run stack point body hy
        ⟨_, _, beq_iff_eq.mp is, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ hg named
    simp only [SeqRun.rootTy, stackRootTy, List.findSome?_cons, point, Option.bind_some, body, no,
      Option.bind_none]
  | _ => rfl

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

/-! ## The writes -/

/-- What the frames `gs` below a returning one keep in store `w`, between the
writes of its results, from the store `u` the end of its activation left. -/
structure Low (R : SeqRun C P Ty) (m : Machine P) (gs : List (Frame P)) (u w : Store) : Prop where
  ranges : rangesWellFormed w = true
  types : R.rootTy gs w = R.rootTy gs u
  refs : ∀ h ∈ gs, ∀ y held ts, w.root? (.binding h.act y) = some held → held.targets = some ts →
    u.root? (.binding h.act y) = some held
  keeps : ∀ h ∈ gs, Keeps R (R.val m h) w gs h

/-- The place `d` may take a result in store `u`: it has a type, no reference a
frame of `gs` reads selects something strictly inside it, and it covers no key
set such a reference depends on. -/
structure Takes (R : SeqRun C P Ty) (gs : List (Frame P)) (u : Store) (d : Place) : Prop where
  typed : ∃ T, typedAt R.tc u (R.rootTy gs u) T d = true
  clear : ∀ h ∈ gs, ∀ y held, Reads R h y → u.root? (.binding h.act y) = some held → held.selectsInside d = false
  missed : ∀ h ∈ gs, ∀ y held, Reads R h y → u.root? (.binding h.act y) = some held →
    ∀ key ∈ held.selectors, d.covers key = false

section Writes
variable {gs : List (Frame P)} {u w w' : Store} (reach : R.Reached m)
  (order : gs.Pairwise fun f g => R.order.rank g.act < R.order.rank f.act) (idle : ∀ h ∈ gs, Idle u h.act)
  (names : ∀ h ∈ gs, ∀ i k c, R.nodeOf h.point = some (i, k) → R.prog[i]? = some c →
    ReferenceNames.Names u h.act c)
include reach order idle names

theorem low_put {d : Place} {v : Owned} (old : Low R m gs u w) (put : w.put d (some (.owned v)) = some w')
    (fixed : ∀ c, d.root ≠ .constant c) (takes : Takes R gs u d) (same : w.root? d.root = u.root? d.root) :
    Low R m gs u w' := by
  obtain ⟨T, typed⟩ := takes.typed
  have typed : typedAt R.tc w (R.rootTy gs w) T d = true := by
    rw [old.types, CallFill.typed_root same]
    exact typed
  obtain ⟨D, declared⟩ := typed_some fixed typed
  have types : R.rootTy gs w' = R.rootTy gs w := by
    refine RowShares.stackRootTy_put put ?_
    intro _ h hh c hc n hn same
    rw [same] at declared
    obtain ⟨⟨i, k⟩, point, body⟩ := Option.bind_eq_some_iff.mp hc
    have body : R.prog[i]? = some c := body
    have own := StackOrder.own_declared order hh declared point body
    obtain ⟨t, ref⟩ := Guards.binder_ref reach.1.2.2.2.1 body hn
    rw [own] at ref
    cases ref
  have law : LawfulCells R.tc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := reach.1
    exact law
  refine ⟨put_ranges old.ranges put, types.trans old.types, fun h hh y held ts root targets => ?_, fun h hh => ?_⟩
  · by_cases there : d.root = .binding h.act y
    · obtain ⟨z, eq⟩ := resultRoot put
      rw [eq, there, Store.root?_setRoot_self] at root
      obtain rfl := Option.some.inj root
      cases targets
    · obtain ⟨z, set, _⟩ := put_shape put
      rw [set, Store.root?_setRoot_other _ _ (Ne.symm there)] at root
      exact old.refs h hh y held ts root targets
  obtain ⟨⟨i, k, c, x, _, point, body, state, _⟩, _⟩ := old.keeps h hh
  refine (old.keeps h hh).put reach law old.ranges put (fun y eq => by cases eq; rfl) fixed typed types ?_ ?_ ?_ ?_
  · intro n held ts root targets eq
    rw [eq] at declared
    have own := StackOrder.own_declared order hh declared point body
    have now : ReferenceNames.Names w h.act c := by
      rintro y q ⟨held, ts, root, targets, sel⟩
      exact names h hh i k c point body y q ⟨held, ts, old.refs h hh y held ts root targets, targets, sel⟩
    exact own_free reach body own now n held ts root targets rfl
  · intro y held reads root
    cases targets : held.targets with
    | none =>
      cases held with
      | owned _ => rfl
      | ref _ => cases targets
      | range _ _ => cases targets
    | some ts => exact takes.clear h hh y held reads (old.refs h hh y held ts root targets)
  · intro y held reads root key hk _
    obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector hk
    exact takes.missed h hh y held reads (old.refs h hh y held ts root targets) key hk
  · intro n held root
    cases targets : held.targets with
    | none => rfl
    | some ts =>
      have plain := idle h hh n held (old.refs h hh _ held ts root targets)
      rw [targets] at plain
      cases plain

/-- The results are written one after the other, each at a root of its own. -/
theorem low_puts : ∀ (ps : List (Place × Held)) {w w' : Store}, Low R m gs u w → Puts w ps w' →
    ps.Pairwise (fun p q => p.1.root ≠ q.1.root) → (∀ p ∈ ps, ∃ v, p.2 = .owned v) →
    (∀ p ∈ ps, Takes R gs u p.1) → (∀ p ∈ ps, w.root? p.1.root = u.root? p.1.root) →
    Low R m gs u w' ∧ ∀ r, (∀ p ∈ ps, r ≠ p.1.root) → w'.root? r = w.root? r
  | [], _, _, old, puts, _, _, _, _ => by
    obtain rfl := puts
    exact ⟨old, fun _ _ => rfl⟩
  | (d, x) :: ps, _, _, old, all, distinct, owned, takes, same => by
    obtain ⟨w₁, fixed, put, puts⟩ := all
    obtain ⟨first, later⟩ := List.pairwise_cons.mp distinct
    obtain ⟨v, eq⟩ := owned _ List.mem_cons_self
    have eq : x = .owned v := eq
    rw [eq] at put
    obtain ⟨z, set, _⟩ := put_shape put
    have one := low_put reach order idle names old put fixed (takes _ List.mem_cons_self) (same _ List.mem_cons_self)
    obtain ⟨all, other⟩ := low_puts ps one puts later (fun p hp => owned p (List.mem_cons_of_mem _ hp))
      (fun p hp => takes p (List.mem_cons_of_mem _ hp)) fun p hp => by
        rw [set, Store.root?_setRoot_other _ _ (Ne.symm (first p hp))]
        exact same p (List.mem_cons_of_mem _ hp)
    refine ⟨all, fun r away => (other r fun p hp => away p (List.mem_cons_of_mem _ hp)).trans ?_⟩
    rw [set]
    exact Store.root?_setRoot_other _ _ (away _ List.mem_cons_self)

end Writes

/-! ## The end of the activation -/

/-- A row that returns leaves the frames below it, once its activation has
ended, all they keep. -/
theorem ended_low (reach : R.Reached m) (history : R.AgreedRun m) (shares : R.AllShare m)
    (run : R.Running m s st f) (hfr : st.frames = f :: callers) {r : List Owned}
    (hres : R.result m st f = .ok store evs (.ret r)) :
    Low R m callers (store.dropActivation f.act) (store.dropActivation f.act) ∧
      (∀ h ∈ callers, Idle (store.dropActivation f.act) h.act) ∧
      ∀ h ∈ callers, ∀ i k c, R.nodeOf h.point = some (i, k) → R.prog[i]? = some c →
        ReferenceNames.Names (store.dropActivation f.act) h.act c := by
  have live := run.2.1
  have hs := run.2.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of reach run hres
  obtain ⟨z0, q0, last⟩ := ret_last (c := ctxAt R.tc (R.pr fn) b j) at'.control
  have ordinary := ordinary_of reach at' fun callee i eq => by rw [last] at eq; cases eq
  have after := after_row reach history run hfr hres at' ordinary (at'.unbegun fun _ _ _ eq => by cases eq)
  have noBegin : ∀ y p q, Ev.atomicBegin y p q ∉ node.evs := by
    intro y p q begins
    have only : node.evs = [Ev.atomicBegin y p q] :=
      (contextOf reach history run hfr hres at' ordinary).toRowRun.atomic_only begins
    rw [only] at last
    cases last
  obtain ⟨u, dropEq⟩ : ∃ u, u = store.dropActivation f.act := ⟨_, rfl⟩
  rw [← dropEq]
  have order := StackOrder.activationOrder reach mem
  rw [hfr] at order
  obtain ⟨first, _⟩ := List.pairwise_cons.mp order
  have sub : ∀ h ∈ callers, h ∈ st.frames := fun h hh => by rw [hfr]; exact List.mem_cons_of_mem _ hh
  have other : ∀ q, (∀ x, q ≠ .binding f.act x) → u.root? q = store.root? q := fun q no => by
    rw [dropEq]
    exact RootKept.dropActivation_same store f.act no
  have below : ∀ h ∈ callers, ∀ q, ExitFacts.accessible R.order h.act q → ∀ x, q ≠ .binding f.act x := by
    intro h hh q acc x eq
    subst eq
    have le : R.order.rank f.act ≤ R.order.rank h.act := ExitFacts.accessible.le acc
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (first h hh).2 le)
  have bindings : ∀ h ∈ callers, ∀ n, u.root? (.binding h.act n) = store.root? (.binding h.act n) :=
    fun h hh n => other _ (below h hh _ ExitFacts.accessible.self)
  have typesTop : R.rootTy st.frames store = R.rootTy st.frames m.store :=
    WaitingKept.types_kept reach run hres at'.point at'.body at'.atNode (fun _ h => h) fun _ _ _ => noBegin
  have typesLow : R.rootTy callers store = R.rootTy callers m.store :=
    WaitingKept.types_kept reach run hres at'.point at'.body at'.atNode sub fun _ _ _ => noBegin
  have typesDrop : R.rootTy callers u = R.rootTy callers store := rootTy_same bindings
  have wf : rangesWellFormed u = true := by rw [dropEq]; exact RootKept.dropActivation_ranges f.act after.ranges
  refine ⟨⟨wf, rfl, fun _ _ _ _ _ root _ => root, fun h hh => ?_⟩, fun h hh => ?_, fun h hh i k c point body => ?_⟩
  · have back : ∀ q, Named R store h q → Named R m.store h q := fun _ => named_back live shares hs hfr after hh
    refine Keeps.kept reach after.ranges (.of_same (bindings h hh)) (fun q named => ?_) (fun q named _ => ?_)
      (after.keeps h hh)
    · exact other q (below h hh q (named_at reach live hs (sub h hh) (back q named)).1)
    · rw [typesDrop, typesLow, typesTop]
      exact shorter_types reach run hfr at'.point at'.body hh (back q named)
  · exact ((after.before h hh).kept (after.refs h hh)).kept (.of_same (bindings h hh))
  · have ready := FrameSteps.ready (ReferenceNames.nameTracking R) reach live mem
    obtain ⟨_, names⟩ := (ready.running run.2.2.2.2.1).mem h (sub h hh)
    have names : ReferenceNames.NamesAt R m.store h := names
    have ne : h.act ≠ f.act := fun same => by
      have lt := (first h hh).2
      rw [same] at lt
      exact Nat.lt_irrefl _ lt
    rintro y q ⟨held, ts, root, targets, sel⟩
    have root : u.root? (.binding h.act y) = some held := root
    rw [bindings h hh] at root
    exact names i k c point body y q (ExitHistory.other_row reach run hres ne y q ⟨held, ts, root, targets, sel⟩)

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
  have fid : R.order.home f.act.1 = s := (ExitHistory.frame_ids reach live mem f top).trans sid
  obtain ⟨low, idle, names⟩ := ended_low reach hfrom.2.2.2.2.2.1 shares run hfr hres
  obtain ⟨m1, e, step, rfl⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  have away : ∀ t (o : Strand P), t ≠ s → ∀ q, StrandLocal.Readable R.order.home t o.holding q → ∀ x, q ≠
    .binding f.act x := by
    intro t o ne q reads x eq
    subst eq
    have mine : R.order.home f.act.1 = t := reads
    exact ne (mine.symm.trans fid)
  cases callers with
  | nil =>
    obtain ⟨X, strands, id, stack, own⟩ := last_return step ended
    rw [Machine.afterRow_strands] at strands
    rw [Machine.afterRow_store] at own
    have strands : (commit m1 e).strands = Strands.setL m.strands X := strands
    have own : Local f.act store (commit m1 e).store := own
    obtain ⟨_, _, _, _, _, _, at'⟩ := at_of reach run hres
    obtain ⟨_, _, last⟩ := ret_last at'.control
    have ordinary := ordinary_of reach at' fun callee i eq => by rw [last] at eq; cases eq
    have after := after_row reach hfrom.2.2.2.2.2.1 run hfr hres at' ordinary
      (at'.unbegun fun _ _ _ eq => by cases eq)
    refine allShare_step hfrom strands (id.trans sid) (own.ranges after.ranges) (fun t o ne ho _ q reads => ?_)
      fun g hg => ?_
    · exact (own.other q (away t o ne q reads)).trans ((row_unread reach hfrom.2.1 run hfr hres ne ho).root q reads)
    · rw [stack] at hg
      cases hg
  | cons g rest =>
    obtain ⟨strands, puts⟩ := return_store step straight
    rw [Machine.afterRow_strands] at strands
    rw [Machine.afterRow_store] at puts
    obtain ⟨u, dropEq⟩ : ∃ u, u = store.dropActivation f.act := ⟨_, rfl⟩
    rw [← dropEq] at puts low idle names
    have puts : Puts u (f.dests.zip (r.map Held.owned)) (commit m1 e).store := puts
    obtain ⟨X, strands, id, stack⟩ : ∃ X : Strand P,
        (commit m1 e).strands = Strands.setL m.strands X ∧ X.id = s ∧ X.frames = g :: rest :=
      ⟨_, strands, sid, rfl⟩
    have order := StackOrder.activationOrder reach mem
    rw [hfr] at order
    obtain ⟨first, order⟩ := List.pairwise_cons.mp order
    have sub : ∀ h ∈ g :: rest, h ∈ st.frames := fun h hh => by rw [hfr]; exact List.mem_cons_of_mem _ hh
    have other : ∀ q, (∀ x, q ≠ .binding f.act x) → u.root? q = store.root? q := fun q no => by
      rw [dropEq]
      exact RootKept.dropActivation_same store f.act no
    have bindings : ∀ h ∈ g :: rest, ∀ n, u.root? (.binding h.act n) = store.root? (.binding h.act n) :=
      fun h hh n => other _ fun x eq => by
        have lt := (first h hh).2
        rw [(Root.binding.inj eq).1] at lt
        exact Nat.lt_irrefl _ lt
    have agree : R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f (g :: rest) := by
      have ha := hfrom.2.1.2 live s st hs
      rw [Strand.awaited_run hm, hp, hfr] at ha
      rw [hfr]
      exact ha
    have waits := suspendedFramesAgree C P Ty R m s st f (g :: rest) store evs (.ret r) reach run hfr agree.1
      agree.2 hfrom.2.2.2.2.2.1 hres
    have pending := waits
    simp only [SeqRun.SuspendedAgree] at pending
    obtain ⟨_, _, pending, _⟩ := pending
    have rowTypes : R.rootTy (g :: rest) u = R.rootTy (g :: rest) store := rootTy_same bindings
    have takes : ∀ d ∈ f.dests, Takes R (g :: rest) u d := by
      intro d saved
      obtain ⟨_, _, _, T, _, _, _, position⟩ := pending.ready d saved
      rw [Machine.afterRow_store] at position
      have far := StackOrder.destsBelow reach mem f top d saved
      refine ⟨⟨T, ?_⟩, ?_, ?_⟩
      · rw [rowTypes, CallFill.typed_root (other d.root fun x eq => Nat.lt_irrefl _ (far.2 _ x eq))]
        exact (Bool.and_eq_true_iff.mp position).1
      · intro h hh y held reads root
        obtain ⟨i', k', c', x', point', body', state', reads⟩ := reads
        rcases reads with ⟨z, hz, valid, rfl⟩ | ⟨n, _, _, _, rfl⟩
        · obtain ⟨i2, k2, c2, x2, point2, body2, state2, clear⟩ :=
            UpdateReturn.pending_clear (d := d) (g :: rest) [] f (by simpa using saved) waits h hh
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
      · intro h hh y held reads root key hk
        obtain ⟨i', k', c', x', point', body', state', reads⟩ := reads
        obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector hk
        rcases reads with ⟨z, hz, valid, rfl⟩ | ⟨n, _, _, _, rfl⟩
        · have ne : h.act ≠ f.act := fun same => by
            have lt := (first h hh).2
            rw [same] at lt
            exact Nat.lt_irrefl _ lt
          rw [bindings h hh] at root
          exact SavedKeys.callers_clear reach hfrom.2.2.2.2.2.1 live hs hfr h hh key
            ⟨i', k', c', x', z, held, point', body', state', hz, valid,
              SavedKeys.RefsFrom.row reach run hres ne _ held ts root targets, hk⟩ d saved
        · rw [idle h hh n held root] at targets
          cases targets
    have at' : ∀ p ∈ f.dests.zip (r.map Held.owned), p.1 ∈ f.dests := fun _ hp => (List.of_mem_zip hp).1
    -- what every caller keeps in the store after the step
    obtain ⟨final, rest_⟩ := low_puts reach (order.imp fun h => h.2) idle names _ low puts
      (pairwise_zip _ _ pending.2.2) (fun p hp => by
        obtain ⟨v, _, eq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
        exact ⟨v, eq.symm⟩) (fun p hp => takes p.1 (at' p hp)) fun _ _ => rfl
    have own := own_strand hfrom strands id
    refine allShare_step hfrom strands id final.ranges (fun t o ne ho _ q reads => ?_) fun h hh => ?_
    · have before := (row_unread reach hfrom.2.1 run hfr hres ne ho).root q reads
      refine (rest_ q fun p hp eq => ?_).trans ((other q (away t o ne q reads)).trans before)
      have saved := at' p hp
      have acc := (StackOrder.destsBelow reach mem f top p.1 saved).1
      have held := (stateRootsHeld C P Ty R m s st reach live hs f top).1 p.1 saved
      rw [← eq] at acc held
      cases q with
      | binding a x =>
        have mine : R.order.home a.1 = t := reads
        exact ne (mine.symm.trans (acc.1.trans fid))
      | state i =>
        obtain ⟨_, _, apart⟩ := atomicStackHolds C P Ty R m s st reach live hs
        exact apart t o ne ho i held reads
      | constant c =>
        exact puts_fixed _ puts p hp c eq.symm
      | frozen _ => exact acc
      | word _ => exact acc
    · rw [stack] at hh ⊢
      have keep := final.keeps h hh
      rcases List.mem_cons.mp hh with eq | hr
      · rw [eq] at keep ⊢
        have carry := ((capturesKept_step reach.1 m (commit m1 e) s s s st X g g reach.2.2.1 hfrom.2.2.2.2.2.2.2 hs
          (sub g List.mem_cons_self) own rfl).1 rest stack).resolve_left fun stays => hfrom.goes_on stays.1
        rw [stack] at carry
        exact keep.land reach final.ranges (.inl carry)
      · have waiting := waiting_lands hfrom hfr own stack hh hr final.ranges (by rw [stack]; exact keep)
        rw [stack] at waiting
        exact waiting

end StepShares
end Kernel
