module

public import Whitefoot.OwnProofs.BegunFrames
public import Whitefoot.OwnProofs.BoundRecords
public import Whitefoot.OwnProofs.ExitHolding
public import Whitefoot.OwnProofs.OwnedMoves

/-!
# A bound reference variable has a value [REF-1, PAR-1]

A reference variable the trace records keeps a value in the store for as long as
its activation has a frame (`values`). A step empties the place of a release, of a
close or of a move: each is of a binding that owns its value, of an object, or of
an activation that has no frame. It ends an activation only after its last frame.

So where every way to the point of a running frame has bound a reference
variable, that variable has a value (`bound_value`), whatever ended the reference
since.
-/

@[expose] public section


namespace Kernel
namespace BoundValues

open BoundHolders BoundRecords ControlSame ReferenceNames Strands
open FrameSteps (bound_or_old)

/-- The store has a value at a root. -/
def Has (r : Root) (s : Store) : Prop := (s.root? r).isSome = true

/-! ## The changes of a store -/

section Stores
variable {r : Root} {s t : Store} {a : ActId} {y : String}

theorem Has.same (had : Has r s) (same : t.root? r = s.root? r) : Has r t := by
  unfold Has
  rw [same]
  exact had

theorem Has.of_eq (had : Has r s) (eq : t = s) : Has r t := by
  rw [eq]
  exact had

theorem has_self (s : Store) (r : Root) (v : Held) : Has r (s.setRoot r (some v)) := by
  unfold Has
  rw [Store.root?_setRoot_self]
  rfl

theorem Has.set (had : Has r s) (q : Root) (v : Held) : Has r (s.setRoot q (some v)) := by
  by_cases eq : r = q
  · rw [eq]
    exact has_self s q v
  · exact had.same (Store.root?_setRoot_other s _ eq)

theorem Has.put (had : Has r s) {p : Place} {v : Held} (put : s.put p (some v) = some t) : Has r t := by
  cases path : p.path with
  | nil =>
    simp only [Store.put, path] at put
    cases put
    exact had.set _ _
  | cons i rest =>
    obtain ⟨_, _, _, _, _, rfl⟩ := FrameStep.put_cons path put
    exact had.set _ _

theorem Has.take (had : Has r s) {p : Place} (put : s.put p none = some t) (ne : r ≠ p.root) : Has r t :=
  had.same ((ConsumeKeeps.Released.of_put put).root r ne)

theorem Has.drop (had : Has (.binding a y) s) {b : ActId} (ne : a ≠ b) : Has (.binding a y) (s.dropActivation b) :=
  had.same (RootKept.dropActivation_same s b fun _ eq => ne (Root.binding.inj eq).1)

/-- An activation that is there after the end of another is neither. -/
theorem dropped_ne {b : ActId} (there : a ∈ (s.dropActivation b).acts) : a ≠ b := by
  have mem : a ∈ s.acts.filter (· != b) := there
  simpa using (List.mem_filter.mp mem).2

theorem Has.begin_ (had : Has r s) (b : ActId) (args : List (String × Held)) : Has r (bindArgs s b args) := by
  unfold bindArgs
  refine Joins.fold_inv (Has r) (show Has r (s.beginActivation b) from had) ?_
  rintro u here ⟨x, v⟩ _
  exact here.set _ _

private theorem fold_given {v : Held} (b : ActId) : ∀ (args : List (String × Held)) (s : Store), (y, v) ∈ args →
    Has (.binding b y) (args.foldl (fun s nv => s.setRoot (.binding b nv.1) (some nv.2)) s)
  | [], _, mem => by cases mem
  | z :: zs, s, mem => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with eq | later
    · subst eq
      exact Joins.fold_inv (Has _) (has_self s _ v) fun _ here _ _ => here.set _ _
    · exact fold_given b zs _ later

/-- Each argument an activation begins with is there. -/
theorem has_given {v : Held} {args : List (String × Held)} (mem : (y, v) ∈ args) (s : Store) (b : ActId) :
    Has (.binding b y) (bindArgs s b args) := by
  unfold bindArgs
  exact fold_given b args _ mem

/-- What writes only values and ends only activations that have no frame keeps a
binding of one that has. -/
theorem Has.filled {over : List ActId} (had : Has (.binding a y) s) (h : StackOrder.Filled over s t)
    (there : a ∈ t.acts) : Has (.binding a y) t := by
  induction h with
  | refl => exact had
  | put _ put _ ih =>
    rw [FrameStep.put_acts put] at there
    exact (ih there).put put
  | drop _ _ ih => exact (ih (List.mem_filter.mp there).1).drop (dropped_ne there)

end Stores

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m n : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent} {ctl : Control P} {K : Machine P → Prop}

/-! ## The names of a frame's records -/

/-- At the frame's point, `y` is a name that may hold a reference. -/
def NamedAt (R : SeqRun C P Ty) (g : Frame P) (y : String) : Prop :=
  ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → MayHoldRef b y

private theorem stack_records {t : History} {h : List ObjId} {id : StrandId} : ∀ {fs : List (Frame P)},
    FrameSteps.Stack (tracking (K := K) R) u t h id fs → ∀ g ∈ fs, RecordsAt R t g
  | [], _, _, mem => by cases mem
  | g :: rest, k, x, mem => by
    simp only [FrameSteps.Stack] at k
    rcases List.mem_cons.mp mem with rfl | later
    · exact k.1.2.2
    · exact stack_records k.2 x later

/-- A frame of a strand that runs records only names that may hold a reference. -/
theorem named {now : Prop} (reach : R.ReachedOver now K m) (live : m.ended = none) (mem : st ∈ m.strands)
    (mode : st.mode = .run) {g : Frame P} (hg : g ∈ st.frames) {y : String} (noted : Recorded m.trace g.act y) :
    NamedAt R g y := by
  have ready := (FrameSteps.ready (tracking R) reach live mem).running mode
  intro fn j b pt hb
  exact (stack_records ready g hg fn j b pt hb).1 y noted

/-- The frames of a strand give such a name of any frame no type. -/
theorem untyped {now : Prop} (reach : R.ReachedOver now K m) (hst : st ∈ m.strands) {x : Strand P} (hx : x ∈ m.strands)
    {g : Frame P} (hg : g ∈ x.frames) {y : String} (names : g ∈ st.frames → NamedAt R g y) (v : Store) :
    R.rootTy st.frames v (.binding g.act y) = none := by
  cases found : st.frames.find? (·.act == g.act) with
  | none =>
    simp only [SeqRun.rootTy, stackRootTy, found]
    exact StackOrder.callerTy_none reach hx hg y
  | some h =>
    have mem := List.mem_of_find?_eq_some found
    have same : h.act = g.act := by simpa using List.find?_some found
    obtain ⟨_, eq⟩ := ExitActs.frames_unique reach hx hst hg mem same.symm
    subst eq
    cases pt : R.nodeOf g.point with
    | none => simp [SeqRun.rootTy, stackRootTy, found, pt]
    | some at_ =>
      obtain ⟨fn, j⟩ := at_
      cases hb : R.prog[fn]? with
      | none => simp [SeqRun.rootTy, stackRootTy, found, pt, hb]
      | some b =>
        rcases names mem fn j b pt hb with ⟨t, decl⟩ | ⟨z, _, eq⟩
        · simp [SeqRun.rootTy, stackRootTy, found, pt, hb, decl]
        · have none_ : b.decl? y = none := by
            cases look : b.decl? y with
            | none => rfl
            | some _ =>
              obtain ⟨_, _, _, _, _, _, _, _, formed, _⟩ := reach.1
              have source := ExitPlaces.sourceNames formed (List.mem_of_getElem? hb) y (by rw [look]; rfl)
              exact (ReleaseOwners.apart_from_parameters (.inl source) z.1 eq).elim
          simp [SeqRun.rootTy, stackRootTy, found, pt, hb, none_]

/-! ## One row -/

/-- A row keeps a value at a root the stack gives no type, and leaves one at each
root it records a reference of. -/
theorem row_has (d : RowWhole C P Ty) {r : Root} (none_ : ∀ v, d.R.rootTy d.st.frames v r = none)
    (had : Has r d.m.store ∨ ∃ ts base, RowEvent.refBind r ts base ∈ d.events) : Has r d.store := by
  refine execRow_induction d.st.reach d.start d.m.store d.store d.events d.ctl d.result
    (fun v acc => (Has r d.m.store ∨ ∃ ts base, RowEvent.refBind r ts base ∈ acc) → Has r v) ?_ ?_ had
  · rintro (old | ⟨_, _, mem⟩)
    · exact old
    · cases mem
  intro row v acc a added next t path move run ih had
  let x : RowAccess d.toRowRun :=
    { row, before := v, prior := acc, access := a, added, next, after := t, path, advance := move, rest := run }
  have new : ∀ ts base, RowEvent.refBind r ts base ∈ added → Has r t := by
    intro ts base mem
    cases move with
    | read => simp at mem
    | consume => simp at mem
    | claim => simp at mem
    | write _ _ put =>
      unfold RowEvent.ofWrite at mem
      split at mem
      · rename_i path _
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, RowEvent.refBind.injEq] at mem
        rw [mem.1]
        simp only [Store.put, path] at put
        cases put
        exact has_self _ _ _
      · simp at mem
  have kept : Has r v → Has r t := by
    intro here
    rcases move.storeEffect with ⟨same, _⟩ | ⟨w, put, _, take⟩
    · rw [same]
      exact here
    · cases w with
      | some w => exact here.put put
      | none =>
        refine here.take put fun eq => ?_
        have typed := OwnedMoves.consumed_typed (d := d) x (take rfl)
        rw [show x.access.place.root = r from eq.symm] at typed
        exact typed (none_ _)
  rcases had with old | ⟨ts, base, mem⟩
  · exact kept (ih (.inl old))
  · rcases List.mem_append.mp mem with old | here
    · exact kept (ih (.inr ⟨ts, base, old⟩))
    · exact new ts base here

/-- The row a running frame executes, with its node. -/
theorem whole_row {Q : Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl)
    (use : ∀ d : RowWhole C P Ty, d.R = R → d.m = m → d.st = st → d.f = f → d.store = u → d.events = es → Q) : Q := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  obtain ⟨b, body, hi, hn, rfl⟩ := nodeAt?_some hat
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  exact use (StepRow.whole
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store := u, events := es, ctl, runs := reach.bare, running := run, point, body
      atNode := hn, state := Realized.stateAt_of body hi
      out := SeqRun.outAt_of (R := R) body (pass.atNode lt).after, result := res }) rfl rfl rfl rfl rfl rfl

theorem row_values (reach : R.ReachedWith K m) (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl)
    {x : Strand P} (hx : x ∈ m.strands) {g : Frame P} (hg : g ∈ x.frames) {y : String}
    (names : g ∈ st.frames → NamedAt R g y)
    (had : Has (.binding g.act y) m.store ∨ ∃ ts base, RowEvent.refBind (.binding g.act y) ts base ∈ es) :
    Has (.binding g.act y) u := by
  obtain ⟨_, _, found, _⟩ := id run
  have none_ := untyped reach (List.mem_of_find?_eq_some found) hx hg names
  refine whole_row reach run res fun d hR hm hst _ hu he => ?_
  subst hR hm hst hu he
  exact row_has d none_ had

/-- What the trace records of the running frame after its row is of a name that
may hold a reference, and was there or is the row's. -/
theorem row_recorded (reach : R.ReachedWith K m) (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl)
    (input : RecordsAt R m.trace f) (id : StrandId) {y : String}
    (noted : Recorded (m.afterRow id u es).trace f.act y) :
    NamedAt R f y ∧ (Recorded m.trace f.act y ∨ ∃ ts base, RowEvent.refBind (.binding f.act y) ts base ∈ es) := by
  constructor
  · refine whole_row reach run res fun d hR hm hst hf hu he => ?_
    subst hR hm hst hf hu he
    intro fn j b pt hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (d.point.symm.trans pt))
    obtain rfl := Option.some.inj (d.body.symm.trans hb)
    obtain ⟨names, bound⟩ := input _ _ _ d.point d.body
    exact (row_records d id names (bound d.input d.state)).1 y noted
  · unfold Recorded at noted
    rw [RowKept.trace_after _ (ExitHistory.recording reach)] at noted
    obtain ⟨⟨i, ts, base⟩, last⟩ := Option.isSome_iff_exists.mp noted
    rcases bound_or_old _ _ last with new | old
    · obtain ⟨e, mem, eq⟩ := List.mem_map.mp new
      cases e with
      | access => cases eq
      | refBind r us c =>
        simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at eq
        obtain ⟨rfl, rfl, rfl⟩ := eq
        exact .inr ⟨_, _, mem⟩
    · left
      unfold Recorded
      rw [old]
      rfl

/-! ## One control -/

/-- A control keeps a value of an activation that is there after it, but for the
handle a close takes. -/
theorem control_has {env : Env} {fs : List (Frame P)} {accs : List Access} {eff e : List Effect}
    (ok : (ctl.realizable || ctl.concurrent) = true) (vals : HostCalls.supplied env m f.origin ctl)
    (hc : applyControl env m st f fs ctl accs eff = .next n e) {a : ActId} {y : String}
    (had : Has (.binding a y) m.store) (there : a ∈ n.store.acts)
    (closes : ∀ handle dest next, ctl = .close handle dest next → Root.binding a y ≠ (st.reached handle).root) :
    Has (.binding a y) n.store := by
  cases ctl
  case goto =>
    simp only [applyControl] at hc
    cases hc
    exact had
  case scopeExit =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      refine had.of_eq ?_
      simp only [setStrand_store]
      split
      · rfl
      · exact Machine.emit_store _ _ _
    · cases hc
  case ret => exact had.filled (StackOrder.ret_filled hc) there
  case call =>
    simp only [applyControl] at hc
    cases hc
    simp only [setStrand_store, setCounts_store, Machine.emit_store]
    exact had.begin_ _ _
  case tail =>
    rw [Strands.tail_store hc]
    exact had.begin_ _ _
  case start =>
    simp only [applyControl] at hc
    cases hc
    simp only [setStrand_store, setCounts_store, Machine.emit_store]
    exact had.begin_ _ _
  case join =>
    simp only [applyControl] at hc
    cases hc
    exact had
  case joinOne =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      exact had
    · cases hc
  case create =>
    simp only [applyControl] at hc
    split at hc
    · rename_i made
      cases hc
      have put := create_ok_store made
      exact (had.set _ _).put put
    · cases hc
  case share =>
    simp only [applyControl] at hc
    split at hc
    · rename_i made
      cases hc
      have filled := StackOrder.Filled.share (over := []) .refl made
      exact had.filled filled there
    · cases hc
  case close handle dest next =>
    simp only [applyControl] at hc
    split at hc
    · rename_i made
      cases hc
      obtain ⟨_, _, put⟩ := close_put made
      exact had.take put (closes _ _ _ rfl)
    · cases hc
  case atomicBegin =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
    · split at hc
      · rename_i made
        cases hc
        have same := StackOrder.begins_store made
        exact had.of_eq same
      · cases hc
  case atomicEnd =>
    simp only [applyControl] at hc
    split at hc
    · rename_i made
      cases hc
      have same := StackOrder.complete_store _ made
      exact had.of_eq same
    · cases hc
  case input => exact had.filled (StackOrder.Filled.input (over := []) .refl vals hc) there
  case host => exact had.filled (StackOrder.Filled.host (over := []) .refl vals hc) there
  case endExecution =>
    rw [StackOrder.end_store hc]
    exact had
  all_goals simp [Control.realizable, Control.concurrent] at ok

/-- A control gives the activation it begins its arguments. -/
theorem control_given {env : Env} {fs : List (Frame P)} {accs : List Access} {eff e : List Effect}
    (hc : applyControl env m st f fs ctl accs eff = .next n e) {a : ActId} {args : List (String × Held)}
    (passes : FrameSteps.PassesTo m.counts f.origin ctl a args) {y : String} {v : Held} (mem : (y, v) ∈ args) :
    Has (.binding a y) n.store := by
  rcases passes with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
  · simp only [applyControl] at hc
    cases hc
    simp only [setStrand_store, setCounts_store, Machine.emit_store]
    exact has_given mem _ _
  · simp only [applyControl] at hc
    cases hc
    simp only [setStrand_store, setCounts_store, Machine.emit_store]
    exact has_given mem _ _
  · rw [Strands.tail_store hc]
    exact has_given mem _ _

/-- A step that runs a row ends with its control. -/
theorem row_control (reach : R.ReachedWith K m) (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl)
    {e : List Effect} (step : stepStrand R.code R.env m s = .next n e) :
    (ctl.realizable || ctl.concurrent) = true ∧ HostCalls.supplied R.env (m.afterRow s u es) f.origin ctl ∧
      ∃ (st' : Strand P) (fs : List (Frame P)) (accs : List Access) (eff : List Effect),
        applyControl R.env (m.afterRow s u es) st' f fs ctl accs eff = .next n e ∧ st'.redirect = [] := by
  obtain ⟨hend, ⟨st', hs, hc⟩, hex⟩ := stepStrand_next_shape step
  obtain ⟨_, _, found, hp, mode, callers, hfr⟩ := id run
  obtain rfl := Option.some.inj (found.symm.trans hs)
  obtain rfl : st.id = s := strand?_id found
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st (List.mem_of_find?_eq_some found)
  have exec : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok u es ctl := res
  rw [stepStrand_row hend found hc hex hp mode] at step
  unfold rowStep at step
  have same : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [same] at step
  simp only [hfr, exec] at step
  replace step := reach.plain run hfr step
  obtain ⟨_, _, _, hz⟩ := realizes_at reach.1 run
  rw [exec] at hz
  obtain ⟨_, _, _, _, acts, _⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at acts
  exact ⟨controlMatches_realizable acts.2, HostCalls.supplied_counts (funext (Machine.afterRow_counts _ _ _ _))
    (HostCalls.supplied_at reach.1 run hc exec), _, _, _, _, step, shape.redirect⟩

/-- A step that runs a row keeps a value of a frame's activation, and the row's
own references have one. -/
theorem row_step (reach : R.ReachedWith K m) (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl)
    {e : List Effect} (step : stepStrand R.code R.env m s = .next n e)
    {x : Strand P} (hx : x ∈ m.strands) {g : Frame P} (hg : g ∈ x.frames) {y : String}
    (names : g ∈ st.frames → NamedAt R g y)
    (had : Has (.binding g.act y) m.store ∨ ∃ ts base, RowEvent.refBind (.binding g.act y) ts base ∈ es)
    (there : g.act ∈ n.store.acts) : Has (.binding g.act y) n.store := by
  have after := row_values reach run res hx hg names had
  obtain ⟨ok, vals, st', fs, accs, eff, hc, plain⟩ := row_control reach run res step
  refine control_has ok vals hc (by rw [Machine.afterRow_store]; exact after) there fun handle dest next eq root => ?_
  subst eq
  rw [Strand.reached_nil plain] at root
  obtain ⟨fn, j, b, _, _, z, t, pt, hb, _, _, place, _, decl, _, entry, _⟩ := ExitHistory.close_handle reach run res
  rw [place] at root
  obtain ⟨act, rfl⟩ := Root.binding.inj root
  obtain ⟨_, _, found, _, _, callers, stack⟩ := run
  have mem : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
  obtain ⟨_, rfl⟩ := ExitActs.frames_unique reach hx (List.mem_of_find?_eq_some found) hg mem act
  rcases names mem fn j b pt hb with ⟨_, ref⟩ | ⟨w, _, eq⟩
  · rw [decl] at ref
    cases ref
  · exact entry w.1 eq

/-! ## One step of a strand -/

/-- A frame of an activation the strand runs is one of its frames. -/
theorem of_home {now : Prop} (reach : R.ReachedOver now K m) (found : m.strand? st.id = some st) {x : Strand P}
    (hx : x ∈ m.strands) {g : Frame P} (hg : g ∈ x.frames) (home : R.order.home g.act.1 = st.id) : g ∈ st.frames := by
  obtain ⟨shape, own⟩ := reached_inv1 reach.1 reach.2.2.1
  have byId := strand?_of_nodup shape.1 hx
  rw [← (own x hx g hg).1, home, found] at byId
  rw [Option.some.inj byId]
  exact hg

/-- The place a release a strand owes empties holds no recorded reference of a
frame's activation. -/
theorem release_apart (reach : R.ReachedWith K m) (live : m.ended = none) (found : m.strand? st.id = some st)
    {q : Place} {walk : Owned → List ObjId} {ps : List Pending} (hp : st.pending = .release q walk :: ps)
    {x : Strand P} (hx : x ∈ m.strands) {g : Frame P} (hg : g ∈ x.frames) {y : String}
    (noted : Recorded m.trace g.act y) : Root.binding g.act y ≠ q.root := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have mode := (FrameSteps.ready (tracking R) reach live mem).pending (by rw [hp]; simp)
  rcases ExitHistory.due_at reach found 0 _ ps hp with ⟨k, o, eq⟩ | ⟨h, cs, stack, due⟩ | ⟨a, none_, home, eq, _⟩ | due
  · rw [eq]
    intro root
    change Root.binding g.act y = k.root o at root
    cases k <;> cases root
  · intro root
    obtain ⟨z, at_, entry, _, ⟨fn, j, b, pt, hb, own⟩, _⟩ := due
    obtain ⟨act, rfl⟩ := Root.binding.inj (root.trans at_)
    have top : h ∈ st.frames := by rw [stack]; exact List.mem_cons_self
    obtain ⟨_, rfl⟩ := ExitActs.frames_unique reach hx mem hg top act
    rcases named reach live mem mode top noted fn j b pt hb with ⟨t, decl⟩ | ⟨w, _, eq⟩
    · exact own t decl
    · exact entry w.1 eq
  · intro root
    rw [eq] at root
    have act : g.act = a := (Root.binding.inj root).1
    have here := of_home reach found hx hg (by rw [act]; exact home)
    rw [none_] at here
    cases here
  · intro root
    obtain ⟨a, _, replaced, home, at_, _⟩ := due
    have act : g.act = a := (Root.binding.inj (root.trans at_)).1
    exact replaced.ne g (of_home reach found hx hg (by rw [act]; exact home)) act

/-- A step of a strand keeps the value of a recorded reference of a frame's
activation that is there after it. -/
theorem step_has (reach : R.ReachedWith K m) {e : List Effect} (step : stepStrand R.code R.env m s = .next n e)
    {x : Strand P} (hx : x ∈ m.strands) {g : Frame P} (hg : g ∈ x.frames) {y : String}
    (noted : Recorded m.trace g.act y) (had : Has (.binding g.act y) m.store) (there : g.act ∈ n.store.acts) :
    Has (.binding g.act y) n.store := by
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape step
  obtain rfl : st.id = s := strand?_id hs
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  cases hp : st.pending with
  | cons p ps =>
    rw [stepStrand_pending hend hs hc hex hp] at step
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at step
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at step
        cases step
        have put := StackOrder.release_put hr
        exact had.take put (release_apart reach hend hs hp hx hg noted)
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at step
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at step
        cases step
        cases recv with
        | none => exact had.of_eq (ConsumeKeeps.endOfLife_shape hr).1.store
        | some d =>
          obtain ⟨ob, _, _, _, _, _, put, _⟩ := life_put hr
          refine Has.put (had.same ?_) put
          exact Store.root?_setRoot_other _ _ fun eq => by cases kind : ob.kind <;> rw [kind] at eq <;> cases eq
    | drop b =>
      simp only [pendingStep] at step
      split at step
      · cases step
      · cases step
        simp only [setStrand_store, Machine.dropActivation_store, Machine.emit_store] at there ⊢
        exact had.drop (dropped_ne there)
  | nil =>
    rcases shape.mode with mode | ⟨_, _, ids, next, _, mode, _⟩ |
        ⟨_, _, o, hd, seen, next, _, mode, _, _⟩ | ⟨_, _, k, dest, writes, produced, _, mode⟩
    · have raw := step
      rw [stepStrand_row hend hs hc hex hp mode] at raw
      unfold rowStep at raw
      have same : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      rw [same] at raw
      cases stack : st.frames with
      | nil => simp [stack] at raw
      | cons f callers =>
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [stack, res] at raw
        | ok u es ctl =>
          have run : R.Running m st.id st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, reach.2.2.1.calm hex⟩, hend, hs, hp, mode, callers, stack⟩
          exact row_step reach run res step hx hg (fun inside => named reach hend mem mode inside noted) (.inl had) there
    · exact had.filled (StackOrder.joining_filled hend hs hc hex hp mode (StackOrder.result_plain reach) step) there
    · exact had.of_eq (StackOrder.atomic_store hend hs hc hex hp mode step)
    · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode
      exact had.filled (StackOrder.Filled.resume (over := []) .refl hend hs hc hex hp mode vals given step) there

/-! ## The run -/

/-- Each recorded reference of an activation with a frame has a value. -/
def Valued (x : Machine P) : Prop :=
  ∀ z ∈ x.strands, ∀ g ∈ z.frames, ∀ y, Recorded x.trace g.act y → Has (.binding g.act y) x.store

/-- A frame after a move of its strand is of an activation the strand had a frame
of, or of one the move begins. -/
theorem move_older {c : C} {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P}
    (move : CallProof.Move c new fs md gs md') {g : Frame P} (hg : g ∈ gs) :
    (∃ k ∈ fs, k.act = g.act) ∨ new g.act := by
  cases move with
  | still => exact .inl ⟨g, hg, rfl⟩
  | leave | next | enter =>
    rcases List.mem_cons.mp hg with rfl | later
    · exact .inl ⟨_, List.mem_cons_self, rfl⟩
    · exact .inl ⟨g, List.mem_cons_of_mem _ later, rfl⟩
  | leaveNone => cases hg
  | call _ begun =>
    rcases List.mem_cons.mp hg with rfl | later
    · exact .inr begun
    rcases List.mem_cons.mp later with rfl | later
    · exact .inl ⟨_, List.mem_cons_self, rfl⟩
    · exact .inl ⟨g, List.mem_cons_of_mem _ later, rfl⟩
  | inOrder _ all =>
    rcases List.mem_append.mp hg with member | below
    · exact .inr (all g member).2.2.1
    rcases List.mem_cons.mp below with rfl | later
    · exact .inl ⟨_, List.mem_cons_self, rfl⟩
    · exact .inl ⟨g, List.mem_cons_of_mem _ later, rfl⟩
  | ret => exact .inl ⟨g, List.mem_cons_of_mem _ hg, rfl⟩
  | tail _ begun =>
    rcases List.mem_cons.mp hg with rfl | later
    · exact .inr begun
    · exact .inl ⟨g, List.mem_cons_of_mem _ later, rfl⟩

omit [DecidableEq Ty] in
/-- A frame of an activation the machine had numbered before a step is of one
that had a frame. -/
theorem older_frame {src : StepSource} (step : stepAt R.code R.env m src = some n) {z : Strand P} (hz : z ∈ n.strands)
    {g : Frame P} (hg : g ∈ z.frames) (numbered : FrameStep.Allocated m g.act) : BegunFrames.Had m g.act := by
  rcases CallProof.step_moves step z hz with same | ⟨x, hx, ⟨move, _⟩ | ⟨_, _, _, g', _, one, _, begun, _⟩⟩
  · exact ⟨z, same, g, hg, rfl⟩
  · rcases move_older move hg with ⟨k, mem, eq⟩ | begun
    · exact ⟨x, hx, k, mem, eq⟩
    · exact (begun.1 numbered).elim
  · rw [one] at hg
    obtain rfl := List.mem_singleton.mp hg
    exact (begun.1 numbered).elim

private theorem numbered {now : Prop} (reach : R.ReachedOver now K m) {a : ActId} {y : String} (noted : Recorded m.trace a y) :
    FrameStep.Allocated m a := by
  refine Classical.byContradiction fun no => ?_
  unfold Recorded at noted
  rw [FrameSteps.unrecorded reach a no y] at noted
  cases noted

private theorem strand_valued (reach : R.ReachedWith K m) (old : Valued m) {e : List Effect}
    (step : stepStrand R.code R.env m s = .next n e)
    (older : ∀ z ∈ n.strands, ∀ g ∈ z.frames, FrameStep.Allocated m g.act → BegunFrames.Had m g.act)
    (there : ∀ z ∈ n.strands, ∀ g ∈ z.frames, g.act ∈ n.store.acts) : Valued n := by
  intro z hz g hg y noted
  have acts := there z hz g hg
  rcases FrameSteps.step_records reach step g.act with quiet | ⟨_, st, f, u, es, ctl, args, run, res, passes, passed⟩ |
      ⟨st, f, u, es, ctl, run, res, act, quiet⟩
  · have noted := (Recorded.quiet quiet).mp noted
    obtain ⟨x, hx, g', hg', act⟩ := older z hz g hg (numbered reach noted)
    rw [← act] at noted acts ⊢
    exact step_has reach step hx hg' noted (old x hx g' hg' y noted) acts
  · obtain ⟨⟨i, ts, support⟩, last⟩ := Option.isSome_iff_exists.mp noted
    obtain ⟨v, given, _⟩ := passed (FrameSteps.unrecorded reach _ passes.fresh) y i ts support last
    obtain ⟨_, _, _, _, _, _, hc, _⟩ := row_control reach run res step
    refine control_given hc ?_ given
    rw [show (m.afterRow s u es).counts = m.counts from funext (Machine.afterRow_counts _ _ _ _)]
    exact passes
  · have noted := (Recorded.quiet quiet).mp noted
    obtain ⟨_, live, found, _, mode, callers, stack⟩ := id run
    have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
    have top : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
    rw [act] at noted acts ⊢
    obtain ⟨names, from_⟩ := row_recorded reach run res (of_running reach live found mode stack) st.id noted
    exact row_step reach run res step mem top (fun _ => names) (from_.imp (old st mem f top y) id) acts

omit [DecidableEq Ty] in
private theorem start_valued : Valued (Machine.start R.code : Machine P) := by
  intro z hz g hg y noted
  simp only [Machine.start, Machine.startAt, List.mem_singleton] at hz
  subst hz
  simp only [List.mem_singleton] at hg
  subst hg
  obtain ⟨⟨i, ts, support⟩, last⟩ := Option.isSome_iff_exists.mp noted
  obtain ⟨w, v, root, mem, _⟩ := StartState.last_argument last
  obtain rfl := (Root.binding.inj root).2
  unfold Has
  exact (congrArg Option.isSome (Machine.start_arg (record := true) mem)).trans rfl

private theorem shift_valued (reach : R.ReachedWith K m) (old : Valued m) (sh : R.Shift m s n) : Valued n := by
  intro z hz g hg y noted
  have before : BegunFrames.Had m g.act := by
    rw [sh.strands, Strands.setStrand_strands] at hz
    rcases CallProof.out_set hz with rfl | same
    · have mem : sh.st ∈ m.strands := List.mem_of_find?_eq_some sh.found
      rcases List.mem_cons.mp hg with rfl | later
      · exact ⟨_, mem, sh.f, by rw [sh.frames]; exact List.mem_cons_self, rfl⟩
      · exact ⟨_, mem, g, by rw [sh.frames]; exact List.mem_cons_of_mem _ later, rfl⟩
    · exact ⟨z, same, g, hg, rfl⟩
  obtain ⟨x, hx, g', hg', act⟩ := before
  rw [← act] at noted ⊢
  have had := old x hx g' hg' y
  rcases sh.begun with ⟨store, trace⟩ | ⟨args, _, _, _, _, _, store, trace⟩ | ⟨_, _, gone, store, trace⟩
  · rw [trace] at noted
    rw [store]
    exact had noted
  · rw [trace] at noted
    rw [store]
    have ne := sh.fresh (reach.2.2.1.allocated hx hg')
    exact (had ((Recorded.quiet (FrameSteps.bind_quiet (t := m.trace) (x := m) rfl s sh.next args [] (by simp) ne)).mp noted)).begin_ _ _
  · rw [trace] at noted
    rw [store]
    exact (had ((Recorded.quiet ((FrameSteps.drop_silent m s sh.last).quiet g'.act)).mp noted)).drop
      ((gone.unheld x hx).1 g' hg')

/-- At a machine a realized run reaches, each recorded reference variable of an
activation with a frame has a value in the store. -/
theorem values {now : Prop} (reach : R.ReachedOver now K m) (live : m.ended = none) : Valued m := by
  refine reach.invariant (fun x => x.ended = none → Valued x) (fun _ => start_valued) ?_ live
  intro x y src hr after old step live
  have there : ∀ z ∈ y.strands, ∀ g ∈ z.frames, g.act ∈ y.store.acts := fun z hz g hg => by
    obtain ⟨shape, _⟩ := reached_inv1 after.1 after.2.2.1
    exact after.2.2.1.frameLive (strand?_of_nodup shape.1 hz) hg
  cases hr.2.2.1.steps step with
  | shift sh => exact shift_valued hr (old sh.live) sh
  | honest step => ?_
  have older : ∀ z ∈ y.strands, ∀ g ∈ z.frames, FrameStep.Allocated x g.act → BegunFrames.Had x g.act :=
    fun z hz g hg => older_frame step hz hg
  cases src with
  | terminate =>
    obtain ⟨_, ended, _⟩ := stepAt_terminate step
    rw [ended] at live
    cases live
  | host sid =>
    have vals : ∀ w k d writes next, x.strand? sid = some w → w.mode = .host k d writes next none →
        R.env.inputs.hostValues w.origin k writes = true := fun _ _ _ _ _ found mode =>
      (HostCalls.supplied_waiting hr.1 hr.2.2.1 (List.mem_of_find?_eq_some found) mode).1
    have quiet := FrameSteps.production_silent step vals
    obtain ⟨_, _, _, _, _, _, ended, _⟩ := stepAt_host step
    intro z hz g hg w noted
    have noted := (Recorded.quiet (quiet.quiet g.act)).mp noted
    obtain ⟨x', hx, g', hg', act⟩ := older z hz g hg (numbered hr noted)
    have acts := there z hz g hg
    rw [← act] at noted acts ⊢
    exact (old ended x' hx g' hg' w noted).filled (StackOrder.Filled.production (over := []) .refl step vals) acts
  | strand id =>
    obtain ⟨z, eff, raw⟩ := stepBy_next step
    obtain rfl := ReplaySteps.commitOf step raw
    obtain ⟨live, _⟩ := stepStrand_next_shape raw
    exact strand_valued (n := z) hr (old live) raw older there

/-- Where every way to the point of a running frame has bound a reference
variable, the variable has a value in the store [PAR-1]. -/
theorem bound_value {now : Prop} (reach : R.ReachedOver now K m) (live : m.ended = none) (found : m.strand? s = some st)
    (mode : st.mode = .run) {callers : List (Frame P)} (stack : st.frames = f :: callers) {fn j : Nat} {a : AState Ty}
    (point : R.nodeOf f.point = some (fn, j)) (state : R.stateAt fn j = some a) {y : String}
    (bound : BoundIn y a.holders) : Has (.binding f.act y) m.store := by
  obtain ⟨b, body⟩ : ∃ b, R.prog[fn]? = some b := by
    cases look : R.prog[fn]? with
    | none => simp [Realized.stateAt, Realized.analysis, look] at state
    | some b => exact ⟨b, rfl⟩
  exact values reach live st (List.mem_of_find?_eq_some found) f (by rw [stack]; exact List.mem_cons_self) y
    ((of_running reach live found mode stack fn j b point body).2 a state y bound)

end BoundValues
end Kernel
