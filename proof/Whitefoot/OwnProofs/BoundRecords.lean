module

public import Whitefoot.OwnProofs.BoundHolders
public import Whitefoot.OwnProofs.ExitHoldRow
public import Whitefoot.OwnProofs.ReferenceNames
public import Whitefoot.OwnProofs.RowBegins
public import Whitefoot.OwnProofs.StateHeld

/-!
# The trace records every bound reference variable [REF-1, PAR-1]

At a frame's point, each reference variable that every way there has bound has a
record in the trace of the run, and only a name that may hold a reference has one
(`RecordsAt`). A row records each reference its node binds, a call and a
self-tail transfer record the reference parameters they pass, a context starts
with none, and no step takes a record back. So the fact holds of every frame of a
run, by the induction of `FrameSteps.lean` (`tracking`).
-/

@[expose] public section


namespace Kernel
namespace BoundRecords

open BoundHolders ReferenceNames
open FrameSteps (Quiet bound_or_old)
open Creation (appendEvents append_nil append_cons last_push)

/-- The trace records a binding of `x` in activation `a`. -/
def Recorded (t : History) (a : ActId) (x : String) : Prop := (lastBind t (.binding a x)).isSome = true

theorem Recorded.quiet {t t' : History} {a : ActId} (quiet : Quiet a t t') {x : String} :
    Recorded t' a x ↔ Recorded t a x := by
  unfold Recorded
  rw [quiet x]

/-- A record stays, and each binding event makes one. -/
theorem recorded_append {a : ActId} {x : String} {s o : StrandId} (ks : List EvKind) :
    ∀ t : History, (Recorded t a x ∨ ∃ ts base, EvKind.refBind (.binding a x) ts base ∈ ks) →
      Recorded (appendEvents t s o ks) a x := by
  induction ks with
  | nil =>
    intro t h
    rw [append_nil]
    rcases h with old | ⟨_, _, mem⟩
    · exact old
    · cases mem
  | cons k ks ih =>
    intro t h
    rw [append_cons]
    apply ih
    rcases h with old | ⟨ts, base, mem⟩
    · left
      unfold Recorded at old ⊢
      rw [last_push]
      cases k
      case refBind r ts b =>
        dsimp only
        split
        · rfl
        · exact old
      all_goals exact old
    · rcases List.mem_cons.mp mem with rfl | later
      · left
        unfold Recorded
        rw [last_push]
        simp
      · exact .inr ⟨ts, base, later⟩

variable {C P Ty : Type} [DecidableEq Ty]

/-- At a frame's point, only a name that may hold a reference has a record, and
each variable bound on every way there has one. -/
def RecordsAt (R : SeqRun C P Ty) (t : History) (g : Frame P) : Prop :=
  ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
    (∀ x, Recorded t g.act x → MayHoldRef b x) ∧
      ∀ a, R.stateAt fn j = some a → ∀ x, BoundIn x a.holders → Recorded t g.act x

theorem RecordsAt.keep {R : SeqRun C P Ty} {t t' : History} {g : Frame P} (k : RecordsAt R t g)
    (quiet : Quiet g.act t t') : RecordsAt R t' g := by
  intro fn j b pt hb
  obtain ⟨names, bound⟩ := k fn j b pt hb
  exact ⟨fun x r => names x ((Recorded.quiet quiet).mp r),
    fun a ha x held => (Recorded.quiet quiet).mpr (bound a ha x held)⟩

variable [Code C P] {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {u : Store} {es : List RowEvent} {ctl : Control P} {K : Machine P → Prop}

/-! ## One row -/

/-- The records a row leaves are of names that may hold a reference, and each
variable bound after its events has one. -/
theorem row_records (d : RowWhole C P Ty) (id : StrandId)
    (names : ∀ x, Recorded d.m.trace d.f.act x → MayHoldRef d.b x)
    (bound : ∀ x, BoundIn x d.input.holders → Recorded d.m.trace d.f.act x) :
    (∀ x, Recorded (d.m.afterRow id d.store d.events).trace d.f.act x → MayHoldRef d.b x) ∧
      ∀ x, BoundIn x d.output.holders → Recorded (d.m.afterRow id d.store d.events).trace d.f.act x := by
  rw [RowKept.trace_after _ (ExitHistory.recording d.reached)]
  constructor
  · intro x some_
    obtain ⟨⟨i, ts, base⟩, last⟩ := Option.isSome_iff_exists.mp some_
    rcases bound_or_old _ _ last with new | old
    · obtain ⟨e, mem, eq⟩ := List.mem_map.mp new
      cases e with
      | access => cases eq
      | refBind r us c =>
        simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at eq
        obtain ⟨rfl, rfl, rfl⟩ := eq
        obtain ⟨w, here⟩ := RowBegins.record_access d.toRowRun mem
        obtain ⟨y, t, eq, decl⟩ := recorded_declared d w here
        rw [(Root.binding.inj eq).2]
        exact .inl ⟨t, decl⟩
    · exact names x (by unfold Recorded; rw [old]; rfl)
  · intro x held
    rw [d.output_after] at held
    apply recorded_append
    rcases bound_before d.context d.node.evs held with old | new
    · exact .inl (bound x old)
    · obtain ⟨ts, base, record⟩ := d.toRowRun.binds_of_refWrites new
      exact .inr ⟨ts, base, List.mem_map.mpr ⟨_, record, rfl⟩⟩

/-- An edge of the node leads to a point where the records the row leaves are
enough. -/
theorem edge_records (d : RowWhole C P Ty) {t : History}
    (names : ∀ x, Recorded t d.f.act x → MayHoldRef d.b x)
    (bound : ∀ x, BoundIn x d.output.holders → Recorded t d.f.act x) {n : P}
    (to : Strands.EdgeTo d.R.nodeOf d.fn d.node n) : RecordsAt d.R t { d.f with point := n } := by
  obtain ⟨k, hk, follows⟩ := to
  intro g k' b pt hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans pt))
  obtain rfl := Option.some.inj (d.body.symm.trans hb)
  refine ⟨names, fun a ha x held => bound x ?_⟩
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at follows
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have out := d.out
  simp only [Realized.outAt, Realized.analysis, d.body, Option.map_some, Option.bind_some] at out
  exact bound_edge pass d.reached.1.2.1 d.body d.atNode follows out (Realized.ins_of_stateAt d.body ha) held

theorem landed (reach : R.ReachedWith K m) (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl)
    (input : RecordsAt R m.trace f) (id : StrandId) {fn j : Nat} {b : Body Ty} {node : Node Ty}
    (rf : Hold.RowFacts R f u ctl fn j b node) {n : P} (to : Strands.EdgeTo R.nodeOf fn node n) :
    RecordsAt R (m.afterRow id u es).trace { f with point := n } := by
  obtain ⟨fn', j', point, hz⟩ := realizes_at reach.1 run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (rf.point.symm.trans point))
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node', hat, acts, leaves⟩ := stepRealizes_ok hz
  obtain ⟨b', body, hi, hn, rfl⟩ := nodeAt?_some hat
  obtain rfl := Option.some.inj (rf.body.symm.trans body)
  obtain rfl := Option.some.inj (rf.hn.symm.trans hn)
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  have state := Realized.stateAt_of body hi
  let d : RowWhole C P Ty := StepRow.whole
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store := u, events := es, ctl, runs := reach.bare, running := run, point, body
      atNode := hn, state
      out := SeqRun.outAt_of (R := R) body (pass.atNode lt).after, result := res }
  obtain ⟨names, bound⟩ := input fn j b point body
  have after := row_records d id names (bound a state)
  exact edge_records d after.1 after.2 to

/-! ## The activations a step begins -/

/-- An activation whose records are those of its arguments, which name the
callee's parameters and carry its references. -/
theorem entered {now : Prop} {N : Machine P} (reach : R.ReachedOver now K N) {g : Frame P}
    {args : List (String × Held)} {callee : Nat} {cb : Body Ty} (point : R.nodeOf g.point = some (callee, 0))
    (body : R.prog[callee]? = some cb) (distinct : cb.boundNames.Nodup)
    (refs : ∀ x v, (x, v) ∈ args → v.targets.isSome = true →
      (∃ t, (x, t, BindMode.ref) ∈ cb.params) ∨ ∃ y, x = entryName y)
    (given : ∀ x t, (x, t, BindMode.ref) ∈ cb.params → ∃ v, (x, v) ∈ args ∧ v.targets.isSome = true)
    (store : ∀ x v, (x, v) ∈ args → N.store.root? (.binding g.act x) = some v)
    (passed : ∀ x i ts support, lastBind N.trace (.binding g.act x) = some (i, ts, support) →
      ∃ v, (x, v) ∈ args ∧ v.targets.isSome = true) : RecordsAt R N.trace g := by
  intro fn j b pt hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans pt))
  obtain rfl := Option.some.inj (body.symm.trans hb)
  constructor
  · intro x some_
    obtain ⟨⟨i, ts, support⟩, last⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨v, mem, ref⟩ := passed x i ts support last
    rcases refs x v mem ref with ⟨t, par⟩ | entry
    · unfold Body.boundNames at distinct
      have look := (NodeEntry.lookup_param _ cb.locals (List.nodup_append.mp distinct).1 par).1
      exact .inl ⟨t, by rw [Body.decl?, look]; rfl⟩
    · exact .inr entry
  · intro a ha x held
    obtain ⟨t, par⟩ := bound_entry (Realized.ins_of_stateAt body ha) held
    obtain ⟨v, mem, ref⟩ := given x t par
    obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.mp ref
    obtain ⟨_, _, last, _⟩ := ExitHistory.recordedAt reach _ v ts (store x v mem) targets
    unfold Recorded
    rw [last]
    rfl

private theorem passed_refs {t : History} {a : ActId} {args : List (String × Held)}
    (passed : FrameSteps.Passed t a args) :
    ∀ x i ts support, lastBind t (.binding a x) = some (i, ts, support) →
      ∃ v, (x, v) ∈ args ∧ v.targets.isSome = true := by
  intro x i ts support last
  obtain ⟨v, mem, targets, _⟩ := passed x i ts support last
  exact ⟨v, mem, by rw [targets]; rfl⟩

theorem call_records {now : Prop} {entry n : P} {args : List (String × Held)} {dests : List Place} {N : Machine P}
    {act : ActId} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.call entry args dests n)) (after : R.ReachedOver now K N)
    (store : N.store = bindArgs u act args) (passed : FrameSteps.Passed N.trace act args) {g : Frame P}
    (point : g.point = entry) (own : g.act = act) : RecordsAt R N.trace g := by
  subst point own
  obtain ⟨callee, cb, body, at_, _, distinct, pairs⟩ := call_entries reach.1 run res
  obtain ⟨_, _, body', at', _, bound, refs⟩ := call_refs reach run res
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans at'))
  obtain rfl := Option.some.inj (body.symm.trans body')
  refine entered after at_ body bound refs (fun x t par => ?_)
    (fun x v mem => by rw [store]; exact Kernel.bindArgs_root distinct mem) (passed_refs passed)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp par
  obtain ⟨v, w, mem, _, same⟩ := pairs k x t hk
  obtain ⟨rfl, ref⟩ := Held.sameRef_eq same
  exact ⟨_, mem, ref⟩

theorem tail_records {now : Prop} {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} {N : Machine P}
    {act : ActId} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.tail entry args rel)) (after : R.ReachedOver now K N)
    (store : N.store = bindArgs u act args) (passed : FrameSteps.Passed N.trace act args) {g : Frame P}
    (point : g.point = entry) (own : g.act = act) : RecordsAt R N.trace g := by
  subst point own
  obtain ⟨callee, cb, body, at_, _, distinct, pairs⟩ := tail_entries reach.1 run res
  obtain ⟨_, _, body', at', _, bound, refs⟩ := tail_refs reach run res
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans at'))
  obtain rfl := Option.some.inj (body.symm.trans body')
  refine entered after at_ body bound refs (fun x t par => ?_)
    (fun x v mem => by rw [store]; exact Kernel.bindArgs_root distinct mem) (passed_refs passed)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp par
  obtain ⟨v, w, mem, _, same⟩ := pairs k x t hk
  obtain ⟨rfl, ref⟩ := Held.sameRef_eq same
  exact ⟨_, mem, ref⟩

/-- A function a context starts has value parameters alone [WAIT-3]. -/
private theorem start_own {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (res : R.result m st f = .ok u es (.start entry args dest n walk)) :
    ∃ callee cb, R.nodeOf entry = some (callee, 0) ∧ R.prog[callee]? = some cb ∧
      ∀ x t, (x, t, BindMode.ref) ∉ cb.params := by
  obtain ⟨fn, j, _, hz⟩ := realizes_at reach.1 run
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, _, hn, rfl⟩ := nodeAt?_some hat
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨callee, eargs, target, last, point, _⟩ := Strands.controlMatches_start acts.2
  have typed := typed_last_event reach.1.2.2.2.1 body hn last
  simp only [evTyped] at typed
  cases found : R.prog[callee]? with
  | none => simp [found] at typed
  | some cb =>
    simp only [found, Bool.and_eq_true] at typed
    refine ⟨callee, cb, point, found, fun x t par => ?_⟩
    have own : BindMode.ref = .own := beq_iff_eq.mp (List.all_eq_true.mp typed.1.2 _ par)
    cases own

theorem start_records {now : Prop} {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} {callers : List (Frame P)} {N : Machine P} {act : ActId}
    (reach : R.ReachedWith K m) (run : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u es (.start entry args dest n walk)) (after : R.ReachedOver now K N)
    (passed : FrameSteps.Passed N.trace act args) {g : Frame P} (point : g.point = entry) (own : g.act = act) :
    RecordsAt R N.trace g := by
  subst point own
  have owned := (StateHeld.row_leaves atomicStackHolds reach run stack res).starts _ _ _ _ _ rfl
  obtain ⟨callee, cb, at_, body, none_⟩ := start_own reach run res
  intro fn j b pt hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans pt))
  obtain rfl := Option.some.inj (body.symm.trans hb)
  constructor
  · intro x some_
    obtain ⟨⟨i, ts, support⟩, last⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨v, mem, targets, _⟩ := passed x i ts support last
    rw [show v.targets = none from owned _ mem] at targets
    cases targets
  · intro a ha x held
    obtain ⟨t, par⟩ := bound_entry (Realized.ins_of_stateAt body ha) held
    exact (none_ x t par).elim

theorem initial_records {now : Prop} (reach : R.ReachedOver now K (Machine.start R.code)) :
    RecordsAt R (Machine.start R.code : Machine P).trace
      { point := Code.entry R.code, act := (Code.entryStart (P := P) R.code).act, origin := [] } := by
  have at_ : R.nodeOf (Code.entry R.code) = some (0, 0) := reach.1.2.2.2.2.2.2.2.2.2.1
  intro fn j b pt hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans pt))
  have args := (StartState.realized reach.1).args b hb
  refine entered reach at_ hb (StateRuns.names_nodup reach hb) (args := (Code.entryStart (P := P) R.code).args)
    (fun x v mem ref => ?_) (fun x t par => ?_) (fun x v mem => Machine.start_arg (record := true) mem)
    (fun x i ts support last => ?_) 0 0 b at_ hb
  · obtain ⟨y, t, par, rfl | rfl⟩ := StartState.reference_names reach.1 hb mem ref
    · exact .inl ⟨t, par⟩
    · exact .inr ⟨y, rfl⟩
  · obtain ⟨v, mem, _, ref⟩ := entry_pair args.names args.copies par
    exact ⟨v, mem, ref⟩
  · obtain ⟨y, v, root, mem, targets, _⟩ := StartState.last_argument last
    obtain rfl := (Root.binding.inj root).2
    exact ⟨v, mem, by rw [targets]; rfl⟩

/-! ## The run -/

/-- The records of a frame as a fact of the induction over a run. -/
def tracking (R : SeqRun C P Ty) : FrameSteps.Tracking R K where
  At _ t _ g _ := RecordsAt R t g
  Wait _ _ _ _ _ := True
  Closed _ := True
  keep hk k := k.keep (hk _ List.mem_cons_self).2
  keepWait _ _ := trivial
  children _ k := k
  childrenWait _ _ := trivial
  move _ _ at_ here k := fun fn' j' b' pt hb => k fn' j' b' (at_.trans (here.symm.trans pt)) hb
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial reach := initial_records reach
  landing {m s st f callers u es ctl} reach run stack res idle input := by
    obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts reach run res
    have to : ∀ {n}, Strands.EdgeTo R.nodeOf fn node n →
        RecordsAt R (m.afterRow s u es).trace { f with point := n } := landed reach run res input s rf
    have edge := rf.edge
    cases ctl
    case goto => exact to edge.2
    case tail => exact True.intro
    case scopeExit => exact to edge.2
    case call => exact to edge.2.2
    case ret => exact True.intro
    case create => exact to edge.2
    case close => exact to edge.2
    case start => exact to edge.2.2
    case join => exact ⟨to edge.2, trivial⟩
    case joinOne => exact ⟨to edge.2, trivial⟩
    case share => exact to edge.2
    case input => exact to edge.2
    case host => exact to edge.2
    case endExecution => exact True.intro
    case atomicBegin => exact ⟨to edge.1, trivial⟩
    case atomicEnd => exact to edge.1
    all_goals exact edge.elim
  call reach run _ res _ after store passed _ := call_records reach run res after store passed rfl rfl
  start reach run stack res _ after _ passed := start_records reach run stack res after passed rfl rfl
  tail reach run _ res _ after store passed _ := tail_records reach run res after store passed rfl rfl

/-- The running frame of a strand has it. -/
theorem of_running {now : Prop} (reach : R.ReachedOver now K m) (live : m.ended = none) (found : m.strand? s = some st)
    (mode : st.mode = .run) {callers : List (Frame P)} (stack : st.frames = f :: callers) :
    RecordsAt R m.trace f := by
  have ready := (FrameSteps.ready (tracking R) reach live (List.mem_of_find?_eq_some found)).running mode
  rw [stack] at ready
  simp only [FrameSteps.Stack] at ready
  exact ready.1.2.2

end BoundRecords
end Kernel
