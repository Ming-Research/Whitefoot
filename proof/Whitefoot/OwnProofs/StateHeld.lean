import Whitefoot.OwnProofs.StateRuns
import Whitefoot.OwnProofs.ExitHolding
import Whitefoot.OwnProofs.ExitDests
import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.ExitSeparate

/-!
# The states a frame names are held by its strand (#1625)

`StateRootsHeld` (`OwnProofs/ExitStacks.lean`) is proved here, from
`AtomicStackHolds` and the origins of state selections (`StateRuns.lean`).

A frame names the state of an object through its entry records, the last
recorded bindings of its entry targets, and through the destinations it
saves for its return. Neither can name the object of a statement the frame
itself has open: a call made both before that statement began. The fact the
induction of `FrameSteps.lean` keeps is that the strand holds each object a
frame names and that a frame below it has an open statement.

A call gives it at the new frame: what its arguments and the target of an
in-place update select has an origin in the caller, the caller's own open
statement or a name of the caller. A self transfer takes its new entry
records from the argument temporaries, whose states have an entry origin
since no statement is open at a transfer. Where a statement begins the
strand holds nothing, and where one ends no frame below has an open
statement, so neither leaves a frame that names a state. The open frame
below is what carries this across the end: the holding alone would not say
that the object given up is not one a frame still names.
-/

namespace Kernel.StateHeld

open ExitFacts ExitHistory FrameSteps StateLanding StateRuns

variable {C P Ty : Type}

/-! ## What a frame names -/

/-- Frame `g` names the state of `o`: the last recorded binding of an entry
target of its activation selects it or depends on a key set in it, or a
destination it saves is in it. -/
def Names (t : History) (g : Frame P) (o : ObjId) : Prop :=
  (∃ x k ts support, lastBind t (.binding g.act (entryName x)) = some (k, ts, support) ∧
    UsesState ts support o) ∨ ∃ d ∈ g.dests, d.root = .state o

theorem Names.earlier {t t' : History} {g : Frame P} {o : ObjId} (q : Quiet g.act t t') :
    Names t' g o → Names t g o
  | .inl ⟨x, k, ts, base, last, sel⟩ => .inl ⟨x, k, ts, base, (q _).symm.trans last, sel⟩
  | .inr saved => .inr saved

variable [Code C P] [DecidableEq Ty]

/-- A statement is open at the frame's point. -/
def Opened (R : Realized C P Ty) (g : Frame P) : Prop :=
  ∃ fn j b x, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ labelAt b j = some (some x)

omit [Code C P] [DecidableEq Ty] in
theorem closed_opened {R : Realized C P Ty} {g : Frame P} (closed : StateRuns.Closed R g) : ¬ Opened R g :=
  fun ⟨fn, j, b, x, point, body, label⟩ => closed fn j b x point body label

/-- The strand holds each object whose state the frame names, and a frame
below it has an open statement. -/
def NamesHeld (R : Realized C P Ty) (t : History) (h : List ObjId) (g : Frame P) (rest : List (Frame P)) : Prop :=
  ∀ o, Names t g o → o ∈ h ∧ ∃ x ∈ rest, Opened R x

/-! ## The target of an in-place update -/

section Target

variable (d : RowWhole C P Ty) {pre post : List (Ev Ty)} {p : RPlace Ty} {fn : Nat} {args : List (Arg Ty)}
  {ws : List (RPlace Ty)}

/-- The access of the target resolves it afresh, so it has no referent step
below its reference variable. -/
theorem target_noDeref (mem : Ev.update p fn args ws ∈ d.node.evs) :
    .deref ∉ (writtenSteps d.context p).2 := by
  obtain ⟨k', st', hk⟩ := Dests.nodeAccessesFrom_mem_of d.context d.node.evs 0 d.input _ mem
  have static := hk ⟨if targetConsumed d.context p then .consume else .read, resolve st' p,
      targetConsumed d.context p, some p, none⟩
    (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp static
  obtain ⟨x, _, _, facts⟩ := access_at_static d.toRowRun hi
  obtain ⟨_, _, held, _⟩ := facts
  simp only [accessHeld] at held
  split at held
  · rename_i sel fresh
    exact RowTail.fresh_noDeref fresh
  · cases held

/-- The holder the target is reached through is valid where the update is
judged. -/
theorem target_valid (he : d.node.evs = pre ++ .update p fn args ws :: post) :
    (holderOf d.context p).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true := by
  rw [(d.capturePositions pre).2.2.1]
  let st := pre.foldl (fun s e => (evStep d.context s e).1) d.input
  have clean : (evStep d.context st (.update p fn args ws)).2 = [] :=
    event_not_rejected d.reached.1.1 d.nodeAtRow pre _ _ (d.whole_split he)
  simp only [evStep] at clean
  cases hh : holderOf d.context p with
  | none => rfl
  | some r =>
    cases ha : accessRejection d.context st p with
    | some why =>
      rw [ha] at clean
      simp at clean
    | none =>
      obtain ⟨g, found, valid⟩ := access_valid ha hh
      show (st.holders.find? (·.name == r)).any (·.invalid.isNone) = true
      rw [found]
      simp [valid]

/-- The place an update's target selects, which its call saves as the
destination of the result, is in a state only with an origin. -/
private theorem target_origin (tin : TrackedIn d.toRowRun) (last : d.node.evs.getLast? = some (.update p fn args ws))
    {sel : Sel} (res : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some sel)
    {o : ObjId} (u : SelUses sel o) : stateOrigin d.st.holding (after d) d.f.act d.b d.j o := by
  obtain ⟨pre, split⟩ := last_split last
  have quiet : ∀ y ∈ [Ev.update p fn args ws], refWrites y = [] := by
    intro y hy
    rw [List.mem_singleton.mp hy]
    rfl
  exact place_origin d tin split quiet (step := selStep d.R.tc (d.R.val d.m d.f) d.store)
    (fun _ _ _ h => h) (target_noDeref d (Ev.mem_of_getLast? last)) List.mem_cons_self
    (target_valid d split) res u

end Target

/-! ## What one row leaves -/

/-- What a row leaves of the names of its frame, and what its control gives
the frames of a call or a start. -/
structure RowLeaves (R : Realized C P Ty) (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (u : Store) (es : List RowEvent) (ctl : Control P) : Prop where
  /-- The row gives its frame no new name. -/
  names : ∀ o, Names (m.afterRow s u es).trace f o → Names m.trace f o
  /-- A statement ends in the only frame with an open one. -/
  ends : ∀ n, ctl = .atomicEnd n → ∀ g ∈ callers, StateRuns.Closed R g
  /-- What a call passes and saves is in a state that the statement open at
  the call holds or the frame names. -/
  uses : ∀ entry args dests n, ctl = .call entry args dests n → ∀ o,
    ((∃ y v ts, (y, v) ∈ args ∧ v.targets = some ts ∧ UsesState ts v.support o) ∨
      ∃ q ∈ dests, q.root = .state o) →
    (o ∈ st.holding ∧ Opened R f) ∨ Names m.trace f o
  /-- The same with the statement open where the caller resumes. -/
  calls : ∀ entry args dests n, ctl = .call entry args dests n → ∀ o,
    ((∃ y v ts, (y, v) ∈ args ∧ v.targets = some ts ∧ UsesState ts v.support o) ∨
      ∃ q ∈ dests, q.root = .state o) →
    (o ∈ st.holding ∧ Opened R { f with point := n }) ∨ Names m.trace f o
  /-- A place a call to the host names is in such a state too. -/
  hosts : ∀ name args waits dest writes n, ctl = .host name args waits dest writes n → ∀ o,
    (∃ q ∈ dest :: writes, q.root = .state o) → (o ∈ st.holding ∧ Opened R f) ∨ Names m.trace f o
  /-- A start passes no reference. -/
  starts : ∀ entry args dest n walk, ctl = .start entry args dest n walk →
    ∀ z ∈ args, z.2.targets = none

section Ordinary

variable (d : RowWhole C P Ty)

theorem ordinary_names {o : ObjId} (named : Names (after d) d.f o) : Names d.m.trace d.f o := by
  rcases named with ⟨x, k, ts, base, last, sel⟩ | saved
  · change lastBind (d.m.afterRow d.strand d.store d.events).trace _ = _ at last
    rw [RowKept.trace_after _ (recording d.reached)] at last
    rcases bound_or_old _ _ last with new | old
    · obtain ⟨ev, hev, eq⟩ := List.mem_map.mp new
      cases ev with
      | access => cases eq
      | refBind r ts' b' =>
        simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at eq
        obtain ⟨root, _, _⟩ := eq
        rw [root] at hev
        exact (no_entry_bind d x _ _ hev).elim
    · exact .inl ⟨x, k, ts, base, old, sel⟩
  · exact .inr saved

theorem ordinary_control : controlMatches d.context d.fn d.R.prog d.R.nodeOf (d.R.val d.m d.f)
    d.input d.node.evs d.store d.f.act d.ctl = true := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  exact acts.2

private theorem ordinary_ends (H : AtomicStackHolds) {callers : List (Frame P)}
    (frames : d.st.frames = d.f :: callers) {n : P} (ctl : d.ctl = .atomicEnd n) :
    ∀ g ∈ callers, StateRuns.Closed d.R g := by
  have control := ordinary_control d
  rw [ctl] at control
  unfold controlMatches at control
  generalize nodeReleases d.context d.input d.node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  have last := (Bool.and_eq_true_iff.mp control).2
  split at last
  · rename_i x heq
    have mem := Ev.mem_of_getLast? heq
    have only := alone d mem rfl
    have atomic : d.b.hasAtomic = true := by
      unfold Body.hasAtomic
      rw [List.any_eq_true]
      refine ⟨d.node, List.mem_of_getElem? d.atNode, ?_⟩
      rw [List.any_eq_true]
      exact ⟨_, mem, rfl⟩
    obtain ⟨lj, out, label, ho, _⟩ := alone_labels d H frames only atomic
    obtain ⟨rfl, rfl⟩ := end_open ho
    have stack := (H C P Ty d.R d.m d.strand d.st d.reached d.running.2.1 d.running.2.2.1).1
    rw [frames] at stack
    obtain ⟨fn', j', b', hn, hb, c⟩ := HoldingChanges.stackHolding_cons stack
    rw [d.point] at hn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
    rw [d.body] at hb
    cases hb
    rcases c with ⟨plain, _⟩ | ⟨_, shut, _⟩ | ⟨_, _, _, _, below⟩
    · rw [atomic] at plain
      cases plain
    · have both : some (some x) = some none := label.symm.trans shut
      cases both
    · exact closed_stack (R := d.R) callers below
  · contradiction

/-- A call's node goes on to the caller's resumption, and neither begins nor
ends a statement. -/
theorem call_edge {entry n : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests n) :
    (∃ k, d.R.nodeOf n = some (d.fn, k) ∧ (k ∈ d.node.succ ∨ d.node.back = some k)) ∧
      ∀ e ∈ d.node.evs, e.standsAlone = false := by
  have follow : (match d.R.nodeOf n with
      | some (g, k) => g == d.fn && (d.node.succ.contains k || d.node.back == some k)
      | none => false) = true →
      ∃ k, d.R.nodeOf n = some (d.fn, k) ∧ (k ∈ d.node.succ ∨ d.node.back = some k) := by
    intro next
    cases hn : d.R.nodeOf n with
    | none => simp [hn] at next
    | some pair =>
      obtain ⟨g, k⟩ := pair
      simp only [hn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at next
      obtain ⟨same, edge⟩ := next
      exact ⟨k, by rw [same], edge⟩
  have others : ∀ {e₀ : Ev Ty}, d.node.evs.getLast? = some e₀ → e₀.standsAlone = false →
      ∀ e ∈ d.node.evs, e.standsAlone = false := by
    intro e₀ last plain e mem
    cases stands : e.standsAlone with
    | false => rfl
    | true =>
      have only := alone d mem stands
      rw [only] at last
      have same : e = e₀ := by simpa using last
      rw [← same, stands] at plain
      cases plain
  have control := ordinary_control d
  have hnd : d.context.body.nodes[d.context.node]? = some d.node := d.atNode
  unfold controlMatches at control
  generalize nodeReleases d.context d.input d.node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  simp only [hnd, Option.map_some, Option.getD_some] at control
  rw [ctl] at control
  have last := (Bool.and_eq_true_iff.mp control).2
  split at last
  · rename_i heq
    simp only [Bool.and_eq_true, beq_iff_eq] at last
    exact ⟨follow last.2, others heq rfl⟩
  · rename_i heq
    simp only [Bool.and_eq_true, beq_iff_eq] at last
    exact ⟨follow last.1.2, others heq rfl⟩
  · contradiction

private theorem ordinary_uses (tin : TrackedIn d.toRowRun) {entry n : P} {args : List (String × Held)}
    {dests : List Place} (ctl : d.ctl = .call entry args dests n) {o : ObjId}
    (used : (∃ y v ts, (y, v) ∈ args ∧ v.targets = some ts ∧ UsesState ts v.support o) ∨
      ∃ q ∈ dests, q.root = .state o) :
    (o ∈ d.st.holding ∧ Opened d.R d.f) ∨ Names d.m.trace d.f o := by
  have lift : stateOrigin d.st.holding (after d) d.f.act d.b d.j o →
      (o ∈ d.st.holding ∧ Opened d.R d.f) ∨ Names d.m.trace d.f o := by
    rintro (⟨x, label, held⟩ | records)
    · exact .inl ⟨held, d.fn, d.j, d.b, x, d.point, d.body, label⟩
    · exact .inr (ordinary_names d (.inl records))
  apply lift
  rcases used with ⟨y, v, ts, mem, ht, sel⟩ | ⟨q, mem, root⟩
  · exact call_args_origin d tin ctl y v mem ts o ht sel
  · have control := ordinary_control d
    rw [ctl] at control
    rcases Dests.dest_shape control mem with ⟨_, _, _, _, eq⟩ | ⟨p, g, actual, ws, last, _⟩
    · rw [eq] at root
      cases root
    · have cm := (stepLeaves_parts d.stepChecks.2).callArgsMatch
      rw [ctl] at cm
      simp only [callArgsMatch, last, Bool.and_eq_true] at cm
      have taken := cm.1.1
      split at taken
      · have target := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp taken).1).2
        unfold updateMatches at target
        split at target
        · rename_i q' res
          have saved : dests = [q'] := beq_iff_eq.mp (Bool.and_eq_true_iff.mp target).1
          rw [saved] at mem
          rw [List.mem_singleton.mp mem] at root
          exact target_origin d tin last res root
        · contradiction
      · contradiction

/-- A place a call to the host names is in a state only as an update's target
or what a call passes is: the frame's own open statement's, or one it names. -/
private theorem ordinary_host (tin : TrackedIn d.toRowRun) {name : String} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {n : P} (ctl : d.ctl = .host name args waits dest writes n) {o : ObjId}
    (used : ∃ q ∈ dest :: writes, q.root = .state o) :
    (o ∈ d.st.holding ∧ Opened d.R d.f) ∨ Names d.m.trace d.f o := by
  have lift : stateOrigin d.st.holding (after d) d.f.act d.b d.j o →
      (o ∈ d.st.holding ∧ Opened d.R d.f) ∨ Names d.m.trace d.f o := by
    rintro (⟨x, label, held⟩ | records)
    · exact .inl ⟨held, d.fn, d.j, d.b, x, d.point, d.body, label⟩
    · exact .inr (ordinary_names d (.inl records))
  obtain ⟨q, mem, root⟩ := used
  rcases List.mem_cons.mp mem with rfl | mem
  case inr => exact lift (host_writes_origin d tin ctl q mem o root)
  have control := ordinary_control d
  rw [ctl] at control
  rcases (controlMatches_host control).2 with ⟨_, _, _, x, _, _, eq⟩ | ⟨p, g, actual, ws, last, _⟩
  · rw [eq] at root
    cases root
  · have cm := (stepLeaves_parts d.stepChecks.2).callArgsMatch
    rw [ctl] at cm
    simp only [callArgsMatch, last, Bool.and_eq_true] at cm
    have taken := cm.1
    split at taken
    · have target := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp taken).1).2
      unfold updateMatches at target
      split at target
      · rename_i q' res
        have saved : [q] = [q'] := beq_iff_eq.mp (Bool.and_eq_true_iff.mp target).1
        rw [List.singleton_inj.mp saved] at root
        exact lift (target_origin d tin last res root)
      · contradiction
    · contradiction

private theorem ordinary_calls (tin : TrackedIn d.toRowRun) {entry n : P} {args : List (String × Held)}
    {dests : List Place} (ctl : d.ctl = .call entry args dests n) {o : ObjId}
    (used : (∃ y v ts, (y, v) ∈ args ∧ v.targets = some ts ∧ UsesState ts v.support o) ∨
      ∃ q ∈ dests, q.root = .state o) :
    (o ∈ d.st.holding ∧ Opened d.R { d.f with point := n }) ∨ Names d.m.trace d.f o := by
  obtain ⟨⟨k, point, edge⟩, plain⟩ := call_edge d ctl
  rcases ordinary_uses d tin ctl used with ⟨held, fn, j, b, x, here, body, label⟩ | named
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (here.symm.trans d.point))
    obtain rfl := Option.some.inj (body.symm.trans d.body)
    refine .inl ⟨held, d.fn, k, d.b, x, point, d.body, label_step d edge label ?_ ?_⟩
    · intro y p gs mem
      cases plain _ mem
    · intro y mem
      cases plain _ mem
  · exact .inr named

private theorem ordinary_leaves (H : AtomicStackHolds) {callers : List (Frame P)}
    (frames : d.st.frames = d.f :: callers) (tin : TrackedIn d.toRowRun) :
    RowLeaves d.R d.m d.strand d.st d.f callers d.store d.events d.ctl where
  names _ named := ordinary_names d named
  ends _ ctl := ordinary_ends d H frames ctl
  uses _ _ _ _ ctl _ used := ordinary_uses d tin ctl used
  calls _ _ _ _ ctl _ used := ordinary_calls d tin ctl used
  hosts _ _ _ _ _ _ ctl _ used := ordinary_host d tin ctl used
  starts _ _ _ _ _ ctl := by
    have passed := StackOrder.arguments d
    rw [ctl] at passed
    exact passed

end Ordinary

section Transfer

/-- A transfer binds the entry target only of a reference parameter. -/
private theorem entry_param (d : SelfTransfer.TransferRow P Ty) {y : String} {ts : List Place}
    {base : RefSupport}
    (mem : RowEvent.refBind (.binding d.act (entryName y)) ts base ∈ d.es) :
    ∃ (i : Nat) (x : String) (t : Ty), d.c.body.params[i]? = some (x, t, BindMode.ref) ∧
      entryName x = entryName y := by
  have bound : entryName y ∈ d.c.body.boundNames := by
    apply Classical.byContradiction
    intro free
    have outside : ∀ a ∈ RowEvent.accesses d.es, a.kind ≠ .read →
        ¬ a.place.root = .binding d.act (entryName y) := by
      intro a ha _ root
      rcases d.shape ha with ⟨_, j, place⟩ | ⟨_, z, hz, place⟩
      · rw [place] at root
        exact entry_ne_argument y j (Root.binding.inj root).2.symm
      · rw [place] at root
        exact free ((Root.binding.inj root).2 ▸ hz)
    exact (ExitSeparate.row_apart (Z := fun r => r = .binding d.act (entryName y)) d.run outside).2 _ mem rfl
  rcases List.mem_append.mp bound with param | entry
  · obtain ⟨⟨z, t, mode⟩, hp, eq⟩ := List.mem_map.mp param
    change z = entryName y at eq
    have user := d.names z t mode hp
    rw [eq, Creation.entry_machine] at user
    cases user
  · obtain ⟨⟨z, t, mode⟩, hp, eq⟩ := List.mem_map.mp entry
    obtain ⟨hp, isRef⟩ := List.mem_filter.mp hp
    cases mode with
    | own => simp at isRef
    | ref =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      exact ⟨i, z, t, hi, eq⟩

end Transfer

variable {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {callers : List (Frame P)} {u : Store} {es : List RowEvent} {ctl : Control P}

/-- Where the states the running frame uses come from, at the start of its row. -/
theorem tracked_in (H : AtomicStackHolds) {K : Machine P → Prop} (reach : R.ReachedWith K m)
    (run : RunningFrame R.code R.env m s st f) (stack : st.frames = f :: callers) :
    trackedFrame R m.store m.trace st.holding f := by
  have ready := FrameSteps.ready (stateTracking H stateOriginsLanding R) reach run.2.1
    (List.mem_of_find?_eq_some run.2.2.1)
  obtain ⟨_, k⟩ := (ready.running run.2.2.2.2.1).mem f (by rw [stack]; exact List.mem_cons_self)
  exact k

/-- What the row of a running frame leaves, a self transfer's included. -/
theorem row_leaves (H : AtomicStackHolds) {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u es ctl) :
    RowLeaves R m s st f callers u es ctl := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b, body, hi, hn, rfl⟩ := nodeAt?_some hat
  have tin := tracked_in H reach run stack fn j b a point body (Realized.stateAt_of body hi)
  cases tr : node.transfers with
  | false =>
    obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    let d : RowWhole C P Ty := StepRow.whole
      { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
        store := u, events := es, ctl, runs := reach.bare, running := run, point, body
        atNode := hn, ordinary := tr, state := Realized.stateAt_of body hi
        out := Realized.outAt_of (R := R) body (pass.atNode lt).after, result := res }
    exact ordinary_leaves d H stack tin
  | true =>
    have single := SelfTransfer.singleton reach.1.2.2.2.1 body hn formed tr
    have checked := acts
    simp only [stepActs, Bool.and_eq_true] at checked
    have control := checked.2
    unfold controlMatches at control
    generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    cases ctl <;> try simp [single] at control
    case create kind walk value dest n => cases kind <;> simp at control
    case scopeExit => simp [Ev.goesOn, Ev.endsStep] at control
    case goto n =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro o named
        rcases named with ⟨y, k, ts, base, last, sel⟩ | saved
        · have recorded := last
          rw [RowKept.trace_after _ (recording reach)] at recorded
          rcases bound_or_old _ _ recorded with new | old
          · obtain ⟨ev, hev, eq⟩ := List.mem_map.mp new
            cases ev with
            | access => cases eq
            | refBind r ts' b' =>
              simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at eq
              obtain ⟨root, _, _⟩ := eq
              rw [root] at hev
              let d := SelfTransfer.TransferRow.ofStep R s j reach.1 (recording reach) body tr single res
                acts leaves
              obtain ⟨i, x, t, param, same⟩ := entry_param d hev
              obtain ⟨h, temp, _, copy, refs⟩ := d.reference param
              obtain ⟨ts₂, ht⟩ := Option.isSome_iff_exists.mp refs
              obtain ⟨_, _, logged, _⟩ := recordedAfter reach run res (.binding f.act (entryName x)) h ts₂ copy ht
              rw [same, last] at logged
              simp only [Option.some.injEq, Prod.mk.injEq] at logged
              obtain ⟨_, targets, bases⟩ := logged
              rw [targets, bases] at sel
              rcases tin.2.1 i x t param o ⟨h, ts₂, temp, ht, sel⟩ with ⟨z, label, _⟩ | records
              · obtain ⟨_, open_after⟩ := closed_out (closed_of_formed reach.1.2.1 body) hn label
                unfold Node.openAfter at open_after
                rw [single] at open_after
                simp [Ev.openAfter] at open_after
              · exact .inl records
          · exact .inl ⟨y, k, ts, base, old, sel⟩
        · exact .inr saved
      · intro _ eq
        cases eq
      · intro _ _ _ _ eq
        cases eq
      · intro _ _ _ _ eq
        cases eq
      · intro _ _ _ _ _ _ eq
        cases eq
      · intro _ _ _ _ _ eq
        cases eq

/-! ## The instance -/

/-- The holding of the states a frame names, as a fact of the induction over
a run. It reads neither the store nor the frame's own point. -/
def heldTracking {K : Machine P → Prop} (H : AtomicStackHolds) (R : Realized C P Ty) :
    FrameSteps.Tracking R K where
  At _ t h g rest := NamesHeld R t h g rest
  Wait _ t h g rest := NamesHeld R t h g rest
  Closed := StateRuns.Closed R
  keep hk _ k := fun o named => k o (named.earlier (hk _ List.mem_cons_self).2)
  keepWait hk k := fun o named => k o (named.earlier (hk _ List.mem_cons_self).2)
  children _ k := k
  childrenWait _ k := k
  reheld _ _ below k := fun o named =>
    have ⟨_, x, hx, opened⟩ := k o named
    (closed_opened (below x hx) opened).elim
  closed := (stateTracking H stateOriginsLanding R).closed
  initial _ := by
    rintro o (⟨x, k, ts, base, last, uses⟩ | ⟨_, mem, _⟩)
    · obtain ⟨y, v, root, arg, ht, rfl⟩ := StartState.last_argument last
      have get := Machine.start_arg (record := true) arg
      exact absurd uses (StateRuns.start_uses_none get ht o)
    · exact absurd mem List.not_mem_nil
  landing {m s st f callers u es ctl} reach run stack res idle input := by
    have leaves := row_leaves H reach run stack res
    have kept : NamesHeld R (m.afterRow s u es).trace st.holding f callers :=
      fun o named => input o (leaves.names o named)
    have lands := (stateTracking H stateOriginsLanding R).landing reach run stack res idle
      (tracked_in H reach run stack)
    cases ctl
    case atomicBegin o hd n =>
      have empty := idle o hd n rfl
      have unnamed : ∀ o', ¬ Names (m.afterRow s u es).trace f o' := by
        intro o' named
        have held := (kept o' named).1
        rw [empty] at held
        cases held
      exact ⟨fun o' named => (unnamed o' named).elim, fun o' named => (unnamed o' named).elim⟩
    case atomicEnd n =>
      intro o named
      obtain ⟨_, x, hx, opened⟩ := kept o named
      exact (closed_opened (leaves.ends n rfl x hx) opened).elim
    all_goals first
      | exact kept
      | exact ⟨kept, kept⟩
      | exact True.intro
      | exact False.elim lands
  call {m s st f callers u es entry n args dests N} reach run stack res input _ _ passed _ := by
    intro o named
    have origin := (row_leaves H reach run stack res).calls entry args dests n rfl o (by
      rcases named with ⟨x, k, ts, base, last, sel⟩ | saved
      · obtain ⟨v, mem, ht, hb⟩ := passed _ k ts base last
        exact .inl ⟨_, v, ts, mem, ht, by rw [hb]; exact sel⟩
      · exact .inr saved)
    rcases origin with ⟨held, opened⟩ | older
    · exact ⟨held, _, List.mem_cons_self, opened⟩
    · obtain ⟨held, x, hx, opened⟩ := input o older
      exact ⟨held, x, List.mem_cons_of_mem _ hx, opened⟩
  start {m s st f callers u es entry n args dest walk N} reach run stack res _ _ _ passed := by
    rintro o (⟨x, k, ts, base, last, _⟩ | ⟨_, mem, _⟩)
    · obtain ⟨v, mem, ht, _⟩ := passed _ k ts base last
      have owned := (row_leaves H reach run stack res).starts entry args dest n walk rfl _ mem
      rw [show v.targets = none from owned] at ht
      cases ht
    · exact absurd mem List.not_mem_nil

/-- Every frame of a strand names only states the strand holds. -/
theorem named_held (H : AtomicStackHolds) {K : Machine P → Prop} (reach : R.ReachedWith K m) (live : m.ended = none)
    (hs : m.strand? s = some st) : ∀ g ∈ st.frames, ∀ o, Names m.trace g o → o ∈ st.holding := by
  intro g hg o named
  have ready := FrameSteps.ready (heldTracking H R) reach live (List.mem_of_find?_eq_some hs)
  obtain ⟨holding, atomic, _⟩ := H C P Ty R m s st reach live hs
  unfold FrameSteps.Ready at ready
  cases mode : st.mode with
  | run =>
    simp only [mode] at ready
    obtain ⟨_, k⟩ := ready.mem g hg
    exact ((show NamesHeld R _ _ _ _ from k) o named).1
  | joining ids cells p =>
    simp only [mode] at ready
    cases hfs : st.frames with
    | nil => rw [hfs] at hg; cases hg
    | cons top rest =>
      rw [hfs] at hg ready
      rcases List.mem_cons.mp hg with rfl | below
      · exact ((show NamesHeld R _ _ _ _ from ready.2.2) o named).1
      · obtain ⟨_, k⟩ := ready.2.1.mem g (List.mem_cons_of_mem _ below)
        exact ((show NamesHeld R _ _ _ _ from k) o named).1
  | atomic o' hd seen p =>
    have empty := atomic o' hd seen p mode
    simp only [mode] at ready
    rw [empty] at holding ⊢
    have closed := closed_stack (R := R) _ holding
    cases hfs : st.frames with
    | nil => rw [hfs] at hg; cases hg
    | cons top rest =>
      rw [hfs] at hg ready closed
      rcases List.mem_cons.mp hg with rfl | below
      · exact ((show NamesHeld R _ _ _ _ from ready.2.2) o named).1
      · obtain ⟨_, k⟩ := (ready.2.1.2.reheld [] fun x hx => closed x (List.mem_cons_of_mem _ hx)).mem g below
        exact ((show NamesHeld R _ _ _ _ from k) o named).1
  | host k' dest writes p produced =>
    simp only [mode] at ready
    obtain ⟨_, k⟩ := ready.2.mem g hg
    exact ((show NamesHeld R _ _ _ _ from k) o named).1

/-- A place a row's call to the host names is in no state but one the strand
holds. -/
theorem host_held (H : AtomicStackHolds) (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) {name : String} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {n : P} (res : R.result m st f = .ok u es (.host name args waits dest writes n)) :
    ∀ q ∈ dest :: writes, stateHeld st.holding q.root := by
  intro q hq
  cases root : q.root with
  | state o =>
    show o ∈ st.holding
    rcases (row_leaves H reach run stack res).hosts _ _ _ _ _ _ rfl o ⟨q, hq, root⟩ with ⟨held, _⟩ | named
    · exact held
    · exact named_held H reach run.2.1 run.2.2.1 f (by rw [stack]; exact List.mem_cons_self) o named
  | _ => exact True.intro

/-- Nor is a place the call a strand waits for the host at names. -/
theorem waiting_held (H : AtomicStackHolds) (reach : R.Reached m) (mem : st ∈ m.strands) {k : Nat}
    {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : st.mode = .host k dest writes next produced) :
    ∀ q ∈ dest :: writes, stateHeld st.holding q.root := by
  obtain ⟨m₀, _, s, x, f, callers, store, evs, name, args, d, ws, n, out, made, step, path, eq, _⟩ :=
    HostCalls.hostCall_made reach.1 reach.2.2.1 mem ⟨_, _, _, _, _, mode⟩
  subst eq
  have same : (Mode.host (m₀.counts f.origin).hostCalls d ws n out : Mode P) = .host k dest writes next produced :=
    mode
  cases same
  exact host_held (st := x) (f := f) H (reach.earlier made.running.1 (.step _ _ _ (.strand _) step path)) made.running
    made.frames made.row

/-- The place a strand waits for the host's outcome at is in no state but one
the strand holds. -/
theorem awaited_held (H : AtomicStackHolds) (reach : R.Reached m) (mem : st ∈ m.strands) :
    ∀ d ∈ st.awaited, stateHeld st.holding d.root := by
  intro q hq
  cases mode : st.mode with
  | host k dest writes next produced =>
    unfold Strand.awaited at hq
    rw [mode] at hq
    rw [List.mem_singleton.mp hq]
    exact waiting_held H reach mem mode dest List.mem_cons_self
  | _ =>
    unfold Strand.awaited at hq
    rw [mode] at hq
    cases hq

end Kernel.StateHeld

namespace Kernel

/-- `AwaitedStatesHeld`, from what each strand's holding is accounted for by. -/
theorem awaitedStatesHeld : AwaitedStatesHeld :=
  fun _ _ _ _ _ _ _ _ _ reach _ found =>
    StateHeld.awaited_held atomicStackHolds reach (List.mem_of_find?_eq_some found)

open ExitFacts ExitHistory StateHeld

private theorem uses_held {ts : List Place} {support : RefSupport} {holding : List ObjId}
    (sel : ∀ o, UsesState ts support o → o ∈ holding) : rootsOf ts support (stateHeld holding) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · cases root : q.root with
    | state o => exact sel o (.inl (.inl ⟨q, hq, root⟩))
    | _ => exact True.intro
  · cases root : q.root with
    | state o =>
      rcases List.mem_append.mp hq with base | selector
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp base
        exact sel o (.inl (.inr ⟨b, Option.mem_toList.mp hb, root⟩))
      · exact sel o (.inr ⟨q, selector, root⟩)
    | _ => exact True.intro

/-- Block L4 (#1625): each running or waiting frame uses only its strand's
held states, from what each strand's holding is accounted for by. -/
theorem stateRootsHeld_of_holding : AtomicStackHolds → StateRootsHeld := by
  intro H C P Ty _ _ R _ m s st reach live hs f hf
  have named := named_held H reach live hs f hf
  refine ⟨?_, ?_⟩
  · intro d hd
    cases root : d.root with
    | state o => exact named o (.inr ⟨d, hd, root⟩)
    | _ => exact True.intro
  intro fn j b a point body state
  have origins := frameStateOrigins H C P Ty R m s st reach live hs f hf fn j b a point body state
  have from_origin : ∀ o, stateOrigin st.holding m.trace f.act b j o → o ∈ st.holding := by
    rintro o (⟨_, _, held⟩ | records)
    · exact held
    · exact named o (.inl records)
  refine ⟨?_, ?_⟩
  · intro h hh valid held ts get ht
    exact uses_held fun o sel => from_origin o (origins o (.inl ⟨h, hh, valid, held, ts, get, ht, sel⟩))
  · intro i x t param
    refine ⟨fun _ held ts get ht => ?_, fun held ts get ht => ?_⟩
    · obtain ⟨k, _, last, _⟩ := recordedAt reach _ held ts get ht
      exact uses_held fun o sel => named o (.inl ⟨x, k, ts, held.support, last, sel⟩)
    · exact uses_held fun o sel => from_origin o (origins o (.inr ⟨i, x, t, param, held, ts, get, ht, sel⟩))

/-- After the row of a node that begins and ends no atomic statement, the
running frame still uses only its strand's held states, now for the valid
references of the state after the node. -/
theorem output_states_held {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowWhole C P Ty)
    {callers : List (Frame P)} (frames : d.st.frames = d.f :: callers)
    (nb : ∀ y p gs, Ev.atomicBegin y p gs ∉ d.node.evs) (ne : ∀ y, Ev.atomicEnd y ∉ d.node.evs) :
    frameStatesHeld d.store d.st.holding d.f.act d.b d.output := by
  have H := atomicStackHolds
  have out := StateLanding.plain_kept d
    (tracked_in H d.reached d.running frames _ _ _ _ d.point d.body d.state) nb ne
  have named : ∀ o, entryRecords (StateLanding.after d) d.f.act d.b o → o ∈ d.st.holding := by
    rintro o ⟨x, k, ts, support, last, sel⟩
    exact named_held H d.reached d.running.2.1 d.running.2.2.1 d.f
      (by rw [frames]; exact List.mem_cons_self) o
      ((row_leaves H d.reached d.running frames d.ran).names o (.inl ⟨x, k, ts, support, last, sel⟩))
  refine ⟨fun h hh valid held ts get ht => uses_held fun o sel => ?_, fun i x t param =>
    ⟨fun _ held ts get ht => ?_, fun held ts get ht => uses_held fun o sel => ?_⟩⟩
  · rcases out.holders h hh valid o ⟨held, ts, get, ht, sel⟩ with entry | ⟨_, _, ⟨here, _⟩, _⟩
    · exact named o entry
    · exact here
  · obtain ⟨k, _, last, _⟩ := recordedAfter d.reached d.running d.ran _ held ts get ht
    exact uses_held fun o sel => named o ⟨x, k, ts, held.support, last, sel⟩
  · rcases out.temps i x t param o ⟨held, ts, get, ht, sel⟩ with ⟨_, _, here⟩ | entry
    · exact here
    · exact named o entry

/-- The frames of a stack below whose first no statement is open name no
object's state. -/
private theorem stack_unnamed {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {K : Machine P → Prop} {H : AtomicStackHolds} {u : Store} {t : History} {h : List ObjId} {s : StrandId} :
    ∀ fs : List (Frame P), FrameSteps.Stack (heldTracking (K := K) H R) u t h s fs →
      (∀ x ∈ fs.drop 1, StateRuns.Closed R x) → ∀ g ∈ fs, ∀ o, ¬ Names t g o := by
  intro fs
  induction fs with
  | nil => intro _ _ _ hg; cases hg
  | cons f rest ih =>
    intro k closed g hg o named
    simp only [FrameSteps.Stack] at k
    have closed : ∀ x ∈ rest, StateRuns.Closed R x := closed
    rcases List.mem_cons.mp hg with same | below
    · rw [same] at named
      obtain ⟨_, y, hy, opened⟩ := (show NamesHeld R t h f rest from k.1.2.2) o named
      exact closed_opened (closed y hy) opened
    · exact ih k.2 (fun y hy => closed y (List.mem_of_mem_drop hy)) g below o named

/-- Where the row of a running frame ends an atomic statement, nothing the
strand's frames still hold valid lies in an object's state: the statement that
ends was the only one open, its end leaves no valid reference reached through
its binding, and no entry target names a state. -/
theorem ended_unused {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowWhole C P Ty) {callers : List (Frame P)}
    (frames : d.st.frames = d.f :: callers) {n : P} (ctl : d.ctl = .atomicEnd n) :
    (∀ h ∈ d.output.holders, h.invalid = none → ∀ o, ¬ selectsState d.store d.f.act h.name o) ∧
      ∀ g ∈ callers, ∀ fn j b a, d.R.nodeOf g.point = some (fn, j) → d.R.prog[fn]? = some b →
        d.R.stateAt fn j = some a → ∀ h ∈ a.holders, h.invalid = none →
          ∀ o, ¬ selectsState d.m.store g.act h.name o := by
  have H := atomicStackHolds
  have leaves := row_leaves H d.reached d.running frames d.ran
  have closed := leaves.ends n ctl
  have ready := FrameSteps.ready (heldTracking H d.R) d.reached d.running.2.1
    (List.mem_of_find?_eq_some d.running.2.2.1)
  have unnamed : ∀ g ∈ d.st.frames, ∀ o, ¬ Names d.m.trace g o :=
    stack_unnamed _ (ready.running d.running.2.2.2.2.1) (by rw [frames]; exact closed)
  refine ⟨fun h hh valid o sel => ?_, fun g hg fn j b a point body state h hh valid o sel => ?_⟩
  · have control := ordinary_control d
    rw [ctl] at control
    obtain ⟨x, last⟩ := HoldingChanges.controlMatches_atomicEnd control
    have out := StateLanding.end_kept d H frames
      (tracked_in H d.reached d.running frames _ _ _ _ d.point d.body d.state) (Ev.mem_of_getLast? last)
    rcases out.holders h hh valid o sel with entry | ⟨_, no, _⟩
    · obtain ⟨y, k, ts, support, bound, uses⟩ := entry
      exact unnamed d.f (by rw [frames]; exact List.mem_cons_self) o
        (leaves.names o (.inl ⟨y, k, ts, support, bound, uses⟩))
    · exact no
  · have mem : g ∈ d.st.frames := by rw [frames]; exact List.mem_cons_of_mem _ hg
    rcases frameStateOrigins H C P Ty d.R d.m d.strand d.st d.reached d.running.2.1 d.running.2.2.1 g mem fn j b a
      point body state o (.inl ⟨h, hh, valid, sel⟩) with ⟨x, label, _⟩ | records
    · exact closed g hg fn j b x point body label
    · exact unnamed g mem o (.inl records)

/-- Block L4 (#1625): each running or waiting frame uses only its strand's
held states for its valid references, entry and argument selections and
saved destinations. -/
theorem stateRootsHeld : StateRootsHeld :=
  stateRootsHeld_of_holding atomicStackHolds

end Kernel
