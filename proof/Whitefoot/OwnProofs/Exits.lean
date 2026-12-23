import Whitefoot.OwnProofs.ExitHistory
import Whitefoot.OwnProofs.ExitQueue
import Whitefoot.OwnProofs.ExitStacks
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block E: a scope exit keeps the frame invariant

For the acting strand, `ScopeExitStepAgrees` uses `RowEventsAgreeShared`,
`edgeKeepsAgreement` and `SuspendedFramesAgree` with `exitStackOrigins` and
`scopeExitRecords`. `OtherExitStacksAgree` covers every other strand.
The scope end follows the row events and precedes the first pending release.

The machine after the step holds the row's store, the row's trace with one
`scopeEnd` event appended when the exit ends a binding, and the strand's frame
at the exit's successor with the exit's releases queued. The running frame's
agreement is carried to the successor by the proved edge theorem, after the
`scopeEnd` event is shown to end no reference the output state still holds
valid, which `scopeExitRecords` gives. The waiting frames below it are carried
across the same event alike.

The theorem here takes no premise on the run beyond the three statements it
names, and is of every program: the machine after the step is read through
the strand's identity, not through a run of one strand.
-/

namespace Kernel
namespace ScopeExit

open ExitFacts

section Machines
variable {P : Type}

private theorem mapped (t : Strand P) (x : StrandId) (xs : List (Strand P)) :
    (xs.map fun a => if a.id == t.id then t else a).find? (·.id == x) =
      (xs.find? (·.id == x)).map (fun a => if x = t.id then t else a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, ih]
    by_cases same : a.id = t.id
    · by_cases hit : t.id = x
      · simp [same, hit]
      · have miss : (t.id == x) = false := by simp [hit]
        simp [same, miss]
    · by_cases hit : a.id = x
      · subst x; simp [same]
      · have miss : (a.id == x) = false := by simp [hit]
        simp [same, miss]

/-- The strand a machine finds by an identity after one strand was replaced. -/
theorem strand?_commit_set (M : Machine P) (X : Strand P) (e : List Effect) (t : StrandId) :
    (commit (M.setStrand X) e).strand? t = (M.strand? t).map (fun a => if t = X.id then X else a) :=
  mapped X t M.strands

theorem commit_setStrand_store (M : Machine P) (X : Strand P) (e : List Effect) :
    (commit (M.setStrand X) e).store = M.store := rfl

theorem commit_setStrand_record (M : Machine P) (X : Strand P) (e : List Effect) :
    (commit (M.setStrand X) e).record = M.record := rfl

theorem commit_setStrand_trace (M : Machine P) (X : Strand P) (e : List Effect) :
    (commit (M.setStrand X) e).trace = M.trace := rfl

/-- Ending bindings appends one event to a recording machine's trace. -/
theorem emit_scopeEnd_trace (A : Machine P) (t : StrandId) (es : List Root) (hr : A.record = true) :
    (A.emit t [.scopeEnd es]).trace = A.trace.push ⟨t, .scopeEnd es, A.originOf t, false⟩ := by
  unfold Machine.emit
  simp only [hr, ↓reduceIte]
  apply Array.ext'
  simp

theorem sel_strands (A : Machine P) (t : StrandId) (es : List Root) :
    (if es.isEmpty = true then A else A.emit t [.scopeEnd es]).strands = A.strands := by
  split
  · rfl
  · exact Machine.emit_strands ..

theorem sel_store (A : Machine P) (t : StrandId) (es : List Root) :
    (if es.isEmpty = true then A else A.emit t [.scopeEnd es]).store = A.store := by
  split
  · rfl
  · exact Machine.emit_store ..

theorem sel_record (A : Machine P) (t : StrandId) (es : List Root) :
    (if es.isEmpty = true then A else A.emit t [.scopeEnd es]).record = A.record := by
  split
  · rfl
  · exact Machine.emit_record ..

theorem sel_strand? (A : Machine P) (t : StrandId) (es : List Root) (s : StrandId) :
    (if es.isEmpty = true then A else A.emit t [.scopeEnd es]).strand? s = A.strand? s := by
  unfold Machine.strand?
  rw [sel_strands]

theorem afterRow_strand? (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent)
    (t : StrandId) : (m.afterRow s store evs).strand? t = m.strand? t := by
  unfold Machine.strand?
  rw [Machine.afterRow_strands]

/-- The trace after a scope exit's optional event extends the row's by that
event. -/
theorem sel_trace (A : Machine P) (t : StrandId) (es : List Root) (hr : A.record = true) :
    (if es.isEmpty = true then A else A.emit t [.scopeEnd es]).trace = A.trace ∨
      ∃ e : Event, e.kind = .scopeEnd es ∧
        (if es.isEmpty = true then A else A.emit t [.scopeEnd es]).trace = A.trace.push e := by
  by_cases h : es.isEmpty = true
  · left
    simp [h]
  · right
    refine ⟨⟨t, .scopeEnd es, A.originOf t, false⟩, rfl, ?_⟩
    simp only [h]
    exact emit_scopeEnd_trace A t es hr

end Machines

/-! ## What the control leaves of the machine -/

section Control
variable {P : Type}

theorem pendingPlaces_exit (rs : List (Place × (Owned → List ObjId))) (g : Place → Place) :
    pendingPlaces ((rs.map fun (p, w) => (g p, w)).map fun (p, w) => Pending.release p w) =
      rs.map fun (p, _) => g p := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, w⟩ := x
    exact congrArg (List.cons (g p)) ih

/-- What `applyControl` makes of a scope exit: the strand's frame at the
successor with the releases queued behind its own, and the machine with the
event that ends the bindings appended when there are some. -/
theorem applyControl_scopeExit {env : Env} {M m'' : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {es : List Root} {rs : List (Place × (Owned → List ObjId))} {n : P}
    {accs : List Access} {eff e : List Effect}
    (hac : applyControl env M st f callers (.scopeExit es rs n) accs eff = .next m'' e) :
    ∃ X : Strand P,
      m'' = (if es.isEmpty = true then M else M.emit st.id [.scopeEnd es]).setStrand X ∧
      X.id = st.id ∧ X.frames = { f with point := n } :: callers ∧
      X.pending = st.pending ++
        (rs.map fun (p, w) => (st.reached p, w)).map (fun (p, w) => Pending.release p w) ∧
      X.mode = st.mode := by
  simp only [applyControl] at hac
  split at hac
  · cases hac
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  · cases hac

end Control

/-! ## The node a scope exit goes on at -/

section Node
variable {P Ty : Type} [DecidableEq Ty]

/-- The control of a scope exit goes on at a successor or the loop head of
its node. -/
theorem next_of_scopeExit {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {st0 : AState Ty} {node : Node Ty}
    {u : Store} {act : ActId} {es : List Root} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (hn : c.body.nodes[c.node]? = some node)
    (hc : controlMatches c fn prog nodeOf val st0 node.evs u act (.scopeExit es rs n) = true) :
    ∃ k, nodeOf n = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
  unfold controlMatches at hc
  generalize nodeReleases c st0 node.evs = z at hc
  obtain ⟨rels, ends⟩ := z
  simp only [hn, Option.map_some, Option.getD_some] at hc
  have hx := (Bool.and_eq_true_iff.mp hc).2
  cases hp : nodeOf n with
  | none => simp [hp] at hx
  | some y =>
    obtain ⟨g, k⟩ := y
    simp only [hp, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hx
    obtain ⟨rfl, follows⟩ := hx
    exact ⟨k, rfl, follows⟩

end Node

/-! ## An event that ends bindings misses every reference still valid -/

section Trace
variable {Ty : Type} [DecidableEq Ty]

/-- Ending bindings that none of a reference's targets, base or selecting key
sets is rooted at leaves it valid. -/
theorem scopeEnd_misses {ends : List Root} {ts : List Place} {base : RefSupport}
    (h : ExitFacts.rootsOf ts base (· ∉ ends)) :
    ts.any (invalidates machineRel (.scopeEnd ends)) = false ∧
      base.endedBy (.scopeEnd ends) = false := by
  refine ⟨List.any_eq_false.mpr ?_, ?_⟩
  · intro q hq
    have hq' : q.root ∉ ends := h.1 q hq
    first
      | simp [invalidates, machineRel, hq']
      | (intro hh
         simp only [invalidates, machineRel, List.any_eq_true, beq_iff_eq] at hh
         obtain ⟨x, hx, hqx⟩ := hh
         exact hq' (by rw [hqx]; exact hx))
  · show base.places.any (rangePathEnds (InvEv.scopeEnd ends)) = false
    apply List.any_eq_false.mpr
    intro q hq hh
    have hq' : q.root ∉ ends := h.2 q hq
    simp [rangePathEnds, invalidates, rangePathRel] at hh
    first
      | exact hq' hh
      | (obtain ⟨x, hx, hqx⟩ := hh
         exact hq' (by rw [hqx]; exact hx))

/-- A frame agrees with the state after an event that ends bindings none of
the state's valid references names, which `records` says of the trace the
event extends. -/
theorem frameAgrees_push {tc : TypeCells Ty} {val : Valuation} {store : Store} {trace : History}
    {rootTy : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place}
    {a : AState Ty} (ev : Event) (ends : List Root) (he : ev.kind = .scopeEnd ends)
    (hrec : ExitFacts.records store trace act a (· ∉ ends))
    (h : frameAgrees tc val store trace rootTy b act holes releasing a = true) :
    frameAgrees tc val store (trace.push ev) rootTy b act holes releasing a = true := by
  unfold frameAgrees at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, List.all_eq_true.mpr ?_⟩
  intro x hx
  have hr := List.all_eq_true.mp h.2 x hx
  cases hinv : x.invalid with
  | some _ => simp
  | none =>
    obtain ⟨hallow, hall⟩ := hrec x hx hinv
    simp only [hinv, Option.isSome_none, Bool.false_or] at hr ⊢
    cases hroot : store.root? (.binding act x.name) with
    | none => simp [hroot] at hr
    | some held =>
      cases hts : held.targets with
      | none => simp [hroot, hts] at hr
      | some ts =>
        simp only [hroot, hts, Bool.and_eq_true] at hr ⊢
        obtain ⟨⟨i, _, hb, _⟩, hroots⟩ := hall held ts hroot hts
        refine ⟨⟨hr.1.1, ?_⟩, hr.2⟩
        apply Creation.valid_push hb hr.1.2 ev
        · simp [Creation.last_push, he]
        · intro v hv'
          have hinv' : invEvOf (fun _ => none) ev = some (InvEv.scopeEnd ends) := by
            simp [invEvOf, he]
          rw [hinv'] at hv'
          obtain rfl := Option.some.inj hv'
          obtain ⟨m1, m2⟩ := scopeEnd_misses hroots
          refine ⟨m1, m2, ?_⟩
          show ends.contains (Root.binding act x.name) = false
          cases hc : ends.contains (Root.binding act x.name) with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc) hallow

end Trace

/-! ## The frames that wait across the same event -/

section Waiting
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

omit [Code C P] in
theorem waitsHeldAt_store {R : Realized C P Ty} {x y : Machine P} {g above : Frame P}
    (hs : y.store = x.store) : R.WaitsHeldAt y g above ↔ R.WaitsHeldAt x g above := by
  unfold Realized.WaitsHeldAt
  rw [hs] <;> exact Iff.rfl

omit [Code C P] in
/-- The pending places of a waiting frame read only the store. -/
theorem pendingHeld_store {R : Realized C P Ty} {x y : Machine P} {g above : Frame P}
    {rest : List (Frame P)} {holes : List Place} (hs : y.store = x.store) :
    R.PendingHeld y g rest holes above ↔ R.PendingHeld x g rest holes above := by
  unfold Realized.PendingHeld
  rw [hs] <;> exact Iff.rfl

omit [Code C P] in
/-- The frames that wait agree after an event that ends bindings none of
their valid references names, at a machine with the same store and the
valuation of the first. -/
theorem suspendedAgree_extend {R : Realized C P Ty} {x y : Machine P} {frames : List (Frame P)}
    {store : Store} {ends : List Root} (hs : y.store = store) (hxs : x.store = store)
    (hv : ∀ g, R.val y g = R.val x g)
    (ht : y.trace = x.trace ∨ ∃ e : Event, e.kind = .scopeEnd ends ∧ y.trace = x.trace.push e) :
    ∀ (callers : List (Frame P)),
      (∀ g ∈ callers, ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
        R.stateAt fn j = some a → ExitFacts.records store x.trace g.act a (· ∉ ends)) →
      ∀ (holes : List Place) (above : Frame P),
        R.SuspendedAgree x frames holes above callers → R.SuspendedAgree y frames holes above callers := by
  intro callers
  induction callers with
  | nil => intro _ holes above h; exact h
  | cons g rest ih =>
    intro hrec holes above h
    simp only [Realized.SuspendedAgree] at h ⊢
    refine ⟨?_, (waitsHeldAt_store (hs.trans hxs.symm)).mpr h.2.1,
      (pendingHeld_store (hs.trans hxs.symm)).mpr h.2.2.1,
      ih (fun g' hg' => hrec g' (List.mem_cons_of_mem _ hg')) _ g h.2.2.2⟩
    obtain ⟨fn, j, b, a, hn, hb, ha, hag⟩ := h.1
    refine ⟨fn, j, b, a, hn, hb, ha, ?_⟩
    rw [hv g, hs]
    rw [hxs] at hag
    rcases ht with ht | ⟨e, he, ht⟩
    · rw [ht]
      exact hag
    · rw [ht]
      exact frameAgrees_push e ends he (hrec g List.mem_cons_self fn j b a hn hb ha) hag

end Waiting

/-! ## The machine a scope exit leaves -/

section After
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The machine a realized scope exit leaves: the row's store; the row's trace,
with one event that ends the bindings appended when there are some; the
record kept; and its strand's one frame at the successor with the exit's
releases queued, found by the strand's identity. -/
theorem scopeExit_after {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {es : List Root} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.scopeExit es rs n))
    (hred : st.redirect = []) :
    ∃ X : Strand P, X.id = s ∧ X.mode = .run ∧ X.frames = { f with point := n } :: callers ∧
      pendingPlaces X.pending = rs.map (·.1) ∧ m'.strand? s = some X ∧ m'.store = store ∧
      m'.record = m.record ∧
      (m'.trace = (m.afterRow s store evs).trace ∨
        ∃ e : Event, e.kind = .scopeEnd es ∧ m'.trace = (m.afterRow s store evs).trace.push e) := by
  obtain ⟨m'', e, hac, hm'⟩ := rowStep_of_stepFrom hfrom hp hm hfr hres
  obtain ⟨X, hX, hid, hfrX, hpend, hmode⟩ := applyControl_scopeExit hac
  have hs : st.id = s := strand?_id hfrom.2.2.1
  have hst : m.strand? s = some st := hfrom.2.2.1
  have hrec : m.record = true := hfrom.2.1.1
  have hArec : (m.afterRow s store evs).record = true :=
    (Machine.afterRow_record m s store evs).trans hrec
  have hXs : X.id = s := hid.trans hs
  rw [hX] at hm'
  refine ⟨X, hXs, hmode.trans hm, hfrX, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpend]
    have h0 : ({ st with steps := st.steps + 1, frames := f :: callers } : Strand P).pending = [] := hp
    have hred0 : ({ st with steps := st.steps + 1, frames := f :: callers } : Strand P).redirect = [] := hred
    rw [h0, List.nil_append, pendingPlaces_exit]
    apply List.map_congr_left
    intro x _
    obtain ⟨p, w⟩ := x
    exact Strand.reached_nil hred0 p
  · rw [hm', strand?_commit_set, sel_strand?, afterRow_strand?, hst]
    show some (if s = X.id then X else st) = some X
    simp [hXs]
  · rw [hm', commit_setStrand_store, sel_store, Machine.afterRow_store]
  · rw [hm', commit_setStrand_record, sel_record, Machine.afterRow_record]
  · rw [hm', commit_setStrand_trace]
    exact sel_trace _ _ _ hArec

end After

end ScopeExit

/-- `ScopeExitStepAgrees` from the row's agreement after its events
(`RowEventsAgreeShared`), the waiting frames' (`SuspendedFramesAgree`) and the
other strands' (`OtherExitStacksAgree`). The running frame is carried across
the event that ends the exit's bindings by `scopeExitRecords` and to the
successor by `edgeKeepsAgreement`; its stack by `exitStackOrigins` has no
redirect, so the exit's releases are the places the strand owes. No machine
before the step, and not the one after it, is assumed to agree: the step's
own source is all the statement gives. -/
theorem scopeExitStepAgrees_of_obligations
    (row : RowEventsAgreeShared) (waiting : SuspendedFramesAgree) (other : OtherExitStacksAgree) :
    ScopeExitStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs es rs n hfrom hp hm hfr hres
  have real := hfrom.1.1
  have reach := hfrom.1.2.2.1
  have step := hfrom.2.2.2.1
  have hst := hfrom.2.2.1
  have hag := hfrom.2.1
  obtain ⟨_, _, hss⟩ := stepBy_next step
  have hend := (stepStrand_next_shape hss).1
  have run : RunningFrame R.code R.env m s st f := ⟨reach, hend, hst, hp, hm, callers, hfr⟩
  have hred : st.redirect = [] := (exitStackOrigins C P Ty R m s st hfrom.1 hend hst).1
  have stack := hag.2 hend s st hst
  rw [Strand.awaited_run hm, hp] at stack
  have both : R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f callers := by
    rw [hfr] at stack ⊢
    exact stack
  have hw : (R.valuedAt m).SuspendedAgree (m.afterRow s store evs) st.frames [] f callers :=
    waiting C P Ty R m s st f callers store evs (.scopeExit es rs n) hfrom.1 run hfr both.1 both.2 hfrom.2.2.2.2.2 hres
  obtain ⟨fn, j, b, a, hj, hb, ha, before⟩ := both.1
  obtain ⟨g, i, hg, hz⟩ := realizes_at real run
  rw [hj] at hg
  obtain ⟨eg, ei⟩ := Prod.mk.inj (Option.some.inj hg)
  subst g i
  have res := hres
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, input, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed real.2.1 hat
  obtain ⟨b', hb', hi, hn, rfl⟩ := nodeAt?_some hat
  rw [hb] at hb'
  cases hb'
  rw [Realized.ins_of_stateAt hb ha] at hi
  cases hi
  simp only [stepActs, Bool.and_eq_true] at acts
  have ordinary : node.transfers = false := by
    cases ht : node.transfers with
    | false => rfl
    | true =>
      have single := SelfTransfer.singleton real.2.2.2.1 hb hn formed ht
      have control := acts.2
      simp [controlMatches, single, nodeReleases, nodeReleasesFrom, Ev.goesOn, Ev.endsStep] at control
  obtain ⟨k, hk, hedge⟩ := ScopeExit.next_of_scopeExit hn acts.2
  have hlt := ExitHistory.edge_lt (R := R) real.2.1 hb hn hedge
  obtain ⟨extra, pass⟩ := Joins.final_pass real.1 real.2.1 hb
  have hjlt := (List.getElem?_eq_some_iff.mp hn).1
  obtain ⟨o, ho⟩ : ∃ o, R.outAt fn j = some o :=
    ⟨_, Realized.outAt_of (R := R) hb (pass.atNode hjlt).after⟩
  obtain ⟨a', ha'⟩ : ∃ a', R.stateAt fn k = some a' :=
    ⟨_, Realized.stateAt_of (R := R) hb (pass.atNode hlt).before⟩
  have recs : ExitFacts.records store (m.afterRow s store evs).trace f.act o (· ∉ es) ∧
      ∀ g ∈ callers, ExitFacts.atFrame R g fun _ a =>
        ExitFacts.records store (m.afterRow s store evs).trace g.act a (· ∉ es) :=
    scopeExitRecords C P Ty R m s st f callers fn j o store evs es rs n hfrom.1 run hfr hj ho hres
  have aft : frameAgrees R.tc (R.val m f) store (m.afterRow s store evs).trace
      (R.rootTy st.frames store) b f.act [] (rs.map (·.1)) o = true :=
    row C P Ty R m s st f fn j b node a o store evs (.scopeExit es rs n) hfrom.1 run hj hb hn ordinary ha ho
      before (Realized.shares_of_running hfrom.2.2.2.2.1 run hj hb ha) hfrom.2.2.2.2.2 hres
  obtain ⟨X, hXid, hXmode, hXfr, hXpend, hnew, hstore, hrecord, hext⟩ :=
    ScopeExit.scopeExit_after hfrom hp hm hfr hres hred
  have agreeO : frameAgrees R.tc (R.val m f) store m'.trace (R.rootTy st.frames store) b f.act []
      (rs.map (·.1)) o = true := by
    rcases hext with h | ⟨ev, hev, h⟩
    · rw [h]
      exact aft
    · rw [h]
      exact ScopeExit.frameAgrees_push ev es hev recs.1 aft
  have carried : CapturesCarried R.tc (reboundAt b k) a' (R.val m f) (R.val m' { f with point := n })
      store f.act := by
    have hc := (capturesKept_step real m m' s s s st X f { f with point := n } reach step hst
      (by rw [hfr]; exact List.mem_cons_self) hnew rfl).1 callers hXfr fn k b a' hk hb
      (Realized.ins_of_stateAt hb ha')
    rw [hstore] at hc
    exact hc.1
  have edgeRes := edgeKeepsAgreement C P Ty R fn j k b node o a' (R.val m f)
    (R.val m' { f with point := n }) store m'.trace (R.rootTy st.frames store) f.act []
    (rs.map (·.1)) real.1 real.2.1 hb hn hedge ho ha' carried agreeO
  have hrt : R.rootTy ({ f with point := n } :: callers) = R.rootTy st.frames := by
    rw [hfr]
    exact stackRootTy_point hj hk
  refine ⟨hrecord.trans hag.1, ?_⟩
  intro hend' t x hx
  by_cases hts : t = s
  · rw [hts] at hx
    have hxX : x = X := Option.some.inj (hx.symm.trans hnew)
    subst hxX
    have idle : x.awaited = [] := Strand.awaited_run hXmode
    rw [hXfr, hXpend, idle]
    change R.FrameAgreesAt m' ({ f with point := n } :: callers) { f with point := n } []
        (rs.map (·.1)) ∧
      R.SuspendedAgree m' ({ f with point := n } :: callers) [] { f with point := n } callers
    constructor
    · refine ⟨fn, k, b, a', hk, hb, ha', ?_⟩
      rw [hstore, hrt]
      exact edgeRes
    · apply (suspendedAgree_after (R := R) real reach step hst hfr hnew hXfr
        ({ f with point := n } :: callers) []).mp
      have hrest : (R.valuedAt m).SuspendedAgree m' st.frames [] f callers :=
        ScopeExit.suspendedAgree_extend (R := R.valuedAt m) (x := m.afterRow s store evs) (y := m')
          (frames := st.frames) (store := store) (ends := es) hstore (Machine.afterRow_store m s store evs)
          (fun _ => rfl) hext callers (fun g hg => recs.2 g hg) [] f hw
      have above := (suspendedAgree_point (R := R.valuedAt m) (m := m') (frames := st.frames)
        hj hk [] callers).mpr hrest
      exact Creation.stack_types (R := R.valuedAt m) (fs := st.frames) hrt [] { f with point := n }
        callers above
  · exact other C P Ty R m m' s st f callers store evs es rs n hfrom hp hm hfr hres hend' t x hts hx

end Kernel
