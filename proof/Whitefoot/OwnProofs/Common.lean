import Whitefoot.OwnStatements
import Whitefoot.Determinism
import Whitefoot.OwnProofs.NodeAcceptance

/-!
# What the proofs of part L4 share

Lemmas each block of part L4's proofs reads: an invariant of every machine a
run reaches, proved one step at a time from the start (`reaches_invariant`);
the controls a realized step ends with (`Control.realizable`, and
`Control.concurrent` for a start or a join), the only ones `controlMatches`
admits; the parts of a realized step (`stepRealizes_ok`); the step clause
`RealizesProgram` gives at a running frame (`realizes_at`, `joins_at`); and
the analysis's state at a node (`Realized.stateAt_of`).
The store's and a row's lemmas are in `Store.lean`. Every machine a realized
run of a program that starts and joins no strand reaches has one strand, in
the mode that runs rows, each of whose frames is at a point of a node
(`reached_shape`); `OwnProofs/Strands.lean` gives the shape of every
strand of any realized run (`reached_strands`). The start's store holds only
the named constants' roots, which hold no handle (`storeHandles_start`); that
no step changes them is `ConstantsKept.lean`'s.
-/

namespace Kernel

section
variable {C P : Type}

/-- An invariant of every machine a run reaches from `m₀`: it holds of `m₀`,
and a step of any strand keeps it on every machine the run reaches. -/
theorem reaches_invariant [Code C P] {c : C} {env : Env} (Q : Machine P → Prop) {m₀ : Machine P}
    (h0 : Q m₀) (hstep : ∀ m m' s, Reaches c env m₀ m → Q m → stepBy c env m s = some m' → Q m')
    {m : Machine P} (h : Reaches c env m₀ m) : Q m := by
  have key : ∀ {m₁ m₂ : Machine P}, Reaches c env m₁ m₂ → Reaches c env m₀ m₁ → Q m₁ → Q m₂ := by
    intro m₁ m₂ hr
    induction hr with
    | refl m => exact fun _ hq => hq
    | step m m' m'' s hs _ ih => exact fun hr0 hq => ih (hr0.tail hs) (hstep m m' s hr0 hq hs)
  exact key h (Reaches.refl m₀) h0

/-- A value whose release does no work holds no handle. -/
theorem Owned.handles_nil_of_releaseWork {v : Owned} (h : v.releaseWork = false) : v.handles = [] := by
  unfold Owned.releaseWork at h
  cases hh : v.handles with
  | nil => rfl
  | cons o os => rw [hh] at h; simp at h

/-- A named constant's value does no work when released (`Code.consts_static`). -/
theorem Code.releaseWork_of_mem [Code C P] {c : C} {x : String} {v : Owned}
    (h : (x, v) ∈ Code.consts (P := P) c) : v.releaseWork = false := by
  have hs : (!v.releaseWork) = true := List.all_eq_true.mp (Code.consts_static (P := P) c) (x, v) h
  cases hr : v.releaseWork
  · rfl
  · rw [hr] at hs
    exact absurd hs (by decide)

/-- The start's store holds no handle: each of its roots is a named
constant's, whose value does no work when released (`Code.consts_static`). -/
theorem storeHandles_start [Code C P] (c : C) (record : Bool := true) :
    storeHandles (Machine.start c record : Machine P).store = [] := by
  have hs := Code.consts_static (P := P) c
  show ((Code.consts c).map
      (fun x => ((Root.constant x.1 : Root), (Held.owned x.2 : Held)))).flatMap (fun x => x.2.handleList) = []
  generalize Code.consts (P := P) c = l at hs ⊢
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hs
    have hr : a.2.releaseWork = false := by
      cases hr : a.2.releaseWork
      · rfl
      · have h1 := hs.1
        rw [hr] at h1
        exact absurd h1 (by decide)
    rw [List.map_cons, List.flatMap_cons, ih hs.2, List.append_nil]
    exact Owned.handles_nil_of_releaseWork hr

/-- A binding of the start's store holds nothing. -/
theorem Machine.start_root?_binding [Code C P] (c : C) (record : Bool := true) (a : ActId) (x : String) :
    (Machine.start c record : Machine P).store.root? (.binding a x) = none :=
  Machine.start_root?_none (fun _ e => by cases e)

/-- An object's state holds nothing at the start. -/
theorem Machine.start_root?_state [Code C P] (c : C) (record : Bool := true) (o : ObjId) :
    (Machine.start c record : Machine P).store.root? (.state o) = none :=
  Machine.start_root?_none (fun _ e => by cases e)

/-- Whether a control is one a realized step of a program that starts and
joins no strand ends with: going on at a node, leaving scopes, a call, a
return, or the creation of a shared object. -/
def Control.realizable : Control P → Bool
  | .goto _ => true
  | .scopeExit .. => true
  | .call .. => true
  | .ret _ => true
  | .create .shared .. => true
  | _ => false

/-- Whether a control starts or joins a strand [WAIT-3]. -/
def Control.concurrent : Control P → Bool
  | .start .. => true
  | .join _ => true
  | .joinOne .. => true
  | _ => false

end

section
variable {Ty : Type} [DecidableEq Ty]

/-- `controlMatches` admits only the controls a realized step ends with, and
those that start or join a strand. -/
theorem controlMatches_realizable {P : Type} {c : Ctx Ty} {fn : Nat} {prog : Program Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (h : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) :
    (ctl.realizable || ctl.concurrent) = true := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  cases ctl <;> (try cases ‹ObjKind›) <;> first | rfl | simp at h

/-- A defined step that realizes its node makes its node's accesses and
control (`stepActs`) and leaves what its node gives (`stepLeaves`), against
the node's context and the analysis's state on entry to it (`nodeAt?`). -/
theorem stepRealizes_ok {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : Program Ty}
    {nodeOf : P → Option (Nat × Nat)} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store}
    {act : ActId} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {before : Nat → Option Store}
    (h : stepRealizes tc val prog nodeOf pr fn j st act before (.ok store evs ctl) = true) :
    ∃ c st0 node, nodeAt? tc prog pr fn j = some (c, st0, node) ∧
      stepActs c fn prog nodeOf val st act st0 node store evs ctl = true ∧
      stepLeaves c prog val st act before st0 node store evs ctl = true := by
  unfold stepRealizes at h
  cases hn : nodeAt? tc prog pr fn j with
  | none => rw [hn] at h; simp at h
  | some x =>
    obtain ⟨c, st0, node⟩ := x
    rw [hn] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨c, st0, node, rfl, h.1, h.2⟩

/-- A defined step that realizes its node ends with a control a realized step
ends with, or one that starts or joins a strand. -/
theorem stepRealizes_controls {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : Program Ty}
    {nodeOf : P → Option (Nat × Nat)} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store}
    {act : ActId} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {before : Nat → Option Store}
    (h : stepRealizes tc val prog nodeOf pr fn j st act before (.ok store evs ctl) = true) :
    (ctl.realizable || ctl.concurrent) = true := by
  obtain ⟨c, st0, node, _, hacts, _⟩ := stepRealizes_ok h
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  exact controlMatches_realizable hacts.2

/-- The last of a list's elements is one of them. -/
theorem Ev.mem_of_getLast? {evs : List (Ev Ty)} {e : Ev Ty} (h : evs.getLast? = some e) : e ∈ evs := by
  induction evs with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp at h
      simp [h]
    | cons y ys => exact List.mem_cons_of_mem x (ih h)

/-- No node of a program that starts and joins no strand holds an event that
does. -/
theorem Program.sequential_node {prog : Program Ty} {fn j : Nat} {b : Body Ty} {node : Node Ty}
    (hseq : prog.sequential = true) (hb : prog[fn]? = some b) (hn : b.nodes[j]? = some node) :
    ∀ e ∈ node.evs, e.concurrent = false := by
  unfold Program.sequential at hseq
  have h1 := List.all_eq_true.mp hseq b (List.mem_of_getElem? hb)
  have h2 := List.all_eq_true.mp h1 node (List.mem_of_getElem? hn)
  intro e he
  cases hc : e.concurrent with
  | false => rfl
  | true =>
    have hany : node.evs.any Ev.concurrent = true := List.any_eq_true.mpr ⟨e, he, hc⟩
    rw [hany] at h2
    cases h2

/-- A control `controlMatches` admits that starts or joins a strand ends a
node whose last event does. -/
theorem controlMatches_concurrent {P : Type} {c : Ctx Ty} {fn : Nat} {prog : Program Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (h : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) (hc : ctl.concurrent = true) :
    ∃ e, evs.getLast? = some e ∧ e.concurrent = true := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  cases ctl <;> simp only [Control.concurrent] at hc
  all_goals
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    split at h2
    · rename_i heq
      exact ⟨_, heq, rfl⟩
    · cases h2

/-- A defined step that realizes its node, in a program that starts and joins
no strand, ends with a control a realized step of such a program ends with. -/
theorem stepRealizes_realizable {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : Program Ty}
    {nodeOf : P → Option (Nat × Nat)} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store}
    {act : ActId} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {before : Nat → Option Store} (hseq : prog.sequential = true)
    (h : stepRealizes tc val prog nodeOf pr fn j st act before (.ok store evs ctl) = true) :
    ctl.realizable = true := by
  obtain ⟨c, st0, node, hn, hacts, _⟩ := stepRealizes_ok h
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  have hk := controlMatches_realizable hacts.2
  cases hr : ctl.realizable with
  | true => rfl
  | false =>
    cases hcon : ctl.concurrent with
    | false => simp [hr, hcon] at hk
    | true =>
      obtain ⟨e, he, hce⟩ := controlMatches_concurrent hacts.2 hcon
      obtain ⟨b, hb, _, hnd, _⟩ := nodeAt?_some hn
      have := Program.sequential_node hseq hb hnd e (Ev.mem_of_getLast? he)
      rw [hce] at this
      cases this

/-- The step clause of `RealizesProgram` at a running frame. -/
theorem realizes_at {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (hreal : RealizesProgram c env tc pr prog nodeOf val) (hrun : RunningFrame c env m s st f) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc (val m f) prog nodeOf pr fn j m.store f.act (rowStoreBefore c m st f)
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  unfold RealizesProgram at hreal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsteps, _⟩ := hreal
  obtain ⟨fn, j, hn, hz, _⟩ := hsteps m s st f hrun
  exact ⟨fn, j, hn, hz⟩

/-- A step of a running frame that joins every strand the frame started joins
none a binding statement started (`joinsTakeUnboundStarts`). -/
theorem joins_at {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (hreal : RealizesProgram c env tc pr prog nodeOf val) (hrun : RunningFrame c env m s st f) :
    joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  unfold RealizesProgram at hreal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsteps, _⟩ := hreal
  obtain ⟨_, _, _, _, hj⟩ := hsteps m s st f hrun
  exact hj

/-! ## The shape of the machines of a realized run -/

/-- Every frame of a list is at a point of a node. -/
def AtNodes {P : Type} (nodeOf : P → Option (Nat × Nat)) (frames : List (Frame P)) : Prop :=
  ∀ g ∈ frames, (nodeOf g.point).isSome = true

/-- The shape of a machine of a realized run: one strand, in the mode that
runs rows, each of whose frames is at a point of a node. -/
def RunShape {P : Type} (nodeOf : P → Option (Nat × Nat)) (m : Machine P) : Prop :=
  ∃ x : Strand P, m.strands = [x] ∧ x.mode = .run ∧ AtNodes nodeOf x.frames

/-- The control a realized step ends with goes on at points of nodes: a step
at a node's successor or loop head, a call at its callee's entry and its
resume node, a scope exit and a creation at a node; a return goes on at the
frames below. `controlMatches` admits no other control. -/
def ControlGoesOn {P : Type} (nodeOf : P → Option (Nat × Nat)) : Control P → Prop
  | .goto n => (nodeOf n).isSome = true
  | .scopeExit _ _ n => (nodeOf n).isSome = true
  | .call entry _ _ resume => (nodeOf entry).isSome = true ∧ (nodeOf resume).isSome = true
  | .ret _ => True
  | .create .shared _ _ _ n => (nodeOf n).isSome = true
  | _ => False

/-- A control `controlMatches` admits goes on at points of nodes
(`ControlGoesOn`). -/
theorem controlMatches_goesOn {P : Type} {c : Ctx Ty} {fn : Nat} {prog : Program Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P} (hk : ctl.realizable = true)
    (h : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) : ControlGoesOn nodeOf ctl := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  cases ctl
  case goto n =>
    show (nodeOf n).isSome = true
    cases hx : nodeOf n with
    | some _ => rfl
    | none =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨_, h2⟩ := h
      split at h2 <;> simp_all
  case scopeExit es rs n =>
    show (nodeOf n).isSome = true
    cases hx : nodeOf n with
    | some _ => rfl
    | none => simp [hx] at h
  case call entry args dest resume =>
    show (nodeOf entry).isSome = true ∧ (nodeOf resume).isSome = true
    constructor
    · cases hx : nodeOf entry with
      | some _ => rfl
      | none =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨_, h2⟩ := h
        split at h2 <;> simp_all
    · cases hx : nodeOf resume with
      | some _ => rfl
      | none =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨_, h2⟩ := h
        split at h2 <;> simp_all
  case ret r => trivial
  case create k w v d n =>
    cases k
    case shared =>
      show (nodeOf n).isSome = true
      cases hx : nodeOf n with
      | some _ => rfl
      | none =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨_, h2⟩ := h
        split at h2 <;> simp_all
    all_goals simp [Control.realizable] at hk
  all_goals simp [Control.realizable] at hk

section
variable {P : Type}

/-- Appending events to the trace changes no strand. -/
theorem Machine.emit_strands (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).strands = m.strands := by
  unfold Machine.emit
  split <;> rfl

/-- Appending events to the trace changes no store. -/
theorem Machine.emit_store (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).store = m.store := by
  unfold Machine.emit
  split <;> rfl

/-- Counting the claims of one-word cells changes no store. -/
theorem Machine.noteClaims_store : ∀ (accs : List Access) (m : Machine P),
    (m.noteClaims accs).store = m.store
  | [], _ => rfl
  | a :: as, m => by
    have ih := Machine.noteClaims_store as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

/-- Counting the claims of one-word cells changes no strand. -/
theorem Machine.noteClaims_strands : ∀ (accs : List Access) (m : Machine P),
    (m.noteClaims accs).strands = m.strands
  | [], _ => rfl
  | a :: as, m => by
    have ih := Machine.noteClaims_strands as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

/-- A lifecycle step's write changes no strand. -/
theorem lifecycleWrite_strands {m m' : Machine P} {s : StrandId} {holding : List ObjId} {dest : Place}
    {v : Held} (h : lifecycleWrite m s holding dest v = .ok m') : m'.strands = m.strands := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    exact Machine.emit_strands _ _ _
  · cases h

/-- An object's creation changes no strand. -/
theorem create_strands {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (h : create m s holding o kind walk value dest = .ok m') : m'.strands = m.strands := by
  simp only [create] at h
  rw [lifecycleWrite_strands h, Machine.emit_strands]

/-- The end of a handle changes no strand. -/
theorem endHandle_strands {m m' : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {pend : List Pending} (h : endHandle m s o r = .ok (m', pend)) : m'.strands = m.strands := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact Machine.emit_strands _ _ _)

/-- The ends of several handles change no strand. -/
theorem endHandles_strands {s : StrandId} {os : List ObjId} {m m' : Machine P} {pend : List Pending}
    (h : endHandles m s os = .ok (m', pend)) : m'.strands = m.strands := by
  induction os generalizing m m' pend with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | cons o os ih =>
    cases h1 : endHandle m s o none with
    | error err => simp [endHandles, h1] at h
    | ok r1 =>
      obtain ⟨m1, p⟩ := r1
      cases h2 : endHandles m1 s os with
      | error err => simp [endHandles, h1, h2] at h
      | ok r2 =>
        obtain ⟨m2, q⟩ := r2
        simp only [endHandles, h1, h2, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1, ih h2, endHandle_strands h1]

/-- A release changes no strand. -/
theorem release_strands {walk : Owned → List ObjId} {m m' : Machine P} {s : StrandId} {p : Place}
    {pend : List Pending} (h : release walk m s p = .ok (m', pend)) : m'.strands = m.strands := by
  simp only [release] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact Machine.emit_strands _ _ _)
    | (rw [endHandles_strands h]; simp [Machine.emit_strands])

/-- An object's end of life changes no strand. -/
theorem endOfLife_strands {m m' : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {pend : List Pending} (h : endOfLife m s o r = .ok (m', pend)) : m'.strands = m.strands := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; simp [Machine.emit_strands, Machine.setObj])

/-- A machine whose strands are another's has its shape. -/
theorem RunShape.of_strands {nodeOf : P → Option (Nat × Nat)} {m m' : Machine P}
    (h : m'.strands = m.strands) (hs : RunShape nodeOf m) : RunShape nodeOf m' := by
  obtain ⟨x, hx, hm, hf⟩ := hs
  exact ⟨x, h.trans hx, hm, hf⟩

/-- Replacing the one strand of a machine by a strand of its identity, in the
mode that runs rows with its frames at nodes, gives a machine of the shape. -/
theorem RunShape.setStrand {nodeOf : P → Option (Nat × Nat)} {m : Machine P} {x y : Strand P}
    (h : m.strands = [x]) (hid : y.id = x.id) (hm : y.mode = .run) (hf : AtNodes nodeOf y.frames) :
    RunShape nodeOf (m.setStrand y) := by
  refine ⟨y, ?_, hm, hf⟩
  simp [Machine.setStrand, h, hid]

/-- A step a strand owes keeps the shape: it replaces the strand by one with
other steps owed. -/
theorem shape_pendingStep {nodeOf : P → Option (Nat × Nat)} {m m'' : Machine P} {x st : Strand P}
    {p : Pending} {e : List Effect} (hsts : m.strands = [x]) (hid : st.id = x.id) (hm : st.mode = .run)
    (hf : AtNodes nodeOf st.frames) (h : pendingStep m st p = .next m'' e) : RunShape nodeOf m'' := by
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨m2, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      exact RunShape.setStrand (by rw [release_strands hr, hsts]) hid hm hf
  | endOfLife o recv =>
    cases hr : endOfLife m st.id o recv with
    | error err => simp [pendingStep, hr] at h
    | ok res =>
      obtain ⟨m2, pend⟩ := res
      simp only [pendingStep, hr] at h
      cases h
      exact RunShape.setStrand (by rw [endOfLife_strands hr, hsts]) hid hm hf

/-- A control that goes on at points of nodes keeps the shape: it replaces the
one strand by one of its identity in the same mode, or ends the execution. -/
theorem shape_applyControl {nodeOf : P → Option (Nat × Nat)} {env : Env} {m m'' : Machine P}
    {x st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff e : List Effect} (hsts : m.strands = [x]) (hxm : x.mode = .run) (hxf : AtNodes nodeOf x.frames)
    (hid : st.id = x.id) (hmode : st.mode = .run) (hcallers : AtNodes nodeOf callers)
    (hgo : ControlGoesOn nodeOf ctl) (h : applyControl env m st f callers ctl accs eff = .next m'' e) :
    RunShape nodeOf m'' := by
  have hset : ∀ (m0 : Machine P) (y : Strand P), m0.strands = m.strands → y.id = x.id → y.mode = .run →
      AtNodes nodeOf y.frames → RunShape nodeOf (m0.setStrand y) :=
    fun m0 y h0 hy hym hyf => RunShape.setStrand (h0.trans hsts) hy hym hyf
  have hsame : ∀ m0 : Machine P, m0.strands = m.strands → RunShape nodeOf m0 :=
    fun m0 h0 => ⟨x, h0.trans hsts, hxm, hxf⟩
  have hhere : ∀ n : P, (nodeOf n).isSome = true → AtNodes nodeOf ({ f with point := n } :: callers) := by
    intro n hn g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hn
    · exact hcallers g hg
  cases ctl
  case goto n =>
    simp only [applyControl] at h
    cases h
    exact hset _ _ rfl hid hmode (hhere n hgo)
  case call entry args dest resume =>
    obtain ⟨hen, hre⟩ := hgo
    simp only [applyControl] at h
    cases h
    refine hset _ _ (by simp [Machine.setCounts, Machine.emit_strands]) hid hmode ?_
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hen
    · exact hhere resume hre g hg
  case ret r =>
    cases callers with
    | nil =>
      simp only [applyControl] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact hsame _ (by simp [Machine.emit_strands]))
        | (cases h; exact hset _ _ rfl hid hmode (by simp [AtNodes]))
    | cons g rest =>
      simp only [applyControl] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; refine hset _ _ ?_ hid hmode hcallers; rw [lifecycleWrite_strands (by assumption)]
           (try simp [Machine.emit_strands]); done)
        | (cases h; refine hset _ _ ?_ hid hmode hcallers; (try simp [Machine.emit_strands]); done)
        | (cases h; refine hsame _ ?_; (try simp [Machine.emit_strands]); done)
  case scopeExit es rs n =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact hset _ _ (by first | simp [Machine.emit_strands] | (split <;> simp [Machine.emit_strands]))
          hid hmode (hhere n hgo))
  case create k w v d n =>
    cases k
    case shared =>
      simp only [applyControl] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact hset _ _ (by simp only [Machine.setCounts]; rw [create_strands (by assumption)])
            hid hmode (hhere n hgo))
    all_goals exact False.elim hgo
  all_goals exact False.elim hgo

end

/-- A strand's next step, where the execution has not ended, the strand is
there, has not completed and owes the step `p`, and no exhaustion is met:
the step it owes. -/
theorem stepStrand_pending {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId}
    {st : Strand P} {p : Pending} {rest : List Pending} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = p :: rest) :
    stepStrand c env m s = pendingStep m { st with steps := st.steps + 1, pending := rest } p := by
  simp [stepStrand, hend, hs, hc, hx, hp]

/-- A strand's next step, where the execution has not ended, the strand is
there, has not completed, owes no step and runs rows, and no exhaustion is
met: the row step. -/
theorem stepStrand_row {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId}
    {st : Strand P} (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .run) :
    stepStrand c env m s = rowStep c env m { st with steps := st.steps + 1 } := by
  simp [stepStrand, hend, hs, hc, hx, hp, hm]

/-- The strand of a machine of the shape that takes a step is its one strand. -/
theorem RunShape.strand_eq {P : Type} {m : Machine P} {x st : Strand P} {s : StrandId}
    (hsts : m.strands = [x]) (hs : m.strand? s = some st) : st = x := by
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  rw [hsts] at hmem
  simpa using hmem

/-- Every machine a realized run of a program that starts and joins no strand
(`Program.sequential`) reaches has one strand, in the mode that runs rows,
each of whose frames is at a point of a node (`RunShape`): the run starts
with the entry's one frame at node 0 of the entry function, a step it owes
keeps them, and a realized row step of such a program ends with a control
that goes on at points of nodes (`stepRealizes_realizable`,
`controlMatches_goesOn`), which starts, joins and overlaps no context and
reaches no host or atomic statement. -/
theorem reached_shape {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} (hseq : prog.sequential = true)
    (hreal : RealizesProgram c env tc pr prog nodeOf val)
    {m : Machine P} (hr : Reaches c env (Machine.start c) m) : RunShape nodeOf m := by
  refine reaches_invariant (RunShape nodeOf) ?_ ?_ hr
  · have hentry : nodeOf (Code.entry c) = some (0, 0) := by
      unfold RealizesProgram at hreal
      exact hreal.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨_, rfl, rfl, ?_⟩
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    show (nodeOf (Code.entry c)).isSome = true
    simp [hentry]
  · intro m m' s hrm hsh hstep
    obtain ⟨x, hsts, hxm, hxf⟩ := hsh
    obtain ⟨m'', e, hss⟩ := stepBy_next hstep
    have hm' : m' = commit m'' e := by
      unfold stepBy at hstep
      simp only [hss] at hstep
      split at hstep
      · exact (Option.some.inj hstep).symm
      · cases hstep
    subst hm'
    refine RunShape.of_strands (m := m'') rfl ?_
    obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
    have hstx := RunShape.strand_eq hsts hs
    subst hstx
    cases hp : st.pending with
    | cons p rest =>
      rw [stepStrand_pending hend hs hcomp hexh hp] at hss
      exact shape_pendingStep (st := { st with steps := st.steps + 1, pending := rest }) hsts rfl hxm hxf hss
    | nil =>
      rw [stepStrand_row hend hs hcomp hexh hp hxm] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        have hrun : RunningFrame c env m s st f := ⟨hrm, hend, hs, hp, hxm, callers, hfr⟩
        obtain ⟨fn, j, _, hrz⟩ := realizes_at hreal hrun
        cases hex : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          rw [hex] at hrz
          obtain ⟨cx, s0, node, _, hacts, _⟩ := stepRealizes_ok hrz
          unfold stepActs at hacts
          simp only [Bool.and_eq_true] at hacts
          have hgo := controlMatches_goesOn (stepRealizes_realizable hseq hrz) hacts.2
          simp only [hfr, hex] at hss
          have hcallers : AtNodes nodeOf callers := fun g hg => hxf g (by rw [hfr]; exact List.mem_cons_of_mem _ hg)
          refine shape_applyControl (x := st) (st := { st with frames := f :: callers, steps := st.steps + 1 }) ?_
            hxm hxf rfl hxm hcallers hgo hss
          simp only [Machine.noteClaims_strands, Machine.emit_strands, hsts]

/-- The analysis's state on entry to node `j` of function `fn`, read from its
pass. -/
theorem Realized.stateAt_of {C P : Type} [Code C P] {R : Realized C P Ty} {fn j : Nat} {b : Body Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b)
    (ha : (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a)) : R.stateAt fn j = some a := by
  simp [Realized.stateAt, Realized.analysis, hb, ha]

/-- The pass's state on entry to node `j` of function `fn`, read from the
analysis's state there (`Realized.stateAt`). -/
theorem Realized.ins_of_stateAt {C P : Type} [Code C P] {R : Realized C P Ty} {fn j : Nat} {b : Body Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a) :
    (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) := by
  simp only [Realized.stateAt, Realized.analysis, hb, Option.map_some, Option.bind_some] at ha
  cases h : (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? with
  | none => rw [h] at ha; simp at ha
  | some o =>
    rw [h] at ha
    cases o with
    | none => simp at ha
    | some a' =>
      simp only [Option.bind_some, id, Option.some.injEq] at ha
      rw [ha]

/-- The parts of what a step leaves (`stepLeaves`), each by its clause. -/
theorem stepLeaves_parts {P : Type} {c : Ctx Ty} {prog : Program Ty} {val : Valuation} {st : Store}
    {act : ActId} {st0 : AState Ty} {node : Node Ty} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {before : Nat → Option Store}
    (h : stepLeaves c prog val st act before st0 node store evs ctl = true) :
    refBindsMatch c val st store act st0 node.evs evs (nodeCaptures c val act before st0 node.evs) = true ∧
      boundRefsHeld c.tc val st act store (nodeCaptures c val act before st0 node.evs) = true ∧
      callArgsMatch c prog val store act st0 node.evs evs ctl = true ∧ entryHeld c store act node.evs = true ∧
      transferLeaves c st store act node.evs = true ∧
      fitsAfter c store act st0 node.evs ctl.pendingDest.toList = true ∧ retFits c ctl = true ∧
      tailArgsHeld c val store act st0 node.evs = true ∧ ctl.canSuspend store act = true := by
  unfold stepLeaves at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Each binding record of a successful match came from a source
formation in this row or from a checked transfer. -/
theorem matchRefRecords_origin {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {transfer : Root → List Place → Option Place → Bool} {bs : List (RefCapture Ty)}
    {rows : List RowEvent} {r : Root} {ts : List Place} {base : Option Place}
    (h : matchRefRecords tc val st act transfer bs rows = true)
    (hm : RowEvent.refBind r ts base ∈ rows) :
    (∃ b ∈ bs, r = .binding act b.name ∧ b.matchesRecord tc val st act ts base = true) ∨
      transfer r ts base = true := by
  induction rows generalizing bs with
  | nil => cases hm
  | cons row rows ih =>
    cases row with
    | access a v =>
      simp only [matchRefRecords] at h
      exact ih h (by simpa using hm)
    | refBind root targets q =>
      cases bs with
      | nil =>
        simp only [matchRefRecords, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hm with he | he
        · cases he; exact .inr h.1
        · exact ih h.2 he
      | cons b bs =>
        rw [matchRefRecords] at h
        split at h
        · rename_i eq
          obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp h
          rcases List.mem_cons.mp hm with he | he
          · cases he
            exact .inl ⟨b, List.mem_cons_self, beq_iff_eq.mp eq, here⟩
          · rcases ih rest he with ⟨x, hx, hw⟩ | ht
            · exact .inl ⟨x, List.mem_cons_of_mem _ hx, hw⟩
            · exact .inr ht
        · obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp h
          rcases List.mem_cons.mp hm with he | he
          · cases he; exact .inr here
          · exact ih rest he

/-- The conjunct of `RealizesProgram` that keeps the captured symbols the
frames' agreement reads (`CapturesKept`). -/
theorem capturesKept_of_realizes {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} (h : RealizesProgram c env tc pr prog nodeOf val) :
    CapturesKept c env tc pr prog nodeOf val := by
  unfold RealizesProgram at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, _⟩ := h
  exact hk

/-! ## Valuations that agree on the symbols read -/

omit [DecidableEq Ty] in
/-- A symbol of the known prefix of a location of a reference the state holds
valid is one of the state's `heldSyms`. -/
theorem mem_heldSyms {a : AState Ty} {x : Holder Ty} {l : Loc Ty} {i : Sym} (hx : x ∈ a.holders)
    (hinv : x.invalid = none) (hl : l ∈ x.targets) (hi : i ∈ l.known.steps.flatMap StepR.syms) :
    i ∈ a.heldSyms := by
  unfold AState.heldSyms
  rw [List.mem_flatMap]
  refine ⟨x, hx, ?_⟩
  rw [hinv]
  exact List.mem_flatMap.mpr ⟨l, hl, hi⟩

/-- `List.all` of two predicates that agree on the list's members. -/
theorem own_all_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.all_cons]
    rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- `List.any` of two predicates that agree on the list's members. -/
theorem own_any_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.any_cons]
    rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

omit [DecidableEq Ty] in
/-- One step selects the same under two valuations equal on its symbols. -/
theorem selStep_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} (sel : Sel) (s : StepR Ty)
    (h : ∀ i ∈ s.syms, v i = w i) : selStep tc v st sel s = selStep tc w st sel s := by
  cases s with
  | deref => cases sel <;> rfl
  | field _ => cases sel <;> rfl
  | payload _ _ => cases sel <;> rfl
  | index t i =>
    have hi : v i = w i := h i (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hi]
  | segment t i =>
    have hi : v i = w i := h i (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hi]
  | range t lo hi =>
    have hl : v lo = w lo := h lo (by simp [StepR.syms])
    have hh : v hi = w hi := h hi (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hl, hh]
  | segAll _ => cases sel <;> rfl
  | page t k =>
    have hk : v k = w k := h k (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hk]
  | part _ _ => cases sel <;> rfl
  | measure _ => cases sel <;> rfl

omit [DecidableEq Ty] in
/-- Steps from one selection select the same under two valuations equal on
their symbols. -/
theorem foldl_selStep_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} :
    ∀ (ss : List (StepR Ty)) (init : Option Sel), (∀ i ∈ ss.flatMap StepR.syms, v i = w i) →
      ss.foldl (fun acc s => acc.bind fun sel => selStep tc v st sel s) init =
        ss.foldl (fun acc s => acc.bind fun sel => selStep tc w st sel s) init
  | [], _, _ => rfl
  | s :: ss, init, h => by
    simp only [List.foldl_cons]
    have hs : ∀ i ∈ s.syms, v i = w i := fun i hi =>
      h i (List.mem_flatMap.mpr ⟨s, List.mem_cons_self, hi⟩)
    have hrest : ∀ i ∈ ss.flatMap StepR.syms, v i = w i := fun i hi => by
      obtain ⟨s', hs', hi'⟩ := List.mem_flatMap.mp hi
      exact h i (List.mem_flatMap.mpr ⟨s', List.mem_cons_of_mem _ hs', hi'⟩)
    have hb : (init.bind fun sel => selStep tc v st sel s) = (init.bind fun sel => selStep tc w st sel s) := by
      cases init with
      | none => rfl
      | some sel => exact selStep_congr sel s hs
    rw [hb]
    exact foldl_selStep_congr ss _ hrest

omit [DecidableEq Ty] in
/-- A place selects the same under two valuations equal on its symbols. -/
theorem concretize_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} (p : RPlace Ty)
    (h : ∀ i ∈ p.steps.flatMap StepR.syms, v i = w i) :
    concretize tc v st act p = concretize tc w st act p := by
  unfold concretize
  exact foldl_selStep_congr p.steps _ h

omit [DecidableEq Ty] in
/-- A place is bounded in a store under two valuations equal on its
symbols alike. -/
theorem boundedIn_holds_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} (p : RPlace Ty)
    (h : ∀ i ∈ p.steps.flatMap StepR.syms, v i = w i) :
    boundedIn (fun q => q.holds tc v st act) p = boundedIn (fun q => q.holds tc w st act) p := by
  unfold boundedIn
  apply own_all_congr
  intro n _
  try dsimp only
  have hpre : ∀ i ∈ (p.take n).steps.flatMap StepR.syms, v i = w i := by
    intro i hi
    obtain ⟨s', hs', hi'⟩ := List.mem_flatMap.mp hi
    exact h i (List.mem_flatMap.mpr ⟨s', List.mem_of_mem_take hs', hi'⟩)
  have hlen : lenOf tc v st act (p.take n) = lenOf tc w st act (p.take n) := by
    unfold lenOf
    rw [concretize_congr (p.take n) hpre]
  cases hs : p.steps[n]? with
  | none => rfl
  | some s =>
    have hsyms : ∀ i ∈ s.syms, v i = w i := by
      intro i hi
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hs
      have hmem : s ∈ p.steps := heq ▸ List.getElem_mem hlt
      exact h i (List.mem_flatMap.mpr ⟨s, hmem, hi⟩)
    cases s with
    | deref => rfl
    | field _ => rfl
    | payload _ _ => rfl
    | index t i =>
      have hi : v i = w i := hsyms i (by simp [StepR.syms])
      simp only [Query.holds, hlen, hi]
    | segment _ _ => rfl
    | range t lo hi =>
      have hh : v hi = w hi := hsyms hi (by simp [StepR.syms])
      simp only [Query.holds, hlen, hh]
    | segAll _ => rfl
    | page _ _ => rfl
    | part _ _ => rfl
    | measure _ => rfl

omit [DecidableEq Ty] in
/-- A location holds a reference in a store under two valuations equal on the
symbols of its known prefix alike (`locHolds`). -/
theorem locHolds_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} (l : Loc Ty)
    (ts : List Place) (base : Option Place) (h : ∀ i ∈ l.known.steps.flatMap StepR.syms, v i = w i) :
    locHolds tc v st act l ts base = locHolds tc w st act l ts base := by
  have hb : l.boundedAt tc v st act = l.boundedAt tc w st act := boundedIn_holds_congr l.known h
  have hs : locSelects tc v st act l ts base = locSelects tc w st act l ts base := by
    cases l with
    | path p =>
      have hc := concretize_congr (tc := tc) (st := st) (act := act) p h
      simp only [locSelects, hc]
    | cover a t s =>
      have hc := concretize_congr (tc := tc) (st := st) (act := act) a h
      have hf : concretizesB tc v st act (.cover a t s) = concretizesB tc w st act (.cover a t s) := by
        funext q
        simp only [concretizesB, hc]
      simp only [locSelects, hf, hc]
  unfold locHolds
  rw [hs, hb]

end

end Kernel
