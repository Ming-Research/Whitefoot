import Whitefoot.OwnProofs.ConsumeKeeps
import Whitefoot.OwnProofs.ExitControls
import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.Exits
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.StateLanding
import Whitefoot.OwnProofs.Suspended

/-!
# Part L4: what the steps that end a row have in common (#1799)

A step whose row ends with a control other than a call or a return changes its
own strand in one of two ways: its running frame goes on along an edge of its
node, judged at the state on entry to the node it reaches (`advance`), or it
stays at its node, judged at the state on entry to that node, while the strand
waits (`stay`). `ofRow` gives what every such step starts from: the row's data
(`RowContext`), with the frames that wait below its frame.

`allAgree_of_others` puts a step's `AllAgree` together from the stack of the
strand that takes it, that of any strand it starts, and `OtherStrandsAgree`. It
holds of every kind of step.
-/

namespace Kernel
namespace RowControl

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## The machine a step leaves -/

section Step
variable {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st X : Strand P}

theorem next_reached (h : R.StepFrom m s st m') : R.Reached m' :=
  ⟨h.1.1, h.1.2.1, Reaches.tail (s := StepSource.strand s) h.1.2.2.1 h.2.2.2.1, h.1.2.2.2⟩

/-- The invariant after a step of strand `s`, from its stack and that of a
strand the step starts. -/
theorem allAgree_of_others (others : OtherStrandsAgree) (h : R.StepFrom m s st m')
    (found : m'.strand? s = some X)
    (acting : m'.ended = none → R.StackAgrees m' X.awaited (pendingPlaces X.pending) X.frames)
    (started : m'.ended = none → ∀ t x, m.strand? t = none → m'.strand? t = some x →
      R.StackAgrees m' x.awaited (pendingPlaces x.pending) x.frames) : R.AllAgree m' := by
  refine ⟨ExitHistory.recording (next_reached h), fun live t x ht => ?_⟩
  by_cases same : t = s
  · rw [same, found] at ht
    cases ht
    exact acting live
  · cases before : m.strand? t with
    | none => exact started live t x before ht
    | some y =>
      obtain ⟨kept, stack⟩ := others C P Ty R m m' s t st y h live same before
      rw [kept] at ht
      cases ht
      exact stack

/-- The strand a step puts in the place of its own is the one found there. -/
theorem acting_found {mc : Machine P} {e : List Effect} (h : R.StepFrom m s st m')
    (eq : m' = commit (mc.setStrand X) e) (strands : mc.strands = m.strands) (id : X.id = st.id) :
    m'.strand? s = some X := by
  have found : mc.strand? s = some st := by
    unfold Machine.strand?
    rw [strands]
    exact h.2.2.1
  rw [eq, ExitOthers.commit_strand?]
  exact FrameStep.strand?_setStrand_self mc (id.trans (ExitOthers.strand_id h.2.2.1)) found

/-- A step that only replaces its own strand starts none. -/
theorem none_started {mc : Machine P} {e : List Effect} (h : R.StepFrom m s st m')
    (eq : m' = commit (mc.setStrand X) e) (strands : mc.strands = m.strands) (id : X.id = st.id)
    {Q : Prop} (t : StrandId) (x : Strand P) (old : m.strand? t = none) (new : m'.strand? t = some x) : Q := by
  have sid := id.trans (ExitOthers.strand_id h.2.2.1)
  by_cases same : t = s
  · rw [same, h.2.2.1] at old
    cases old
  · rw [eq, ExitOthers.commit_strand?, ExitOthers.strand?_set_of_id sid same] at new
    unfold Machine.strand? at new old
    rw [strands, old] at new
    cases new

end Step

/-! ## Events that end no reference -/

/-- The end of an atomic statement changes no store and ends no reference by
its events, and owes at most ends of life. -/
theorem complete_extends {s : StrandId} {os : List ObjId} {m n : Machine P} {ps : List Pending}
    (h : completeStatement m s os = .ok (n, ps)) :
    ConsumeKeeps.Extends ConsumeKeeps.InertKind m n ∧ pendingPlaces ps = [] := by
  induction os generalizing m n ps with
  | nil =>
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.refl _ _, rfl⟩
  | cons o os ih =>
    simp only [completeStatement] at h
    split at h
    · cases h
    · rename_i u us ended
      split at h
      · cases h
      · rename_i w ws rest
        cases h
        obtain ⟨first, life⟩ := ConsumeKeeps.endHandle_extends ended
        obtain ⟨last, none⟩ := ih rest
        refine ⟨((ConsumeKeeps.Extends.emit _ m s ?_).trans first).trans last, ?_⟩
        · intro k hk
          rw [List.mem_singleton.mp hk]
          exact trivial
        · have quiet : pendingPlaces us = [] := by
            unfold pendingPlaces
            apply List.filterMap_eq_nil_iff.mpr
            intro p hp
            obtain ⟨_, _, rfl⟩ := life p hp
            rfl
          unfold pendingPlaces at quiet none ⊢
          rw [List.filterMap_append, quiet, none]
          rfl

theorem begin_extends {s : StrandId} {o : ObjId} {m n : Machine P} (h : beginStatement m s o = .ok n) :
    ConsumeKeeps.Extends ConsumeKeeps.InertKind m n := by
  simp only [beginStatement] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       refine (ConsumeKeeps.Extends.setObj _ _ _ _).trans (ConsumeKeeps.Extends.emit _ _ _ ?_)
       intro k hk
       rw [List.mem_singleton.mp hk]
       exact trivial)

/-! ## A row that accesses nothing -/

/-- A row that records no access changes nothing. -/
theorem silent_row {r : StrandReach} {row : Row P} {u v : Store} {es : List RowEvent} {ctl : Control P}
    (h : execRow r row u [] = .ok v es ctl) (quiet : RowEvent.accesses es = []) : v = u ∧ es = [] := by
  have loud : ∀ {next : Row P} {t : Store} {a : Access} {x : Option Held} {more : List RowEvent},
      execRow r next t (.access a x :: more) = .ok v es ctl → False := by
    intro next t a x more run
    obtain ⟨rest, eq⟩ := own_execRow_extends r next t _ v es ctl run
    rw [eq] at quiet
    simp [RowEvent.accesses] at quiet
  cases row with
  | finish c =>
    simp only [execRow] at h
    cases h
    exact ⟨rfl, rfl⟩
  | outside why => simp only [execRow] at h; cases h
  | read p k =>
    simp only [execRow] at h
    split at h
    · exact (loud h).elim
    · cases h
  | consume p k mark =>
    simp only [execRow] at h
    split at h
    · exact (loud h).elim
    · cases h
  | write p x next =>
    simp only [execRow] at h
    split at h
    · obtain ⟨more, eq⟩ : ∃ more, RowEvent.ofWrite { kind := .write, place := p.redirectBy r.redirect }
          (p.redirectBy r.redirect) x =
          .access { kind := .write, place := p.redirectBy r.redirect } none :: more := by
        unfold RowEvent.ofWrite
        split <;> exact ⟨_, rfl⟩
      rw [List.nil_append, eq] at h
      exact (loud h).elim
    · cases h
  | claim p update k =>
    simp only [execRow] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact (loud h).elim

/-! ## The row of a step -/

/-- To prove a step's `AllAgree` where its strand runs a row that does not end
with a jump, it is enough to prove it of the row's `RowContext`, with the
frames that wait below the running one in agreement. -/
theorem ofRow {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run) (hfr : st.frames = f :: callers)
    (hres : R.result m st f = .ok store evs ctl) (plain : ∀ n, ctl ≠ .goto n)
    (use : ∀ d : RowContext C P Ty, d.R.StepFrom d.m d.strand d.st m' → d.st.frames = d.f :: callers →
      d.R.SuspendedAgree d.m d.st.frames [] d.f callers → d.ctl = ctl → d.R.AllAgree m') : R.AllAgree m' := by
  obtain ⟨_, _, hss⟩ := stepBy_next h.2.2.2.1
  have live := (stepStrand_next_shape hss).1
  have run : RunningFrame R.code R.env m s st f := ⟨h.1.2.2.1, live, h.2.2.1, hp, hm, callers, hfr⟩
  have stack := h.2.1.2 live s st h.2.2.1
  rw [Strand.awaited_run hm, hp] at stack
  have both : R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f callers := by
    rw [hfr] at stack ⊢
    exact stack
  obtain ⟨fn, j, b, a, point, body, state, agrees⟩ := both.1
  obtain ⟨node, a', o, atNode, ordinary, state', out⟩ := ExitOthers.row_node h.1 run hres plain point body
  exact use
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := o, store, events := evs, ctl
      reached := h.1, running := run, point, body, atNode, ordinary, state, out, result := hres
      agrees, shared := Realized.shares_of_running h.2.2.2.2.1 run point body state
      history := h.2.2.2.2.2 }
    h hfr both.2 rfl

variable (d : RowContext C P Ty) {callers : List (Frame P)} {m' : Machine P} {X : Strand P}

/-- The machine just after the row's events. -/
abbrev rowMachine : Machine P := d.m.afterRow d.strand d.store d.events

/-- The running frame agrees with the state after its node once the row's
events are made. -/
theorem after_row (row : RowEventsAgreeShared) :
    frameAgrees d.R.tc (d.R.val d.m d.f) d.store (rowMachine d).trace (d.R.rootTy d.st.frames d.store) d.b d.f.act
      d.ctl.pendingDest d.ctl.releasedPlaces d.output (d.ctl.waitingBinder d.node) = true :=
  row C P Ty d.R d.m d.strand d.st d.f d.fn d.j d.b d.node d.input d.output d.store d.events d.ctl d.reached
    d.running d.point d.body d.atNode d.ordinary d.state d.out d.agrees d.shared d.history d.result

/-- So do the frames that wait below it. -/
theorem waits_after_row (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) :
    (d.R.valuedAt d.m).SuspendedAgree (rowMachine d) d.st.frames d.ctl.pendingDest d.f callers :=
  suspendedFramesAgree C P Ty d.R d.m d.strand d.st d.f callers d.store d.events d.ctl d.reached d.running frames
    ⟨d.fn, d.j, d.b, d.input, d.point, d.body, d.state, d.agrees⟩ waits d.history d.result

/-- The edge the row's control takes. -/
theorem control_edge : Strands.ControlEdge d.R.nodeOf d.fn d.node d.ctl := by
  have acts := d.toRowRun.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  refine Strands.controlMatches_edge (cx := d.context) d.atNode ?_ acts.2
  intro g k last
  exact absurd rfl (List.any_eq_false.mp d.ordinary (.transfer g k) (Ev.mem_of_getLast? last))

omit [DecidableEq Ty] in
theorem edge_cases {node : Node Ty} {k : Nat} (h : (node.succ.contains k || node.back == some k) = true) :
    k ∈ node.succ ∨ node.back = some k := by
  simpa only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] using h

/-! ## The strands a frame started are read by no clause -/

omit [Code C P] in
theorem suspendedAgree_children {R : Realized C P Ty} {m : Machine P} {frames : List (Frame P)}
    {f : Frame P} {cs : List StrandId} {holes : List Place} {callers : List (Frame P)}
    (h : R.SuspendedAgree m frames holes f callers) :
    R.SuspendedAgree m frames holes { f with children := cs } callers := by
  cases callers with
  | nil => exact h
  | cons g rest => exact h

omit [Code C P] [DecidableEq Ty] in
theorem rootTy_children {R : Realized C P Ty} {f : Frame P} {cs : List StrandId} {callers : List (Frame P)} :
    R.rootTy ({ f with children := cs } :: callers) = R.rootTy (f :: callers) := by
  funext s r
  cases r with
  | binding a x =>
    unfold Realized.rootTy stackRootTy
    cases ha : f.act == a <;> simp [List.find?, ha]
  | state o =>
    unfold Realized.rootTy stackRootTy
    simp [List.findSome?_cons]
  | _ => rfl

/-! ## The stack of the strand that takes the step -/

omit [Code C P] in
/-- The stack of a strand that waits for no outcome of the host. -/
theorem stack_quiet {R : Realized C P Ty} {m : Machine P} {X : Strand P} {releasing : List Place}
    {frames : List (Frame P)} (quiet : X.awaited = []) (stack : R.StackAgrees m [] releasing frames) :
    R.StackAgrees m X.awaited releasing frames := by
  rw [quiet]
  exact stack

/-- The running frame goes on along an edge of its node, but at the places
`holes` a later step of its strand writes. -/
theorem advance (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    {n : P} {cs : List StrandId} {holes releasing : List Place} (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node n)
    (found : m'.strand? d.strand = some X)
    (now : X.frames = { d.f with point := n, children := cs } :: callers)
    (agree : frameAgrees d.R.tc (d.R.val d.m d.f) m'.store m'.trace (d.R.rootTy d.st.frames m'.store) d.b d.f.act
      holes releasing d.output = true)
    (waits : (d.R.valuedAt d.m).SuspendedAgree m' d.st.frames holes d.f callers) :
    d.R.StackAgrees m' holes releasing X.frames := by
  obtain ⟨k, point, takes⟩ := goes
  have edge := edge_cases takes
  have real := d.reached.1
  have reach := d.reached.2.2.1
  have step := h.2.2.2.1
  have mem : d.f ∈ d.st.frames := by
    rw [frames]
    exact List.mem_cons_self
  obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 d.body
  have lt := ExitHistory.edge_lt (R := d.R) real.2.1 d.body d.atNode edge
  obtain ⟨a', state⟩ : ∃ a', d.R.stateAt d.fn k = some a' :=
    ⟨_, Realized.stateAt_of (R := d.R) d.body (pass.atNode lt).before⟩
  have carried : CapturesCarried d.R.tc (reboundAt d.b k) a' (d.R.val d.m d.f)
      (d.R.val m' { d.f with point := n, children := cs }) m'.store d.f.act :=
    ((capturesKept_step real d.m m' d.strand d.strand d.strand d.st X d.f
      { d.f with point := n, children := cs } reach step h.2.2.1 mem found rfl).1 callers now d.fn k d.b a' point
      d.body (Realized.ins_of_stateAt d.body state)).1
  have agreed := edgeKeepsAgreement C P Ty d.R d.fn d.j k d.b d.node d.output a' (d.R.val d.m d.f)
    (d.R.val m' { d.f with point := n, children := cs }) m'.store m'.trace (d.R.rootTy d.st.frames m'.store)
    d.f.act holes releasing real.1 real.2.1 d.body d.atNode edge d.out state carried agree
  have types : d.R.rootTy ({ d.f with point := n, children := cs } :: callers) = d.R.rootTy d.st.frames := by
    rw [frames]
    exact (stackRootTy_point (f := { d.f with children := cs }) d.point point).trans rootTy_children
  rw [now]
  show d.R.FrameAgreesAt m' ({ d.f with point := n, children := cs } :: callers)
      { d.f with point := n, children := cs } holes releasing ∧
    d.R.SuspendedAgree m' ({ d.f with point := n, children := cs } :: callers) holes
      { d.f with point := n, children := cs } callers
  constructor
  · refine ⟨d.fn, k, d.b, a', point, d.body, state, ?_⟩
    rw [types]
    exact agreed
  · apply (suspendedAgree_after (R := d.R) real reach step h.2.2.1 frames found now
      ({ d.f with point := n, children := cs } :: callers) holes).mp
    have above := (suspendedAgree_point (R := d.R.valuedAt d.m) (m := m') (frames := d.st.frames)
      (f := { d.f with children := cs }) d.point point holes callers).mpr (suspendedAgree_children waits)
    exact Creation.stack_types (R := d.R.valuedAt d.m) (fs := d.st.frames) types holes
      { d.f with point := n, children := cs } callers above

/-- The running frame stays at its node while its strand waits. -/
theorem stay (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    {cs : List StrandId} (found : m'.strand? d.strand = some X)
    (now : X.frames = { d.f with children := cs } :: callers)
    (agree : frameAgrees d.R.tc (d.R.val d.m d.f) m'.store m'.trace (d.R.rootTy d.st.frames m'.store) d.b d.f.act
      [] [] d.input = true)
    (waits : (d.R.valuedAt d.m).SuspendedAgree m' d.st.frames [] d.f callers) :
    d.R.StackAgrees m' [] [] X.frames := by
  have types : d.R.rootTy ({ d.f with children := cs } :: callers) = d.R.rootTy d.st.frames := by
    rw [frames]
    exact rootTy_children
  rw [now]
  show d.R.FrameAgreesAt m' ({ d.f with children := cs } :: callers) { d.f with children := cs } [] [] ∧
    d.R.SuspendedAgree m' ({ d.f with children := cs } :: callers) [] { d.f with children := cs } callers
  constructor
  · refine frameAgreesAt_of_valued (R := d.R) d.reached.1 d.reached.2.2.1 h.2.2.2.1 h.2.2.1 frames found now rfl
      d.point d.body d.state ?_
    rw [types]
    exact agree
  · apply (suspendedAgree_after (R := d.R) d.reached.1 d.reached.2.2.1 h.2.2.2.1 h.2.2.1 frames found now
      ({ d.f with children := cs } :: callers) []).mp
    exact Creation.stack_types (R := d.R.valuedAt d.m) (fs := d.st.frames) types [] { d.f with children := cs }
      callers (suspendedAgree_children waits)

/-- The frames that wait agree after events that end no reference. -/
theorem waits_inert {n : Machine P} {holes : List Place} (store : m'.store = n.store)
    (events : ∃ evs : List Event, m'.trace = n.trace ++ evs.toArray ∧ ∀ e ∈ evs, ConsumeKeeps.InertKind e.kind)
    (waits : (d.R.valuedAt d.m).SuspendedAgree n d.st.frames holes d.f callers) :
    (d.R.valuedAt d.m).SuspendedAgree m' d.st.frames holes d.f callers :=
  ConsumeKeeps.suspendedAgree_inert (R := d.R.valuedAt d.m) store events callers holes d.f waits

end RowControl
end Kernel
