module

public import Whitefoot.OwnProofs.ExitControlSame
public import Whitefoot.OwnProofs.RowPrefixBindings
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.ConcurrencyProof.FrameReach

/-! # Preserving a captured binding through row and cleanup turns -/

@[expose] public section

namespace Kernel.ArrivalValues.Histories

open ControlSame RootKept StoreSame

variable {C P : Type}

/-- Inspect destinations separately from the row access list. A scope
exit schedules work, which is checked when the machine performs it. -/
def controlAway (m : Machine P) (st : Strand P) (k : Frame P) (a : ActId) (x : String) :
    Control P → Prop
  | .goto .. | .scopeExit .. | .join .. | .joinOne .. | .atomicBegin .. | .atomicEnd ..
  | .endExecution .. => True
  | .call .. | .tail .. | .start .. | .overlap .. => FrameStep.Allocated m a
  | .ret .. => st.redirect = [] ∧ a ≠ k.act ∧ ∀ q ∈ k.dests, q.root ≠ .binding a x
  | .create _ _ _ d _ | .share _ d _ | .close d _ _ | .input d _ =>
    st.redirect = [] ∧ d.root ≠ .binding a x
  | .host _ _ true .. => True
  | .host _ _ false d writes _ => st.redirect = [] ∧ ∀ q ∈ d :: writes, q.root ≠ .binding a x

private theorem newChild {m : Machine P} {a : ActId} {o : StrandId}
    (old : Lineage.Reserved m a.1) : a ≠ (o ++ [(m.counts o).started], 0) := by
  intro eq
  subst a
  exact FrameReach.notReserved m o old

private theorem orderedBinding {a : ActId} {o : StrandId} {x : String}
    (site : Nat) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (i : Nat), Lineage.Reserved m a.1 →
      Same (.binding a x) m.store (inOrderMembers m o site i es).1.store
  | [], _, _, _ => rfl
  | (_, args) :: rest, m, i, old => by
    rw [inOrderMembers_cons]
    refine Same.trans ?_ (orderedBinding (a := a) (o := o) site rest (inOrderNext m o site i args) (i + 1)
      (FrameReach.grown (FrameReach.inOrderNext_counts m o site i args) old))
    exact bindArgs_same m.store (o ++ [(m.counts o).started], 0) args
      (fun _ eq => newChild (a := a) (o := o) old (Root.binding.inj eq).1)

private theorem parallelBinding {a : ActId} {o : StrandId} {x : String}
    (s : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (i : Nat), Lineage.Reserved m a.1 →
      Same (.binding a x) m.store (startMembers m s o site cells r i es).1.store
  | [], _, _, _ => rfl
  | (entry, args) :: rest, m, i, old => by
    rw [startMembers_cons]
    refine Same.trans ?_ (parallelBinding (a := a) (o := o) s site cells r rest
      (startNext m s o site cells r i entry args) (i + 1)
      (FrameReach.grown (FrameReach.startNext_counts m s o site cells r i entry args) old))
    unfold startNext
    rw [Machine.emit_store]
    apply bindArgs_same
    exact fun _ eq => newChild (a := a) (o := o) old (Root.binding.inj eq).1

private theorem controlBinding {m u : Machine P} {env : Env} {st : Strand P} {k : Frame P}
    {fs : List (Frame P)} {ctl : Control P} {store : Store} {evs : List RowEvent}
    {stamp : WindowStamp} {accs : List Access} {eff e : List Effect} {a : ActId} {x : String}
    (away : controlAway m st k a x ctl)
    (step : applyControl env (m.afterStampedRow st.id store evs stamp) st k fs ctl accs eff = .next u e) :
    Same (.binding a x) (m.afterStampedRow st.id store evs stamp).store u.store := by
  cases ctl with
  | goto => exact .of_eq (goto_store step)
  | scopeExit => exact .of_eq (scopeExit_store step)
  | join => exact .of_eq (join_store step)
  | joinOne => exact .of_eq (joinOne_store step)
  | atomicBegin => exact .of_eq (atomicBegin_store step)
  | atomicEnd => exact .of_eq (atomicEnd_store step)
  | call =>
    apply call_same step
    rw [ReplaySteps.stamped_counts]
    intro _ eq
    have old : FrameStep.Allocated m a := away
    rw [(Root.binding.inj eq).1] at old
    exact Nat.lt_irrefl _ old.1
  | tail =>
    apply tail_same step
    rw [ReplaySteps.stamped_counts]
    intro _ eq
    have old : FrameStep.Allocated m a := away
    rw [(Root.binding.inj eq).1] at old
    exact Nat.lt_irrefl _ old.1
  | start =>
    apply start_same step
    rw [ReplaySteps.stamped_counts]
    intro _ eq
    have old : FrameStep.Allocated m a := away
    rw [(Root.binding.inj eq).1] at old
    exact FrameReach.notReserved m k.origin old.2
  | ret =>
    exact ret_same step away.1 (fun _ eq => away.2.1 (Root.binding.inj eq).1)
      (fun q h => .other (away.2.2 q h))
  | create kind =>
    refine create_ctl_same step ?_ away.1 (.other away.2)
    cases kind <;> exact fun eq => nomatch eq
  | share => exact share_ctl_same step away.1 (.other away.2)
  | close => exact close_ctl_same step away.1 (.other away.2)
  | input => exact input_ctl_same step away.1 (.other away.2)
  | host fn args waits dest writes n =>
    cases waits with
    | false => exact host_ctl_same step away.1 (fun q h => .other (away.2 q h))
    | true =>
      simp only [applyControl, ↓reduceIte] at step
      split at step
      · cases step
      · cases step
        exact .of_eq (by simp only [ControlSame.setStrand_store, Machine.emit_store, ControlSame.setCounts_store])
  | endExecution =>
    simp only [applyControl] at step
    split at step
    · cases step
    · cases step
      exact .of_eq (by simp only [ControlSame.setCounts_store, Machine.emit_store])
  | overlap members cells next =>
    let base := m.afterStampedRow st.id store evs stamp
    let counts := base.counts k.origin
    let launched := base.setCounts k.origin { counts with sites := counts.sites + 1 }
    have old : Lineage.Reserved launched a.1 := by
      apply FrameStep.reservedGrow (m := m) away.2
      intro y
      unfold launched
      rw [FrameStep.counts_ite]
      split
      · subst y
        exact Nat.le_of_eq (congrArg Counts.started (ReplaySteps.stamped_counts m st.id store evs stamp k.origin)).symm
      · unfold base
        simp only [ReplaySteps.stamped_counts, Nat.le_refl]
    simp only [applyControl] at step
    split at step
    · cases step
      rw [ControlSame.setStrand_store, Machine.noteLaunch_store]
      exact parallelBinding (o := k.origin) st.id counts.sites cells st.reach members launched 0 old
    · cases step
      rw [ControlSame.setStrand_store, Machine.noteLaunch_store, Machine.emit_store]
      exact orderedBinding (o := k.origin) counts.sites members launched 0 old

def pendingAway (a : ActId) (x : String) : Pending → Prop
  | .release q _ => q.root ≠ .binding a x
  | .endOfLife _ dest => ∀ q, dest = some q → q.root ≠ .binding a x
  | .drop b => a ≠ b

private theorem pendingBinding {m u : Machine P} {st : Strand P} {a : ActId} {x : String}
    {p : Pending} {e : List Effect} (away : pendingAway a x p)
    (step : pendingStep m st p = .next u e) : Same (.binding a x) m.store u.store := by
  cases p with
  | release =>
    simp only [pendingStep] at step
    split at step
    · rename_i w ps done
      cases step
      exact release_same (u := w) done (.other away)
    · cases step
  | endOfLife =>
    simp only [pendingStep] at step
    split at step
    · rename_i w ps done
      cases step
      apply endOfLife_same (u := w) done
      intro q hit
      refine ⟨?_, ?_, ?_, (away q hit).symm⟩ <;> intro eq <;> cases eq
    · cases step
  | drop b =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      have kept := dropActivation_same m.store b (r := .binding a x) (fun _ eq => away (Root.binding.inj eq).1)
      simpa only [ControlSame.setStrand_store, Machine.dropActivation_store, Machine.emit_store] using kept

def beginsActivation : Control P → Prop
  | .call .. | .tail .. | .start .. | .overlap .. => True
  | _ => False

/-- Non-binding roots cannot modify a suspended frame. For a binding
root, check the particular activation, not just the strand. -/
def writesHere (a : ActId) (p : Place) : Prop :=
  ∀ b name, p.root = .binding b name → b = a

/-- Check destinations outside the row access list. Return destinations
belong to the caller and need their own argument. -/
def localControl (st : Strand P) (k : Frame P) : Control P → Prop
  | .ret .. => False
  | .create _ _ _ d _ | .share _ d _ | .close d _ _ | .input d _ =>
    st.redirect = [] ∧ writesHere k.act d
  | .host _ _ false d writes _ =>
    st.redirect = [] ∧ ∀ q ∈ d :: writes, writesHere k.act q
  | _ => True

variable [Code C P]

def RowTurn (c : C) (env : Env) (m u : Machine P) (a : ActId) (x : String) : Prop :=
  ∃ s st, stepBy c env m s = some u ∧ m.strand? s = some st ∧
    ((∃ p ps, st.pending = p :: ps ∧ pendingAway a x p) ∨
      (st.pending = [] ∧ st.mode = .run ∧ ∃ k fs store evs ctl, st.frames = k :: fs ∧
        execRow st.reach (Code.rowAt c k.point k.act) m.store [] = .ok store evs ctl ∧
        (∀ access ∈ RowEvent.accesses evs, access.kind ≠ .read → access.place.root ≠ .binding a x) ∧
        controlAway m st k a x ctl))

/-- The current stack supplies freshness for every activation begun by
the control, including the entire batch at an overlap site. -/
theorem RowTurn.ofLaunch {c : C} {env : Env} {m u : Machine P} {s : StrandId}
    {st : Strand P} {k owner : Frame P} {fs : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} {x : String}
    (reach : Reaches c env (Machine.start c) m) (step : stepBy c env m s = some u)
    (look : m.strand? s = some st) (empty : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = k :: fs) (present : owner ∈ st.frames)
    (row : execRow st.reach (Code.rowAt c k.point k.act) m.store [] = .ok store evs ctl)
    (reads : ∀ access ∈ RowEvent.accesses evs, access.kind ≠ .read →
      access.place.root ≠ .binding owner.act x)
    (launch : beginsActivation ctl) : RowTurn c env m u owner.act x := by
  refine ⟨s, st, step, look, .inr ⟨empty, mode, k, fs, store, evs, ctl, stack, row, reads, ?_⟩⟩
  have member : st ∈ m.strands := List.mem_of_find?_eq_some look
  have old : FrameStep.Allocated m owner.act := by
    apply (FrameReach.struct_reaches reach).allocated member
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨FrameReach.key owner, List.mem_map.mpr ⟨owner, present, rfl⟩, rfl⟩)
  cases ctl <;> first | exact old | exact False.elim launch

#print axioms RowTurn.ofLaunch

theorem RowTurn.localCaller {c : C} {env : Env} {m u : Machine P} {s : StrandId}
    {st : Strand P} {k owner : Frame P} {fs : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P}
    (reach : Reaches c env (Machine.start c) m) (step : stepBy c env m s = some u)
    (look : m.strand? s = some st) (empty : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = k :: fs) (caller : owner ∈ fs)
    (row : execRow st.reach (Code.rowAt c k.point k.act) m.store [] = .ok store evs ctl)
    (writes : ∀ access ∈ RowEvent.accesses evs, access.kind ≠ .read → writesHere k.act access.place)
    (dest : localControl st k ctl) : ∀ x, RowTurn c env m u owner.act x := by
  have member : st ∈ m.strands := List.mem_of_find?_eq_some look
  have once := (FrameReach.struct_reaches reach).once st member
  have nd := (List.nodup_append.mp once).1
  simp only [FrameReach.keys, stack, List.map_cons, List.nodup_cons] at nd
  have apart : owner.act ≠ k.act := fun eq => nd.1 (List.mem_map.mpr
    ⟨FrameReach.key owner, List.mem_map.mpr ⟨owner, caller, rfl⟩, eq⟩)
  intro x
  have spare (p : Place) (here : writesHere k.act p) : p.root ≠ .binding owner.act x :=
    fun eq => apart (here _ _ eq)
  have reads := fun access mem write => spare _ (writes access mem write)
  by_cases launch : beginsActivation ctl
  · have present : owner ∈ st.frames := by rw [stack]; exact List.mem_cons_of_mem _ caller
    exact RowTurn.ofLaunch reach step look empty mode stack present row reads launch
  refine ⟨s, st, step, look, .inr ⟨empty, mode, k, fs, store, evs, ctl, stack, row, reads, ?_⟩⟩
  cases ctl with
  | ret => exact False.elim dest
  | create | share | close | input => exact ⟨dest.1, spare _ dest.2⟩
  | host _ _ waits =>
    cases waits with
    | true => exact True.intro
    | false => exact ⟨dest.1, fun q mem => spare q (dest.2 q mem)⟩
  | _ => first | exact True.intro | exact (launch True.intro).elim

#print axioms RowTurn.localCaller

theorem RowTurn.binding {c : C} {env : Env} {m u : Machine P} {a : ActId} {x : String}
    (turn : RowTurn c env m u a x) : u.store.root? (.binding a x) = m.store.root? (.binding a x) := by
  obtain ⟨s, st, step, look, kind⟩ := turn
  rcases kind with ⟨p, ps, owes, away⟩ | ⟨empty, mode, k, fs, store, evs, ctl, stack, row, reads, away⟩
  · obtain ⟨w, e, taken, rfl⟩ := ReplaySteps.pendingNext step look owes
    exact pendingBinding (u := w) away taken
  · obtain ⟨stamp, windows, w, e, taken, rfl⟩ :=
      ReplaySteps.rowNextOfWith step look empty mode stack row
    have before := execRow_same _ _ row (.binding a x) reads
    let next := { st with steps := st.steps + 1, windows }
    have safe : controlAway m next k a x ctl := by
      cases ctl with
      | host _ _ waits => cases waits <;> exact away
      | _ => exact away
    have after := controlBinding (st := next) (stamp := stamp) (store := store) (evs := evs) safe taken
    rw [ReplaySteps.stamped_store] at after
    exact before.trans after

#print axioms RowTurn.binding

/-- Absolute start and length determine the endpoint readings for a
fixed parent origin. Owned data and keyed selections give no reading. -/
def rangeInfo (slot : Option Held) : Option (Nat × Nat) :=
  slot.bind fun h => (h.base.bind RunBase.start).map fun start =>
    (start, (h.targets.getD []).length)

private theorem partInfo {s t : Store} {p : Place} {v : Option Held}
    (put : s.put p v = some t) (part : p.path ≠ []) :
    rangeInfo (t.root? p.root) = rangeInfo (s.root? p.root) := by
  unfold Store.put at put
  split at put
  · contradiction
  split at put
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
    have old : ∃ o, s.root? p.root = some (.owned o) := ⟨_, by assumption⟩
    obtain ⟨_, root⟩ := old
    rw [Store.root?_setRoot_self, root]
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
    have old : ∃ o, s.root? p.root = some (.owned o) := ⟨_, by assumption⟩
    obtain ⟨_, root⟩ := old
    rw [Store.root?_setRoot_self, root]
    rfl
  · cases put

theorem rowInfo {r : StrandReach} {row : Row P} {s t : Store} {evs : List RowEvent}
    {ctl : Control P} {root : Root} (ok : execRow r row s [] = .ok t evs ctl)
    (whole : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → a.place.root = root → a.place.path ≠ []) :
    rangeInfo (t.root? root) = rangeInfo (s.root? root) := by
  refine execRow_induction r row s t evs ctl ok
    (fun u _ => rangeInfo (u.root? root) = rangeInfo (s.root? root)) rfl ?_
  intro _ prior acc a added next u _ move run ih
  obtain ⟨_, he⟩ := own_execRow_extends r next u (acc ++ added) t evs ctl run
  have one : RowEvent.accesses added = [a] := move.one_access
  have mem : a ∈ RowEvent.accesses evs := by
    rw [he]
    unfold RowEvent.accesses at one ⊢
    rw [List.filterMap_append, List.filterMap_append, one]
    simp
  rcases move.storeEffect with ⟨rfl, _⟩ | ⟨_, put, nr, _⟩
  · exact ih
  by_cases same : a.place.root = root
  · subst root
    exact (partInfo put (whole a mem nr rfl)).trans ih
  · exact (congrArg rangeInfo (put_same put same : u.root? root = prior.root? root)).trans ih

/-- Whole-root writes are also allowed when the initial slot carries
no endpoint readings and the prefix has introduced no reference there.
Claims can install a value without producing a refBind record. -/
structure NoRangeWrite (s : Store) (root : Root) (evs : List RowEvent) : Prop where
  initial : rangeInfo (s.root? root) = none
  bindings : ∀ ts support, RowEvent.refBind root ts support ∉ evs
  claims : ∀ a v, RowEvent.access a v ∈ evs → a.claim = true → (v.bind Held.targets).isNone = true

theorem NoRangeWrite.prefixInfo {r : StrandReach} {start row : Row P} {s t : Store}
    {evs : List RowEvent} {root : Root} (safe : NoRangeWrite s root evs)
    (path : RowPrefix r start s row t evs) : rangeInfo (t.root? root) = none := by
  cases got : t.root? root with
  | none => rfl
  | some held =>
    cases targets : held.targets with
    | none => cases held <;> first | rfl | cases targets
    | some ts =>
      rcases path.reference_origin safe.claims got targets with prior | bound
      · rw [← prior]
        exact safe.initial
      · exact (safe.bindings _ _ bound).elim

theorem NoRangeWrite.finishInfo {r : StrandReach} {row : Row P} {s t : Store}
    {evs : List RowEvent} {root : Root} {ctl : Control P} (safe : NoRangeWrite s root evs)
    (ok : execRow r row s [] = .ok t evs ctl) :
    rangeInfo (t.root? root) = rangeInfo (s.root? root) := by
  have path : ∃ last, RowPrefix r row s last t evs := by
    refine execRow_induction r row s t evs ctl ok
      (fun u acc => ∃ last, RowPrefix r row s last u acc) ⟨_, .entry⟩ ?_
    intro _ _ _ _ _ _ _ pre move _ _
    exact ⟨_, pre.step move⟩
  obtain ⟨_, pre⟩ := path
  exact (safe.prefixInfo pre).trans safe.initial.symm

/-- At a saved slot, inspect non-read paths. At a slot initially
without a range, the binding and claim records suffice instead. -/
def RangeEdits (s : Store) (root : Root) (evs : List RowEvent) : Prop :=
  (∀ access ∈ RowEvent.accesses evs, access.kind ≠ .read →
    access.place.root = root → access.place.path ≠ []) ∨ NoRangeWrite s root evs

theorem RangeEdits.info {r : StrandReach} {row : Row P} {s t : Store}
    {evs : List RowEvent} {root : Root} {ctl : Control P} (safe : RangeEdits s root evs)
    (ok : execRow r row s [] = .ok t evs ctl) :
    rangeInfo (t.root? root) = rangeInfo (s.root? root) :=
  safe.elim (rowInfo ok) (fun plain => plain.finishInfo ok)

#print axioms NoRangeWrite.prefixInfo
#print axioms RangeEdits.info

def PartTurn (c : C) (env : Env) (m u : Machine P) (a : ActId) (x : String) : Prop :=
  ∃ s st k fs store evs ctl, stepBy c env m s = some u ∧ m.strand? s = some st ∧
    st.pending = [] ∧ st.mode = .run ∧ st.frames = k :: fs ∧
    execRow st.reach (Code.rowAt c k.point k.act) m.store [] = .ok store evs ctl ∧
    RangeEdits m.store (.binding a x) evs ∧
    controlAway m st k a x ctl

/-- An ordinary reference formation and an atomic binding both write
the executing activation. This uses only the records and the claim
check, independently of which valuation will be used at the landing. -/
theorem NoRangeWrite.ofRecords {T : Type} {tc : TypeCells T} {val : Valuation}
    {s : Store} {act owner : ActId} {x : String} {evs : List (Ev T)}
    {captures : List (RefCapture T)} {events : List RowEvent}
    (apart : owner ≠ act) (initial : rangeInfo (s.root? (.binding owner x)) = none)
    (records : matchRefRecords tc val s act (atomicBindMatches act evs) captures events = true)
    (claims : ∀ a v, RowEvent.access a v ∈ events → a.claim = true → (v.bind Held.targets).isNone = true) :
    NoRangeWrite s (.binding owner x) events := by
  refine ⟨initial, ?_, claims⟩
  intro ts support mem
  rcases matchRefRecords_origin records mem with ⟨_, _, same, _⟩ | begun
  · exact apart (Root.binding.inj same).1
  · obtain ⟨_, _, _, _, same⟩ := atomicBindMatches_root begun
    exact apart (Root.binding.inj same).1

/-- On a checked row, whole-slot exclusion for a lower frame is needed
only at slots that already carry numerical range information. -/
theorem PartTurn.ofStepRow {T : Type} [DecidableEq T] (d : StepRow C P T)
    {u : Machine P} {owner : Frame P} {fs : List (Frame P)} {x : String}
    (reach : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (step : stepBy d.R.code d.R.env d.m d.strand = some u)
    (stack : d.st.frames = d.f :: fs) (caller : owner ∈ fs)
    (saved : rangeInfo (d.m.store.root? (.binding owner.act x)) ≠ none →
      ∀ access ∈ RowEvent.accesses d.events, access.kind ≠ .read →
        access.place.root = .binding owner.act x → access.place.path ≠ [])
    (away : controlAway d.m d.st d.f owner.act x d.ctl) :
    PartTurn d.R.code d.R.env d.m u owner.act x := by
  obtain ⟨_, _, look, empty, mode, _⟩ := d.running
  refine ⟨d.strand, d.st, d.f, fs, d.store, d.events, d.ctl, step, look, empty, mode,
    stack, d.result, ?_, away⟩
  by_cases initial : rangeInfo (d.m.store.root? (.binding owner.act x)) = none
  · have member : d.st ∈ d.m.strands := List.mem_of_find?_eq_some look
    have nd := (List.nodup_append.mp ((FrameReach.struct_reaches reach).once d.st member)).1
    simp only [FrameReach.keys, stack, List.map_cons, List.nodup_cons] at nd
    have apart : owner.act ≠ d.f.act := fun eq => nd.1 (List.mem_map.mpr
      ⟨FrameReach.key owner, List.mem_map.mpr ⟨owner, caller, rfl⟩, eq⟩)
    exact .inr (NoRangeWrite.ofRecords apart initial d.records.2 d.claims)
  · exact .inl (saved initial)

#print axioms PartTurn.ofStepRow

theorem PartTurn.info {c : C} {env : Env} {m u : Machine P} {a : ActId} {x : String}
    (turn : PartTurn c env m u a x) :
    rangeInfo (u.store.root? (.binding a x)) = rangeInfo (m.store.root? (.binding a x)) := by
  obtain ⟨s, st, k, fs, store, evs, ctl, step, look, empty, mode, stack, row, whole, away⟩ := turn
  obtain ⟨stamp, windows, w, e, taken, rfl⟩ :=
    ReplaySteps.rowNextOfWith step look empty mode stack row
  let next := { st with steps := st.steps + 1, windows }
  have safe : controlAway m next k a x ctl := by
    cases ctl with
    | host _ _ waits => cases waits <;> exact away
    | _ => exact away
  have after := controlBinding (st := next) (stamp := stamp) (store := store) (evs := evs) safe taken
  rw [ReplaySteps.stamped_store] at after
  exact (congrArg rangeInfo (show w.store.root? (.binding a x) = store.root? (.binding a x) from after)).trans
    (whole.info row)

#print axioms PartTurn.info

/-- A waiting call writes the supplied prefix on production and the
result on resumption. In both cases use the redirected addresses. -/
def HostTurn (c : C) (env : Env) (m u : Machine P) (a : ActId) (x : String) : Prop :=
  ∃ s st k dest writes next, m.strand? s = some st ∧
    ((st.mode = .host k dest writes next none ∧ stepAt c env m (.host s) = some u ∧
      ∀ pv ∈ (writes.map st.reached).zip (env.inputs.hostWrites st.origin k),
        pv.1.root ≠ .binding a x) ∨
     (∃ v, st.mode = .host k dest writes next (some v) ∧ st.pending = [] ∧
       stepBy c env m s = some u ∧ (st.reached dest).root ≠ .binding a x))

theorem HostTurn.binding {c : C} {env : Env} {m u : Machine P} {a : ActId} {x : String}
    (turn : HostTurn c env m u a x) : u.store.root? (.binding a x) = m.store.root? (.binding a x) := by
  obtain ⟨s, st, k, dest, writes, next, look, kind⟩ := turn
  rcases kind with ⟨mode, step, away⟩ | ⟨v, mode, empty, step, away⟩
  · obtain ⟨st', k', dest', writes', next', n, _, hit, _, host, produced, rfl⟩ :=
      Strands.stepAt_host step
    have eq := Option.some.inj (look.symm.trans hit)
    subst st'
    rw [mode] at host
    cases host
    obtain ⟨w, pairs, rfl⟩ := HostCalls.produce_step produced
    have kept := writePairs_same (r := .binding a x) _ _ _ pairs (fun pv mem => .other (away pv mem))
    rw [Machine.emit_store] at kept
    exact kept
  · obtain ⟨w, e, taken⟩ := stepBy_next step
    rw [ReplaySteps.commitOf step taken]
    obtain ⟨live, ⟨y, hit, running⟩, more⟩ := stepStrand_next_shape taken
    have eq := Option.some.inj (look.symm.trans hit)
    subst y
    obtain ⟨_, out, _, write, rfl⟩ := HostCalls.resume_step live look running more empty mode taken
    have kept := lifecycleWrite_same (r := .binding a x) write (.other away)
    rw [Machine.emit_store] at kept
    exact kept

#print axioms HostTurn.binding

end Kernel.ArrivalValues.Histories
