module

public import Whitefoot.OwnProofs.MemberControls
public import Whitefoot.CallProof.Beginnings
public import Whitefoot.ConcurrencyProof.ObjectEvents
public import Whitefoot.ConcurrencyProof.StrandTrace
public import Whitefoot.CallProof.ReturnBindings
public import Whitefoot.OwnProofs.ReferenceTracking

/-!
# The last binding read at an ordered return

The declaration and range classification belong to one variable of one
body. The last binding belongs to its actual holder. Replacing that
binding starts a new record even if the variable had no value on entry.
The record concerns the kind read, independently of validity for use.
-/

@[expose] public section


namespace Kernel.DescribeProof.Loop

variable {T : Type} {b : Body T} {runs : String → Option Bool} {x : String}
  {v : Held} {own : ActId} {tr : Kernel.History} {t u : Store} {e : Event}

/-- The preparation point saves the exact list, in order, when the
read values are references and their names, targets and support are
open. A range with no elements still needs its base to be open. -/
theorem preparedReferences (pt : SourcePt) (args : List (String × Held))
    (typed : ∀ arg ∈ args, ReturnValue b runs arg.1 arg.2)
    (names : ∀ arg ∈ args, arg.1.startsWith copyPrefix = false)
    (places : ∀ arg ∈ args, arg.2.places.all Place.isOpen = true) :
    ({ pt with caller := some (.launch none args pt.inside) } : SourcePt).refs = args := by
  unfold SourcePt.refs
  apply List.filter_eq_self.mpr
  intro arg mem
  obtain ⟨_, z, selected, _⟩ := typed arg mem
  change (arg.2.targets.isSome && !arg.1.startsWith copyPrefix && arg.2.places.all Place.isOpen) = true
  rw [(RowFormedStep.held_parts selected).1, names arg mem, places arg mem]
  rfl

/-- Keep the selection of the last write, including the base of an
empty range. Do not require a node at the member's return. -/
def ReturnRecord (b : Body T) (runs : String → Option Bool) (own : ActId) (x : String) (tr : Kernel.History) : Prop :=
  (∃ ty, b.decl? x = some (ty, .ref)) ∧
    ∃ i ts support z, lastBind tr (.binding own x) = some (i, ts, support) ∧
      recordSel ts support.base = some z ∧ z.run? = runs x

theorem ReturnRecord.keep {later : Kernel.History} (old : ReturnRecord b runs own x tr)
    (same : lastBind later (.binding own x) = lastBind tr (.binding own x)) :
    ReturnRecord b runs own x later := by
  obtain ⟨decl, i, ts, support, z, last, sel, kind⟩ := old
  exact ⟨decl, i, ts, support, z, same.trans last, sel, kind⟩

/-- An installed copy, a declaration, a reassignment and a write from
an inner member all record the selection of the value they write. -/
theorem ReturnValue.bind {ts : List Place} (value : ReturnValue b runs x v)
    (targets : v.targets = some ts) (event : e.kind = .refBind (.binding own x) ts v.support)
    (before : Kernel.History) : ReturnRecord b runs own x (before.push e) := by
  obtain ⟨decl, z, sel, kind⟩ := value
  refine ⟨decl, before.size, ts, v.support, z, ?_, (WritableStates.record_sel targets).trans sel, kind⟩
  simp [Creation.last_push, event]

/-- Logging identifies the actual selection even when the target will
leave with the activation and the write must be skipped. -/
theorem ReturnRecord.value (record : ReturnRecord b runs own x tr) (log : ExitHistory.Logged t tr)
    (get : t.root? (.binding own x) = some v) (ref : v.targets.isSome = true) : ReturnValue b runs x v := by
  obtain ⟨decl, i, ts, support, z, last, sel, kind⟩ := record
  obtain ⟨places, targets⟩ := Option.isSome_iff_exists.mp ref
  obtain ⟨_, _, logged, _⟩ := log _ v places get targets
  have eq := last.symm.trans logged
  simp only [Option.some.injEq, Prod.mk.injEq] at eq
  obtain ⟨_, rfl, rfl⟩ := eq
  exact ⟨decl, z, (WritableStates.record_sel targets).symm.trans sel, kind⟩

variable {table : Nat → String → Option Bool}
  {start : List (String × Held)} {fn : Nat}

/-- Classify each actual formation at its event boundary, where an
earlier binder of this row can already supply its holder. -/
def FormationKinds [DecidableEq T] (d : RowRun (Started SiteCode) SourcePt T)
    (runs : String → Option Bool) : Prop :=
  ∀ pre s prior, d.boundary pre s prior → ∀ e post, d.node.evs = pre ++ e :: post →
    ∀ x ∈ e.boundRefs, ∀ p z reads, e.formedPlace d.context x = some p →
      captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e x =
        some (s, z, reads) →
      RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s)
        d.f.act (boundSoFar d.f.act prior) p = some z → z.run? = runs x

theorem formationKindsOfRow [DecidableEq T] (d : RowDone (Started SiteCode) SourcePt T)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog table start = true)
    (counted : ∀ p h, d.m.store.get? p = some h → h.counted)
    (held : ReferenceKinds.HeldSo d.b (table d.fn) d.m.store d.f.act) :
    FormationKinds d.toRowRun (table d.fn) := by
  have checked : ReferenceKinds.Checked d.toRowContext table :=
    ReferenceKinds.events_formed formed d.body d.atWhole
  have initial := ReferenceKinds.kinds_of d.toRowContext (runs := table) counted held
  have shape := RowShape.endShaped d
  intro pre s prior cut e post split x bound p z reads place capture fresh
  have pos := d.toRowRun.position_of_boundary _ _ _ cut
  have le := RowShares.accesses_le d.toRowRun pre (e :: post)
  have total := (d.toRowRun.position_of_boundary _ _ _ d.toRowRun.finalBoundary).2.1
  rw [← split, total] at le
  have before := ReferenceKinds.snapshots d.toRowContext shape named checked initial
    _ s le pos.2.2.2.1
  exact (ReferenceKinds.formed_ok d.toRowContext shape named checked split cut before
    bound place capture fresh).1

/-- Walk backwards from the row's actual final store until the access
which supplied this reference. A skipped write cannot supply it. -/
theorem changedAccess [DecidableEq T] (d : RowRun (Started SiteCode) SourcePt T)
    {ts : List Place} (targets : v.targets = some ts)
    (changed : d.m.store.root? (.binding d.f.act x) ≠ some v)
    (get : d.store.root? (.binding d.f.act x) = some v) :
    ∃ access : RowAccess d, RowEvent.refBind (.binding d.f.act x) ts v.support ∈ access.added := by
  have pos := d.position_of_boundary _ _ _ d.finalBoundary
  suffices find : ∀ k, k ≤ (RowEvent.accesses d.events).length → ∀ s, d.snapshot k = some s →
      s.root? (.binding d.f.act x) = some v →
      ∃ access : RowAccess d, RowEvent.refBind (.binding d.f.act x) ts v.support ∈ access.added from
    find _ (Nat.le_of_eq pos.2.1) d.store pos.2.2.2.1 get
  intro k
  induction k with
  | zero =>
    intro _ s snap read
    change some d.m.store = some s at snap
    rw [← Option.some.inj snap] at read
    exact (changed read).elim
  | succ k ih =>
    intro le s snap read
    obtain ⟨a, index⟩ := d.access_at k le
    have next := a.snapshot_after
    rw [index, snap] at next
    have eq := Option.some.inj next
    subst s
    have claims : ∀ p value, RowEvent.access p value ∈ a.added → p.claim = true →
        (value.bind Held.targets).isNone = true := fun p value mem => d.claims p value (a.made mem)
    rcases a.advance.reference_origin claims read targets with earlier | written
    · refine ih (Nat.le_of_lt le) a.before ?_ earlier
      rw [← index]
      exact a.path.storeBefore
    · exact ⟨a, written⟩

/-- Recover the exact selection from the binding record at the access.
The two captures use the same snapshot, including for an empty range. -/
theorem returnAtAccess [DecidableEq T] (d : RowRun (Started SiteCode) SourcePt T)
    (kinds : FormationKinds d runs)
    (access : RowAccess d) {ts : List Place} (targets : v.targets = some ts)
    (record : RowEvent.refBind (.binding d.f.act x) ts v.support ∈ access.added)
    (ordinary : atomicBindMatches d.f.act d.node.evs (.binding d.f.act x) ts v.support = false) :
    ReturnValue d.b runs x v := by
  rcases d.source_records.2 access _ _ _ record with atomic | ⟨pre, ev, post, i, name, split, slot, eq, atSource⟩
  · rw [ordinary] at atomic
    cases atomic
  have sameName := (Root.binding.inj eq).2
  subst name
  obtain ⟨s, prior, cut⟩ := d.boundary_exists pre ⟨ev :: post, split.symm⟩
  obtain ⟨_, _, _, now, selected, reads, snap, capture, pick, _⟩ := atSource
  have here := (d.position_of_boundary pre s prior cut).2.2.2.1
  have sameStore : now = s := Option.some.inj (snap.symm.trans here)
  subst now
  obtain ⟨p, z, _, place, captured, _, _, ⟨ty, decl, _⟩, _, fresh⟩ :=
    d.formation_checked split cut _ (List.mem_of_getElem? slot)
  have sameSelection : z = selected := congrArg (fun y : Store × Sel × List (Nat × Place) => y.2.1)
    (Option.some.inj (captured.symm.trans capture))
  subst selected
  refine ⟨⟨ty, decl⟩, z, (WritableStates.record_sel targets).symm.trans pick, ?_⟩
  exact kinds pre s prior cut ev post split x (List.mem_of_getElem? slot) p z _ place captured fresh

/-- An inner member changes the classification evidence of the outer
binding only when it actually writes. An outer value is not required
before the first write. -/
theorem Handed.ownerValue {w : MemberAt} {ns : List String} (h : Handed w own ns t u)
    (mem : x ∈ ns)
    (inner : ∀ a, t.root? (.binding own x) = some a → ReturnValue b runs x a)
    (old : ∀ a, t.root? (.binding (w.owner own x) x) = some a → ReturnValue b runs x a)
    (get : u.root? (.binding (w.owner own x) x) = some v) : ReturnValue b runs x v := by
  obtain ⟨a, read, final⟩ := h.result x mem
  rw [final] at get
  split at get
  · exact old v get
  · cases get
    exact inner _ read

/-- When the destination changed, the handback cannot have skipped
that name. This also covers the first write into an empty owner slot. -/
theorem Handed.changedOwner {w : MemberAt} {ns : List String} (h : Handed w own ns t u)
    (mem : x ∈ ns)
    (changed : t.root? (.binding (w.owner own x) x) ≠ some v)
    (get : u.root? (.binding (w.owner own x) x) = some v) :
    t.root? (.binding own x) = some v ∧ departing own v = false := by
  obtain ⟨a, read, final⟩ := h.result x mem
  rw [final] at get
  split at get
  · exact (changed get).elim
  · rename_i stays
    cases get
    exact ⟨read, Bool.eq_false_iff.mpr stays⟩

/-- Evidence at the step that produced a private binding. A copy uses
the saved source. A write from an inner member uses its actual row
before the activation is dropped. Formation uses the store at the event. -/
inductive ReturnOrigin [DecidableEq T] (code : Started SiteCode) (sourceStep : StepSource)
    (fn : Nat) (b : Body T) (runs : String → Option Bool) (own : ActId)
    (x : String) (before : Machine SourcePt) : Held → Prop where
  | copy {source : ActId} {z : Sel} {ks : List Place}
      (read : before.store.root? (.binding source x) = some (z.capture ks))
      (log : ExitHistory.Logged before.store before.trace) (record : ReturnRecord b runs source x before.trace) :
      ReturnOrigin code sourceStep fn b runs own x before (z.capture ks)
  | writeBack {w : MemberAt} {inner : ActId} {ns : List String} {after : Store}
      {z : Sel} {ks : List Place}
      (steps : Handed w inner ns before.store after) (mem : x ∈ ns) (dest : w.owner inner x = own)
      (written : after.root? (.binding own x) = some (z.capture ks))
      (log : ExitHistory.Logged before.store before.trace) (record : ReturnRecord b runs inner x before.trace) :
      ReturnOrigin code sourceStep fn b runs own x before (z.capture ks)
  | form {v : Held} {ts : List Place} (d : RowWhole (Started SiteCode) SourcePt T)
      (program : d.R.code = code) (turn : sourceStep = .strand d.strand) (function : d.fn = fn)
      (machine : d.m = before) (act : d.f.act = own) (body : d.b = b)
      (targets : v.targets = some ts)
      (written : d.store.root? (.binding d.f.act x) = some v)
      (bound : x ∈ d.node.evs.flatMap Ev.boundRefs)
      (kinds : FormationKinds d.toRowRun runs) : ReturnOrigin code sourceStep fn b runs own x before v

/-- A binding can occur anywhere in a batch. Recover the capture at
the event boundary and follow that root through the remaining accesses.
Only writes to this private root require a newer producer. -/
theorem ReturnOrigin.binder [DecidableEq T] {before : Machine SourcePt}
    {code : Started SiteCode} {sourceStep : StepSource}
    (d : RowDone (Started SiteCode) SourcePt T)
    (program : d.R.code = code) (turn : sourceStep = .strand d.strand) (function : d.fn = fn)
    (machine : d.m = before) (act : d.f.act = own) (body : d.b = b)
    {pre : List (Ev T)} {ev : Ev T} {post : List (Ev T)}
    (split : d.node.evs = pre ++ ev :: post) (bound : x ∈ ev.boundRefs)
    (away : ∀ a : RowAccess d.toRowRun,
      (d.captures (pre ++ [ev])).accesses ≤ (RowEvent.accesses a.prior).length →
      (RowEvent.accesses a.prior).length < (RowEvent.accesses d.events).length →
      a.access.kind ≠ .read → a.access.place.root ≠ .binding d.f.act x)
    (written : d.store.root? (.binding d.f.act x) = some v)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog table start = true)
    (counted : ∀ p h, d.m.store.get? p = some h → h.counted)
    (held : ReferenceKinds.HeldSo d.b (table d.fn) d.m.store d.f.act) :
    ReturnOrigin code sourceStep fn b (table fn) own x before v := by
  obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨ev :: post, split.symm⟩
  obtain ⟨u, later, after⟩ := d.toRowRun.boundary_exists (pre ++ [ev]) ⟨post, by simp [split]⟩
  obtain ⟨sel, _, _, put⟩ := (RowBinding.binding_lookups (d := d.toRowContext.toInput)
    split bound cut after d.toRowRun.source_records).2.1 x bound
  have pos := d.toRowRun.position_of_boundary _ _ _ d.toRowRun.finalBoundary
  have snap := (d.toRowRun.position_of_boundary _ _ _ after).2.2.2.1
  have le := RowShares.accesses_le d.toRowRun (pre ++ [ev]) post
  rw [show pre ++ [ev] ++ post = d.node.evs by simp [split], pos.2.1] at le
  have kept := RowBinding.root_interval d.toRowContext.toInput (root := .binding d.f.act x)
    (start := (d.captures (pre ++ [ev])).accesses)
    (count := (RowEvent.accesses d.events).length - (d.captures (pre ++ [ev])).accesses)
    snap (Nat.le_of_eq (Nat.add_sub_cancel' le)) fun a lo hi =>
      RowOperands.advance_root a.advance _ (away a lo (by rwa [Nat.add_sub_cancel' le] at hi))
  rw [Nat.add_sub_cancel' le, ← pos.2.1, pos.2.2.2.1, Option.map_some, Option.some.injEq,
    written, put] at kept
  obtain rfl := Option.some.inj kept
  have kinds := formationKindsOfRow d named formed counted held
  rw [function] at kinds
  have member : x ∈ d.node.evs.flatMap Ev.boundRefs :=
    List.mem_flatMap.mpr ⟨ev, by simp [split], bound⟩
  refine .form (ts := sel.places) d.toRowWhole program turn function machine act body ?_ written member kinds
  cases sel <;> rfl

/-- In the final event every bound name survives to the end of the row,
including the earlier names of a multi-binding event. -/
theorem ReturnOrigin.finalBinder [DecidableEq T] {before : Machine SourcePt}
    {code : Started SiteCode} {sourceStep : StepSource}
    (d : RowDone (Started SiteCode) SourcePt T)
    (program : d.R.code = code) (turn : sourceStep = .strand d.strand) (function : d.fn = fn)
    (machine : d.m = before) (act : d.f.act = own) (body : d.b = b)
    {pre : List (Ev T)} {ev : Ev T}
    (last : d.node.evs = pre ++ [ev]) (bound : x ∈ ev.boundRefs)
    (written : d.store.root? (.binding d.f.act x) = some v)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog table start = true)
    (counted : ∀ p h, d.m.store.get? p = some h → h.counted)
    (held : ReferenceKinds.HeldSo d.b (table d.fn) d.m.store d.f.act) :
    ReturnOrigin code sourceStep fn b (table fn) own x before v := by
  refine ReturnOrigin.binder d program turn function machine act body (post := []) last bound ?_
    written named formed counted held
  intro a lo hi
  have count := (d.toRowRun.position_of_boundary _ _ _ d.toRowRun.finalBoundary).2.1
  rw [last] at count
  rw [count] at lo
  exact (Nat.not_lt_of_ge lo hi).elim

private theorem capturedRef (z : Sel) (ks : List Place) : (z.capture ks).targets.isSome = true := by
  cases z <;> rfl

theorem ReturnOrigin.value [DecidableEq T] {code : Started SiteCode} {sourceStep : StepSource}
    {before : Machine SourcePt} (changed : before.store.root? (.binding own x) ≠ some v)
    (origin : ReturnOrigin code sourceStep fn b runs own x before v) : ReturnValue b runs x v := by
  cases origin with
  | copy read log record => exact record.value log read (capturedRef _ _)
  | writeBack steps mem dest written log record =>
    subst own
    exact record.value log (steps.changedOwner mem changed written).1 (capturedRef _ _)
  | form d _program _turn _function machine act same targets written bound kinds =>
    subst b
    rw [← machine, ← act] at changed
    obtain ⟨access, record⟩ := changedAccess d.toRowRun targets changed written
    refine returnAtAccess d.toRowRun kinds access targets record ?_
    apply Bool.eq_false_iff.mpr
    intro atomic
    obtain ⟨_, _, last, begun, _⟩ := atomicBindMatches_root atomic
    obtain ⟨_, _, _, _, rfl, _⟩ := Ev.begin_of_begun begun
    rw [d.toRowRun.atomic_only (Ev.mem_of_getLast? last)] at bound
    simp [Ev.boundRefs] at bound

section Prefix

variable {C : Type} [Code C SourcePt] {c : C} {env : Env}
  {ms : Nat → Machine SourcePt} {n i : Nat}

/-- Find a producer without assuming the value is a reference. A write
of the same value preserves its type, but may change its last binding
event. The event is located separately by lastReturnBinding. -/
theorem lastValueChange (run : RunTo c env ms n) (member : own.1 ≠ [])
    (get : (ms n).store.root? (.binding own x) = some v) :
    ∃ j < n, ∃ src, stepAt c env (ms j) src = some (ms (j + 1)) ∧
      (ms j).store.root? (.binding own x) ≠ some v ∧
      ∀ k, j < k → k ≤ n → (ms k).store.root? (.binding own x) = some v := by
  induction n with
  | zero =>
    rw [run.1] at get
    rcases Machine.start_root?_some get with held | ⟨_, _, _, eq, _⟩
    · rcases held.binding rfl with ⟨eq, _⟩ | ⟨eq, _⟩
      · exact (member (congrArg Prod.fst eq)).elim
      · exact (member (congrArg Prod.fst eq)).elim
    · cases eq
  | succ n ih =>
    by_cases old : (ms n).store.root? (.binding own x) = some v
    · obtain ⟨j, lt, src, step, changed, kept⟩ := ih (run.before (Nat.le_succ n)) old
      refine ⟨j, Nat.lt_succ_of_lt lt, src, step, changed, ?_⟩
      intro k after le
      rcases Nat.eq_or_lt_of_le le with rfl | earlier
      · exact get
      · exact kept k after (Nat.le_of_lt_succ earlier)
    · obtain ⟨src, step⟩ := run.2 n (Nat.lt_succ_self n)
      refine ⟨n, Nat.lt_succ_self n, src, step, old, ?_⟩
      intro k after le
      have eq : k = n + 1 := Nat.le_antisymm le after
      exact eq.symm ▸ get

/-- Locate an event on this prefix, even if the final machine has
no step and several steps since the event added no records. -/
theorem eventAtTurn (run : RunTo c env ms n) (event : (ms n).trace[i]? = some e) :
    (ms 0).trace[i]? = some e ∨
      ∃ j < n, ∃ src, stepAt c env (ms j) src = some (ms (j + 1)) ∧
        (ms j).trace.size ≤ i ∧ (ms (j + 1)).trace[i]? = some e ∧
        e ∈ stepEvents (ms j) (ms (j + 1)) := by
  induction n with
  | zero => exact .inl event
  | succ n ih =>
    by_cases old : i < (ms n).trace.size
    · have le := Nat.le_succ n
      have pre := ObjectPlaces.tracePrefix (run.started le) (run.reaches le (Nat.le_refl _))
      have earlier := (getElem?_of_prefix pre old).symm.trans event
      rcases ih (run.before le) earlier with entry | ⟨j, lt, rest⟩
      · exact .inl entry
      · exact .inr ⟨j, Nat.lt_succ_of_lt lt, rest⟩
    · obtain ⟨src, step⟩ := run.2 n (Nat.lt_succ_self _)
      have lower := Nat.le_of_not_lt old
      exact .inr ⟨n, Nat.lt_succ_self _, src, step, lower, event, StrandTrace.mem_events lower event⟩

/-- The actual held value fixes the targets and support in the record.
In particular a member declaration needs no incoming reference to look up. -/
theorem lastReturnBinding (run : RunTo c env ms n) (member : own.1 ≠ [])
    (log : ExitHistory.Logged (ms n).store (ms n).trace)
    (get : (ms n).store.root? (.binding own x) = some v)
    {ts : List Place} (targets : v.targets = some ts) :
    ∃ (k : Nat) (ev : Event), lastBind (ms n).trace (.binding own x) = some (k, ts, v.support) ∧
      ev.kind = .refBind (.binding own x) ts v.support ∧
      ∃ j < n, ∃ src, stepAt c env (ms j) src = some (ms (j + 1)) ∧
          (ms j).trace.size ≤ k ∧ (ms (j + 1)).trace[k]? = some ev ∧
          ev ∈ stepEvents (ms j) (ms (j + 1)) := by
  obtain ⟨k, _, last, ev, atEv, kind⟩ := log _ v ts get targets
  refine ⟨k, ev, last, kind, ?_⟩
  rcases eventAtTurn run atEv with entry | step
  · rw [run.1] at entry
    have mem := List.mem_of_getElem? (Array.getElem?_toList.trans entry)
    obtain ⟨_, _, _, ⟨_, _, _, create | share⟩ | ⟨_, _, _, _, _, bind⟩⟩ := Machine.start_event mem
    · rw [kind] at create
      cases create
    · rw [kind] at share
      cases share
    · rw [kind] at bind
      have eq := (Root.binding.inj (EvKind.refBind.inj bind).1).1
      exact (member (congrArg Prod.fst eq)).elim
  · exact step

/-- A same-value write may have replaced the binding event. Read the
last record from the final log after independently classifying the value. -/
theorem returnRecordAlong (run : RunTo c env ms n) (member : own.1 ≠ [])
    (log : ExitHistory.Logged (ms n).store (ms n).trace)
    (get : (ms n).store.root? (.binding own x) = some v)
    (classified : ReturnValue b runs x v) :
    ReturnRecord b runs own x (ms n).trace ∧ v.targets.isSome = true := by
  obtain ⟨decl, z, sel, kind⟩ := classified
  have targets := (RowFormedStep.held_parts sel).1
  obtain ⟨i, _, last, _, _⟩ := lastReturnBinding run member log get targets
  refine ⟨⟨decl, i, _, v.support, z, last, (WritableStates.record_sel targets).trans sel, kind⟩, ?_⟩
  exact Option.isSome_iff_exists.mpr ⟨_, targets⟩

end Prefix

/-- Classify the private lookup before the return starts. Its selection
comes from the producing step, independently of the return's redirections
and of whether the last event wrote an equal value. -/
theorem returnValueAlong [DecidableEq T] {code : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {n : Nat}
    (run : RunTo code env ms n) (member : own.1 ≠ [])
    (get : (ms n).store.root? (.binding own x) = some v)
    (origins : ∀ j < n, ∀ source, stepAt code env (ms j) source = some (ms (j + 1)) →
      (ms j).store.root? (.binding own x) ≠ some v →
      (∀ k, j < k → k ≤ n → (ms k).store.root? (.binding own x) = some v) →
      ReturnOrigin code source fn b runs own x (ms j) v) : ReturnValue b runs x v := by
  obtain ⟨j, lt, source, step, changed, kept⟩ := lastValueChange run member get
  exact ReturnOrigin.value changed (origins j lt source step changed kept)

/-- A return identifies the member's end even when the lower frame
starts another iteration and has a different node. -/
theorem returnMarker {c : SiteCode} {prog : OwnProgram T} {nodes : NodeMap SourcePt T}
    {f below : Frame SourcePt} (back : MemberControl.returnsTo c prog nodes f below = true) :
    ∃ p, nodes.memberEnd f.point = some p := by
  unfold MemberControl.returnsTo at back
  rcases Bool.or_eq_true_iff.mp back with ordinary | member
  · unfold MemberControl.resumes at ordinary
    obtain ⟨p, found, _⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp ordinary).2
    exact ⟨p, found⟩
  · obtain ⟨p, found, _⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp member).2
    exact ⟨p, found⟩

/-- The end marker identifies the body whose declarations and tape
classify the values read by the member. -/
theorem Handed.returnAnswers {R : Reader} {wit : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {ms : Nat → Machine SourcePt} {n : Nat}
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {w : MemberAt}
    {ns : List String} {fn j : Nat} {body : Body R.BodyTy}
    (handed : Handed w f.act ns m.store u)
    (chapters : ChapterPremises wit src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (frame : OrderedFrame (R.started src start received) env m s st f)
    (node : wit.nodeOf.memberEnd f.point = some (fn, j)) (found : (R.bodies src)[fn]? = some body)
    (row : Code.rowAt (R.started src start received) f.point f.act = Row.handBackEach f.act (w.owner f.act) ns)
    (plain : st.reach.redirect = []) (log : ExitHistory.Logged m.store m.trace)
    (run : RunTo (R.started src start received) env ms n) (last : ms n = m)
    (member : f.act.1 ≠ [])
    (origins : ∀ x ∈ ns, ∀ j < n, ∀ source,
      stepAt (R.started src start received) env (ms j) source = some (ms (j + 1)) →
      ∀ v, (ms j).store.root? (.binding f.act x) ≠ some v →
      (∀ k, j < k → k ≤ n → (ms k).store.root? (.binding f.act x) = some v) →
      ReturnOrigin (R.started src start received) source fn body (wit.types.runs fn) f.act x (ms j) v) :
    ∃ a k b, wit.nodeOf.memberEnd f.point = some (a, k) ∧ (R.bodies src)[a]? = some b ∧
      (∀ x ∈ ns, ∃ ty, b.decl? x = some (ty, .ref)) ∧
      RowAnswers (R.cells src) st.reach (Code.rowAt (R.started src start received) f.point f.act)
        (ns.map (bindingKind b (wit.types.runs a))) m.store := by
  refine ⟨fn, j, body, node, found, ?_⟩
  rw [row]
  subst m
  apply handed.readsAt (m := ms n) (fn := fn) (body := body) plain chapters free frame.1.1
  intro x hx v get
  have value := returnValueAlong (fn := fn) (b := body) (runs := wit.types.runs fn)
    run member get fun j lt source step => origins x hx j lt source step v
  obtain ⟨record, ref⟩ := returnRecordAlong run member log get value
  exact record.value log get ref

#print axioms returnMarker
#print axioms preparedReferences
#print axioms returnValueAlong
#print axioms formationKindsOfRow
#print axioms ReturnOrigin.value
#print axioms ReturnOrigin.binder
#print axioms ReturnOrigin.finalBinder
#print axioms Handed.returnAnswers
#print axioms lastValueChange
#print axioms returnRecordAlong
#print axioms lastReturnBinding
#print axioms ReturnRecord.value
#print axioms returnAtAccess
#print axioms changedAccess
#print axioms Handed.ownerValue
#print axioms Handed.changedOwner

end Kernel.DescribeProof.Loop
