module

public import Whitefoot.DescribeProof.EntryArrivals

/-!
# An activation's first arrival meets what its entry asks (part L8, #1992)

`entriesDescribed` proves `EntriesDescribed`. An activation that arrives for
the first time is the program's first, at the start of the execution, or one
that a row of a caller entered by a call or a start (`entered`).

- The program's first activation has what its entry asks from the trusted base,
  which speaks of the machine's start as this arrival reads it
  (`entry_reading`).
- A row's callee has the parameters, the requirements and the type invariants
  from its caller's state (`passed_meets`), and its arguments are apart by
  `EntryArgumentsApart` (`EntryArguments.lean`).

What an entry's clauses read is then available, and the way from the entry to
the arrival is the function's leading invariant statements (`entry_way`): the
new activation holds no hidden slot of a statement, since a row binds only
parameters and what a reference parameter was given (`hidden_empty`).
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.EntryRows

open _root_.Kernel.DescribeProof.Formed

/-! ## The names a row binds -/

/-- A statement's hidden slot has a position in its name. -/
theorem declared_hidden (x : String) (pos : SPos) : declaredInBody (hiddenName x pos) = true := by
  unfold declaredInBody hiddenName binderName
  rw [List.contains_iff_mem, String.toList_append, String.toList_append]
  exact List.mem_append_left _ (List.mem_append_right _ (by decide +kernel))

/-- What keeps a parameter's reference has no position in its name. -/
theorem declared_entry {x : String} (plain : declaredInBody x = false) : declaredInBody (entryName x) = false := by
  have parts : (entryName x).toList = "$in".toList ++ x.toList := by
    show ("$in" ++ x).toList = _
    exact String.toList_append
  unfold declaredInBody at plain ⊢
  rw [Bool.eq_false_iff] at plain ⊢
  intro there
  rw [List.contains_iff_mem, parts] at there
  rcases List.mem_append.1 there with first | rest
  · exact absurd first (by decide +kernel)
  · exact plain (List.contains_iff_mem.2 rest)

/-- A formed entry's contract names its parameters. -/
theorem params_named {σ : StateSetting} {sig : EntrySig σ} (formed : sig.formed = true) :
    sig.contract.params = sig.params.map (·.1) := by
  have parts := formed
  unfold EntrySig.formed at parts
  simp only [Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, names⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := parts
  exact (beq_iff_eq.1 names).symm

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits}

/-! ## An arrival that meets its entry -/

/-- A first arrival at its function's first point that meets what the entry asks
is described. -/
theorem described_first {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (arrives : Reader.Arrives (m :: prior) s f)
    (first : R.lastPoint src prior s f = none) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    (point : f.point = entryOf g) {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    (meets : EntryMeets (R.setting src) sig (R.reading src m prior s f))
    (empty : m.store.get? (Place.binding f.readAct (hiddenName "result" f.point.pos)) = none) :
    ∃ start sig, SymCode.into (R.symbolic src) start = .entry sig ∧
      EntryArrival (R.setting src) sig (R.reading src m prior s f) ∧
      ∃ last to_, (∃ t ends, R.Moment src m prior s f t ends ∧
          R.StepWay src (R.ValidIn src f.readAct t ends) start (R.reading src m prior s f) (fun _ => True)
            (SPt.of f.point) last to_) ∧
        Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f) ∧
        VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) to_ ∧
        R.SlotsHold src f (R.reading src m prior s f) to_ := by
  obtain ⟨atEntry, -⟩ := first_places ex arrives first
  have formed := entry_formed h.accepts h.reads hg entry
  have available := ClauseReads.reads_at_entry_prefix h.reads h.laws ex
    (fun n hn => by
      obtain ⟨before, after, eq⟩ := List.append_of_mem hn
      exact (h.suffix ex ⟨before, eq.symm⟩).countedAt)
    (first_reading ex arrives first) formed atEntry meets
  exact ⟨entryPt g, sig, entry_into h.reads hg entry,
    ⟨formed, atEntry, meets.2.1, meets.1, constants_at h.reads (newest_reached ex) rfl atEntry sig, meets.2.2.1,
      meets.2.2.2, available⟩,
    entry_way h.laws h.validity h.accepts h.reads hg entry formed ex first point atEntry empty⟩

/-! ## The names an entry is given -/

/-- What an entry's call binds is named after the parameters, so no name of it
is a statement's hidden slot. -/
theorem hidden_unnamed (reads : R.Reads src) {args : List (String × Held)} {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    (formed : sig.formed = true) (names : ∀ b ∈ args, ∃ x ∈ sig.contract.params, b.1 = x ∨ b.1 = entryName x)
    (x : String) (pos : SPos) : hiddenName x pos ∉ args.map (·.1) := by
  intro mem
  obtain ⟨b, hb, eq⟩ := List.mem_map.1 mem
  obtain ⟨y, hy, named⟩ := names b hb
  obtain ⟨sig', entry', -, params, -⟩ := reads.entry g hg
  rw [entry] at entry'
  cases entry'
  rw [params_named formed, params] at hy
  have plain := (reads.parameters g hg y hy).2
  have hidden : declaredInBody b.1 = true := by
    rw [eq]
    exact declared_hidden x pos
  rcases named with e | e
  · rw [e, plain] at hidden
    cases hidden
  · rw [e, declared_entry plain] at hidden
    cases hidden

/-- The program's entry is given its parameters' arguments, and each reference
again under the name that keeps it. -/
theorem receives_names {T : Type} {params : List (String × T × Bool)} {args : List (String × Held)}
    (h : Receives params args) : ∀ b ∈ args, ∃ x ∈ params.map (·.1), b.1 = x ∨ b.1 = entryName x := by
  intro b hb
  have parts := List.take_append_drop params.length args
  rw [← parts] at hb
  rcases List.mem_append.1 hb with hb | hb
  · refine ⟨b.1, ?_, .inl rfl⟩
    rw [← h.1]
    exact List.mem_map.2 ⟨b, hb, rfl⟩
  · rw [h.2] at hb
    obtain ⟨⟨q, r⟩, hq, eq⟩ := List.mem_filterMap.1 hb
    split at eq
    · cases eq
      exact ⟨q.1, List.mem_map.2 ⟨q, (List.of_mem_zip hq).1, rfl⟩, .inr rfl⟩
    · cases eq

/-! ## The start of the program -/

/-- The first arrival of an activation is its machine as the trusted base reads
an entry in it. -/
theorem entry_reading {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: prior)) {s : StrandId}
    {f : Frame SourcePt} (arrives : Reader.Arrives (m :: prior) s f) (first : R.lastPoint src prior s f = none) :
    R.reading src m prior s f = arrivalRead (R.setting src) (R.history src) referentBinding none s f m := by
  obtain ⟨r, hr, opened, took, entry⟩ := first_record ex arrives first
  unfold Reader.reading arrivalRead recordKey
  simp only [hr, opened, took, entry, Option.map_some, Option.getD_some, Option.bind_some, Option.bind_none,
    Option.map_none, Option.getD_none, List.lookup_nil]

theorem start_described {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m)
    (ex : Execution (R.started src entryStart received) env [m]) : EntryDescribed R src env entryStart m [] := by
  intro s f ready _ arrives first
  obtain ⟨machine, strand, frame⟩ := first_start ex ready
  obtain ⟨sig, signature, receives, base, -⟩ := h.base.entry.1
  obtain ⟨g, found, entry⟩ := Option.bind_eq_some_iff.1 signature
  have point : f.point = entryOf g := by
    rw [frame]
    show (R.source src).entryPt = entryOf g
    simp only [Source.entryPt, found]
  have meets : EntryMeets (R.setting src) sig (R.reading src m [] s f) := by
    rw [entry_reading ex arrives first, machine, strand, frame]
    exact base
  have mem := List.mem_of_find?_eq_some found
  have formed := entry_formed h.accepts h.reads mem entry
  refine described_first h ex arrives first mem point entry meets ?_
  have own : f.readAct = entryStart.act := by
    rw [Others.read_ready h ready, frame]
    rfl
  rw [machine, own]
  refine FrameStep.get?_of_root?_none (Machine.start_root?_none (fun k held => ?_) fun x constant => ?_)
  · have held : entryStart.Holds (.binding entryStart.act (hiddenName "result" f.point.pos)) k := held
    rcases held.binding rfl with ⟨-, arg⟩ | ⟨first', _, -, caller⟩
    · exact hidden_unnamed h.reads mem entry formed
        (fun b hb => by rw [params_named formed]; exact receives_names receives b hb) _ _ (List.mem_map.2 ⟨_, arg, rfl⟩)
    · rw [EntryStart.act_of_caller (List.mem_map.2 ⟨_, caller, rfl⟩)] at first'
      simp at first'
  · have constant : Root.binding entryStart.act (hiddenName "result" f.point.pos) = .constant x := constant
    cases constant

/-! ## A row's callee -/

/-- The activation a row began holds no hidden slot of a statement. -/
theorem hidden_empty (reads : R.Reads src) {m : Machine SourcePt} {store : Store} {act : ActId}
    {args : List (String × Held)} (bound : EntryBindings m store act args) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig) (formed : sig.formed = true)
    (names : ∀ b ∈ args, ∃ x ∈ sig.contract.params, b.1 = x ∨ b.1 = entryName x) (x : String) (pos : SPos) :
    m.store.get? (Place.binding act (hiddenName x pos)) = none := by
  refine FrameStep.get?_of_root?_none ?_
  show m.store.root? (.binding act (hiddenName x pos)) = none
  rw [bound.roots, bindArgs_unnamed store act args (hidden_unnamed reads hg entry formed names x pos)]
  exact bound.fresh _

end Source

end DescribeProof.EntryRows

open DescribeProof DescribeProof.EntryRows in
/-- An activation's first arrival meets what its function's entry asks, from
what the row that entered the function passes it and that those arguments are
apart. -/
theorem entriesDescribed : EntriesDescribed := by
  intro passes apart covered formed typed others rows ways references _ R w permits src env entryStart received
    h free m prior so
  have lands := h.lands free so.execution
  cases prior with
  | nil => exact start_described lands so.execution
  | cons made earlier =>
    intro s f ready source arrives first
    obtain ⟨atRow, past, caller, g, st0, store, events, c, fn, args, st, acts, info, inputs, a1, values, sub, point, bound, passed⟩ :=
      entered lands (h.frozenUnread free _ (newest_reached so.execution)).1 covered so (fun n prior sub =>
        (rows covered formed typed others R w permits src env entryStart received h free n prior
          (soFar_before so sub)).calls) ready source first
    have before := soFar_before so sub
    have gives := passes covered formed typed others rows R w permits src env entryStart received h free atRow past
      before (so.before _ sub) caller g st0 passed.ready passed.found st acts info inputs passed.state
      passed.owed passed.traced store events c (entryOf fn) args passed.ran passed.enters a1 values passed.taken
    obtain ⟨sig, entry, -⟩ := h.reads.entry fn passed.mem
    have signed := source_signed h.accepts h.reads passed.mem entry passed.given passed.callee
    obtain ⟨given, requires, invariants⟩ := passed_meets lands so.execution sub
      (references covered formed ways R w permits src env entryStart received h free atRow past before) bound
      passed.toPassedTo gives ready arrives first signed
    have compared := apart passes covered formed typed others rows ways references R w permits src env
      entryStart received h free m (made :: earlier) so (List.cons_ne_nil _ _) s f ready arrives first sig
      (.inl ⟨fn, passed.mem, point, entry⟩)
    have signature := signed.entered
    refine described_first lands so.execution arrives first passed.mem point entry
      ⟨given, compared, requires, invariants⟩ ?_
    rw [Others.read_ready lands ready]
    exact hidden_empty h.reads bound.bindings passed.mem entry signature.formed
      (fun b hb => by rw [← signature.named]; exact gives.names b hb) _ _

end Kernel
