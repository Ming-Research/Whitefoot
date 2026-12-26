import Whitefoot.DescribeProof.EntryArrivals

/-!
# An activation's first arrival meets what its entry asks (part L8, #1992)

`entriesDescribed` proves `EntriesDescribed`. An activation that arrives for
the first time is the program's first, at the start of the execution, or one
that a row of a caller entered by a call or a start (`entered`).

- The program's first activation has what its entry asks from the trusted base,
  which speaks of the machine's start as this arrival reads it
  (`start_reading`).
- A row's callee has the parameters, the requirements and the type invariants
  from its caller's state (`passed_meets`), and its arguments are apart by
  `EntryArgumentsApart`.

What an entry's clauses read is then available, and the way from the entry to
the arrival is the function's leading invariant statements (`entry_way`): the
new activation holds no hidden slot of a statement, since a row binds only
parameters and what a reference parameter was given (`hidden_empty`).
-/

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

theorem get?_none {s : Store} {q : Place} (none_ : s.root? q.root = none) : s.get? q = none := by
  unfold Store.get?
  rw [none_]
  obtain ⟨root, path⟩ := q
  cases path <;> rfl

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {w : Witness R} {permits : HostPermits}

/-! ## An arrival that meets its entry -/

/-- A first arrival at its function's first point that meets what the entry asks
is described. -/
theorem described_first (h : DescribePremises w permits src env) (free : RaceFreeRuns (R.code src) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} (ex : Execution (R.code src) env (m :: prior))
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
  have available := ClauseReads.reads_at_entry h.reads h.laws ex (h.ownership.counted free)
    (first_reading ex arrives first) formed atEntry meets
  exact ⟨entryPt g, sig, entry_into h.reads hg entry,
    ⟨formed, atEntry, meets.2.1, meets.1, constants_at h.reads (newest_reached ex) rfl atEntry sig, meets.2.2.1,
      meets.2.2.2, available⟩,
    entry_way h.laws h.validity h.accepts h.reads hg entry formed ex first point atEntry empty⟩

/-! ## The start of the program -/

/-- The arrival at the start of an execution is the start as the trusted base
reads it. -/
theorem start_reading {m : Machine SourcePt} (ex : Execution (R.code src) env [m]) {s : StrandId}
    {f : Frame SourcePt} (arrives : Reader.Arrives [m] s f) :
    R.reading src m [] s f = arrivalRead (R.setting src) (R.history src) referentBinding none s f m := by
  obtain ⟨r, hr, opened, took, entry⟩ := first_record ex arrives rfl
  unfold Reader.reading arrivalRead recordKey
  simp only [hr, opened, took, entry, Option.map_some, Option.getD_some, Option.bind_some, Option.bind_none,
    Option.map_none, Option.getD_none, List.lookup_nil]

theorem start_described (h : DescribePremises w permits src env) (free : RaceFreeRuns (R.code src) env)
    {m : Machine SourcePt} (ex : Execution (R.code src) env [m]) : EntryDescribed R src env m [] := by
  intro s f ready _ arrives first
  obtain ⟨machine, strand, frame⟩ := first_start ex ready
  obtain ⟨sig, signature, -, base⟩ := h.base.entry.1
  obtain ⟨g, found, entry⟩ := Option.bind_eq_some_iff.1 signature
  have point : f.point = entryOf g := by
    rw [frame]
    show (R.source src).entryPt = entryOf g
    simp only [Source.entryPt, found]
  have meets : EntryMeets (R.setting src) sig (R.reading src m [] s f) := by
    rw [start_reading ex arrives, machine, strand, frame]
    exact base
  refine described_first h free ex arrives first (List.mem_of_find?_eq_some found) point entry meets ?_
  rw [machine]
  exact get?_none (Machine.start_root?_binding _ _ _ _)

/-! ## A row's callee -/

/-- The activation a row began holds no hidden slot of a statement. -/
theorem hidden_empty (reads : R.Reads src) {m : Machine SourcePt} {store : Store} {act : ActId}
    {args : List (String × Held)} (bound : Bound m store act args) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig) (formed : sig.formed = true)
    (names : ∀ b ∈ args, ∃ x ∈ sig.contract.params, b.1 = x ∨ b.1 = entryName x) (x : String) (pos : SPos) :
    m.store.get? (Place.binding act (hiddenName x pos)) = none := by
  refine get?_none ?_
  show m.store.root? (.binding act (hiddenName x pos)) = none
  rw [bound.stored, bindArgs_unnamed store act args fun mem => ?_]
  · exact bound.fresh _
  · obtain ⟨b, hb, eq⟩ := List.mem_map.1 mem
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

end Source

end DescribeProof.EntryRows

open DescribeProof DescribeProof.EntryRows in
/-- An activation's first arrival meets what its function's entry asks, from
what the row that entered the function passes it and that those arguments are
apart. -/
theorem entriesDescribed : EntriesDescribed := by
  intro passes apart covered formed typed others rows ways references _ R w permits src env h free m prior so
  cases prior with
  | nil => exact start_described h free so.execution
  | cons made earlier =>
    intro s f ready source arrives first
    have before := soFar_before so (List.suffix_refl _)
    have calls := (rows covered formed typed others R w permits src env h free made earlier before).calls
    obtain ⟨caller, g, st0, store, events, c, fn, args, st, acts, info, inputs, a1, values, point, bound, passed⟩ :=
      entered h covered free so calls ready source first
    have gives := passes covered formed typed others rows R w permits src env h free made earlier before
      (so.before _ (List.suffix_refl _)) caller g st0 passed.ready passed.found st acts info inputs passed.state
      passed.owed passed.traced store events c args passed.ran passed.enters.passes a1 values passed.taken
    obtain ⟨sig, entry, -⟩ := h.reads.entry fn passed.mem
    obtain ⟨given, requires, invariants⟩ := passed_meets h free so.execution
      (references covered formed ways R w permits src env h free made earlier before) bound passed gives ready arrives
      first entry
    have compared := apart passes covered formed typed others rows ways references R w permits src env h free m
      (made :: earlier) so (List.cons_ne_nil _ _) s f ready arrives first sig (.inl ⟨fn, passed.mem, point, entry⟩)
    have signature := entered_signature h.accepts h.reads passed.mem entry passed.given passed.callee
    refine described_first h free so.execution arrives first passed.mem point entry
      ⟨given, compared, requires, invariants⟩ ?_
    rw [Others.read_ready h free (newest_reached so.execution) ready]
    exact hidden_empty h.reads bound passed.mem entry signature.formed
      (fun b hb => by rw [← signature.contract]; exact gives.names b hb) _ _

end Kernel
