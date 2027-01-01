module

public import Whitefoot.EntryReturnStatements
public import Whitefoot.StateProof.CallAttributed
public import Whitefoot.StateProof.EntryApart
public import Whitefoot.StateProof.ExitView

/-!
# Writes in a physical argument comparison

The comparison includes the reads needed to select each region and
the reads of contracts. Only a terminal part of a written region can
cover a supplied write.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof RegionReads

variable {σ : StateSetting} {sig : EntrySig σ} {s : Store}
  {params : List (RootEntry σ.toRelSetting)} {p : ComparedPart}

/-- A physical write has an origin in the ordered comparison. -/
structure ComparedWrite (σ : StateSetting) (sig : EntrySig σ) (s : Store)
    (params : List (RootEntry σ.toRelSetting)) (p : ComparedPart) where
  root : String
  reads : FormalReads
  known : (root, reads) ∈ (entryRoots σ sig).known
  argument : RootEntry σ.toRelSetting
  found : params.find? (fun x => x.name == reads.parameter) = some argument
  ty : σ.Ty
  refers : σ.referent argument.ty = some ty
  row : RowRegion
  written : row ∈ reads.writes
  declared : p.declared = some row
  part : ObservedPart
  shown : part ∈ EntryApart.shown σ (entryIndex σ sig s params reads) s ty argument.held
    (row.region (entryIndex σ sig s params reads))
  terminal : part.support = false
  physical : physicalObservation argument.held part = some p.place

/-- Invert both levels of grouping, retaining the row rather than
looking it up by the name of its parameter. -/
theorem comparison_write {parts : List ComparedPart}
    (made : comparisonParts σ sig s params = some parts)
    (mem : p ∈ parts) (writes : p.writes = true) :
    Nonempty (ComparedWrite σ sig s params p) := by
  unfold comparisonParts at made
  obtain ⟨groups, grouped, eq⟩ := Option.bind_eq_some_iff.1 made
  change some groups.flatten = some parts at eq
  cases eq
  obtain ⟨group, hg, hp⟩ := List.mem_flatten.1 mem
  obtain ⟨⟨root, d⟩, known, got⟩ := (ExitProof.mapM_mem _ _ _ grouped).2 group hg
  obtain ⟨e, found, got⟩ := Option.bind_eq_some_iff.1 got
  obtain ⟨ty, refers, got⟩ := Option.bind_eq_some_iff.1 got
  obtain ⟨rows, rowsAt, got⟩ := Option.bind_eq_some_iff.1 got
  obtain ⟨contracts, clauses, eq⟩ := Option.bind_eq_some_iff.1 got
  change some (rows ++ contracts).flatten = some group at eq
  cases eq
  obtain ⟨ps, hps, hp⟩ := List.mem_flatten.1 hp
  rcases List.mem_append.1 hps with row | clause
  · obtain ⟨r, _, loc⟩ := (ExitProof.mapM_mem _ _ _ rowsAt).2 ps row
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 loc
    cases eq
    obtain ⟨part, shown, atPlace⟩ := List.mem_filterMap.1 hp
    obtain ⟨place, physical, rfl⟩ := Option.map_eq_some_iff.1 atPlace
    obtain ⟨written, terminal⟩ := Bool.and_eq_true_iff.1 writes
    refine ⟨⟨root, d, known, e, found, ty, refers, r, List.contains_iff_mem.1 written, rfl,
      part, ?_, by simpa using terminal, physical⟩⟩
    unfold EntryApart.shown
    revert shown
    cases e.held <;> exact id
  · obtain ⟨_, _, loc⟩ := (ExitProof.mapM_mem _ _ _ clauses).2 ps clause
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 loc
    cases eq
    obtain ⟨_, _, atPlace⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 atPlace
    cases writes

/-- A successfully resolved row lists the same terminal part. -/
theorem ComparedWrite.listed (w : ComparedWrite σ sig s params p) {ps : List Place}
    (resolved : w.row.places σ (fun x => entryIndex σ sig s params w.reads (.name x))
      w.ty w.argument.held (captureContents s w.argument.held) = some ps) : p.place ∈ ps := by
  refine (CallAttributed.places_parts resolved).2 w.part ?_ w.terminal p.place w.physical
  exact w.shown

/-- The comparison's write list comes from the declared writes
of this parameter, with the original region unchanged. -/
theorem ComparedWrite.in_row (w : ComparedWrite σ sig s params p) (formed : sig.formed = true) :
    (w.reads.parameter, w.row) ∈ σ.rowWrites sig.fn := by
  have known := w.known
  rw [(entryRoots_shape formed).known] at known
  obtain ⟨a, _, eq⟩ := List.mem_map.1 known
  have reads : w.reads = formalReads σ sig a.1 := (Prod.mk.inj eq).2.symm
  have written := w.written
  rw [reads] at written ⊢
  obtain ⟨⟨x, r⟩, mem, found⟩ := List.mem_filterMap.1 written
  change (if x == a.1 then some r else none) = some w.row at found
  split at found
  · rename_i same
    obtain rfl := beq_iff_eq.1 same
    obtain rfl := Option.some.inj found
    exact mem
  · cases found

/-- Only the constant case of a readable caller root is excluded.
A supplied definition opens no states of its own. -/
theorem kept_passed {strand : StrandId} {held : List ObjId} {act : ActId} {q : Place}
    (kept : KeptRoot strand held act q.root) (mutable : ∀ x, q.root ≠ .constant x) :
    PassedIn [] s act q := by
  obtain ⟨readable, outside⟩ := kept
  cases eq : q.root with
  | binding a x => exact .inl ⟨a, x, eq, fun same => outside x (same ▸ eq)⟩
  | constant x => exact (mutable x eq).elim
  | state o => exact .inr ⟨o, eq, fun ⟨_, mem, _⟩ => nomatch mem⟩
  | frozen | word => rw [eq] at readable; cases readable

/-- The covering region of an actual write to a kept nonconstant
root, identified at the entry of this very execution. -/
theorem supplied_write {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {first m : Machine SourcePt} {s₀ strand : StrandId} {y st : Strand SourcePt} {f g : Frame SourcePt}
    {fn : String} {signature : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
    {written : List (R.setting src).Ty} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    {held : List ObjId} {a : Access}
    (definitions : SuppliedMeets (R.setting src) (R.history src) (R.declaration src) (R.layout src)
      (R.code src) env (R.startOf src start))
    (run : SuppliedRuns (R := R) src env start first s₀ y f m strand st g fn signature ty written)
    (row : execRow st.reach (Code.rowAt (R.code src) g.point g.act) m.store [] = .ok store events ctl)
    (mem : a ∈ RowEvent.accesses events) (write : a.writes = true)
    (kept : KeptRoot strand held g.act a.place.root) (mutable : ∀ x, a.place.root ≠ .constant x) :
    ∀ {out : Store} {args : List (RootEntry (R.setting src).toRelSetting)},
      comparisonParts (R.setting src) signature first.store (R.enteredWith src signature first s₀ f) =
        comparisonParts (R.setting src) signature out args →
      ∃ p : ComparedPart, p.place.covers a.place = true ∧
        Nonempty (ComparedWrite (R.setting src) signature out args p) := by
  intro out args same
  have access := (definitions first m s₀ strand y st f g fn signature ty written run.began run.entry run.first
    run.since run.runs run.invocation run.point run.declared run.meets).2 store events ctl row
  obtain ⟨parts, made, p, hp, permits⟩ := access.1 a mem (kept_passed kept mutable)
  have both : p.writes = true ∧ p.place.covers a.place = true := by
    unfold ComparedPart.permitsAccess at permits
    rw [write] at permits
    split at permits
    · cases permits
    · split at permits
      · cases permits
      · split at permits
        · simp at permits
        · simpa using permits
  exact ⟨p, both.2, comparison_write (same.symm.trans made) hp both.1⟩

end Kernel.DescribeProof.Returns
