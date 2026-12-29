import Whitefoot.StateProof.CallAttributed
import Whitefoot.StateProof.EntryApart
import Whitefoot.StateProof.ExitView

/-!
# Writes in a physical argument comparison

The comparison includes the reads needed to select each region and
the reads of contracts. Only a terminal part of a written region can
cover a supplied write.
-/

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
  have region : ∀ (r : RowRegion) (eval : Term → Option Int),
      r.region (fun t => match t with | .name x => eval (.name x) | _ => none) = r.region eval := by
    intro r eval
    rfl
  unfold RowRegion.parts
  rw [region]
  exact w.shown

end Kernel.DescribeProof.Returns
