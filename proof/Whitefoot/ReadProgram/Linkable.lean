module

public import Whitefoot.ReadProgram.Started
public import Whitefoot.Prelude.LinkedLayout

/-! # Building supplied rows before choosing the execution inputs -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude

private theorem shape {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel) :
    sel.fn.name = app.name ∧ sel.fn.boundary.supplied = true ∧ sel.fn.host = false ∧
    sel.fn.body = none ∧ (∃ t, sel.fn.boundary.results = [t]) ∧
    ((function? app.name).map (fun f => f.header.params.length) = some 1 →
      ∃ p, sel.fn.boundary.params = [p]) := by
  unfold specializationOf at chosen
  obtain ⟨f, found, built⟩ := Option.bind_eq_some_iff.mp chosen
  have name : f.name = app.name := by
    unfold function? at found
    have hit := List.find?_some found
    exact eq_of_beq hit
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨ps, read, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · obtain ⟨ty, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    refine ⟨name, rfl, rfl, rfl, ⟨ty, rfl⟩, ?_⟩
    intro one
    rw [found, Option.map_some] at one
    obtain ⟨param, header⟩ := List.length_eq_one_iff.mp (Option.some.inj one)
    rw [header, List.mapM_cons] at read
    obtain ⟨p, _, tail⟩ := Option.bind_eq_some_iff.mp read
    exact ⟨p, (show [p] = ps from Option.some.inj tail).symm⟩
  · contradiction

def namedImplementations : List String :=
  ["swap", "decision_cell_new", "decision_cell_read", "claim_written", "claim_killed",
   "map_new", "map_count", "key_set_insert", "key_set_read_key", "key_set_new",
   "key_set_bytes", "map_scan", "map_scan_within"]

set_option maxHeartbeats 2000000 in
private theorem fallback (tc : TypeCells Ty) (fn : Fn Ty RelClause) (entry next : SourcePt)
    (mem : fn.name ∈ namedImplementations) :
    windowRows.find? (·.op.spelling == fn.name) = none ∧
    (supplyNamed tc {} fn entry next).isSome = true := by
  have away : ∀ n ∈ namedImplementations, windowRows.find? (·.op.spelling == n) = none := by
    intro n h
    simp only [namedImplementations, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n <;> rfl
  refine ⟨away _ mem, ?_⟩
  simp only [namedImplementations, List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold supplyNamed
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl

def objectImplementations : List String :=
  ["shared_new", "shared_share", "shared_read", "shared_read_share", "shared_close",
   "frozen_new", "frozen_share", "decision_cell_share", "release", "map_clear"]

def boxImplementations : List String :=
  ["box_new", "box_array_filled", "box_segments_filled"]

set_option maxHeartbeats 2000000 in
private theorem objectArity {n : String} (mem : n ∈ objectImplementations) :
    (function? n).map (fun f => f.header.params.length) = some 1 := by
  simp only [objectImplementations, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h <;> subst n <;> decide

set_option maxHeartbeats 2000000 in
private theorem objectRow (tc : TypeCells Ty) (fn : Fn Ty RelClause)
    (p : BoundaryParam Ty) (entry next : SourcePt) (mem : fn.name ∈ objectImplementations) :
    ∃ d, supplyObject tc fn p entry next = some d := by
  simp only [objectImplementations, List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold supplyObject
  rcases mem with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> exact ⟨_, rfl⟩

private theorem boxRow {n : String} (mem : n ∈ boxImplementations)
    (tc : TypeCells Ty) (ts : List Ty) (cs : List CArg) (t : Ty) :
    windowRows.find? (·.op.spelling == n) = none ∧
    ∃ build, construction (P := SourcePt) tc n ts cs t = some build := by
  simp only [boxImplementations, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h <;> subst n <;> exact ⟨rfl, _, rfl⟩

def coveredImplementations := objectImplementations ++ (boxImplementations ++ namedImplementations)

/-- A successful specialization suffices for these implementations, including
the two-row input functions. No execution or successful return is required. -/
theorem builds {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (known : app.name ∈ coveredImplementations) (i : Nat) :
    ∃ d, supply (executionCells inv {}) {} sel.fn app.types sel.consts
      (suppliedPt i) (resumePt i) = some d := by
  obtain ⟨name, supplied, host, body, ⟨t, results⟩, single⟩ := shape chosen
  unfold supply
  rw [ite_eq_left (by simp [supplied, host, body, results])]
  dsimp only
  simp only [coveredImplementations, List.mem_append] at known
  rcases known with obj | box | other
  · obtain ⟨p, params⟩ := single (objectArity obj)
    rw [← name] at obj
    obtain ⟨d, made⟩ := objectRow (executionCells inv {}) sel.fn p (suppliedPt i) (resumePt i) obj
    simp only [params, made]
    exact ⟨_, rfl⟩
  · rw [← name] at box
    obtain ⟨away, build, made⟩ := boxRow box (executionCells inv {}) app.types sel.consts t
    rw [away, results]
    split <;> first | exact ⟨_, rfl⟩ | skip
    all_goals
      simp only [List.head?_cons, Option.bind_some, made]
      exact ⟨_, rfl⟩
  · rw [← name] at other
    obtain ⟨away, ok⟩ := fallback (executionCells inv {}) sel.fn (suppliedPt i) (resumePt i) other
    rw [away, results]
    split <;> first | exact ⟨_, rfl⟩ | skip
    all_goals
      simp only [List.head?_cons, Option.bind_some]
      split
      · exact ⟨_, rfl⟩
      · exact Option.isSome_iff_exists.mp ok

theorem linkRemaining {r : Parallel} {g : Given} {R : Reader} {src : SourceProgram}
    {formal : String → Nat → Option String} (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (remaining : ∀ i app s, r.outer.apps[i]? = some (app, s) →
      app.name ∉ coveredImplementations →
      ∀ z, specializationOf app.name app.types app.consts r.built.parts.inv = some z →
      s.fn.boundary = z.fn.boundary →
      ∃ d, supply (executionCells r.built.parts.inv {}) {} z.fn app.types z.consts
        (suppliedPt i) (resumePt i) = some d)
    (inputs : Inputs) : ∃ c, R.codeFor src inputs = some c := by
  refine link (numbered read).2 library ?_ inputs
  intro i app s index z chosen boundary
  by_cases known : app.name ∈ coveredImplementations
  · exact builds chosen known i
  · exact remaining i app s index known z chosen boundary

/-- For programs whose only supplied calls are in this set, link success
follows from the reading without any additional row construction premise. -/
theorem linkCovered {r : Parallel} {g : Given} {R : Reader} {src : SourceProgram}
    {formal : String → Nat → Option String} (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (covered : ∀ pair ∈ r.outer.apps, pair.1.name ∈ coveredImplementations)
    (inputs : Inputs) : ∃ c, R.codeFor src inputs = some c := by
  refine linkRemaining read library ?_ inputs
  intro i app s index missing
  exact False.elim (missing (covered (app, s) (List.mem_of_getElem? index)))

#print axioms linkCovered
#print axioms linkRemaining

end Kernel.ReadProgram.Parallel
