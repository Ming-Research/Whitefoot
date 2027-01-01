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
    sel.fn.body = none ∧ ∃ t, sel.fn.boundary.results = [t] := by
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
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · obtain ⟨ty, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    exact ⟨name, rfl, rfl, rfl, ty, rfl⟩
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

/-- A successful specialization suffices for these implementations, including
the two-row input functions. No execution or successful return is required. -/
private theorem builds {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (known : app.name = "shared_close" ∨ app.name ∈ namedImplementations) (i : Nat) :
    ∃ d, supply (executionCells inv {}) {} sel.fn app.types sel.consts
      (suppliedPt i) (resumePt i) = some d := by
  obtain ⟨name, supplied, host, body, t, results⟩ := shape chosen
  unfold supply
  rw [ite_eq_left (by simp [supplied, host, body, results])]
  dsimp only
  rcases known with close | other
  · obtain ⟨original, p, params, _⟩ := LinkedSites.close_boundary chosen close
    rw [params]
    simp only [supplyObject, original]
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
      app.name ∉ "shared_close" :: namedImplementations →
      ∀ z, specializationOf app.name app.types app.consts r.built.parts.inv = some z →
      s.fn.boundary = z.fn.boundary →
      ∃ d, supply (executionCells r.built.parts.inv {}) {} z.fn app.types z.consts
        (suppliedPt i) (resumePt i) = some d)
    (inputs : Inputs) : ∃ c, R.codeFor src inputs = some c := by
  refine link (numbered read).2 library ?_ inputs
  intro i app s index z chosen boundary
  by_cases known : app.name ∈ "shared_close" :: namedImplementations
  · exact builds chosen (List.mem_cons.mp known) i
  · exact remaining i app s index known z chosen boundary

#print axioms linkRemaining

end Kernel.ReadProgram.Parallel
