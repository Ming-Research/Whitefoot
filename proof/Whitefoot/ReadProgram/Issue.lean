module

public import Whitefoot.ReadProgram.Installed
public import Whitefoot.ReadProgram.Released
public import Whitefoot.DescribeProof.RowCalls

/-! # Parameter order at a refreshed call or start -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude

private theorem issuedIndex {b : Built} {o : Outer} {sel : Selected}
    {caller : String} {offset : Nat} {t : CallTarget} {i : Nat}
    (lookup : (rowInputs b o sel).target caller offset = some t)
    (kind : t.kind = .supplied (suppliedPt i)) :
    targetAtIndex b.relationInput.cells (o.apps.map Prod.fst)
      (o.apps.map (·.2.fn)) i = some t := by
  simp only [rowInputs, linkedParams] at lookup
  split at lookup
  · rename_i j _
    obtain ⟨_, _, _, _, _, eq⟩ := targetAtIndex_origin lookup
    rw [eq] at kind
    have index : [j] = [i] := congrArg SourcePt.pos (TargetKind.supplied.inj kind)
    cases index
    exact lookup
  · cases lookup
    cases kind
  · cases lookup
    cases kind
  · cases lookup

/-- The refreshed target has the source target's ordered binding modes.
No equality of release walks across map inputs is required. -/
theorem issueBindings {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
    {r : Parallel} {g : Given} {formal : String → Nat → Option String}
    (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (params : (R.params src).target = r.code.base.params.target)
    (prepared : R.codeFor src env.inputs = some c)
    {caller : String} {offset : Nat} {target : CallTarget} {entry : SourcePt}
    (actual : c.sites.base.params.target caller offset = some target)
    (kind : target.kind = .supplied entry) :
    ∃ old, (R.params src).target caller offset = some old ∧ old.kind = .supplied entry ∧
      target.name = old.name ∧ target.params = old.params ∧
      ∀ args, target.Binds args ↔ old.Binds args := by
  obtain ⟨old, lookup, supplied, name, _⟩ := Reader.originalTarget prepared actual kind
  refine ⟨old, lookup, supplied, name, ?_⟩
  have run : R.executionCode src r.built.parts.inv (r.outer.apps.map Prod.fst) env.inputs = some c := by
    unfold Reader.codeFor at prepared
    rw [library] at prepared
    exact prepared
  obtain ⟨i, app, spec, _, point, idx, _, _, _, chosen, _, targetEq, _⟩ :=
    Reader.execution_entry run lookup supplied actual
  obtain ⟨tc, releases⟩ := Laws.releases read
  rw [params, releases] at lookup
  change (rowInputs r.built r.outer (selectedOf r.built)).target caller offset = some old at lookup
  rw [point] at supplied
  obtain ⟨a, fn, found, atFn, _, oldEq⟩ := targetAtIndex_origin (issuedIndex lookup supplied)
  have id : app = a := Option.some.inj (idx.symm.trans found)
  subst a
  rw [List.getElem?_map] at idx atFn
  obtain ⟨⟨b, s⟩, pair, eq⟩ := Option.map_eq_some_iff.mp idx
  change b = app at eq
  subst b
  rw [pair, Option.map_some] at atFn
  have mem := List.mem_of_getElem? pair
  rw [(numbered read).2] at mem
  obtain ⟨_, z, selection, same⟩ := application_exact mem
  have selected : z = spec := Option.some.inj (selection.symm.trans chosen)
  subst z
  have fnEq : s.fn = fn := Option.some.inj atFn
  have modes : target.params = old.params := by
    rw [targetEq, oldEq, ← fnEq, same]
    rfl
  exact ⟨modes, fun args => by unfold CallTarget.Binds; rw [modes]⟩

#print axioms issueBindings

end Kernel.ReadProgram.Parallel
