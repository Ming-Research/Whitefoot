import Whitefoot.StateCallsAgree
import Whitefoot.ViewsProof.Pairs
import Whitefoot.ViewsProof.ReadApart

/-!
# The accesses of a call from its selected signature

These implications use the selected boundary and no source body. They
therefore apply to a supplied instance too. They locate the static access
for each argument path, leaving its selection in a store to the caller.
-/

namespace Kernel.CallViewsAgree

variable {σ : StateSetting} {T K : Type} [TypeSys T] [ContractReads K]
  {name : String} {sig : EntrySig σ} {tyOf : T → σ.Ty} {b : Boundary T K}
  {x : String} {i : Nat} {args : List CallArg} {paths : List CodePath} {q : CodePath}

/-- The reference at this ordinal has the same name and referent type.
Range mode needs the separate check against the signature's ranges. -/
theorem reference_at (agree : CallViewsAgree name sig tyOf b) {ty : σ.Ty}
    (atSig : sig.params[i]? = some (x, ty, true)) :
    ∃ p, b.params[i]? = some p ∧ p.name = x ∧ p.mode ≠ .owned ∧
      σ.referent ty = some (tyOf p.type) := by
  have atName : (b.params.map (·.name))[i]? = some x := by
    rw [← agree.params, List.getElem?_map, atSig]
    rfl
  rw [List.getElem?_map] at atName
  obtain ⟨p, atParam, same⟩ := Option.map_eq_some_iff.mp atName
  have hs := List.mem_of_getElem? atSig
  have hp := List.mem_of_getElem? atParam
  have mode := agree.modes _ hs p hp same.symm
  exact ⟨p, atParam, same, by simpa using mode.symm, agree.types _ hs p hp same.symm⟩

/-- Keep the category of the row entry and its declared steps as well
as the path after substitution. -/
theorem row_access (agree : CallViewsAgree name sig tyOf b)
    (ref : x ∈ b.refParams) (index : b.params.findIdx? (·.name == x) = some i)
    (arg : args[i]? = some (.ref paths)) (path : q ∈ paths) {cat : Cat} {r : RowRegion}
    (listed : match cat with
      | .reads => r ∈ σ.rowPaths name x
      | .writes => (x, r) ∈ σ.rowWrites name) :
    ∃ steps, writtenAs r steps = true ∧
      ({ arg := i, declared := some steps,
         access := { write := cat == .writes, path := { q with
           steps := q.steps ++ steps.map (substStep b args) } } } : CallEffect) ∈ callAccesses b args := by
  have regions := agree.regions
  unfold Boundary.regionsRead at regions
  obtain ⟨reads, writes⟩ := Bool.and_eq_true_iff.mp regions
  have entry : ∃ steps, (x, steps) ∈ b.entriesOf cat ∧ writtenAs r steps = true := by
    cases cat with
    | writes => exact regionsWritten_left writes listed
    | reads =>
      obtain ⟨steps, mem, written⟩ := regionsWritten_left (List.all_eq_true.mp reads x ref)
        (x := x) (d := r) (List.mem_map.mpr ⟨r, listed, rfl⟩)
      exact ⟨steps, (List.mem_filter.mp mem).1, written⟩
  obtain ⟨steps, mem, written⟩ := entry
  obtain ⟨e, filtered, eq⟩ := List.mem_map.mp mem
  obtain ⟨he, kind⟩ := List.mem_filter.mp filtered
  have root : e.root = x := congrArg Prod.fst eq
  have suffix : e.steps = steps := congrArg Prod.snd eq
  refine ⟨steps, written, ViewsProof.row_accesses (ViewsProof.mem_substRow.mpr
    ⟨e, he, i, by rw [root]; exact index, paths, arg, q, path, ?_⟩)⟩
  rw [suffix, eq_of_beq kind]

/-- A captured length is an input of the argument. Only a storage
observation has to appear in the footprint. -/
theorem contract_access (agree : CallViewsAgree name sig tyOf b)
    {p : BoundaryParam T} (param : p ∈ b.params) (ref : p.mode ≠ .owned)
    (index : b.params.findIdx? (·.name == p.name) = some i)
    (arg : args[i]? = some (.ref paths)) (path : q ∈ paths)
    (located : ∀ y ps, b.argument args y = some (.ref ps) → ∃ a, a ∈ ps)
    {tokens : List String} (observation : tokens ∈ sig.contractPaths p.name) :
    ∃ rd ∈ b.contractReads, rd.read.param = p.name ∧
      stepTokens (keepOrWiden rd.read.steps) = tokens ∧
      (rd.read.isCapturedLength b.params = true ∨
        ∃ rename : Term → Term,
          ({ arg := i, declared := none, access := { write := false, path := { q with
            steps := q.steps ++ keepOrWiden (rd.read.steps.map (FootStep.rename rename)) } } } :
            CallEffect) ∈ footprint b args) := by
  have mem := agree.contract p param ref tokens observation
  unfold Boundary.contractPaths Boundary.contractSteps at mem
  obtain ⟨steps, kept, spell⟩ := List.mem_map.mp mem
  obtain ⟨rd, hrd, chosen⟩ := List.mem_filterMap.mp kept
  split at chosen
  · rename_i same
    have root : rd.read.param = p.name := eq_of_beq same
    refine ⟨rd, hrd, root, ?_, ?_⟩
    · rw [Option.some.inj chosen]
      exact spell
    · cases free : rd.read.isCapturedLength b.params with
      | true => exact .inl rfl
      | false =>
        exact .inr (ViewsProof.footprint_mem hrd free (by rw [root]; exact index) arg path located)
  · cases chosen

end Kernel.CallViewsAgree
