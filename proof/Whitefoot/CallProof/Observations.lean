module

public import Whitefoot.StateCallsAgree
public import Whitefoot.ViewsProof.Pairs
public import Whitefoot.ViewsProof.ReadApart

/-!
# The accesses of a call from its selected signature

These implications use the selected boundary and no source body. They
therefore apply to a supplied instance too. They locate the static access
for each argument path, leaving its selection in a store to the caller.
-/

@[expose] public section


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
as the path after substitution. A read is at its descriptor word. -/
theorem row_access (agree : CallViewsAgree name sig tyOf b)
    (ref : x ∈ b.refParams) (index : b.params.findIdx? (·.name == x) = some i)
    (arg : args[i]? = some (.ref paths)) (path : q ∈ paths) {cat : Cat} {r : RowRegion}
    (listed : match cat with
      | .reads => r ∈ (σ.rowPaths name x).map RowRegion.readWord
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
      comparedAlong (stepTokens (keepOrWiden rd.read.steps)) tokens = true ∧
      (rd.read.isCapturedLength b.params = true ∨
        ∃ rename : Term → Term,
          ({ arg := i, declared := none, access := { write := false, path := { q with
            steps := q.steps ++ keepOrWiden (rd.read.steps.map (FootStep.rename rename)) } } } :
            CallEffect) ∈ footprint b args) := by
  obtain ⟨_, mem, along⟩ := agree.contract p param ref tokens observation
  unfold Boundary.contractPaths Boundary.contractSteps at mem
  obtain ⟨steps, kept, spell⟩ := List.mem_map.mp mem
  obtain ⟨rd, hrd, chosen⟩ := List.mem_filterMap.mp kept
  split at chosen
  · rename_i same
    have root : rd.read.param = p.name := eq_of_beq same
    refine ⟨rd, hrd, root, ?_, ?_⟩
    · rw [Option.some.inj chosen, spell]
      exact along
    · cases free : rd.read.isCapturedLength b.params with
      | true => exact .inl rfl
      | false =>
        exact .inr (ViewsProof.footprint_mem hrd free (by rw [root]; exact index) arg path located)
  · cases chosen

end Kernel.CallViewsAgree

namespace Kernel.ViewsProof

variable {T : Type} [DecidableEq T] {o : OverlapAt T} {st : AState T} {off : Nat}
  {effects : List CallEffect} {sub : List (Nat × RowCat × RPlace T)}

/-- The converse of effect_of. Even a wider formal boundary must have
an ownership operand for every effect used at this occurrence. -/
theorem effect_has_operand (same : o.sameEffects st off effects sub = true)
    {e : CallEffect} (mem : e ∈ effects) :
    ∃ a ∈ sub, e.arg = a.1 + off ∧ e.access.write = (a.2.1 == .writes) ∧
      ∃ l ∈ resolve st a.2.2, o.resolve e.access.path = some l := by
  unfold OverlapAt.sameEffects at same
  obtain ⟨⟨i, k, p⟩, ha, yes⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).2 e mem)
  obtain ⟨both, locations⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨arg, kind⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨l, hl, atLoc⟩ := List.any_eq_true.mp locations
  exact ⟨(i, k, p), ha, beq_iff_eq.mp arg, beq_iff_eq.mp kind, l, hl, beq_iff_eq.mp atLoc⟩

/-- Prove the comparison on the substituted rows. No ordering of the
entries is needed, but the argument indices must include the update offset. -/
theorem sameEffects_iff :
    o.sameEffects st off effects sub = true ↔
      (∀ a ∈ sub, ∀ l ∈ resolve st a.2.2, ∃ e ∈ effects, e.arg = a.1 + off ∧
        e.access.write = (a.2.1 == .writes) ∧ o.resolve e.access.path = some l) ∧
      (∀ e ∈ effects, ∃ a ∈ sub, e.arg = a.1 + off ∧ e.access.write = (a.2.1 == .writes) ∧
        ∃ l ∈ resolve st a.2.2, o.resolve e.access.path = some l) := by
  constructor
  · intro same
    refine ⟨?_, fun _ h => effect_has_operand same h⟩
    rintro ⟨i, k, p⟩ ha l hl
    exact effect_of same ha hl
  · rintro ⟨forward, backward⟩
    unfold OverlapAt.sameEffects
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
    · rintro ⟨i, k, p⟩ ha
      refine List.all_eq_true.mpr fun l hl => ?_
      obtain ⟨e, he, arg, kind, loc⟩ := forward _ ha l hl
      exact List.any_eq_true.mpr ⟨e, he, Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr arg, beq_iff_eq.mpr kind⟩, beq_iff_eq.mpr loc⟩⟩
    · intro e he
      obtain ⟨⟨i, k, p⟩, ha, arg, kind, l, hl, loc⟩ := backward e he
      exact List.any_eq_true.mpr ⟨(i, k, p), ha, Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr arg, beq_iff_eq.mpr kind⟩,
          List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr loc⟩⟩⟩

end Kernel.ViewsProof

namespace Kernel.CallViewsAgree

/-- Transport the selected host signature to the numbered ownership
body. The table is determined at every reference parameter: a range has the
kind its type gives, and any other reference has none. An argument need not
contain a first element, so an empty range has its kind, and selected entries
are recorded with the runs. -/
theorem host_declared {σ : StateSetting} {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {sig : EntrySig σ} {tyOf : T → σ.Ty} {ownType : σ.Ty → Option T}
    {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
    {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}
    {f : Nat} {cb : Body T} {b : Boundary T K} {runs : Nat → String → Option Bool}
    (va : ViewsAgree tc pr bodies prog states vm) (body : bodies[f]? = some cb)
    (selected : boundaryOf prog (vm.name f) = some b)
    (agree : CallViewsAgree sig.fn sig tyOf b)
    (ranges : ∀ p ∈ b.params, p.overRun σ tyOf = (sig.ranges.lookup p.name).isSome)
    (translate : ∀ p ∈ b.params, p.mode ≠ .owned → ownType (tyOf p.type) = some p.type)
    (recorded : ∀ p ∈ b.params, p.mode ≠ .owned →
      runs f p.name = if p.overRun σ tyOf then some (σ.entryElement (tyOf p.type)).isSome else none)
    (k : Nat) (x : String) (ty rty : σ.Ty)
    (atSig : sig.params[k]? = some (x, ty, true)) (refers : σ.referent ty = some rty) :
    ∃ t, cb.params[k]? = some (x, t, BindMode.ref) ∧ ownType rty = some t ∧
      runs f x = (sig.ranges.lookup x).map fun _ => (σ.entryElement rty).isSome := by
  obtain ⟨other, lookup, layout, _⟩ := ViewsProof.body_view va body
  have eq := Option.some.inj (lookup.symm.trans selected)
  subst other
  obtain ⟨p, atParam, name, mode, typeEq⟩ := agree.reference_at atSig
  have hp := List.mem_of_getElem? atParam
  have typeSame := Option.some.inj (refers.symm.trans typeEq)
  subst rty
  refine ⟨p.type, ?_, translate p hp mode, ?_⟩
  · rw [layout, Boundary.bodyParams, List.getElem?_map, atParam]
    simp [name, mode]
  · rw [← name, recorded p hp mode, ranges p hp]
    cases sig.ranges.lookup p.name <;> rfl

end Kernel.CallViewsAgree
