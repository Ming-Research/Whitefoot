module

public import Whitefoot.ReadProgram.RowInputs
public import Whitefoot.ReadRecords.GraphsProof
public import Whitefoot.ReadRecords.InstanceNamesProof

/-! # Host identity at the selected token [HOST-2, FN-6] -/

@[expose] public section

namespace Kernel.ReadProgram

/-- A host target cannot come from a supplied index or an inherited target.
The actual lookup fixes both coordinates even if several calls use one host. -/
theorem hostOrigin {b : Built} {o : Outer} {sel : Selected} {caller : String}
    {offset : Nat} {t : CallTarget} {key : HostFn} {writes : List String} {ends : Bool}
    (found : (rowInputs b o sel).target caller offset = some t)
    (kind : t.kind = .host key writes ends) :
    ∃ c ∈ o.calls, ∃ h fn, c.caller = caller ∧ c.offset = offset ∧
      c.called = .inr h ∧ b.hostFn h = some fn ∧
      (o.names b).lookup (caller, offset) = some (.host fn ends) ∧
      ends = endsExecution b.parts.raw h.inst.fn ∧
      t = Prelude.hostTarget b.relationInput.cells fn ends ∧
      key = h.name ∧ t.name = key ∧
      writes = (fn.boundary.row.filter (·.cat == .writes)).map (·.root) := by
  simp only [rowInputs, Prelude.linkedParams] at found
  cases look : (o.names b).lookup (caller, offset) with
  | none => rw [look] at found; cases found
  | some choice =>
    rw [look] at found
    cases choice with
    | supplied i =>
      obtain ⟨app, fn, _, _, _, rfl⟩ := Prelude.targetAtIndex_origin found
      cases kind
    | hostInstance app e =>
      obtain ⟨c, _, made⟩ := List.mem_filterMap.mp (ReadRecords.mem_of_lookup look)
      cases hc : c.called <;> simp [hc] at made
    | host fn e =>
      change some (Prelude.hostTarget b.relationInput.cells fn e) = some t at found
      cases found
      change TargetKind.host fn.name ((fn.boundary.row.filter (·.cat == .writes)).map (·.root)) e = _ at kind
      cases kind
      obtain ⟨c, mem, made⟩ := List.mem_filterMap.mp (ReadRecords.mem_of_lookup look)
      cases hc : c.called with
      | inl a => simp [hc] at made
      | inr h =>
        simp only [hc] at made
        obtain ⟨f, hf, eq⟩ := Option.map_eq_some_iff.mp made
        simp only [Prod.mk.injEq, Prelude.CallName.host.injEq] at eq
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := eq
        refine ⟨c, mem, h, f, rfl, rfl, hc, hf, rfl, rfl, rfl, ?_, rfl, rfl⟩
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hf
        rfl

/-- Retain the written call and its caller together with the bodyless
declaration selected by the singleton lookup. -/
theorem hostSource {b : Built} {c : OuterCall} {h : Callable}
    (mem : c ∈ (outerOf b).calls) (called : c.called = .inr h) :
    h ∈ b.callables ∧ (Modules.definitionOf b.parts.raw h.inst.fn).isSome = false ∧
    ∃ u tree i m f d pt w, (u, tree) ∈ b.units ∧ u.inst = some i ∧
      Modules.definitionOf b.parts.raw i.fn = some (m, f, d) ∧
      (pt, w) ∈ d.writtenCalls ∧ c.site = w.site ∧ c.caller = u.name := by
  simp only [outerOf] at mem
  obtain ⟨z, hz, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨u, tree⟩, inside, hu⟩ := List.mem_flatMap.mp hz
  cases z <;> cases eq
  unfold unitCalls at hu
  split at hu <;> try contradiction
  rename_i i hi
  split at hu <;> try contradiction
  rename_i m f d hd
  obtain ⟨⟨pt, w⟩, written, got⟩ := List.mem_filterMap.mp hu
  dsimp only at got
  split at got <;> try contradiction
  · split at got <;> cases got
    contradiction
  · split at got <;> try contradiction
    rename_i absent
    split at got <;> cases got
    rename_i candidate single
    have chosen : candidate ∈ [candidate] := by simp
    rw [← single] at chosen
    obtain ⟨member, same⟩ := List.mem_filter.mp chosen
    rw [beq_iff_eq] at same
    cases called
    refine ⟨member, ?_, u, tree, i, m, f, d, pt, w, inside, hi, hd, written, rfl, rfl⟩
    rw [same]
    exact Bool.eq_false_iff.mpr absent
  all_goals first
    | cases got
    | (split at got
       · cases got
       · rename_i k hk
         cases got
         obtain ⟨_, _, bound⟩ := Option.bind_eq_some_iff.mp hk
         obtain ⟨member, missing⟩ := bound_host (bound.trans (congrArg (fun z => some (some z)) called))
         exact ⟨member, by simp only [missing, Option.isSome_none], u, tree, i, m, f, d, pt, w, inside, hi, hd,
           written, rfl, rfl⟩
       · cases got)

/-- In particular, escaping a caller's frame cannot change the existing
key of a host whose own instance already had a readable spelling. -/
theorem hostKey {b : Parts} {i : Modules.Inst} {m : Modules.ModId} {f : Modules.FileId}
    {d : Modules.DeclView} {tree : Option Tree} {h : Callable}
    (read : callableAt b i m f d false tree = some h)
    (other : ∀ r, entryOf b.given b.typed = some r → i ≠ ⟨r, [], []⟩)
    (ok : (ReadRecords.instanceChars i []).all (fun c => c != '#' && c != '^' && c != '$') = true) :
    h.inst = i ∧ h.site = d.site ∧ h.name = String.ofList ('@' :: ReadRecords.instanceChars i []) := by
  unfold callableAt at read
  split at read
  · cases read
    refine ⟨rfl, rfl, ?_⟩
    change b.name i = _
    rw [← ReadRecords.instanceName_unchanged i ok]
    unfold Parts.name
    split
    · rename_i r hr
      simp [ReadRecords.unitName, other r hr]
    · rfl
  · contradiction

end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.hostOrigin
#print axioms Kernel.ReadProgram.hostKey
#print axioms Kernel.ReadProgram.hostSource
