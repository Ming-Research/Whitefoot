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
        refine ⟨c, mem, h, f, rfl, rfl, hc, hf, look, rfl, rfl, ?_, rfl, rfl⟩
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hf
        rfl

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
