module

public import Whitefoot.DescribeProof.Returns.SuppliedEffects
public import Whitefoot.StateProof.DomainAtom
public import Whitefoot.StateProof.ExitView
public import Whitefoot.WindowRecords

/-! # Reference positions and writes of a returning retained operation -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open WindowRecords

variable {σ : StateSetting} {info : CallInfo σ}

/-- Count references for the output ordinal, but count all operands
for the input index (including the count argument of split_off). -/
def heldRefs (entries : List (RootEntry σ.toRelSetting)) (base : Nat) : List (String × Nat) :=
  (entries.zipIdx base).filterMap fun x =>
    if x.1.held.targets.isSome then some (x.1.name, x.2) else none

private theorem context_refs (ps : List (String × σ.Ty)) (base : Nat) :
    (ps.zipIdx base).filterMap (fun p =>
      if (σ.referent p.1.2).isSome then some (p.1.1, p.2) else none) =
    signatureRefs (σ := σ) (ps.map fun p => (p.1, p.2, (σ.referent p.2).isSome)) base := by
  induction ps generalizing base with
  | nil => rfl
  | cons p ps ih =>
    unfold signatureRefs at ih ⊢
    simp only [List.map_cons, List.zipIdx_cons, List.filterMap_cons, ih]

private theorem boundary_refs (ps : List (BoundaryParam Ty)) (xs : List (String × σ.Ty))
    (names : xs.map Prod.fst = ps.map BoundaryParam.name) (base : Nat) :
    signatureRefs (σ := σ) ((ps.zip xs).map fun (p, x, ty) => (x, ty, p.mode != .owned)) base =
      (ps.zipIdx base).filterMap fun (p, i) => if p.mode == .owned then none else some (p.name, i) := by
  induction ps generalizing xs base with
  | nil => rfl
  | cons p ps ih =>
    cases xs with
    | nil => cases names
    | cons x xs =>
      obtain ⟨name, rest⟩ := List.cons.inj names
      have tail := ih xs rest (base + 1)
      unfold signatureRefs at tail ⊢
      cases mode : p.mode <;>
        simp [List.zipIdx_cons, mode, show x.1 = p.name from name, tail]

private theorem parameter_names {ps : List (BoundaryParam Ty)} {xs : List (String × σ.Ty)}
    {read : BoundaryParam Ty → Option σ.Ty}
    (ok : ps.mapM (fun p => do return (p.name, ← read p)) = some xs) :
    xs.map Prod.fst = ps.map BoundaryParam.name := by
  induction ps generalizing xs with
  | nil => cases ok; rfl
  | cons p ps ih =>
    obtain ⟨x, ys, rfl, first, rest⟩ := DomainAtom.mapM_cons_some ok
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp first
    cases eq
    simp only [List.map_cons, ih rest]

/-- The caller's typed context has the reference positions of the signature
it entered with. -/
theorem context_positions {sig : EntrySig σ} (entered : info.sig.params = sig.params) :
    info.ctx.params.zipIdx.filterMap (fun p =>
      if (σ.referent p.1.2).isSome then some (p.1.1, p.2) else none) =
      signatureRefs (σ := σ) sig.params 0 := by
  rw [context_refs (σ := σ)]
  change signatureRefs (σ := σ) info.sig.params 0 = _
  rw [entered]

/-- The declaration reads one type per boundary parameter. The signature
zips these types with the actual modes, including interleaved values. -/
theorem declared_ordinals {app : Prelude.Specialization} {d : DeclaredFn σ}
    {toTy : MT → Option σ.Ty} {sig : EntrySig σ}
    (declared : app.declared σ toTy = some d)
    (signature : sig.params = (app.fn.boundary.params.zip d.ctx.params).map
      fun (p, x, ty) => (x, ty, p.mode != .owned)) :
    signatureRefs (σ := σ) sig.params 0 = referenceOrdinals app := by
  rw [signature]
  unfold referenceOrdinals
  apply boundary_refs (σ := σ)
  unfold Prelude.Specialization.declared at declared
  obtain ⟨xs, read, rest⟩ := Option.bind_eq_some_iff.mp declared
  split at rest <;> try contradiction
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact parameter_names (σ := σ) (read := fun p =>
    toTy (if p.mode == .owned then MT.owned p.type else .ref (RefKind.ofReferent p.type))) read

private theorem no_references {params : List (RootEntry σ.toRelSetting)} {s : Store}
    {os : List (σ.Ty × Owned)} (read : params.mapM (storeOperand σ s) = some os)
    (empty : windowPlaces params = []) : heldRefs (σ := σ) params 0 = [] := by
  unfold windowPlaces at empty
  unfold heldRefs
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨e, i⟩ atIndex
  have mem := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp atIndex)
  have absent := List.filterMap_eq_nil_iff.mp empty e mem
  obtain ⟨_, _, found⟩ := (ExitProof.mapM_mem _ _ _ read).1 e mem
  cases held : e.held with
  | owned => simp [Held.targets]
  | ref => simp [held] at absent
  | range => simp [storeOperand, held] at found

/-- A successful evaluation of a retained operation has at least one
output. This excludes the construction alternative of RecordRows even
when the caller never observes the window. -/
theorem retained_record {params : List (RootEntry σ.toRelSetting)} {s : Store}
    {op : String} {row : WindowRow} (records : RecordRows σ)
    (selected : σ.rowOp info.callee = some op)
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (indices : heldRefs (σ := σ) params 0 = σ.rowRefs info.callee)
    (retains : σ.rowRefs info.callee ≠ [])
    (complete : completeWindows σ op s params = true) :
    σ.rowWrites info.callee = windowWrites row.op ∧ σ.rowRefs info.callee = windowRefs row.op := by
  rcases records info.callee op selected with ⟨key, spelling, refs, writes⟩ | empty
  · have lookup : (windowRows.find? (·.op.spelling == key.spelling)).map WindowRow.op = some key := by
      cases key <;> decide +kernel
    rw [← spelling, found, Option.map_some] at lookup
    rw [Option.some.inj lookup]
    exact ⟨writes, refs⟩
  · unfold completeWindows at complete
    obtain ⟨⟨ws, r⟩, answer, count⟩ := (Option.any_eq_true _ _).mp complete
    have size : ws.length = (windowPlaces params).length := eq_of_beq count
    obtain ⟨os, read, stored⟩ := Option.bind_eq_some_iff.mp answer
    rw [empty os ws r stored] at size
    exact (retains (indices.symm.trans (no_references read (List.length_eq_zero_iff.mp size.symm)))).elim

end Kernel.DescribeProof.Returns
