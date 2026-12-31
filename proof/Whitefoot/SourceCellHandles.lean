module

public import Whitefoot.SourceLaunches
public import Whitefoot.OpProof.AccumulateOperands
public import Whitefoot.ConcurrencyProof.HandleDelivery

/-! # Handle origins in reductions read from a source [PAR-4] -/

@[expose] public section


namespace Kernel

/-- A failed decode or domain check selects the first operand. A successful
evaluation gives a scalar, even when the operands do not have the cell type. -/
theorem Family.ofRow_noHandle {own : List (String × Decl)} {o : Op} {t : Ty} {fam : Family}
    (h : Family.ofRow (Inventory.of own) o t = some fam) : fam.MakesNoHandle := by
  obtain ⟨row, rows, ty, plain, _⟩ := Accumulate.identityRowValues h
  obtain ⟨e, rfl⟩ := Accumulate.ofRow_comb rows h
  obtain ⟨e', _, same, typed, _⟩ := accumulationIdentityLaws own o t _ h
  have eq := Option.some.inj (h.symm.trans same)
  cases eq
  constructor
  · rcases ty with ⟨it, rfl⟩ | rfl
    · obtain ⟨z, rfl, _⟩ := Accumulate.hasType_int_iff.mp typed
      rfl
    · obtain ⟨b, rfl⟩ := Accumulate.bool_of_hasType typed rfl
      rfl
  · intro x y i mem
    unfold Accumulate.rowComb ScalarRow.eval at mem
    split at mem
    · split at mem
      · simp [plain] at mem
      · exact .inl mem
    · exact .inl mem

namespace SourceCellHandles

private theorem float {shape : LiteralShape} {v : Owned} (h : floatLiteralValue? shape = some v) :
    v.handles = [] := by
  unfold floatLiteralValue? at h
  repeat' split at h
  all_goals cases h <;> rfl

private theorem literal {tok : Tok} {v : Owned} (h : (literalValue tok).toOption = some v) :
    v.handles = [] := by
  unfold literalValue at h
  repeat' split at h
  all_goals cases h
  all_goals first | rfl | (apply float; assumption)

private theorem constant {prm : RowParams} {src : Source} {e : Tree} {v : Owned}
    (h : constant? prm src e = some v) : v.handles = [] := by
  unfold constant? at h
  repeat' split at h
  all_goals first | exact literal h | (cases h <;> rfl)

theorem mark {c : MemberCtx} {r : String} {v : Owned} (mem : v ∈ c.marksOf r) : v.handles = [] := by
  obtain ⟨p, _, h⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨x, w⟩, atMark, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, _, found⟩ := Option.bind_eq_some_iff.mp atMark
  unfold MemberCtx.markAt at found
  obtain ⟨⟨_, e⟩, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, value, eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  dsimp only at h
  split at h
  · cases h
    exact constant value
  · cases h

private theorem chosen {prm : RowParams} {src : Source} {serves : Serves} {ms : List MemberCtx}
    {r : String} {v : Owned} (h : cellHow prm src serves ms r = some (.mark v)) : v.handles = [] := by
  unfold cellHow at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  · split at h
    · rename_i w vs eq
      split at h
      · cases h
        have mem : v ∈ (ms.map (·.withCells [r])).flatMap (·.marksOf r) := by rw [eq]; simp
        obtain ⟨_, _, held⟩ := List.mem_flatMap.mp mem
        exact mark held
      · cases h
    · cases h
  · cases h

theorem cell {prm : RowParams} {src : Source} {s : SourceSite} {x : SiteCell}
    (mem : x ∈ s.cells prm src) : x.family.MakesNoHandle := by
  have family := SourceSite.cells_family mem
  cases how : x.how with
  | op o t =>
    rw [how] at family
    exact Family.ofRow_noHandle (own := []) (o := o) (t := t.ty) family
  | mark v =>
    rw [how] at family
    have eq : Family.mark v = x.family := Option.some.inj family
    rw [← eq]
    unfold SourceSite.cells at mem
    split at mem
    · unfold cellsOf at mem
      dsimp only at mem
      obtain ⟨_, _, h⟩ := List.mem_filterMap.mp mem
      obtain ⟨_, atCell, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact chosen (atCell.trans (congrArg some how))
    · cases mem

end SourceCellHandles

theorem siteCode_rowCellsSafe (c : Started SiteCode) (env : Env) (last : Machine SourcePt) :
    RowCellsSafe c env last := by
  intro m st f fs u evs ctl _ _ _ _ _ row cl mem
  cases ctl with
  | overlap ms cells next =>
    obtain ⟨s, _, _, rfl, _⟩ := SiteCode.launch_row (c := c.code) row
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact SourceCellHandles.cell hx
  | _ => cases mem

theorem siteCode_handlesNotMade {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (facts : ActualRowHandleFacts c env m) : HandlesNotMade c env m :=
  HandleRows.handlesNotMade facts (siteCode_rowCellsSafe c env m)

end Kernel
