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

/-- Keep the statement, scope and declaration that supplied the constant.
The expression still needs a typing judgment at this point. -/
theorem markSource {c : MemberCtx} {r : String} {v : Owned} (mem : v ∈ c.marksOf r) :
    ∃ p ∈ c.member.positions c.f, ∃ n x e ty, c.stmt? p = some n ∧ wholeSet? n = some (x, e) ∧
      (scopeAt c.f p).lookup x = some r ∧ (c.tys.lookup r).bind cellTy? = some ty ∧
      constant? c.prm c.src e = some v := by
  obtain ⟨p, pos, h⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨x, w⟩, atMark, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, stmt, found⟩ := Option.bind_eq_some_iff.mp atMark
  unfold MemberCtx.markAt at found
  obtain ⟨⟨name, e⟩, set_, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, binding, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ty, decl, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, value, eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  dsimp only at h
  split at h
  · rename_i same
    cases h
    cases eq_of_beq same
    exact ⟨p, pos, n, name, e, ty, stmt, set_, binding, decl, value⟩
  · cases h

theorem mark {c : MemberCtx} {r : String} {v : Owned} (mem : v ∈ c.marksOf r) : v.handles = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, value⟩ := markSource mem
  exact constant value

/-- Selection requires at least one assignment and compares every other
assignment to it. Retain membership in the original member list. -/
theorem chosenMarks {prm : RowParams} {src : Source} {serves : Serves} {ms : List MemberCtx}
    {r : String} {v : Owned} (h : cellHow prm src serves ms r = some (.mark v)) :
    (∃ c ∈ ms, v ∈ (c.withCells [r]).marksOf r) ∧
    ∀ c ∈ ms, ∀ u ∈ (c.withCells [r]).marksOf r, u = v := by
  unfold cellHow at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  · split at h
    · rename_i w vs eq
      split at h
      · rename_i accepted
        cases h
        have mem : v ∈ (ms.map (·.withCells [r])).flatMap (·.marksOf r) := by rw [eq]; simp
        obtain ⟨_, here, held⟩ := List.mem_flatMap.mp mem
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp here
        refine ⟨⟨c, hc, held⟩, ?_⟩
        intro d hd u hu
        have all : u ∈ (ms.map (·.withCells [r])).flatMap (·.marksOf r) :=
          List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨d, hd, rfl⟩, hu⟩
        rw [eq] at all
        rcases List.mem_cons.mp all with same | later
        · exact same
        exact eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2 u later)
      · cases h
    · cases h
  · cases h

theorem choice {prm : RowParams} {src : Source} {s : SourceSite} {x : SiteCell}
    (mem : x ∈ s.cells prm src) :
    ∃ f, src.fn? s.fn = some f ∧
      cellHow prm src s.serves (s.solo.map fun m => MemberCtx.of prm src f s.outer m) x.root = some x.how := by
  unfold SourceSite.cells at mem
  split at mem
  · rename_i f found
    unfold cellsOf at mem
    dsimp only at mem
    obtain ⟨_, _, h⟩ := List.mem_filterMap.mp mem
    obtain ⟨_, atCell, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨f, found, atCell⟩
  · cases mem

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
    obtain ⟨_, _, atCell⟩ := choice mem
    obtain ⟨_, _, held⟩ := (chosenMarks (atCell.trans (congrArg some how))).1
    exact mark held

#print axioms markSource
#print axioms chosenMarks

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
