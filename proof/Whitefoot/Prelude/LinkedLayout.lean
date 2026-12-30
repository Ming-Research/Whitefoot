import Whitefoot.Prelude.LinkedSites
import Whitefoot.Safety

/-! # Point layout of source code with linked definitions -/

namespace Kernel.Prelude.LinkedSites

/-- Project the same row lookup as dispatch. A definition with no
continuation contributes only its entry. -/
def layout (c : LinkedSites) (src : PointLayout SourcePt) : PointLayout SourcePt where
  site pt := if pt.fn = suppliedFn then none else src.site pt
  entry name := match c.definitions.find? (·.fn.name == name) with
    | some d => some d.entry
    | none => src.entry name
  supplied pt := (suppliedRow? c.definitions pt).map Prod.fst

variable {c : LinkedSites} {inv : Inventory} {inputs : Inputs} {apps : List Application}
  {src : PointLayout SourcePt} {pt : SourcePt} {name : String}

theorem marked_iff :
    (c.layout src).supplied pt = some name ↔
      ∃ row, suppliedRow? c.definitions pt = some (name, row) := by
  constructor
  · intro h
    obtain ⟨⟨n, row⟩, found, eq⟩ := Option.map_eq_some_iff.mp h
    change n = name at eq
    exact ⟨row, eq ▸ found⟩
  · rintro ⟨row, found⟩
    simp [layout, found]

/-- Keep the original name and specialization for the operation table.
The layout uses the instance identifier at both points. -/
theorem rowsFromSupply (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (marked : (c.layout src).supplied pt = some name) :
    ∃ i app sel orig row, apps[i]? = some app ∧ name = app.id ∧
      specializationOf app.name app.types app.consts inv = some sel ∧
      supply (executionCells inv inputs) inputs sel.fn app.types sel.consts
        (suppliedPt i) (resumePt i) = some (orig : Definition SourcePt) ∧
      ((pt = suppliedPt i ∧ row = orig.first) ∨ (pt = resumePt i ∧ orig.after = some row)) ∧
      (∀ a, Code.rowAt c pt a = row a) ∧
      (c.layout src).supplied (resumePt i) = if orig.after.isSome then some name else none := by
  obtain ⟨row, found⟩ := marked_iff.mp marked
  obtain ⟨i, app, sel, orig, index, chosen, built, hd, rfl, _, _, phase⟩ :=
    sourceDefinition_at linked found
  refine ⟨i, app, sel, orig, row, index, rfl, chosen, built, ?_, rowAt_supplied found, ?_⟩
  · exact phase.imp (fun h => ⟨h.1, h.2.symm⟩) id
  · cases after : orig.after <;> simp [layout, suppliedRow?_resume, hd, after]

/-- The program may contain other source and host functions. Only its
bodyless non-host declarations need entries in the supply table. -/
theorem confined (linked : sourceDefinitions inv inputs apps = some c.definitions)
    {prog : Prog Ty RelClause}
    (declared : ∀ name f, prog.fn? name = some f → f.body = none → f.host = false →
      ∃ d ∈ c.definitions, d.fn = f) (src : PointLayout SourcePt) :
    SuppliedConfined c prog (c.layout src) := by
  constructor
  · intro q marked
    by_cases h : q.fn = suppliedFn
    · simp [layout, h]
    · exact (marked (by simp [layout, suppliedRow?, suppliedPoint?, h])).elim
  intro name f found body host
  obtain ⟨d, mem, eq⟩ := declared name f found body host
  have named : d.fn.name = name := by
    rw [eq]
    exact eq_of_beq (List.find?_some found)
  constructor
  · intro e entry
    simp only [layout] at entry
    split at entry
    next defn lookup =>
      cases entry
      obtain ⟨i, hi, at_⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some lookup)
      have at_ : c.definitions[i]? = some defn := by rw [List.getElem?_eq_getElem hi, at_]
      have idEq : defn.fn.name = name := eq_of_beq (List.find?_some lookup)
      rw [(sourceDefinition_boundary linked at_).1]
      simp [layout, suppliedRow?_entry, at_, idEq]
    next absent =>
      exact absurd (beq_iff_eq.mpr named) (List.find?_eq_none.mp absent d mem)
  · intro q a marked
    obtain ⟨row, lookup⟩ := marked_iff.mp marked
    obtain ⟨i, hi, at_⟩ := List.mem_iff_getElem.mp mem
    have hd : c.definitions[i]? = some d := by rw [List.getElem?_eq_getElem hi, at_]
    have size := (sourceDefinition_boundary linked hd).2
    rw [eq] at size
    rw [rowAt_supplied lookup, size]
    exact sourceRow_confined linked lookup a

end Kernel.Prelude.LinkedSites
