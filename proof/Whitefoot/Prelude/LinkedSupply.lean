module

public import Whitefoot.Prelude.LinkedLayout
public import Whitefoot.Prelude.LinkedPoints
public import Whitefoot.DescribeStatements.SuppliedTables
public import Whitefoot.DescribeProof.Formed.Keys

/-!
# What the linked definitions give the call and return proofs

`rowsFromSupplyFor` is the condition the store after a library call asks
of its rows (`RowsFromSupplyFor`), at the code of `LinkedSites`.
`entry_reading` gives the entry, the mark and the declaration that
`CallProof.Incoming.Reading` asks of the selected instance. That reading
names points as `CallPoint SourcePt`, so both points here are written
with `linkedAt` and `pointOf`.
-/

@[expose] public section


namespace Kernel.Prelude.LinkedSites

open LinkedPoints DescribeProof.Returns

variable {c : LinkedSites} {inv : Inventory} {inputs : Inputs} {apps : List Application}

theorem rowsFromSupplyFor (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (src : PointLayout SourcePt) : RowsFromSupplyFor c (c.layout src) := by
  intro pt name marked
  obtain ⟨i, app, sel, orig, row, _, _, _, built, phase, rows, resume⟩ := rowsFromSupply linked marked
  refine ⟨_, _, _, _, _, _, _, orig, row, built, ?_, rows, fun more => ?_⟩
  · exact phase.imp And.right And.right
  · rw [resume, ite_eq_left more]

/-- `supply` builds rows only for a declaration with neither a body nor a host. -/
theorem supply_bodyless {P : Type} {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause}
    {types : List Ty} {consts : List CArg} {entry next : P} {d : Definition P}
    (built : supply tc inputs fn types consts entry next = some d) : fn.body = none ∧ fn.host = false := by
  unfold supply at built
  split at built
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    exact ⟨h.1.2, h.1.1.2⟩
  · cases built

/-- The instance at index `i` is entered at that index, marked with its
own identifier there, and found under it in any program that has the
linked definition and no second function of the name. -/
theorem entry_reading (linked : sourceDefinitions inv inputs apps = some c.definitions)
    {i : Nat} {app : Application} {sel : Specialization} (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (src : PointLayout SourcePt) {prog : Prog Ty RelClause}
    (whole : ∀ d ∈ c.definitions, d.fn ∈ prog) (distinct : (prog.map (·.name)).Nodup) :
    ((c.layout src).entry app.id).map linkedAt = some (.enter i) ∧
      (c.layout src).supplied (pointOf (.enter i)) = some app.id ∧
      ∃ actual, prog.fn? app.id = some actual ∧ actual = { sel.fn with name := app.id } ∧
        actual.body = none ∧ actual.host = false := by
  obtain ⟨orig, built, hd⟩ := linkDefinitions_selected linked index chosen
  have point : linkedAt (suppliedPt i) = .enter i := by simp [linkedAt, suppliedPoint?, suppliedPt]
  have same := supply_declaration built
  obtain ⟨body, host⟩ := supply_bodyless built
  refine ⟨by rw [entry_at linked index, Option.map_some, point], ?_, ?_⟩
  · change ((suppliedRow? c.definitions (suppliedPt i)).map Prod.fst) = some app.id
    rw [suppliedRow?_entry, hd]
    rfl
  have mem : { sel.fn with name := app.id } ∈ prog := by
    have there := whole _ (List.mem_of_getElem? hd)
    change { orig.fn with name := app.id } ∈ prog at there
    rwa [same] at there
  refine ⟨{ sel.fn with name := app.id }, ?_, rfl, body, host⟩
  unfold Prog.fn?
  cases found : prog.find? (·.name == app.id) with
  | none => exact absurd (beq_self_eq_true app.id) (List.find?_eq_none.mp found _ mem)
  | some g =>
    have test := List.find?_some found
    have named : g.name = app.id := eq_of_beq test
    rw [DescribeProof.Formed.same_of_nodup_map distinct g (List.mem_of_find?_eq_some found) _ mem named]

end Kernel.Prelude.LinkedSites
