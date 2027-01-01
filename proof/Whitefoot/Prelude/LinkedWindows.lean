module

public import Whitefoot.Prelude.LinkedSites
public import Whitefoot.OpProof.WindowFacts

/-! # The window row run at the selected supplied entry -/

@[expose] public section


namespace Kernel.Prelude

private theorem no_object (op : WinOp) (walk : Owned → List ObjId) :
    objectOp op.spelling walk = none := by
  cases found : function? op.spelling with
  | none => simp [objectOp, found]
  | some f =>
    have name : f.name = op.spelling := by
      unfold function? at found
      have hit := List.find?_some found
      exact beq_iff_eq.mp hit
    simp only [objectOp, found, Option.bind_eq_bind, Option.bind_some, name]
    cases op <;> rfl

private theorem window_builder {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause}
    {types : List Ty} {consts : List CArg} {entry next : SourcePt} {d : Definition SourcePt}
    {row : WindowRow} (lookup : windowRows.find? (·.op.spelling == fn.name) = some row)
    (built : supply tc inputs fn types consts entry next = some d) :
    supplyWindow tc fn types row entry next = some d := by
  have hit := List.find?_some lookup
  have name : row.op.spelling = fn.name := beq_iff_eq.mp hit
  have absent : ∀ p, supplyObject tc fn p entry next = none := by
    intro p
    unfold supplyObject
    dsimp only
    rw [← name, no_object]
    cases row.op <;> rfl
  unfold supply at built
  split at built
  · dsimp only at built
    split at built
    · rename_i object
      split at object
      · rw [absent] at object
        cases object
      · cases object
    · rw [lookup] at built
      exact built
  · cases built

/-- The operation recorded by dispatch is the table row selected before
the linker renamed the instance, including the consuming case. -/
theorem window_tag {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause}
    {types : List Ty} {consts : List CArg} {entry next : SourcePt} {d : Definition SourcePt}
    {row : WindowRow} (lookup : windowRows.find? (·.op.spelling == fn.name) = some row)
    (built : supply tc inputs fn types consts entry next = some d) :
    d.windowOp = some row.op := by
  have made := window_builder lookup built
  unfold supplyWindow at made
  dsimp only at made
  split at made
  · split at made
    · split at made <;> cases made <;> rfl
    · split at made <;> cases made <;> rfl
  · cases made

private theorem admitted {ty : Option Ty} {results : List Ty}
    (one : results.length = 1) (eq : (ty == results.head?) = true) : ty.isSome = true := by
  cases results with
  | nil => cases one
  | cons t ts => cases ty with
    | none => cases eq
    | some => rfl

/-- A selected operation that retains the window enters through takeArgs.
A present result is required independently of the comparison of two
optional types in supplyWindow. -/
private theorem retained_first {tc : TypeCells Ty} {fn : Fn Ty RelClause} {types : List Ty}
    {entry next : SourcePt} {d : Definition SourcePt} {row : WindowRow}
    (built : supplyWindow tc fn types row entry next = some d)
    (one : fn.boundary.results.length = 1) (kept : row.consumes = false) :
    (row.admits (fn.boundary.params.map (·.type))).isSome = true ∧
      ∀ a, d.first a = takeArgs tc a fn.boundary.params fun hs =>
        window tc row (fn.boundary.params.map (·.type)) a hs next := by
  unfold supplyWindow at built
  dsimp only at built
  split at built
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    constructor
    · exact admitted one ok.1
    · simp only [kept, Bool.false_eq_true, ↓reduceIte] at built
      split at built <;> cases built <;> intro a <;> rfl
  · cases built

/-- The same selected definition determines the event's operation
and the operand order. A resume point cannot stamp a second operation. -/
theorem LinkedSites.window_operation {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization} {row : WindowRow}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (caller : SourcePt) :
    Code.windowEntry c (suppliedPt i) caller = some (row.op,
      sel.fn.boundary.params.filterMap (fun p =>
        if p.mode == .ref || row.op == .freeEmpty then some p.name else none), !c.indirect caller) ∧
    Code.windowEntry c (resumePt i) caller = none := by
  obtain ⟨orig, built, hd⟩ := linkDefinitions_selected linked index chosen
  have made := window_builder lookup built
  have op : orig.windowOp = some row.op := by
    unfold supplyWindow at made
    dsimp only at made
    split at made
    · split at made
      · split at made <;> cases made <;> rfl
      · split at made <;> cases made <;> rfl
    · cases made
  simp [Code.windowEntry, suppliedPoint?, suppliedPt, resumePt, hd, Definition.windowEntry,
    op, supply_declaration built]

#print axioms LinkedSites.window_operation

theorem LinkedSites.window_entry {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization} {row : WindowRow}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (kept : row.consumes = false)
    {a : ActId} {reach : StrandReach} {s t : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (Code.rowAt c (suppliedPt i) a) s [] = .ok t events ctl) :
    (row.admits (sel.fn.boundary.params.map (·.type))).isSome = true ∧
    ∃ hs es u, ArgumentSteps (executionCells inv inputs) a reach s sel.fn.boundary.params hs es u ∧
      ∃ words edit vs writes result v fs gs,
      WindowRun (executionCells inv inputs) row (sel.fn.boundary.params.map (·.type)) a hs (resumePt i)
        reach u ([] ++ es) t events ctl words edit vs writes result v fs gs := by
  obtain ⟨orig, built, hd⟩ := linkDefinitions_selected linked index chosen
  have one : sel.fn.boundary.results.length = 1 := by
    have count := (sourceDefinition_boundary linked hd).2
    change orig.fn.boundary.results.length = 1 at count
    rw [supply_declaration built] at count
    exact count
  obtain ⟨admits, first⟩ := retained_first (window_builder lookup built) one kept
  have dispatch : Code.rowAt c (suppliedPt i) a = orig.first a := by
    change linkedRow c.definitions c.sites.rowAt (suppliedPt i) a = _
    rw [linkedRow, suppliedRow?_entry, hd]
    rfl
  rw [dispatch, first] at ran
  obtain ⟨hs, es, u, args, body⟩ := takeArgs_ran ran
  exact ⟨admits, hs, es, u, args, window_ran body⟩

/-- Keep the logical order, including on a ring with a nonzero head. -/
theorem clear_result {tys : List Ty} {vs : List Owned} {out : WinResult}
    (admits : (winClear.admits tys).isSome = true)
    (ev : winClear.eval Layouts.machine tys vs = some out) :
    out.result = .unit ∧ ∃ ty w L v, tys = [ty] ∧ vs = [w] ∧
      viewOf Layouts.machine ty w = some (L, v) ∧ out.released = v.elems.filter Owned.releaseWork := by
  obtain ⟨ty, _, rfl, _⟩ := WinFacts.clear_admits admits
  obtain ⟨w, L, v, w', rfl, view, store, _⟩ := WinFacts.clear_eval ev
  simp only [winClear, view, Option.bind_eq_bind, Option.bind_some, store, Option.pure_def] at ev
  cases Option.some.inj ev
  exact ⟨rfl, ty, w, L, v, rfl, rfl, view, rfl⟩

/-- A leaving definition has an actual unit continuation. Apply the
general return theorem to the indexed row before identifying its value. -/
theorem LinkedSites.unit_resume {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {name : String}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (resume : suppliedRow? c.definitions (resumePt i) = some (name, fun _ => .finish (.ret [.unit])))
    {act : ActId} {r : StrandReach} {u v : Store} {events : List RowEvent} {ret : Control SourcePt}
    (returned : execRow r (Code.rowAt c (resumePt i) act) u [] = .ok v events ret) :
    ret = .ret [.unit] ∧ v = u ∧ events = [] := by
  rw [rowAt_supplied resume] at returned
  obtain ⟨value, eq⟩ := sourceResume_returns linked resume (a := act) returned
  rw [eq] at returned
  simp only [execRow] at returned
  cases returned
  exact ⟨eq, rfl, rfl⟩

theorem LinkedSites.clear_resume {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (name : sel.fn.name = "clear")
    {act : ActId} {r : StrandReach} {u v : Store} {events : List RowEvent} {ret : Control SourcePt}
    (returned : execRow r (Code.rowAt c (resumePt i) act) u [] = .ok v events ret) :
    ret = .ret [.unit] ∧ v = u ∧ events = [] := by
  obtain ⟨orig, built, hd⟩ := linkDefinitions_selected linked index chosen
  have lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some winClear := by
    rw [name]
    rfl
  have made := window_builder lookup built
  refine unit_resume linked (name := app.id) ?_ returned
  unfold supplyWindow at made
  dsimp only at made
  split at made
  · have kept : winClear.consumes = false := rfl
    have clear : (winClear.op == .clear) = true := rfl
    simp only [kept, Bool.false_eq_true, clear, ↓reduceIte] at made
    obtain rfl := Option.some.inj made
    rw [suppliedRow?_resume, hd]
    rfl
  · cases made

/-- The consuming operation reads its owner before the pending release.
The continuation belongs to the same instance. No claim is made here
that a machine reaches it in a fixed number of steps. -/
theorem LinkedSites.free_entry {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (name : sel.fn.name = "free_empty")
    {a : ActId} {reach : StrandReach} {s t : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (Code.rowAt c (suppliedPt i) a) s [] = .ok t events ctl) :
    ∃ p v, sel.fn.boundary.params = [p] ∧
      (winFreeEmpty.admits [p.type]).isSome = true ∧
      s.get? ((Place.binding a p.name).redirectBy reach.redirect) = some (.owned v) ∧
      winFreeEmpty.eval Layouts.machine [p.type] [v] = some { windows := [], result := .unit } ∧
      t = s ∧ ctl = .scopeExit [p.name]
        [(Place.binding a p.name, releaseWalk (executionCells inv inputs) p.type)] (resumePt i) ∧
      suppliedRow? c.definitions (resumePt i) = some (app.id, fun _ => .finish (.ret [.unit])) := by
  obtain ⟨orig, built, hd⟩ := linkDefinitions_selected linked index chosen
  have lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some winFreeEmpty := by
    rw [name]
    rfl
  have one := (sourceDefinition_boundary linked hd).2
  change orig.fn.boundary.results.length = 1 at one
  rw [supply_declaration built] at one
  have made := window_builder lookup built
  unfold supplyWindow at made
  dsimp only at made
  split at made
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    have consumes : winFreeEmpty.consumes = true := rfl
    simp only [consumes, ↓reduceIte] at made
    split at made
    · rename_i p ps
      obtain rfl := Option.some.inj made
      have admits := admitted one ok.1
      rw [ps, List.map_cons, List.map_nil] at admits
      change execRow reach (linkedRow c.definitions c.sites.rowAt (suppliedPt i) a) s [] = _ at ran
      rw [linkedRow, suppliedRow?_entry, hd] at ran
      have body : execRow reach (freeEmpty (executionCells inv inputs) p.type a p.name (resumePt i))
          s [] = .ok t events ctl := ran
      obtain ⟨v, got, evaluated, same, exit⟩ := freeEmpty_evaluated body
      refine ⟨p, v, ps, admits, got, evaluated, same, exit, ?_⟩
      rw [suppliedRow?_resume, hd]
      rfl
    · cases made
  · cases made

end Kernel.Prelude
