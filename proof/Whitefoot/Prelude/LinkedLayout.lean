module

public import Whitefoot.Prelude.LinkInputs
public import Whitefoot.Safety
public import Whitefoot.SiteStates

/-! # Point layout of source code with linked definitions -/

@[expose] public section


namespace Kernel.Prelude.LinkedSites

variable {c : LinkedSites} {inv : Inventory} {inputs : Inputs} {apps : List Application}
  {src : PointLayout SourcePt} {pt : SourcePt} {name : String}

/-- The instance names in the executable table are the requested
names in order. A failed link gives no such table. -/
theorem names (linked : sourceDefinitions inv inputs apps = some c.definitions) :
    c.definitions.map (·.fn.name) = apps.map (·.id) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map]
  cases hd : c.definitions[i]? with
  | none =>
    have bound := List.getElem?_eq_none_iff.mp hd
    rw [linkDefinitions_length linked] at bound
    rw [List.getElem?_eq_none bound]
    rfl
  | some d =>
    obtain ⟨app, _, _, index, _, _, rfl⟩ := linkDefinitions_at linked hd
    rw [index]
    rfl

private theorem distinct_ids (linked : sourceDefinitions inv inputs apps = some c.definitions) :
    (apps.map (·.id)).Nodup := by
  by_cases bad : (apps.map (·.id)).Nodup
  · exact bad
  simp [sourceDefinitions, linkDefinitions, guard, bad, show (failure : Option Unit) = none from rfl] at linked

theorem entry_at (linked : sourceDefinitions inv inputs apps = some c.definitions)
    {i : Nat} {app : Application} (index : apps[i]? = some app) (src : PointLayout SourcePt) :
    (c.layout src).entry app.id = some (suppliedPt i) := by
  have distinct := distinct_ids linked
  have at_ : (apps.map (·.id))[i]? = some app.id := by rw [List.getElem?_map, index]; rfl
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp at_
  have located := StateProof.indexIn_getElem _ distinct i bound
  rw [eq] at located
  simp [layout, names linked, located]

/-- Changing the execution inputs cannot move any entry, including
source entries that fall through the supplied table. -/
theorem same_entries {other : LinkedSites} {right : Inputs}
    (leftLink : sourceDefinitions inv inputs apps = some c.definitions)
    (rightLink : sourceDefinitions inv right apps = some other.definitions)
    (src : PointLayout SourcePt) :
    (c.layout src).entry = (other.layout src).entry := by
  simp only [layout, names leftLink, names rightLink]

/-- Changing the release order can change a row's code. It preserves the
complete domain of dispatch, including failed lookups and absent resumes. -/
theorem same_layout {other : LinkedSites} {right : Inputs}
    (leftLink : sourceDefinitions inv inputs apps = some c.definitions)
    (rightLink : sourceDefinitions inv right apps = some other.definitions)
    (base : PointLayout SourcePt) :
    c.layout base = other.layout base := by
  have tags := linkDefinitions_phases inv inputs right apps suppliedPt resumePt
  unfold sourceDefinitions at leftLink rightLink
  rw [leftLink, rightLink, Option.map_some, Option.map_some] at tags
  have marked : (c.layout base).supplied = (other.layout base).supplied := by
    funext q
    change (suppliedRow? c.definitions q).map Prod.fst =
      (suppliedRow? other.definitions q).map Prod.fst
    cases point : suppliedPoint? q with
    | none => simp [suppliedRow?, point]
    | some pair =>
      obtain ⟨i, first⟩ := pair
      have phases := congrArg (fun xs : List Bool => xs[i]?) (Option.some.inj tags)
      simp only [List.getElem?_map] at phases
      cases l : c.definitions[i]? with
      | none =>
        have r : other.definitions[i]? = none := by
          apply List.getElem?_eq_none
          rw [linkDefinitions_length rightLink, ← linkDefinitions_length leftLink]
          exact List.getElem?_eq_none_iff.mp l
        simp [suppliedRow?, point, l, r]
      | some d =>
        obtain ⟨e, r, fn, _, _, _⟩ := linkDefinitions_same_instance leftLink rightLink l
        rw [l, r, Option.map_some, Option.map_some] at phases
        cases first with
        | true => simp [suppliedRow?, point, l, r, fn]
        | false =>
          cases hd : d.after <;> cases he : e.after <;>
            simp [hd, he, suppliedRow?, point, l, r, fn] at phases ⊢
  have ent := same_entries leftLink rightLink base
  change PointLayout.mk (c.layout base).site (c.layout base).entry (c.layout base).supplied = _
  rw [ent, marked] <;> rfl

/-- The declaration projected at this index wins the actual lookup,
even when some other declaration could not be projected. -/
theorem declaration_at (linked : sourceDefinitions inv inputs apps = some c.definitions)
    {i : Nat} {app : Application} {sel : Specialization} {decl : LinkedDecl}
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (projected : linkedDecl { sel.fn with name := app.id } sel.contract (some sel.fn.name)
      (sel.consts.flatMap fun a => (constTerm a).names) = some decl)
    (base : Source) (calls : List ((String × Nat) × CallName)) :
    (sourceWithDefinitions c.definitions base calls).linked.lookup app.id = some decl := by
  obtain ⟨orig, built, hd⟩ := linkDefinitions_selected linked index chosen
  have same := supply_declaration built
  have pair : ({ sel.fn with name := app.id }, some sel) ∈
      c.definitions.map (fun d => (d.fn, d.selected)) := by
    refine List.mem_map.mpr ⟨_, List.mem_of_getElem? hd, ?_⟩
    change ({ orig.fn with name := app.id }, some sel) = _
    rw [same]
  unfold sourceWithDefinitions declarationSource
  refine suppliedDeclaration_lookup (b := ({ sel.fn with name := app.id }, some sel)) ?_ _ _ ?_ pair
  · simp [suppliedDeclaration, projected]
  · rw [List.map_map]
    change (c.definitions.map (·.fn.name)).Nodup
    rw [names linked]
    exact distinct_ids linked

/-- The operation name, rather than the identifier used to look it
up, decides the exchange exception. The type belongs to the selected
parameter after substitution. -/
theorem shared_context {base : Source} {calls : List ((String × Nat) × CallName)}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    {i : Nat} {app : Application} {sel : Specialization} {decl : LinkedDecl}
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (projected : linkedDecl { sel.fn with name := app.id } sel.contract (some sel.fn.name)
      (sel.consts.flatMap fun a => (constTerm a).names) = some decl)
    {p : BoundaryParam Ty} {result : Ty}
    (creator : sel.fn.name = "shared_new") (params : sel.fn.boundary.params = [p])
    (owned : p.mode = .owned) (results : sel.fn.boundary.results = [result])
    {prm : RowParams} {src : Source} (source : src = sourceWithDefinitions c.definitions base calls)
    {d : DeclaredFn (siteStateSetting src)}
    (read : (siteStateParams src prm).declared app.id = some d) :
    (d.sig app.id).ctx.exchange = false ∧ (p.name, MT.owned p.type) ∈ (d.sig app.id).ctx.params := by
  have lookup : src.linked.lookup app.id = some decl := by
    rw [source]
    exact declaration_at linked index chosen projected base calls
  unfold linkedDecl at projected
  obtain ⟨effects, _, projected⟩ := Option.bind_eq_some_iff.mp projected
  obtain ⟨_, _, projected⟩ := Option.bind_eq_some_iff.mp projected
  cases Option.some.inj projected
  simp only [siteStateParams, lookup, results, params, creator] at read
  cases Option.some.inj read
  refine ⟨rfl, ?_⟩
  change (p.name, MT.owned p.type) ∈ [(p.name, if (p.mode == PassMode.owned) = true
    then MT.owned p.type else MT.ref (RefKind.ofReferent p.type))]
  rw [owned]
  exact List.mem_singleton_self _

/-- The literal declaration has one value parameter. Check its mode
before substitution, leaving its concrete type to the actual reader. -/
private theorem owned_header {decl argName : String} {f : Function}
    (shape : (function? decl).map (fun fn =>
      fn.header.params.map fun p => (p.name, p.kind == "&")) = some [(argName, false)])
    (found : function? decl = some f) :
    ∃ p, f.header.params = [p] ∧ p.name = argName ∧ (p.kind == "&") = false := by
  rw [found, Option.map_some] at shape
  cases h : f.header.params with
  | nil => simp [h] at shape
  | cons p ps =>
    cases ps with
    | nil =>
      simp only [h, List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq,
        Prod.mk.injEq] at shape
      exact ⟨p, rfl, shape.1⟩
    | cons => simp [h] at shape

/-- Recover the value parameter and contract from the successful
specialization. Its effect roots must all be reference parameters,
so the single owned parameter forces an empty row. -/
private theorem owned_boundary {decl argName : String}
    (shape : (function? decl).map (fun fn =>
      fn.header.params.map fun p => (p.name, p.kind == "&")) = some [(argName, false)])
    {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (creator : app.name = decl) :
    sel.fn.name = decl ∧ ∃ p : BoundaryParam Ty, sel.fn.boundary.params = [p] ∧ p.name = argName ∧
      p.mode = .owned ∧ sel.fn.boundary.supplied = true ∧ sel.fn.boundary.row = [] ∧
      sel.contract.params = [p.name] ∧ ∃ result, sel.fn.boundary.results = [result] := by
  unfold specializationOf at chosen
  obtain ⟨f, found, built⟩ := Option.bind_eq_some_iff.mp chosen
  have same : f.name = app.name := by
    unfold function? at found
    have hit := List.find?_some found
    exact eq_of_beq hit
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨ps, read, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · obtain ⟨ty, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨row, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, check, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    rw [creator] at found
    obtain ⟨param, header, named, value⟩ := owned_header shape found
    rw [header, List.mapM_cons] at read
    obtain ⟨p, arg, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, arg⟩ := Option.bind_eq_some_iff.mp arg
    have mode : p.mode = .owned := by
      rw [← Option.some.inj arg]
      simp [value]
    have name : p.name = argName := by
      rw [← Option.some.inj arg]
      exact named
    have single : [p] = ps := Option.some.inj read
    subst ps
    have empty : row = [] := by
      cases row with
      | nil => rfl
      | cons e es => simp [guard, mode, show (failure : Option Unit) = none from rfl] at check
    exact ⟨same.trans creator, p, rfl, name, mode, rfl, empty, rfl, ty, rfl⟩
  · cases built

theorem shared_boundary {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (creator : app.name = "shared_new") :
    sel.fn.name = "shared_new" ∧ ∃ p : BoundaryParam Ty, sel.fn.boundary.params = [p] ∧ p.name = "value" ∧
      p.mode = .owned ∧ sel.fn.boundary.supplied = true ∧ sel.fn.boundary.row = [] ∧
      sel.contract.params = [p.name] ∧ ∃ result, sel.fn.boundary.results = [result] :=
  owned_boundary (decl := "shared_new") (argName := "value") (by decide) chosen creator

/-- The close consumes the one owned shared handle of the original declaration. -/
theorem close_boundary {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (original : app.name = "shared_close") :
    sel.fn.name = "shared_close" ∧ ∃ p : BoundaryParam Ty, sel.fn.boundary.params = [p] ∧
      p.name = "shared" ∧ p.mode = .owned := by
  obtain ⟨name, p, params, named, mode, _⟩ :=
    owned_boundary (decl := "shared_close") (argName := "shared") (by decide) chosen original
  exact ⟨name, p, params, named, mode⟩

/-- For the pure constructor the empty row always projects. Exhibit
the declaration as well as its entry obligations so a missing lookup
cannot discharge the context check. -/
theorem shared_declared {base : Source} {calls : List ((String × Nat) × CallName)}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    {i : Nat} {app : Application} {sel : Specialization}
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (creator : app.name = "shared_new")
    (prm : RowParams) {src : Source} (source : src = sourceWithDefinitions c.definitions base calls) :
    sel.fn.name = "shared_new" ∧ ∃ p : BoundaryParam Ty, ∃ d,
      sel.fn.boundary.params = [p] ∧ p.name = "value" ∧ p.mode = .owned ∧
      (siteStateParams src prm).declared app.id = some d ∧
      sel.declared (siteStateSetting src) some = some d ∧ d.ctx.supplied = true ∧
      (d.sig app.id).ctx.exchange = false ∧ (p.name, MT.owned p.type) ∈ (d.sig app.id).ctx.params := by
  obtain ⟨original, p, params, name, owned, supplied, empty, contract, result, results⟩ :=
    shared_boundary (app := app) chosen creator
  let constants := sel.consts.flatMap fun a => (constTerm a).names
  let decl : LinkedDecl := {
    params := [(p.name, p.mode, p.type)], results := [result], waits := sel.fn.boundary.waits,
    effects := [], contract := sel.contract, operation := some sel.fn.name, consts := constants,
    hostName := if sel.fn.host then some app.id else none }
  have projected : linkedDecl { sel.fn with name := app.id } sel.contract (some sel.fn.name) constants =
      some decl := by
    simp [linkedDecl, empty, projectedRow, params, results, contract, guard, decl]
  have lookup : src.linked.lookup app.id = some decl := by
    rw [source]
    exact declaration_at linked index chosen projected base calls
  have existsDecl : ∃ d, (siteStateParams src prm).declared app.id = some d := by
    simp only [siteStateParams, lookup, decl]
    exact ⟨_, rfl⟩
  obtain ⟨d, read⟩ := existsDecl
  refine ⟨original, p, d, params, name, owned, read, ?_, ?_,
    shared_context linked index chosen projected original params owned results source read⟩
  · rw [← read]
    simp only [Specialization.declared, siteStateParams, lookup, decl, Boundary.refParams,
      params, owned, results, supplied, constants]
    simp [owned, empty] <;> rfl
  · simp only [siteStateParams, lookup, decl] at read
    cases Option.some.inj read
    rfl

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

/-- The same installed application supplies the symbolic context,
the two layout marks and the two rows used by the creation proof. -/
theorem shared_rows {base : Source} {calls : List ((String × Nat) × CallName)} {prm : RowParams}
    (built : ofSource inv inputs prm base apps calls = some c)
    {i : Nat} {app : Application} (index : apps[i]? = some app)
    (creator : app.name = "shared_new") (layoutOfSource : PointLayout SourcePt) :
    ∃ (sel : Specialization) (p : BoundaryParam Ty), ∃ d,
      specializationOf app.name app.types app.consts inv = some sel ∧
      sel.fn.name = "shared_new" ∧ sel.fn.boundary.params = [p] ∧ p.name = "value" ∧ p.mode = .owned ∧
      (siteStateParams c.sites.base.source c.sites.base.params).declared app.id = some d ∧
      sel.declared (siteStateSetting c.sites.base.source) some = some d ∧ d.ctx.supplied = true ∧
      (d.sig app.id).ctx.exchange = false ∧ (p.name, MT.owned p.type) ∈ (d.sig app.id).ctx.params ∧
      (c.layout layoutOfSource).entry app.id = some (suppliedPt i) ∧
      (c.layout layoutOfSource).supplied (suppliedPt i) = some app.id ∧
      (c.layout layoutOfSource).supplied (resumePt i) = some app.id ∧
      (∀ a, Code.rowAt c (suppliedPt i) a = takeArg (executionCells inv inputs) a p fun h =>
        (ObjectOp.create .shared (releaseWalk (executionCells inv inputs) p.type)).apply h
          (resultPlace a) (resumePt i)) ∧
      (∀ a, Code.rowAt c (resumePt i) a = takeResult a) := by
  have parts : sourceDefinitions inv inputs apps = some c.definitions ∧
      c.sites.base.source = sourceWithDefinitions c.definitions base calls := by
    unfold ofSource at built
    obtain ⟨_, linked, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    exact ⟨linked, rfl⟩
  obtain ⟨linked, source⟩ := parts
  have bound : i < c.definitions.length := by
    rw [linkDefinitions_length linked]
    exact (List.getElem?_eq_some_iff.mp index).1
  obtain ⟨_, sel, _, at_, chosen, _, _⟩ := linkDefinitions_at linked (List.getElem?_eq_getElem bound)
  cases Option.some.inj (at_.symm.trans index)
  obtain ⟨original, p, d, params, name, owned, read, declared, supplied, ordinary, param⟩ :=
    shared_declared linked index chosen creator c.sites.base.params source
  let walk := releaseWalk (executionCells inv inputs) p.type
  have op : objectOp sel.fn.name walk = some (.create .shared walk) := by
    rw [original]
    rfl
  have hd := linkDefinitions_object linked index chosen params op
  refine ⟨sel, p, d, chosen, original, params, name, owned, read, declared, supplied, ordinary, param,
    entry_at linked index layoutOfSource, ?_, ?_, object_rows linked index chosen params op⟩
  · simp [layout, suppliedRow?_entry, hd, objectDefinition]
  · simp [layout, suppliedRow?_resume, hd, objectDefinition]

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
    have hit := List.find?_some found
    exact eq_of_beq hit
  constructor
  · intro e entry
    obtain ⟨i, hi, at_⟩ := List.mem_iff_getElem.mp mem
    have hd : c.definitions[i]? = some d := by rw [List.getElem?_eq_getElem hi, at_]
    obtain ⟨app, _, _, index, _, _, renamed⟩ := linkDefinitions_at linked hd
    have appName : name = app.id := by rw [← named, renamed] <;> rfl
    rw [appName, entry_at linked index] at entry
    cases entry
    simp [layout, suppliedRow?_entry, hd, named]
  · intro q a marked
    obtain ⟨row, lookup⟩ := marked_iff.mp marked
    obtain ⟨i, hi, at_⟩ := List.mem_iff_getElem.mp mem
    have hd : c.definitions[i]? = some d := by rw [List.getElem?_eq_getElem hi, at_]
    have size := (sourceDefinition_boundary linked hd).2
    rw [eq] at size
    rw [rowAt_supplied lookup, size]
    exact sourceRow_confined linked lookup a

end Kernel.Prelude.LinkedSites
