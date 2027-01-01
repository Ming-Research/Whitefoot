module

public import Whitefoot.Prelude.Supplied

/-!
# A source linked with the functions that have no source body

The construct table's rows (`Rows.lean`) read what a call of a function with
no source body names from `RowParams.target`. This module gives that parameter
for a source, from the selected PRE-1 instances and the host functions'
boundaries, and links the source's rows with the supplied definitions into
one code. Which instance each call names is part L13's, so the calls come as
data: the calling function's name, the offset of the callee and the choice.
-/

@[expose] public section


namespace Kernel.Prelude

/-- What a call of a function with no source body names: a selected instance
by its index, or a host function by its boundary, with whether its permitted
histories end the execution [HOST-2]. -/
inductive CallName where
  | supplied (index : Nat)
  | host (fn : Fn Ty RelClause) (ends : Bool := false)
  | hostInstance (app : HostInstance) (ends : Bool := false)

/-- The point a row enters the supplied definition of an index at. -/
def suppliedPt (i : Nat) : SourcePt := { fn := suppliedFn, pos := [i] }

def resumePt (i : Nat) : SourcePt := { suppliedPt i with phase := 1 }

def sourceDefinitions (inv : Inventory) (inputs : Inputs) (apps : List Application) :=
  linkDefinitions inv inputs apps suppliedPt resumePt

/-- Only the two reserved addresses can name a supplied row. The
definition table decides whether that index and phase exist. -/
def suppliedPoint? (q : SourcePt) : Option (Nat × Bool) :=
  if q.fn = suppliedFn then
    match q.pos, q.phase, q.caller with
    | [i], 0, none => some (i, true)
    | [i], 1, none => some (i, false)
    | _, _, _ => none
  else none

theorem suppliedPoint?_eq {q : SourcePt} {i : Nat} {first : Bool} :
    suppliedPoint? q = some (i, first) ↔
      q = (if first then suppliedPt i else { suppliedPt i with phase := 1 }) := by
  constructor
  · rcases q with ⟨fn, pos, phase, caller⟩
    unfold suppliedPoint?
    dsimp only
    split
    · rename_i eq
      subst fn
      split <;> intro h <;> cases h <;> rfl
    · intro h; cases h
  · intro h
    subst q
    cases first <;> simp [suppliedPoint?, suppliedPt]

/-- A call can enter a definition only at its first row. -/
def linkPoint (q : SourcePt) (_ : List Passed) : CallPoint SourcePt :=
  match suppliedPoint? q with
  | some (i, true) => .enter i
  | _ => .source q

/-- Row dispatch and the layout read the same lookup. A definition
without a second row gives no name at the continuation address. -/
def suppliedRow? (defs : List (Definition SourcePt)) (q : SourcePt) :
    Option (String × (ActId → Row SourcePt)) := do
  let (i, first) ← suppliedPoint? q
  let d ← defs[i]?
  (if first then some d.first else d.after).map fun row => (d.fn.name, row)

theorem suppliedRow?_entry (defs : List (Definition SourcePt)) (i : Nat) :
    suppliedRow? defs (suppliedPt i) = defs[i]?.map (fun d => (d.fn.name, d.first)) := by
  cases h : defs[i]? <;> simp [suppliedRow?, suppliedPoint?, suppliedPt, h]

theorem suppliedRow?_resume (defs : List (Definition SourcePt)) (i : Nat) :
    suppliedRow? defs (resumePt i) =
      (defs[i]?.bind fun d => d.after.map fun row => (d.fn.name, row)) := by
  simp [suppliedRow?, suppliedPoint?, resumePt, suppliedPt]

theorem suppliedRow?_origin {defs : List (Definition SourcePt)} {q : SourcePt}
    {name : String} {row : ActId → Row SourcePt} (found : suppliedRow? defs q = some (name, row)) :
    ∃ i d, defs[i]? = some d ∧ d.fn.name = name ∧
      ((q = suppliedPt i ∧ d.first = row) ∨ (q = resumePt i ∧ d.after = some row)) := by
  unfold suppliedRow? at found
  obtain ⟨⟨i, first⟩, pt, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨d, at_, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨r, selected, eq⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  refine ⟨i, d, at_, rfl, ?_⟩
  cases first
  · exact .inr ⟨suppliedPoint?_eq.mp pt, selected⟩
  · exact .inl ⟨suppliedPoint?_eq.mp pt, Option.some.inj selected⟩

/-- Select a supplied row only where the layout can name it. Preserve
the site's own dispatch, including member redirection, everywhere else. -/
def linkedRow (defs : List (Definition SourcePt)) (site : SourcePt → ActId → Row SourcePt)
    (q : SourcePt) (a : ActId) : Row SourcePt :=
  match suppliedRow? defs q with
  | some (_, row) => row a
  | none => site q a

theorem linkedRow_at {defs : List (Definition SourcePt)} {q : SourcePt}
    {name : String} {row : ActId → Row SourcePt} (found : suppliedRow? defs q = some (name, row))
    (site : SourcePt → ActId → Row SourcePt) (a : ActId) : linkedRow defs site q a = row a := by
  rw [linkedRow, found]

theorem linkedRow_site (defs : List (Definition SourcePt)) (site : SourcePt → ActId → Row SourcePt)
    {q : SourcePt} (ordinary : q.fn ≠ suppliedFn) (a : ActId) :
    linkedRow defs site q a = site q a := by
  simp [linkedRow, suppliedRow?, suppliedPoint?, ordinary]

theorem linkedRow_member (defs : List (Definition SourcePt)) (site : SourcePt → ActId → Row SourcePt)
    {q : SourcePt} (member : q.caller ≠ none) (a : ActId) :
    linkedRow defs site q a = site q a := by
  cases h : suppliedRow? defs q with
  | none => rw [linkedRow, h]
  | some pair =>
    obtain ⟨name, row⟩ := pair
    obtain ⟨i, _, _, _, phase⟩ := suppliedRow?_origin h
    rcases phase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact (member rfl).elim

/-- What the rows read of a function with no source body, from its boundary
and its name, which for a supplied function is the instance's
(`LinkedCode.ofInstances`). Several results come back as one value, which has
copy where each result has. -/
def boundaryTarget (tc : TypeCells Ty) (fn : Fn Ty RelClause) (kind : TargetKind)
    (object : Option ObjectOp := none) (closes : Bool := false) : CallTarget :=
  { name := fn.name, params := fn.boundary.params.map fun p => (p.name, passedAs p), waits := fn.boundary.waits,
    copy := fn.boundary.results.all tc.copy, release := resultListWalk tc fn.boundary.results, kind, object,
    closes, repeatable := fn.boundary.repeatable }

theorem boundaryTarget_params (tc : TypeCells Ty) (fn : Fn Ty RelClause) (kind : TargetKind)
    (object : Option ObjectOp) (closes : Bool) :
    (boundaryTarget tc fn kind object closes).params.map (fun p => (p.1, p.2 != .owned)) =
      fn.boundary.params.map fun p => (p.name, p.mode != .owned) := by
  change (fn.boundary.params.map fun p => (p.name, passedAs p)).map (fun p => (p.1, p.2 != .owned)) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  change (p.name, passedAs p != .owned) = _
  rw [passedAs_owned]

/-- The target of a call of the selected instance of an index. The object it
makes or shares, and whether it closes one, follow from the declaration's name,
which linking replaces by the instance's. -/
def suppliedTarget (tc : TypeCells Ty) (app : Application) (i : Nat) (fn : Fn Ty RelClause) : CallTarget :=
  boundaryTarget tc fn (.supplied (suppliedPt i))
    (match fn.boundary.params with
    | [p] => objectOp app.name (releaseWalk tc p.type)
    | _ => none)
    (app.name == "shared_close")

/-- The target of a call of a host function: the parameters it may write are
those its row's write entries are rooted at, in the row's order, each named
whole in appendix B [HOST-3]. -/
def hostTarget (tc : TypeCells Ty) (fn : Fn Ty RelClause) (ends : Bool) : CallTarget :=
  boundaryTarget tc fn (.host fn.name ((fn.boundary.row.filter (·.cat == .writes)).map (·.root)) ends)

/-- Resolve an index against the current execution's table. -/
def targetAtIndex (tc : TypeCells Ty) (apps : List Application) (fns : List (Fn Ty RelClause))
    (i : Nat) : Option CallTarget := do
  let app ← apps[i]?
  let fn ← fns[i]?
  guard (app.id = fn.name)
  return suppliedTarget tc app i fn

theorem targetAtIndex_origin {tc : TypeCells Ty} {apps : List Application} {fns : List (Fn Ty RelClause)}
    {i : Nat} {t : CallTarget} (found : targetAtIndex tc apps fns i = some t) :
    ∃ app fn, apps[i]? = some app ∧ fns[i]? = some fn ∧ app.id = fn.name ∧
      t = suppliedTarget tc app i fn := by
  unfold targetAtIndex at found
  obtain ⟨app, ha, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨fn, hf, found⟩ := Option.bind_eq_some_iff.mp found
  by_cases eq : app.id = fn.name
  · exact ⟨app, fn, ha, hf, eq, by simpa [guard, eq] using found.symm⟩
  · simp [guard, eq] at found
    cases found

/-- Keep the reader's host boundary. For an inherited supplied call
rebuild its walks with this execution's cells and check the selected
instance still occupies the given entry. -/
def inheritedTarget (tc : TypeCells Ty) (apps : List Application) (fns : List (Fn Ty RelClause))
    (old : CallTarget) : Option CallTarget := do
  match old.kind with
  | .host .. => return old
  | .supplied pt =>
    let some (i, true) := suppliedPoint? pt | none
    let t ← targetAtIndex tc apps fns i
    guard (t.name = old.name)
    return t

/-- A choice at this caller and token takes precedence even if it
fails to link. Other calls keep their reader resolution. -/
def linkedParams (prm : RowParams) (tc : TypeCells Ty) (apps : List Application) (fns : List (Fn Ty RelClause))
    (calls : List ((String × Nat) × CallName)) : RowParams :=
  { prm with
    target := fun caller at_ =>
      match calls.lookup (caller, at_) with
      | some (.supplied i) => targetAtIndex tc apps fns i
      | some (.host fn ends) => some (hostTarget tc fn ends)
      | some (.hostInstance app ends) => some { hostTarget tc app.fn ends with name := app.id }
      | none => (prm.target caller at_).bind (inheritedTarget tc apps fns) }

/-- A source's rows linked with the supplied definitions its calls name. -/
def LinkedCode.ofSource (inv : Inventory) (inputs : Inputs) (prm : RowParams) (src : Source) (info : PosLookup)
    (apps : List Application) (calls : List ((String × Nat) × CallName)) : Option (LinkedCode SourcePt) :=
  LinkedCode.ofInstances inv inputs src.entryPt apps fun defs =>
    sourceRowWith linkPoint
      (linkedParams prm (executionCells inv inputs) apps (defs.map (·.fn)) calls) src info

/-- Read the same concrete boundary that gives the target its modes and
waiting bit. Keep the written contract, including routes on postconditions. -/
def linkedDecl (fn : Fn Ty RelClause) (contract : Contract) (operation : Option String)
    (consts : List String := []) : Option LinkedDecl := do
  let b := fn.boundary
  let effects ← projectedRow b.row
  guard (contract.params == b.params.map (·.name))
  return { params := b.params.map fun p => (p.name, passedAs p, p.type),
           results := b.results, waits := b.waits, effects, contract, operation, consts,
           hostName := if fn.host then some fn.name else none }

/-- Project a selected instance under its installed name. -/
def suppliedDeclaration (b : Fn Ty RelClause × Option Specialization) : Option (String × LinkedDecl) := do
  let (fn, selected) := b
  let app ← selected
  let consts := app.consts.flatMap fun a => (constTerm a).names
  let decl ← linkedDecl fn app.contract (some app.fn.name) consts
  return (fn.name, decl)

/-- An earlier projection can fail, but it cannot borrow another
instance's name. The host declarations follow all supplied entries. -/
theorem suppliedDeclaration_lookup {name : String} {decl : LinkedDecl}
    {b : Fn Ty RelClause × Option Specialization}
    (projected : suppliedDeclaration b = some (name, decl))
    (hosts : List (String × LinkedDecl)) :
    ∀ bs : List (Fn Ty RelClause × Option Specialization),
      (bs.map (·.1.name)).Nodup → b ∈ bs →
      (bs.filterMap suppliedDeclaration ++ hosts).lookup name = some decl := by
  have key : ∀ pair n d, suppliedDeclaration pair = some (n, d) → pair.1.name = n := by
    rintro ⟨fn, sel⟩ n d h
    unfold suppliedDeclaration at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact congrArg Prod.fst (Option.some.inj h)
  intro bs
  induction bs with
  | nil => simp
  | cons a bs ih =>
    intro distinct mem
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with eq | tail
    · subst a
      simp [projected]
    · have rest := ih distinct.2 tail
      cases h : suppliedDeclaration a with
      | none => simpa [List.filterMap_cons, h] using rest
      | some pair =>
        obtain ⟨n, d⟩ := pair
        have ne : name ≠ n := by
          intro same
          apply distinct.1
          exact List.mem_map.mpr ⟨b, tail, (key _ _ _ projected).trans (same.trans (key _ _ _ h).symm)⟩
        simp [h, List.lookup_cons, beq_eq_false_iff_ne.mpr ne, rest]

/-- The declarations of this linked source by instance name. A host
contract with clauses needs the original block from its declaration.
Leaving a declaration out denies its call a site. -/
def declarationSource (boundaries : List (Fn Ty RelClause × Option Specialization)) (src : Source)
    (calls : List ((String × Nat) × CallName)) : Source :=
  let supplied := boundaries.filterMap suppliedDeclaration
  let hosts := calls.filterMap fun (_, name) => do
    match name with
    | .supplied _ => none
    | .hostInstance app _ =>
      let consts := app.consts.flatMap fun a => (constTerm a).names
      return (app.id, ← linkedDecl app.fn app.contract none consts)
    | .host fn _ =>
      guard (fn.boundary.requires.isEmpty && fn.boundary.ensures.isEmpty)
      let contract : Contract :=
        { params := fn.boundary.params.map (·.name), result := "result", requires := [], ensures := [] }
      return (fn.name, ← linkedDecl fn contract none)
  { src with linked := supplied ++ hosts }

/-- Both representations of code present the same declaration data
to the source judgments. -/
def sourceWithDefinitions {P : Type} (defs : List (Definition P)) (src : Source)
    (calls : List ((String × Nat) × CallName)) : Source :=
  declarationSource (defs.map fun d => (d.fn, d.selected)) src calls

def LinkedCode.withDeclarations (code : LinkedCode SourcePt) (src : Source)
    (calls : List ((String × Nat) × CallName)) : Source :=
  sourceWithDefinitions code.definitions src calls

end Kernel.Prelude
