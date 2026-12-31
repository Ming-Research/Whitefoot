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

/-- A row's point in the linked code. -/
def linkPoint (q : SourcePt) (_ : List Passed) : CallPoint SourcePt :=
  if q.fn = suppliedFn then .enter (q.pos.headD 0) else .source q

/-- What the rows read of a function with no source body, from its boundary
and its name, which for a supplied function is the instance's
(`LinkedCode.ofInstances`). Several results come back as one value, which has
copy where each result has. -/
def boundaryTarget (tc : TypeCells Ty) (fn : Fn Ty RelClause) (kind : TargetKind)
    (object : Option ObjectOp := none) (closes : Bool := false) : CallTarget :=
  { name := fn.name, params := fn.boundary.params.map fun p => (p.name, p.mode), waits := fn.boundary.waits,
    copy := fn.boundary.results.all tc.copy, release := resultListWalk tc fn.boundary.results, kind, object,
    closes }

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

/-- The rows' parameters with the target of each call of a source. -/
def linkedParams (prm : RowParams) (tc : TypeCells Ty) (apps : List Application) (fns : List (Fn Ty RelClause))
    (calls : List ((String × Nat) × CallName)) : RowParams :=
  { prm with
    target := fun caller at_ =>
      match calls.lookup (caller, at_) with
      | some (.supplied i) =>
        match apps[i]?, fns[i]? with
        | some app, some fn => some (suppliedTarget tc app i fn)
        | _, _ => none
      | some (.host fn ends) => some (hostTarget tc fn ends)
      | some (.hostInstance app ends) => some { hostTarget tc app.fn ends with name := app.id }
      | none => none }

/-- A source's rows linked with the supplied definitions its calls name. -/
def LinkedCode.ofSource (inv : Inventory) (inputs : Inputs) (prm : RowParams) (src : Source) (info : PosLookup)
    (apps : List Application) (calls : List ((String × Nat) × CallName)) : Option (LinkedCode SourcePt) :=
  LinkedCode.ofInstances inv inputs src.entryPt apps fun defs =>
    sourceRowWith linkPoint
      (linkedParams prm (L3.actualCells inv L3.segmentsLengths) apps (defs.map (·.fn)) calls) src info

/-- Read the same concrete boundary that gives the target its modes and
waiting bit. Keep the written contract, including routes on postconditions. -/
def linkedDecl (fn : Fn Ty RelClause) (contract : Contract) (operation : Option String)
    (consts : List String := []) : Option LinkedDecl := do
  let b := fn.boundary
  let effects ← projectedRow b.row
  guard (contract.params == b.params.map (·.name))
  return { params := b.params.map fun p => (p.name, p.mode, p.type),
           results := b.results, waits := b.waits, effects, contract, operation, consts,
           hostName := if fn.host then some fn.name else none }

/-- A declaration accounting for a linked operation's contribution can
extend the operand by at most one step. In particular a write below
`free` cannot account for the operation's whole-group write. -/
theorem linkedDecl_prefix {fn : Fn Ty RelClause} {contract : Contract} {op : Option String}
    {consts : List String} {decl : LinkedDecl} {e : Entry}
    (linked : linkedDecl fn contract op consts = some decl) (mem : e ∈ fn.boundary.row)
    (args : List CallArg) {operand path : List RStep}
    (pre : path <+: operand ++ e.steps.map (substStep fn.boundary args)) :
    path.length ≤ operand.length + 1 := by
  cases proj : projectedRow fn.boundary.row with
  | none =>
    simp [linkedDecl, proj] at linked
  | some effects =>
    have bound := projectedRow_short proj mem
    have le := pre.length_le
    rw [List.length_append, List.length_map] at le
    exact Nat.le_trans le (Nat.add_le_add_left bound _)

/-- The declarations of this linked source by instance name. A host
contract with clauses needs the original block from its declaration.
Leaving a declaration out denies its call a site. -/
def LinkedCode.withDeclarations (code : LinkedCode SourcePt) (src : Source)
    (calls : List ((String × Nat) × CallName)) : Source :=
  let supplied := code.definitions.filterMap fun d => do
    let app ← d.selected
    let consts := app.consts.flatMap fun a => (constTerm a).names
    let decl ← linkedDecl d.fn app.contract (some app.fn.name) consts
    return (d.fn.name, decl)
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

end Kernel.Prelude
