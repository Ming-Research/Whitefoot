import Whitefoot.Prelude.Supplied

/-!
# A source linked with the functions that have no source body

The construct table's rows (`Rows.lean`) read what a call of a function with
no source body names from `RowParams.target`. This module gives that parameter
for a source, from the selected PRE-1 instances and the host functions'
boundaries, and links the source's rows with the supplied definitions into
one code. Which instance each call names is part L13's, so the calls come as
data: the calling function's name, the offset of the callee and the choice.
-/

namespace Kernel.Prelude

/-- What a call of a function with no source body names: a selected instance
by its index, or a host function by its boundary, with whether its permitted
histories end the execution [HOST-2]. -/
inductive CallName where
  | supplied (index : Nat)
  | host (fn : Fn Ty RelClause) (ends : Bool := false)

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
  let row ← if first then some d.first else d.after
  return (d.fn.name, row)

theorem suppliedRow?_entry (defs : List (Definition SourcePt)) (i : Nat) :
    suppliedRow? defs (suppliedPt i) = defs[i]?.map (fun d => (d.fn.name, d.first)) := by
  simp [suppliedRow?, suppliedPoint?, suppliedPt]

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
  obtain ⟨r, selected, eq⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨i, d, at_, rfl, ?_⟩
  cases first
  · exact .inr ⟨suppliedPoint?_eq.mp pt, selected⟩
  · exact .inl ⟨suppliedPoint?_eq.mp pt, Option.some.inj selected⟩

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
      | none => none }

/-- A source's rows linked with the supplied definitions its calls name. -/
def LinkedCode.ofSource (inv : Inventory) (inputs : Inputs) (prm : RowParams) (src : Source) (info : PosLookup)
    (apps : List Application) (calls : List ((String × Nat) × CallName)) : Option (LinkedCode SourcePt) :=
  LinkedCode.ofInstances inv inputs src.entryPt apps fun defs =>
    sourceRowWith linkPoint
      (linkedParams prm (executionCells inv inputs) apps (defs.map (·.fn)) calls) src info

end Kernel.Prelude
