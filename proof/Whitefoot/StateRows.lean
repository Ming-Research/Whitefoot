import Whitefoot.StateTypes
import Whitefoot.StateCode

/-!
# The effect rows and calls a reading gives are those the source writes

A call changes what its callee's row writes and tells its caller what the
callee's contract promises [CALL-6, EFF-5]. Part L8 takes both from the
setting (`rowWrites`, `rowPaths`, `rowOp`, `component`) and from the reader
(`declared`), so a proof that a call's continuation describes its return takes
that they are the program's. `RowsRead` ties each function's row to the
effects its declaration writes, entry by entry. It ties a component to the
calls the bodies make. What a declaration outside the source promises has no
body to check, so it holds of what the rows return (`supplied`).

An entry is compared by the tokens that write it. A step in brackets names an
element or a segment and a step after a dot a field, a measure or a part of a
window, so the condition also asks that the steps be typed at the
parameter's referent.
-/

namespace Kernel

variable {σ : StateSetting}

/-! ## An effect row -/

/-- The tokens that write a step of an effect path [EFF-1]. -/
def SStep.rowTokens : SStep → List String
  | .field f => [".", f]
  | .payload v f => [".", v, ".", f]
  | .index i => ["[", i, "]"]

/-- The tokens that write a row's selection, where a row can write it: no
effect path names every element by a step. -/
def SRowSelection.rowTokens : SRowSelection → Option (List String)
  | .whole => some []
  | .measure m => some [".", m]
  | .interval lo hi => some ["[", lo, "..", hi, "]"]
  | .page i => some [".", "pages", "[", i, "]"]
  | .segment i => some ["[", i, "]"]
  | .window p => some [".", p]
  | .all => none

/-- The tokens that write a region after its parameter. -/
def RowRegion.rowTokens (r : RowRegion) : Option (List String) :=
  r.selection.rowTokens.map fun s => r.path.flatMap SStep.rowTokens ++ s ++ r.suffix.flatMap SStep.rowTokens

/-- The entries of one category that a declaration's effect row writes, in
order, each its parameter and the tokens after it [EFF-1]. -/
def writtenEffects (decl : Tree) (category : String) : List (String × List String) :=
  match decl.kids.find? (·.prod == "effects") with
  | some es => (es.kids.filter fun e => e.prod == "effect" && hasLeaf e.kids category).filterMap fun e =>
      (e.kids.find? (·.prod == "effect_path")).bind fun p =>
        match p.tokens.map (·.text) with
        | x :: rest => some (x, rest)
        | [] => none
  | none => []

/-- The parameters a declaration writes as references to runs, each with its
kind: `&[T]` a contiguous one, `&Run<T>` one that may cross pages [REF-4]. -/
def writtenRanges (decl : Tree) : List (String × RangeMode) :=
  (writtenParams decl).filterMap fun (x, n, kids) =>
    if hasLeaf kids "&" then
      if hasLeaf kids "[" then some (x, .contiguous)
      else if (n.tokens.head?.map (·.text)) == some "Run" then some (x, .run)
      else none
    else none

/-! ## The call graph -/

/-- The functions of the source a function's statements call or start. -/
def calledFns (prm : RowParams) (src : Source) (f : SourceFn) : List String :=
  (statementsOf f).flatMap fun (_, s) =>
    (ownNodes true ((s.tokens.length + 1) * 128) s).filterMap fun n =>
      if n.prod == "call" then
        match resolveCall prm src n with
        | .function g => some g
        | _ => none
      else none

/-- One function of the source calls another. -/
def SourceCalls (prm : RowParams) (src : Source) (a b : String) : Prop :=
  ∃ f ∈ src.fns, f.name = a ∧ b ∈ calledFns prm src f

/-! ## The condition -/

/-- The rows, the call graph and the promises a reading gives are the
source's.

- `writes`, `reads`: a function's row writes and reads what its declaration
  writes, entry by entry [EFF-1].
- `placed`: each entry selects a place of the type its reference parameter
  refers to.
- `source`: a function of the source is no row of the operation table.
- `ranges`: a parameter is entered as a reference to a run exactly where it is
  written as one, and of the kind written [REF-4].
- `component`: a function's component is itself with each function that calls
  it and that it calls, through any number of calls [CALL-6].
- `entered`, `called`: the type invariants an entry takes as requirements are
  those of its parameters' types, and a call of the function owes them and
  gives those of what the row writes [REL-3].
- `supplied`: where the rows carry out a declared function that is no
  function of the source, what its contract and its types promise holds of the
  result they return, wherever its requirements hold [CALL-6, HOST-1]. -/
structure RowsRead (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop where
  writes : ∀ d ∈ src.decls, d.prod = "fn_decl" →
    (σ.rowWrites (readFn d).name).map (fun w => (w.1, w.2.rowTokens)) =
      (writtenEffects d "writes").map fun w => (w.1, some w.2)
  reads : ∀ d ∈ src.decls, d.prod = "fn_decl" → ∀ x,
    (σ.rowPaths (readFn d).name x).map RowRegion.rowTokens =
      ((writtenEffects d "reads").filter (·.1 == x)).map fun w => some w.2
  placed : ∀ f ∈ src.fns, ∀ sig, sp.entry f = some sig → ∀ x r,
    ((x, r) ∈ σ.rowWrites f.name ∨ r ∈ σ.rowPaths f.name x) →
      ∃ p ∈ sig.params, p.1 = x ∧ p.2.2 = true ∧ ∃ t, σ.referent p.2.1 = some t ∧ r.typedAt σ t = true
  source : ∀ f ∈ src.fns, σ.rowOp f.name = none
  ranges : ∀ d ∈ src.decls, d.prod = "fn_decl" → ∀ sig, sp.entry (readFn d) = some sig →
    sig.ranges = writtenRanges d
  component : ∀ f ∈ src.fns, ∀ g, g ∈ σ.component f.name ↔
    g = f.name ∨ (Relation.TransGen (SourceCalls prm src) f.name g ∧ Relation.TransGen (SourceCalls prm src) g f.name)
  entered : ∀ f ∈ src.fns, ∀ sig, sp.entry f = some sig →
    (invariantPositions σ.toRelSetting sig.ctx).filter (·.2.2 == .requirement) =
      (invariantPositions σ.toRelSetting { params := sig.params.map fun p => (p.1, p.2.1) }).filter
        (·.2.2 == .requirement)
  called : ∀ f ∈ src.fns, ∀ d, sp.declared f.name = some d →
    invariantPositions σ.toRelSetting d.ctx =
      invariantPositions σ.toRelSetting
        { d.ctx with written := (σ.rowWrites f.name).map (·.1), supplied := false }
  supplied : ∀ (info : CallInfo σ) (d : DeclaredFn σ), sp.declared info.callee = some d →
    src.fn? info.callee = none → info.contract = d.contract → info.ctx = d.ctx → info.resultTy = d.resultTy →
    ∀ (targs : List String) (ws : List Owned) (r : Owned) (params : List (RootEntry σ.toRelSetting))
      (result : RootEntry σ.toRelSetting) (store : Store) (history : σ.History),
      prm.operation info.callee targs ws = .ok r →
      params.map (fun e => (e.name, e.ty)) = d.ctx.params → params.map (·.held) = ws.map Held.owned →
      (∀ e ∈ params, typedHeld σ e.held e.ty = true) →
      ResultEntry σ info result → result.held = .owned r →
      ConstantsInStore σ.toRelSetting (returnFrame σ params result store store history) →
      (∀ s ∈ d.contract.requires,
        Holds σ.toRelSetting { returnFrame σ params result store store history with roots := params } s) →
      (∀ x c, (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting d.ctx →
        Holds σ.toRelSetting { returnFrame σ params result store store history with roots := params }
          ((σ.carriedClause c).2.substMany [((σ.carriedClause c).1, .name x)])) →
      PostconditionsAtReturn σ info (returnFrame σ params result store store history) ∧
        InvariantsAtReturn σ info (returnFrame σ params result store store history) ∧
        rowExecuted σ info.callee params result store store = true

end Kernel
