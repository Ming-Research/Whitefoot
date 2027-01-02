module

public import Whitefoot.MemberRows
public import Whitefoot.RelMeaning
public import Whitefoot.StateSources

@[expose] public section

namespace Kernel.MemberEntry

/-- The expression a statement's row at a point's phase evaluates first,
with the names and the nesting bound of its operands. A result list has a
row for each expression, which holds parts under names of its own, and a statement that moves a part evaluates its
calls in its second row, over the values its first one holds [GRAM-13,
WIN-3]. -/
def expressionAt (prm : RowParams) (src : Source) (f : SourceFn) (pt : SourcePt) :
    Option (Tree × List (String × String) × Nat) := do
  let pi ← posInfo f pt.pos
  match listStage? prm src pt.fn pi.stmt pt.phase with
  | some (es, i, second) =>
    let e ← es[i]?
    let item := listedItem pi.scope i e
    match item.move? with
    | none => return (e, pi.scope, pi.fuel)
    | some m =>
      guard second
      return (item.evaluated m, item.names pt.pos m ++ pi.scope, pi.fuel)
  | none =>
    match statementMove? prm src pt.fn pi.scope pi.stmt with
    | none => return (← (rowExprs pi.stmt).head?, pi.scope, pi.fuel)
    | some m =>
      guard (pt.phase != 0)
      return (← (rowExprs m.stmt).head?, m.names pt.pos ++ pi.scope, pi.fuel)

/-- The row as the strand at the point runs it. A member's names stand for
the activations they were declared in. -/
def asRun (pt : SourcePt) (act : ActId) (row : Row SourcePt) : Row SourcePt :=
  match pt.caller with
  | some (.member w) => w.row act row
  | _ => row

/-- Every state the store has. A reading checks no permission. -/
def statesIn (store : Store) : List ObjId :=
  store.roots.filterMap fun (r, _) => match r with
    | .state o => some o
    | _ => none

/-- Evaluate just one operand, retaining the check of its passing mode. -/
def readHostAtom (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (store : Store)
    (p : String × PassMode) (atom : Tree) : Option Held :=
  let row : Row SourcePt := withAtom prm src act scope fuel atom fun v =>
    withPassed [p] [v] fun args => .finish (.call pt args [] pt)
  match execRow { holding := statesIn store } (asRun pt act row) store [] with
  | .ok _ _ (.call _ ((_, v) :: _) _ _) => some v
  | _ => none

variable {σ : StateSetting}

/-- Keep the signature order, omitting only failed individual readings. -/
def readHostEntries (sig : EntrySig σ) (t : CallTarget) (prm : RowParams) (src : Source)
    (pt : SourcePt) (act : ActId) (scope : List (String × String)) (fuel : Nat) (store : Store)
    (args : List Tree) : List (RootEntry σ.toRelSetting) :=
  ((sig.params.zip t.params).zip args).filterMap fun (((x, ty, _), p), atom) =>
    (readHostAtom prm src pt act scope fuel store p atom).map fun v => ⟨x, .binding act x, v, ty⟩

end Kernel.MemberEntry
