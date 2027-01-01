module

public import Whitefoot.ReadProgram.RowInputs

/-! # The functions the rows of the built source call

`rewrite` names each callee from the calls of the instance it writes, and the
grammar then derives the tree again from the tokens. The entry's checks judge
the instances those calls reach [FN-6, MOD-17], so an execution is under them
only where the derived rows call the same functions. A name that is no call of
the instance is reported, as every other place the source does not hold. -/

@[expose] public section

namespace Kernel.ReadProgram

open Modules (Inst Site)
open ReadRecords (Unread)

/-- Every expression of a statement that a row evaluates whole, where it can
be a call. A call that binds several results stands alone in its statement. -/
def rowCallees (s : Tree) : List Tree :=
  s.kids.flatMap fun k =>
    if k.prod == "call" then [.node "expr" [k]]
    else if k.prod == "expr" then [k]
    else if letRights.contains k.prod then k.kids.filter (·.prod == "expr")
    else []

/-- A call of a function of the source whose name is not among `known`. -/
def strayCallee (prm : RowParams) (src : Source) (known : List String) (site : Site) (e : Tree) : Option Unread :=
  match e.kids with
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .function n => if known.contains n then none else some { site, form := .unresolvedCallee }
    | _ => none
  | _ => none

/-- The calls of each instance's rows outside the names `known` gives it. A
part move's second row evaluates the statement with its values held. -/
def Built.strayFrom (b : Built) (prm : RowParams) (known : Inst → List String) : List Unread :=
  b.units.flatMap fun (u, tree) =>
    match u.inst, tree with
    | some i, some t =>
      let f := readFn t
      let names := known i
      (bodyPositions f.body).flatMap fun pos => (stmtAt f.body pos).toList.flatMap fun s =>
        (s.stmt :: ((partMove? (scopeAt f pos) s.stmt).map (·.stmt)).toList).flatMap fun s =>
          (rowCallees s).filterMap (strayCallee prm b.source names u.site)
    | _, _ => []

/-- The names of the instances the body of `i` calls. -/
def Built.calledNames (b : Built) (i : Inst) : List String :=
  (Modules.succsOf b.parts.given.modules b.parts.typed i).map b.parts.name

def Built.strayCallees (b : Built) (prm : RowParams) : List Unread := b.strayFrom prm b.calledNames

end Kernel.ReadProgram
