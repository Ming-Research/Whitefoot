import Whitefoot.Judge
import Fixtures.Fragment.Static

/-!
# The old fragment as programs for chapter 9's judgments

A provisional reading of a program the fragment reader's parser reads as a
`Prog` of part L6, so that `lake exe runs` judges the conformance cases of
that fragment by chapter 9's judgments. It stands in for chapter 9's view
of a body, the structural graph by the construct table's Control cells, which
part L2 gives its own rows as successors (`Rows.lean`) and not yet as a
`BodyView`, and for a return expression's type, which part L3 gives no
source and which this reading takes from the fragment reader's `exprTy`. Every
function of the fragment has value parameters only, one result and the row
`pure`, and no statement accesses state a parameter supplies, so each body
contributes nothing to its row. None of this is part
of the model; it goes when #762 reads `Prog`, `Boundary` and `BodyView` for
every case from part L13's record view, with part L3's typing over it, into
which #762 projects part L2's derivation tree once. Until then this fixture
reads written programs otherwise than through the record view, against
decision lean-parts-read-one-record-view for the fixtures only: no library
definition reads the older parser.
-/

namespace CallFragment

open Kernel

/-- The statement at a position of a body. -/
def stmtAt : List Whitefoot.Stmt → Whitefoot.Pos → Option Whitefoot.Stmt
  | ss, [i] => ss[i]?
  | ss, i :: k :: rest =>
    match ss[i]? with
    | some (.if_ _ thn els _) =>
      if k == 0 then stmtAt thn rest else if k == 1 then stmtAt els rest else none
    | some (.loop _ _ body) => if k == 0 then stmtAt body rest else none
    | _ => none
  | _, [] => none

/-- The block at a block position: the body at `[]`, an `if`'s blocks at its
position followed by 0 and 1, a loop's body at its position followed by 0. -/
def blockAt (body : List Whitefoot.Stmt) (b : Whitefoot.Pos) : Option (List Whitefoot.Stmt) :=
  if b.isEmpty then some body
  else
    match b.getLast?, stmtAt body b.dropLast with
    | some 0, some (.if_ _ thn _ _) => some thn
    | some 1, some (.if_ _ _ els _) => some els
    | some 0, some (.loop _ _ lb) => some lb
    | _, _ => none

/-- The innermost loop around `pos`, or the one with the label. -/
def enclosingLoop (body : List Whitefoot.Stmt) (pos : Whitefoot.Pos) (label : Option String) :
    Option Whitefoot.Pos :=
  let ns := ((List.range pos.length).filter fun n => n % 2 == 1).reverse
  (ns.map fun n => pos.take n).find? fun q =>
    match stmtAt body q with
    | some (.loop l _ _) => label.isNone || label == l
    | _ => false

/-- The statements of the block at `b`. -/
def blockStmts (body : List Whitefoot.Stmt) (b : Whitefoot.Pos) : List Whitefoot.Stmt :=
  (blockAt body b).getD []

/-- Where control goes: a statement, the body's normal exit or its return
sink. -/
inductive Target where
  | stmt (p : Whitefoot.Pos)
  | normalExit
  | returnSink
  deriving DecidableEq, Repr

/-- Where control goes when the block at `b` completes normally: the body's
normal exit for the body, the loop's header for a loop's body, and what
follows the `if` for an `if`'s block. -/
def blockEnd (body : List Whitefoot.Stmt) : Nat → Whitefoot.Pos → Target
  | 0, _ => .normalExit
  | fuel + 1, b =>
    if b.isEmpty then .normalExit
    else
      let q := b.dropLast
      match stmtAt body q with
      | some (.loop _ _ _) => .stmt q
      | some (.if_ _ _ _ _) =>
        let i := q.getLast?.getD 0
        if i + 1 < (blockStmts body q.dropLast).length then .stmt (q.dropLast ++ [i + 1])
        else blockEnd body fuel q.dropLast
      | _ => .normalExit

/-- A statement's normal successor: its next sibling, or its block's end. -/
def after (body : List Whitefoot.Stmt) (pos : Whitefoot.Pos) : Target :=
  let b := pos.dropLast
  let i := pos.getLast?.getD 0
  if i + 1 < (blockStmts body b).length then .stmt (b ++ [i + 1])
  else blockEnd body (pos.length + 2) b

/-- The entry of the block at `b`: its first statement, or its end. -/
def enterBlock (body : List Whitefoot.Stmt) (b : Whitefoot.Pos) : Target :=
  if (blockStmts body b).isEmpty then blockEnd body (b.length + 2) b else .stmt (b ++ [0])

/-- A statement's structural successors [GRAM-13]: a `let`, a `set`, a call
statement and an invariant statement go on to their normal successor; a
return to the return sink; an `if` to the entries of its two blocks; a loop
to its body's entry, and on past it only by a `break`; a `break` to what
follows its loop, and a `continue` to its loop's header. -/
def succTargets (body : List Whitefoot.Stmt) (pos : Whitefoot.Pos) : Whitefoot.Stmt → List Target
  | .ret _ => [.returnSink]
  | .if_ _ _ _ _ => [enterBlock body (pos ++ [0]), enterBlock body (pos ++ [1])]
  | .loop _ _ _ => [enterBlock body (pos ++ [0])]
  | .brk l =>
    (match enclosingLoop body pos l with
     | some q => [after body q]
     | none => [])
  | .cont l =>
    (match enclosingLoop body pos l with
     | some q => [.stmt q]
     | none => [])
  | _ => [after body pos]

/-- The statements of a block in preorder, each with its position and the
names in scope before it with their types; `fuel` bounds the nesting. -/
def preorder (p : Whitefoot.Program) : Nat → Whitefoot.Static.Scope → Whitefoot.Pos → Nat →
    List Whitefoot.Stmt → List (Whitefoot.Pos × Whitefoot.Stmt × Whitefoot.Static.Scope)
  | 0, _, _, _, _ => []
  | _ + 1, _, _, _, [] => []
  | fuel + 1, sc, b, i, s :: rest =>
    let here := b ++ [i]
    let inner := match s with
      | .if_ _ thn els _ => preorder p fuel sc (here ++ [0]) 0 thn ++ preorder p fuel sc (here ++ [1]) 0 els
      | .loop _ _ lb => preorder p fuel sc (here ++ [0]) 0 lb
      | _ => []
    let sc' := match s with
      | .let_ x e =>
        (match Whitefoot.Static.exprTy p sc e with
         | .ok t => (x, t) :: sc
         | .error _ => sc)
      | _ => sc
    (here, s, sc) :: inner ++ preorder p fuel sc' b (i + 1) rest

/-- A function of the fragment as a body of part L6: its statements in
preorder, which is the traversal order, then the normal exit, the return
sink and the entry. A return is judged by its expression's type in the older
model, or, where that model gives none, by the declared type, so that a
case another part rejects is not rejected here. -/
def bodyOf (p : Whitefoot.Program) (f : Whitefoot.FnDecl) : BodyView Whitefoot.Ty :=
  let sc0 : Whitefoot.Static.Scope := (f.params.map fun x => (x.name, x.ty)).reverse
  let stmts := preorder p 100000 sc0 [] 0 f.body
  let n := stmts.length
  let declared := Whitefoot.Static.normTy p f.resultTy
  let idOf : Target → Option Nat := fun t =>
    match t with
    | .stmt q => stmts.findIdx? (·.1 == q)
    | .normalExit => some n
    | .returnSink => some (n + 1)
  let nodes : List (NodeView Whitefoot.Ty) := stmts.map fun (_, s, sc) =>
    match s with
    | .ret e =>
      (match Whitefoot.Static.exprTy p sc e with
       | .ok t => .ret [(.owned, t)]
       | .error _ => .ret [(.owned, declared)])
    | _ => .other
  { nodes, statements := List.range n, entry := n + 2, normalExit := n, returnSink := n + 1,
    vertices := n + 3,
    contributes := fun _ => [],
    succ := fun i =>
      if i == n + 2 then (idOf (enterBlock f.body [])).toList
      else
        match (stmts[i]? : Option (Whitefoot.Pos × Whitefoot.Stmt × Whitefoot.Static.Scope)) with
        | some (pos, s, _) => (succTargets f.body pos s).filterMap idOf
        | none => [] }

/-- Whether every body view the reading gives a program is numbered
(`BodyView.numbered`): its count of vertices `n + 3` is above its entry and
every target of its edges. The runs pass checks it of every case it judges. -/
def viewsNumbered (p : Whitefoot.Program) : Bool :=
  p.fns.all fun f => (bodyOf p f).numbered

/-- What chapter 9 reads of the fragment's types: an integer type's range,
and no enum or success-or-failure type. They are the fragment reader's types,
not part L3's, so no step below a place of one is read: the fragment's rows
are pure, and the reading of a program (#762) reads its rows' steps over
part L3's types (`l3Step`), with the program's own declarations. -/
instance : TypeSys Whitefoot.Ty where
  rangeReferent t := t matches .named ("[]" :: _ :: _)
  intRange t := match t with
    | .int it => some (it.minVal, it.maxVal)
    | _ => none
  variants _ := none
  resultParts _ := none
  step _ _ := none
  invariantReads _ _ _ := []

/-- The fragment has no contract that reads through a reference. -/
instance : ContractReads Unit where
  reads _ := []

/-- What OWN-7's judgment reads at the fragment's points. No pair of the
fragment's calls is compared, since no argument is a reference, so it
resolves no path, and part L4's `judge` proves no two places disjoint. -/
def noResolution : OverlapAt Whitefoot.Ty where
  tc :=
    { copy := fun _ => true, dropStatus := fun _ => .allowed, fields := fun _ => [], variants := fun _ => [],
      elem := fun _ => none, window := fun _ => false, subscript := fun _ => ⟨true, false, fun _ _ i => i⟩,
      rangeKind := fun _ => none, pageSize := fun _ => 1, segmentExtent := fun _ _ _ => none,
      segmented := fun _ => false,
      handle := fun _ => false, primitive := fun _ => false, scalar := fun _ v => v.isInt 64 false, releaseAction := fun _ => false,
      word := .int .u64, size := fun _ => none, noValue := fun _ => false }
  pr _ := false
  resolve _ := none
  opened := []

/-- A program of the fragment as a program of part L6: its own functions.
A call reaches chapter 9 only as a call node, and this reading gives none
(`bodyOf`), so the host function `exit_status` and the prelude's
`array_filled` that the fragment calls need no boundary here. -/
def progOf (p : Whitefoot.Program) : Prog Whitefoot.Ty Unit :=
  p.fns.map fun f =>
    { name := f.name,
      boundary := { params := f.params.map fun x => { name := x.name, mode := .owned, type := x.ty },
                    results := [Whitefoot.Static.normTy p f.resultTy], row := [], waits := false,
                    requires := [], ensures := [], supplied := false },
      body := some (bodyOf p f) }

/-- Whether every `break` and `continue` of a function names a loop around
it. Where one does not, the construct table gives the statement no Control
cell and the body no structural graph [GRAM-13]: another part's rule rejects
the program, and chapter 9 has no body to judge. -/
def loopControlsResolve (p : Whitefoot.Program) (f : Whitefoot.FnDecl) : Bool :=
  (preorder p 100000 [] [] 0 f.body).all fun (pos, s, _) =>
    match s with
    | .brk l => (enclosingLoop f.body pos l).isSome
    | .cont l => (enclosingLoop f.body pos l).isSome
    | _ => true

/-- Chapter 9's verdict on a program of the fragment: the first function a
judgment rejects, and the rejection's rule. A function whose body has no
structural graph (`loopControlsResolve`) is not judged. -/
def verdict (p : Whitefoot.Program) : Option (String × String) :=
  let prog := progOf p
  let judged := (p.fns.zip prog).filterMap fun (d, f) =>
    if loopControlsResolve p d then some f else none
  (judged.filterMap fun f =>
    (fnCheck prog (fun _ => noResolution) f).map fun x =>
      (f.name, match x with
        | .fn1 _ => "FN-1"
        | .fn11 _ => "FN-11"
        | .fn10 _ _ => "FN-10"
        | .wait1 _ _ => "WAIT-1"
        | .eff1 _ => "EFF-1"
        | .eff2 _ => "EFF-2"
        | .eff5 _ _ => "EFF-5"
        | .err2 _ _ => "ERR-2"
        | .err3 _ _ => "ERR-3"
        | .unresolved _ _ => "unresolved")).head?

end CallFragment
