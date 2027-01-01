module

public import Whitefoot.Chapter6
public import Whitefoot.ChapterSetting
public import Whitefoot.Ownership
public import Whitefoot.ReadRecords.Bodies
public import Whitefoot.Rows
public import Whitefoot.Prelude.Cancellation
public import Whitefoot.ReadRecords.Graphs

/-!
# The types a reader of bodies asks for (TYPE-5, FN-2)

A body is read at the rows' points: a statement is named by its position, and
an expression or a place by its node of the parse tree. Chapter 6 types the
record of the same declaration. `BodyTypes.ofRecords` answers for the tree
from the record, whose statement for a node is the one with the node's span,
and gives every type at the actuals of one instance.

A question without an answer is `none`: no type is made up for it. An atomic
guard uses the point inside the binding scope, its handles the outer point.
-/

@[expose] public section


namespace Kernel.ReadBodies

open Modules (FileId DeclView StmtW Inst)

/-- The types of one function's body, over the types of chapter 7's cells. -/
structure BodyTypes (Ty : Type) where
  /-- A binding by its source name and the position that declares it, as
  `binderName` takes it: `[]` for a parameter, a statement's own position for
  what it binds after it, and a block's position for what it binds inside. -/
  binding : SPos → String → Option (Ty × BindMode)
  /-- The place a `place` node of the statement at a position denotes after so
  many of its steps. The page selector alone selects no place, and has none. -/
  place : SPos → Tree → Nat → Option (Ty × BindMode)
  /-- An `atom` node of the statement at a position. -/
  atom : SPos → Tree → Option (Ty × BindMode)
  /-- An `expr` node of the statement at a position. -/
  expr : SPos → Tree → Option (Ty × BindMode)
  /-- The place of a field among a type's declared ones. -/
  field : Ty → String → Option Nat
  /-- The tag of a variant and the names of its fields in declared order. -/
  variant : Ty → String → Option (Nat × List String)
  /-- How a measure of a type is read [TYPE-12]. -/
  measure : Ty → String → Option MeasureRead

/-- The tag and the index of a variant's field. -/
def BodyTypes.payload {Ty : Type} (bt : BodyTypes Ty) (t : Ty) (v f : String) : Option (Nat × Nat) :=
  (bt.variant t v).bind fun (k, fs) => (indexIn f fs).map (k, ·)

/-- A mode and type of chapter 6 as chapter 7 holds a binding's. -/
def held : MT → Option (Ty × BindMode)
  | .owned t => some (t, .own)
  | .ref (.one t) => some (t, .ref)
  | .ref (.run paged elem) => some (.run paged elem, .ref)
  | .unread _ => none

/-- How a measure is read: the entries a selection reaches are counted by
their map, a run's elements are its length, and an array's fixed length or a
window's fixed capacity is a readonly word though the type determines its value
[TYPE-12]. The
page count is no word of the value, and no row reads it. A name that is a
field of the type is no measure here: its place is the field's [MSR-1]. Nor is
a storage's measure where its element type is missing. -/
def measureOf (I : ChapterInput) (t : Ty) (m : String) : Option MeasureRead :=
  if (I.field (.owned t) m).isSome then none
  else if (I.cells.entryView t).isSome then if m == "len" then some .entries else none
  else if I.measureReady t then (I.measureCell (.owned t) m).bind fun c =>
    match c with
    | .runLen => some .elements
    | .lenConstant => (constCapacityOf t).map fun _ => .word [Layout.len]
    | .capConstant => (constCapacityOf t).map fun _ => .word [Layout.cap]
    | .pageCount | .noMeasure => none
    | _ => c.part.map fun i => .word [i]
  else none

/-- The point and the statement of a declaration's record that a node of its
body is. -/
def recordOf (f : FileId) (d : DeclView) (n : Tree) : Option (Nat × StmtW) :=
  let site := ReadRecords.nodeSpan f n
  (Modules.indexed d.stmts).find? fun x => x.2.site == site

/-- The node whose record evaluates a statement's expressions: a value
initializer's conditional or match has a record of its own. -/
def evaluatedNode (s : Tree) : Tree := (valueForm? s.stmt).getD s.stmt

/-- The scope chapter 6 gives a name, with the point of its declaration. -/
def localKey (f : FileId) (d : DeclView) (body : List Tree) (pos : SPos) (x : String) :
    Option (String × Point × ScopeKey) :=
  if pos.isEmpty then some (x, none, .header) else
    match stmtAt body pos with
    | some s => (recordOf f d s.stmt).map fun (i, r) => (x, some i, .block r.scope)
    | none =>
      -- what a statement binds inside one of its blocks
      pos.getLast?.bind fun k => (stmtAt body pos.dropLast).bind fun s =>
        (recordOf f d (evaluatedNode s)).bind fun (i, r) =>
          match r.kind with
          | .forLoop .. => some (x, some i, .loopHeader i)
          | .atomicS hs inner =>
            if k == 0 && hs.any (·.name == x) then some (x, some i, .block (r.scope ++ [inner])) else none
          | .matchS _ arms => (arms[k]?).map fun a => (x, some i, .block (r.scope ++ [a.inner]))
          | _ => none

/-- The types of the body `body` of an instance of a source function, whose
declaration's record is `d` of the file `f`. -/
def BodyTypes.of (I : ChapterInput) (cx : TCtx) (at_ : MT → MT) (f : FileId) (d : DeclView) (body : List Tree) :
    BodyTypes Ty :=
  let w : ReadRecords.Where := { file := f }
  let point := fun (pos : SPos) (node : Tree) => (stmtAt body pos).bind fun s =>
    let outer := evaluatedNode s
    let atNode := match atomicGuard? outer with
      | some g =>
        let span := ReadRecords.nodeSpan f g
        let part := ReadRecords.nodeSpan f node
        if span.start ≤ part.start && part.stop ≤ span.stop then g else outer
      | none => outer
    (recordOf f d atNode).map (·.1)
  let give := fun (t : MT) => held (at_ t)
  { binding := fun pos x => ((localKey f d body pos x).bind fun k => cx.locals.lookup k).bind fun t => give t.mt
    place := fun pos p n => (point pos p).bind fun i =>
      let whole := (ReadRecords.readPlace w p).1
      let use := useBefore (whole.steps.drop n) .borrowPlace
      (Id.run ((placeTy cx (some i) { whole with steps := whole.steps.take n } { subscript := use }).run {})).1.bind
        fun t => give t.mt
    atom := fun pos a => (point pos a).bind fun i => (ReadRecords.readAtom w a).1.bind fun a =>
      (exprMT cx (some i) (.atom a)).bind give
    expr := fun pos e => (point pos e).bind fun i => (ReadRecords.readExpr w e).1.bind fun e =>
      (exprMT cx (some i) e).bind give
    field := fun t x => (I.field (.owned t) x).map (·.1)
    variant := fun t v => (I.tagged (.owned t)).bind fun vs => (indexIn v (vs.map (·.name))).bind fun k =>
      (vs[k]?).map fun v => (k, v.fields.map (·.name))
    measure := measureOf I }

/-- TYPE-2 reserves construction of the cancellation structs for the
build-supplied PRE-2 definitions. Only infer locals with these constructors
when the whole implementation record matches, including token positions.
The program's inventory still supplies all field, layout and release answers. -/
def localInventory (inv : Inventory) (root : Modules.DirId) (file : FileId)
    (trees : List (FileId × Tree)) : Inventory :=
  let impl := Prelude.timeImplementation root
  if file == impl.1 && (trees.lookup file).any (fun t =>
      (ReadRecords.treeOf .source (bytesOf impl.2)).any (Tree.same t)) then
    ⟨inv.decls.map fun (id, d) =>
      match id with
      | .host "std::time::CancelState" | .host "std::time::CancelSource" | .host "std::time::CancelWatch" =>
        (id, { d with isOpaque := false })
      | _ => (id, d)⟩
  else inv

/-- The types of an instance's body, or `none` where the program defines no
such function or an actual does not read back. `I.inv` is the program's
inventory. -/
def BodyTypes.ofRecords (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (I : ChapterInput) (i : Inst)
    (body : List Tree) (trees : List (FileId × Tree) := []) : Option (BodyTypes Ty) :=
  (Modules.definitionOf p i.fn).bind fun (m, f, d) =>
    let sc := NameScope.of pr l3 p m f d
    match instanceArgs I.inv (typeBinders d.header.generics).length i.tys, instanceFns I.inv i.fns with
    | some (σ, ρ), some φ => some (.of I (typeDecl sc (localInventory I.inv p.stdRoot f trees)).2
        (MT.subst σ ρ φ) f d body)
    | _, _ => none

/-- The same answers for the nodes of a source whose trees were moved and
renamed: `origin` gives the span a node's text was written at, and the
question goes to the node of `body`, the body as its record was read. A node
with no origin there has no type. A node that began with a `move` which denotes
a copy has the span of the rest of it [FN-2]. Statements keep their positions
and bindings their names. -/
def BodyTypes.through {Ty : Type} (bt : BodyTypes Ty) (f : FileId) (body : List Tree)
    (origin : Nat → Nat → Option Modules.Site) : BodyTypes Ty :=
  let nodes := body.flatMap Tree.subtrees
  let written := fun (n : Tree) =>
    let s := ReadRecords.nodeSpan f n
    (origin s.start s.stop).bind fun at_ => nodes.find? fun m => m.prod == n.prod &&
      (ReadRecords.nodeSpan f m == at_ || ReadRecords.spanOf f (m.tokens.dropWhile (·.text == "move")) == at_)
  { bt with
    place := fun pos p n => (written p).bind fun p => bt.place pos p n
    atom := fun pos a => (written a).bind (bt.atom pos)
    -- An expression statement contains a call directly. The body reader
    -- wraps it in an expression for typing. Only the call has a source node.
    expr := fun pos e => match e with
      | .node "expr" [c] =>
        if c.prod == "call" then (written c).bind fun call => bt.expr pos (.node "expr" [call])
        else (written e).bind (bt.expr pos)
      | _ => (written e).bind (bt.expr pos) }

end Kernel.ReadBodies
