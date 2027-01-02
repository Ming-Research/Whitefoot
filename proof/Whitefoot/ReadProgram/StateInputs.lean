module

public import Whitefoot.OperandIntervals
public import Whitefoot.ReadProgram.Carries
public import Whitefoot.ReadProgram.RowInputs
public import Whitefoot.StateReading

/-!
# What the state chapter reads of a program (STATE-1, REL-1, REL-3, CALL-6)

`chapterInput` fills the setting's inputs and `stateParams` the parameters of
the symbolic code, both from the built source, the signatures and contracts of
`Callables.lean`, the applications of the prelude's functions and the types of
chapter 6. A type is `none` only where chapter 6 gives none, and the acts that
ask for it then do not form, which acceptance refuses.

No field access is judged here. The setting asks whether a field is accessible
without the module that writes the relation, which decides it [MOD-5], so the
field is always accessible in it. Chapter 5 judges the fields that chapter 6
resolves in a clause, and `ClauseAccess.lean` lists the others.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (Site)
open ReadRecords (Unread)
open ReadBodies (BodyTypes)

/-! ## Rows and the call graph -/

/-- The regions of a row's entries of one category, each with its parameter: a
function of the program's or an application's. -/
def rowRegions (b : Built) (o : Outer) (cat : Cat) (fn : String) : List (String × RowRegion) :=
  match b.callable? fn with
  | some c => (c.row.filter (·.entry.cat == cat)).map fun e => (e.entry.root, e.region)
  | none =>
    match o.app? fn with
    | none => []
    | some (_, s) =>
      let ps := s.fn.boundary.params.map fun p => (p.name, p.type)
      (s.fn.boundary.row.filter (·.cat == cat)).filterMap fun e =>
        ((ps.lookup e.root).bind (regionOf b.inv · e.steps)).map (e.root, ·)

/-- An application's reference parameters, each with its place among them
all. -/
def windowParams (s : Prelude.Specialization) : List (String × Nat) :=
  s.fn.boundary.params.zipIdx.filterMap fun (p, i) => if p.mode == .owned then none else some (p.name, i)

/-- The row of the operation table that an application is, where the row leaves
a window behind [OP-17]. -/
def windowRow? (a : Prelude.Application) (s : Prelude.Specialization) : Option WindowRow :=
  if (windowParams s).isEmpty then none else windowRows.find? (·.op.spelling == a.name)

/-- The operation an application is a call of: a row of the table by its
spelling, or a construction by the name of its instance, which holds its
arguments [OP-13]. -/
def operationOf (tc : TypeCells Ty) (a : Prelude.Application) (s : Prelude.Specialization) : Option String :=
  if (windowRow? a s).isSome then some a.name else
    (s.fn.boundary.results.head?.bind (Prelude.construction (P := Unit) tc a.name a.types a.consts)).map fun _ => a.id

/-- A construction uses the type and constant arguments of its application.
`ChapterInput.rowStored` checks operand values and evaluates window rows. -/
def constructed (tc : TypeCells Ty) (o : Outer) (op : String) (os : List (MT × Owned)) : Option Owned := do
  let (a, s) ← o.app? op
  Prelude.constructionResult tc a.name a.types a.consts (← s.fn.boundary.results.head?) (os.map (·.2))

/-- The names a graph leads to from some, through any number of edges: `n`
steps, for `n` nodes. -/
def reachable (next : String → List String) : Nat → List String → List String
  | 0, xs => xs
  | n + 1, xs => reachable next n (xs ++ (xs.flatMap next).eraseDups.filter (!xs.contains ·))

/-- Each function of the source with its component of the call graph: itself
and each other that calls it and that it calls [CALL-6]. -/
def components (prm : RowParams) (src : Source) : List (String × List String) :=
  let calls := src.fns.map fun f => (f.name, (calledFns prm src f).eraseDups)
  let next (f : String) : List String := (calls.lookup f).getD []
  let leads := calls.map fun (f, gs) => (f, reachable next calls.length gs)
  leads.map fun (f, gs) => (f, f :: gs.filter fun g => g != f && ((leads.lookup g).getD []).contains f)

/-! ## The setting -/

/-- The types a function's signature names, a reference's referent for it. -/
def Callable.types (c : Callable) : List Ty := (c.params ++ c.results).filterMap (·.2.referent?)

/-- The inputs of the state chapter's setting. -/
def chapterInput (b : Built) (o : Outer) (prm : RowParams) : ChapterInput :=
  let I := b.relationInput
  let c := b.carrying
  -- the same types are asked for at every call
  let kept := (b.callables.flatMap Callable.types).eraseDups.map fun t =>
    (MT.owned t, Thunk.mk fun _ => c.carries (.owned t))
  let graph := components prm b.source
  { I with
    rowPaths := fun f x => (rowRegions b o .reads f).filterMap fun (y, r) => if y == x then some r else none
    rowWrites := rowRegions b o .writes
    rowOp := fun f => (o.app? f).bind fun (a, s) => operationOf I.cells a s
    constructed := constructed I.cells o
    rowRefs := fun f => ((o.app? f).map fun x => windowParams x.2).getD []
    component := fun f => (graph.lookup f).getD [f]
    Carried := Lifted MT
    carries := fun t =>
      match kept.find? (·.1.same t) with
      | some (_, cs) => cs.get
      | none => c.carries t
    carriedClause := Lifted.clause
    partDepth := b.source.decls.foldl (fun n t => n + t.tokens.length) 0 }

/-! ## Signatures -/

/-- What a call of a function of the program reads, and what its entry is
given [REL-3, STATE-6]. -/
def declaredOf (b : Built) (o : Outer) (σ : StateSetting) (toTy : MT → Option σ.Ty) (c : Callable) :
    Option (DeclaredFn σ) := do
  let params ← c.params.mapM fun (x, t) => (toTy t).map (x, ·)
  let contract ← c.contract b.parts σ.toRelSetting toTy
  let resultTy ← toTy (c.result b.parts).2
  return { params := contract.params, contract, resultTy
           ctx := { params, written := (rowRegions b o .writes c.name).map (·.1), consts := b.constantNames
                    results := [(contract.result, resultTy)], supplied := c.supplied } }

/-- What the entry of a function of the program is given [STATE-6]. -/
def signatureOf (b : Built) (o : Outer) (σ : StateSetting) (toTy : MT → Option σ.Ty) (c : Callable) :
    Option (EntrySig σ) := do
  let d ← declaredOf b o σ toTy c
  return { fn := c.name, params := (c.params.zip d.ctx.params).map fun (p, x, ty) => (x, ty, p.2.isRef)
           contract := d.contract, ctx := d.ctx, ranges := (c.tree.map writtenRanges).getD [] }

/-- What a call of an application reads. Its instance keeps the name PRE-1
gives the function, which tells the exchange and the close of an object. -/
def suppliedOf (σ : StateSetting) (toTy : MT → Option σ.Ty) (a : Prelude.Application) (s : Prelude.Specialization) :
    Option (DeclaredFn σ) :=
  ({ s with fn := { s.fn with name := a.name } } : Prelude.Specialization).declared σ toTy

/-! ## Expressions -/

/-- The type of a literal's value. -/
def literalType : Owned → Option MT
  | .int bits signed _ => some (.owned (.int bits signed))
  | .float w _ => some (.owned (.float w))
  | .unit => some (.owned .unit)
  | _ => none

/-- A reference to a value of a type [REF-1]. -/
def referenceTo : MT → Option MT
  | .owned t => some (.ref (RefKind.ofReferent t))
  | _ => none

/-- The state of the object a shared handle names [SHARE-1]. -/
def sharedState : MT → Option MT
  | .owned (.named (.prelude "Shared") [t] _ _) => some (.owned t)
  | _ => none

/-- A type of a body with the mode it is held in, as chapter 6 writes it. -/
def modeOf : Ty × BindMode → MT
  | (t, .own) => .owned t
  | (t, .ref) => .ref (RefKind.ofReferent t)

/-- The type of a place, of a whole one of the statement or of its first
steps, which the acts of a run take apart (`runWithin?`). No two places of a
statement start at one offset. -/
def placeType (bt : BodyTypes Ty) (body : List Tree) (pos : SPos) (p : Tree) : Option MT := do
  let s ← stmtAt body pos
  let whole ← (ownNodes true ((s.tokens.length + 1) * 128) s).find? fun q => q.prod == "place" && startOf q == startOf p
  (bt.place pos whole (p.kids.length - 1)).map modeOf

/-- The type of an expression the acts ask for. Some are no node of the tree:
the read of a place, the borrow of a run's first steps and the call of a list
of results are asked as expressions of their own (`typedTrees`). `through` gives
the result of a call that goes through a formal, which the formal declares. -/
def expressionType (prm : RowParams) (declared : String → Option MT) (through : Tree → Option MT) (src : Source) (bt : BodyTypes Ty) (f : SourceFn)
    (pos : SPos) (e : Tree) : Option MT :=
  let written := (bt.expr pos e).map modeOf
  match e.kids with
  | [.node "atom" [.leaf t]] => (literalValue t).toOption.bind literalType
  | [.node "atom" [.node "borrow_expr" bk]] =>
    ((bt.atom pos (.node "atom" [.node "borrow_expr" bk])).map modeOf).orElse fun _ =>
      ((bk.find? (·.prod == "place")).bind (placeType bt f.body pos)).bind fun
        | .owned t => some (.ref (RefKind.ofReferent t))
        | t => some t
  | [.node "atom" [.node "place" pk]] =>
    let p := Tree.node "place" pk
    let read := ((bt.atom pos (.node "atom" [p])).map modeOf).orElse fun _ => placeType bt f.body pos p
    -- A synthetic read of a segment types the slots in storage. The
    -- borrow expression above retains the source reference kind.
    match descriptorBorrow? (prm.storage src) p, read with
    | some d, some (.owned (.run false el)) =>
      match d.selector with
      | .page _ => read
      | _ => some (.owned el)
    | _, _ => read
  | [.node "atom" ak] => (bt.atom pos (.node "atom" ak)).map modeOf
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .function g => (through (.node "call" ck)).orElse fun _ => declared g
    | .external _ => (through (.node "call" ck)).orElse fun _ =>
        (instanceAt prm f.name (.node "call" ck)).bind fun g => declared g.name
    | .exchange => some (.owned .unit)
    | _ => written
  | _ => written

/-! ## The parameters -/

/-- What the symbolic code reads of the program. The invariants' measures are
read by the types of the names in scope, as `HeadersRead`, `LocalsRead` and
`SeparationsRead` state it. -/
def stateParams (b : Built) (o : Outer) (prm : RowParams) (I : ChapterInput) : SourceStateParams I.chapterSetting :=
  let σ := I.chapterSetting
  let src := b.source
  let own : MT → Option σ.Ty := some
  let types := src.fns.map fun f => (f.name, Thunk.mk fun _ => b.types f.name)
  let resultOf (fn : String) : Option MT :=
    match b.callable? fn with
    | some c => some (c.result b.parts).2
    | none => (o.app? fn).bind fun (_, s) => s.fn.boundary.results.head?.map .owned
  let asked : SourceStateParams σ :=
    { entry := fun f => (b.callable? f.name).bind (signatureOf b o σ own)
      declared := fun fn =>
        match b.callable? fn with
        | some c => declaredOf b o σ own c
        | none => (o.app? fn).bind fun (a, s) => suppliedOf σ own a s
      litTy := literalType
      exprTy := fun _ _ _ => none
      formal := o.formal?
      refOf := referenceTo
      stateOf := sharedState
      headerInvariants := fun _ _ => []
      localInvariant := fun _ _ => none
      separation := fun _ _ => none
      rowReading := fun st r args => (readOccurrence MT.ownedTy? st r args).map fun occ =>
        .occurrence I.inv [] (withIntervals st args occ) }
  let plain : SourceStateParams σ :=
    { asked with
      exprTy := fun f pos e => ((types.lookup f.name).bind (·.get)).bind fun bt =>
        expressionType prm resultOf (fun call => (asked.formalAt f.name call).map (·.2.resultTy)) src bt f pos e }
  let bound := src.fns.map fun f => (f.name, Thunk.mk fun _ => bindingTypes src prm plain f)
  -- `scopeNameTy`, over the bindings of each function found once
  let nameTy (f : SourceFn) (scope : List (String × String)) (x : String) : Option σ.Ty :=
    match scope.lookup x with
    | some key => (((bound.lookup f.name).map (·.get)).bind (·.lookup key)).join
    | none => (σ.constant x).map (·.1)
  { plain with
    headerInvariants := fun f pos =>
      match stmtAt f.body pos with
      | some s => ((s.stmt.kids.filter (·.prod == "header_invariant")).filterMap RelRead.headerInvariant).map
          (·.measures σ.toRelSetting (nameTy f (headerScope f pos s)))
      | none => []
    localInvariant := fun f pos => (stmtAt f.body pos).bind fun s =>
      if s.stmt.prod == "invariant_stmt" then
        (RelRead.localInvariant s.stmt).map (·.measures σ.toRelSetting (nameTy f (scopeAt f pos)))
      else none
    separation := fun f pos => (stmtAt f.body pos).bind fun s =>
      ((s.stmt.kids.find? (·.prod == "apart_clause")).bind RelRead.apartClause).map fun c =>
        c.measures σ.toRelSetting fun x =>
          if x == c.lower || x == c.higher then some (σ.int 64 false) else nameTy f (headerScope f pos s) x }

/-! ## What is unread -/

/-- A node of the source where it is written. -/
def Built.siteOf (b : Built) (n : Tree) : Option Site :=
  (startOf n).bind fun start => n.tokens.getLast?.bind fun t => b.origin start t.stop

/-- The invariants and separation certificates of the bodies that give no
clause. No parameter above holds one, so a program with one has no verdict. -/
def Built.unreadClauses (b : Built) : List Unread :=
  b.source.fns.flatMap fun f => (statementsOf f).flatMap fun (_, s) =>
    let bad := (s.stmt.kids.filter fun k =>
        (k.prod == "header_invariant" && (RelRead.headerInvariant k).isNone) ||
          (k.prod == "apart_clause" && (RelRead.apartClause k).isNone)) ++
      if s.stmt.prod == "invariant_stmt" && (RelRead.localInvariant s.stmt).isNone then [s.stmt] else []
    bad.map fun n => { site := (b.siteOf n).getD { file := default }, form := .unreadClause }

/-- The functions at which a type of the program is over the limit INV-2 sets
on the invariants it carries. No judgment of this data rejects one, and the
setting gives such a type no invariant, so a program with one has no
verdict. -/
def Built.overCarried (b : Built) (prm : RowParams) {σ : StateSetting} (sp : SourceStateParams σ)
    (ofTy : σ.Ty → MT) : List Unread :=
  let c := b.carrying
  if c.table.all (·.2.invariants.isEmpty) then [] else
    b.callables.filterMap fun f =>
      let inside := ((b.source.fn? f.name).map fun g => (bindingTypes b.source prm sp g).filterMap fun x =>
        x.2.bind fun t => (ofTy t).referent?).getD []
      if (f.types ++ inside).eraseDups.all fun t => c.within (.owned t) then none else
        some { site := f.site, form := .carryLimit }

end Kernel.ReadProgram
