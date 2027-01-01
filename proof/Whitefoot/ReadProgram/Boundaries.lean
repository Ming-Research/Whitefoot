module

public import Whitefoot.CellTypes
public import Whitefoot.Prelude.LinkedPoints
public import Whitefoot.ReadProgram.StateInputs
public import Whitefoot.RelLink
public import Whitefoot.Safety

/-!
# What chapter 9 and the machine read of a program's functions (FN-1, FN-2, HOST-3)

`functionsOf` lists each function a call may name, once and by the name the
source has: those with a source body, those of host modules and the instances
of the prelude's. `Built.typeSys` gives what chapter 9 asks of their types. A
function with no source body is run by the build's definition, and
`declarationOf?` gives its declaration as a caller reads it, by the same name.

The resolved bodies are an argument. They are numbered as chapter 7 numbers a
body's points, which reads the rows' parameters.
-/

@[expose] public section


namespace Kernel.ReadProgram

/-- A library instance has no source node. Its entry is the one the
linked target names. To recognize a resumption ask the supplied definition
whether it has a second row. No row is run and no host input is read. -/
def pointLayout (b : Built) (o : Outer) (node : SourcePt → Option Nat) : PointLayout SourcePt where
  site p := if p.fn == suppliedFn then none else (node p).map (p.fn, ·)
  entry n :=
    match o.indexOf? n with
    | some i => some (Prelude.suppliedPt i)
    | none => (b.source.fn? n).map Kernel.entryOf
  supplied p := do
    match Prelude.LinkedPoints.linkedAt p with
    | .source _ => none
    | .enter i => return (← o.apps[i]?).1.id
    | .resume i =>
      let (app, spec) ← o.apps[i]?
      let fn := { spec.fn with name := app.name }
      let d ← Prelude.supply b.relationInput.cells {} fn app.types spec.consts (Prelude.suppliedPt i) p
      guard d.after.isSome
      return app.id

/-- The program as chapter 9 judges it, `bodies` giving the resolved body of a
function of the source. A function whose signature or contract does not read is
absent, and `Built.unreadCallables` lists it. A formal that a call goes through
has its own boundary and no body. -/
def functionsOf (b : Built) (o : Outer) (bodies : String → Option (BodyView Ty)) : Prog Ty RelClause :=
  (b.callables.filterMap fun c =>
    if c.bodied then (b.boundary? c).map fun boundary => { name := c.name, boundary, body := bodies c.name }
    else b.hostFn c) ++ o.apps.map (·.2.fn) ++
    (o.formalDecls b).filterMap fun c =>
      (b.boundary? c).map fun boundary => { name := c.name, boundary, body := none }

/-- What chapter 9 reads of the program's types: their declarations, and the
reads of the invariants a type carries. A constant's name in a clause is that
of the source, which no binding has. -/
@[reducible] def Built.typeSys (b : Built) : TypeSys Ty :=
  L3.typeSys b.inv fun t x requirement =>
    (b.carrying.carries (.owned t)).flatMap (Lifted.reads b.constantNames x requirement)

/-! ## The functions the build supplies -/

/-- The parameters of an application that are references to runs, each with its
kind, as a written declaration gives them (`writtenRanges`). -/
def appliedRanges (s : Prelude.Specialization) : List (String × RangeMode) :=
  s.fn.boundary.params.filterMap fun p =>
    match p.mode, p.type with
    | .rangeRef, .run false _ => some (p.name, .contiguous)
    | .rangeRef, _ | .ref, .named (.prelude "Entries") _ _ _ => some (p.name, .run)
    | _, _ => none

/-- The supplied definition is trusted for its written contract.
The caller also receives the closed state's invariants on a successful
shared_close. DeclarationAgrees.contract adds those to this signature
once, using the same context as the caller. -/
def suppliedSignature (σ : StateSetting) (toTy : MT → Option σ.Ty) (a : Prelude.Application)
    (s : Prelude.Specialization) : Option (EntrySig σ) := do
  let d ← suppliedOf σ toTy a s
  return { fn := a.id
           params := (s.fn.boundary.params.zip d.ctx.params).map fun (p, x, ty) => (x, ty, p.mode != .owned)
           contract := s.contract, ctx := d.ctx, ranges := appliedRanges s }

/-- The type of each place the row of some entries writes, in the row's order,
the parameters' referents being given. -/
def writtenTypes (inv : Inventory) (referents : List (String × Ty)) (row : EffRow) : Option (List Ty) :=
  (row.filter (·.cat == .writes)).mapM fun e =>
    (referents.lookup e.root).bind fun t => e.steps.foldlM (l3Step inv) t

/-- The declaration of a function the build supplies: what its caller reads of
it, its result's type and the types its row writes. -/
def declarationOf? (b : Built) (o : Outer) (σ : StateSetting) (toTy : MT → Option σ.Ty) (fn : String) :
    Option (EntrySig σ × σ.Ty × List σ.Ty) :=
  let owned (ts : List Ty) : Option (List σ.Ty) := ts.mapM fun t => toTy (.owned t)
  match b.callable? fn with
  | some c =>
    if !c.supplied then none else do
      let sig ← signatureOf b o σ toTy c
      let ty ← toTy (c.result b.parts).2
      let referents := c.params.filterMap fun (x, t) => (referentOf t).map (x, ·)
      return (sig, ty, ← owned (← writtenTypes b.inv referents (c.row.map (·.entry))))
  | none => do
    let (a, s) ← o.app? fn
    let d ← suppliedOf σ toTy a s
    let referents := s.fn.boundary.params.map fun p => (p.name, p.type)
    return (← suppliedSignature σ toTy a s, d.resultTy, ← owned (← writtenTypes b.inv referents s.fn.boundary.row))

end Kernel.ReadProgram
