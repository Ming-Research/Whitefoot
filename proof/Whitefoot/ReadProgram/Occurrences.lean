import Whitefoot.ReadProgram.Calls
import Whitefoot.ReadBodies.Launches
import Whitefoot.ReadBodies.Releases
import Whitefoot.ReadBodies.Unread
import Whitefoot.ViewsAgree
import Whitefoot.StateSourceCode

/-! # The ownership input and reference facts at a recorded call -/

namespace Kernel.ReadProgram

local instance : DecidableEq Ty := Ty.decEq

/-- A supplied signature has no declaration tree. Its static row ends
at the first selection that depends on the actual arguments. -/
private def externalRow (I : ChapterInput) (f : Fn Ty RelClause) (e : Entry) :
    Option Kernel.RowEntry := do
  let p ← f.boundary.params.find? (·.name == e.root)
  let mut t := p.type
  let mut steps : List RowStep := []
  for s in staticSteps e.steps do
    let step ← locationStep I (fun _ => none) t s
    match step with
    | .field i => steps := steps ++ [.field i]
    | .payload k i => steps := steps ++ [.payload k i]
    | .measure m => steps := steps ++ [.measure m]
    | _ => none
    t ← l3Step I.inv t s
  return ⟨if e.cat == .writes then .writes else .reads, ⟨e.root, steps⟩⟩

def bodyInputs (b : Built) (o : Outer) (prm : RowParams) (I : ChapterInput) :
    Option (ReadBodies.Inputs Ty) := do
  let parts := b.parts
  let sigs ← (functionsOf b o (fun _ => none)).mapM fun f => do
    if let some d := b.source.fnDecl? f.name then
      let c ← b.callable? f.name
      let sig ← ReadBodies.signatureOf parts.given.modules parts.given.types parts.raw I c.inst d
      return (f.name, sig)
    let row ← f.boundary.row.mapM (externalRow I f)
    let sig : Body Ty :=
      { params := f.boundary.bodyParams, results := f.boundary.results, row
        host := if f.host then some ⟨f.name, f.boundary.waits⟩ else none }
    return (f.name, sig)
  return { prm, src := b.source, tc := I.cells, types := b.types, sigs
           concrete := fun n => (b.callable? n).any fun c => concreteInstance c.inst
           windowRow := fun n => (o.app? n).any fun (a, s) => (windowRow? a s).isSome }

structure Points where
  bodies : ReadBodies.ReadBodies Ty
  code : SiteCode

/-- Retain each ownership reader failure at its original record span.
A missing signature has no statement, so use its declaration site. -/
def readPointsChecked (b : Built) (o : Outer) (sites : List SourceSite) :
    Except (List ReadBodies.UnreadForm) Points := do
  let prm := rowInputs b o (selectedOf b)
  let some inp := bodyInputs b o prm (chapterInput b o prm) |
    throw [{ fn := "", site := some (programSite b.parts.raw), form := .form "unread body signature" }]
  let result := if sites.isEmpty then ReadBodies.readBodies inp else ReadBodies.readLaunched inp sites
  let bodies ← result.mapError fun failures => failures.map fun u =>
    let site := (u.span b.source).bind fun (a, z) => b.origin a z
    { fn := u.fn, site := site <|> (b.callable? u.fn).map (·.site), form := u.why }
  return ⟨bodies, ⟨⟨b.source, bodies.params inp.tc prm⟩, sites⟩⟩

def readPoints (b : Built) (o : Outer) (sites : List SourceSite) : Option Points :=
  (readPointsChecked b o sites).toOption

def Points.layout (ps : Points) (b : Built) (o : Outer) : PointLayout SourcePt :=
  pointLayout b o fun pt => (ps.code.nodeOf ps.bodies pt).map Prod.snd

/-- All subnodes of a source point share its incoming symbolic state.
The state answer judgment itself restricts which symbols are available. -/
def Points.sourcePoint (ps : Points) (fn j : Nat) : Option SourcePt := do
  let (name, some part) ← ps.bodies.parts[fn]? | none
  guard (j < part.body.nodes.length)
  let ((pos, phase), _) ← part.points.reverse.find? (fun p => p.2 ≤ j)
  return { fn := name, pos, phase }

/-- A literal offset has no binding in Body.syms. Its value stays the
same at later uses of the captured position, even across assignments. -/
def literalCapture (part : ReadBodies.ReadBody Ty) (k : Sym) : Option Term := do
  let (_, _, a) ← part.captures.lookup k
  let [.leaf tok] := a.kids | none
  let .ok (.int bits signed z) := Kernel.literalValue tok | none
  return .lit bits signed z

private def captureObligation (I : ChapterInput) (part : ReadBodies.ReadBody Ty)
    (j : Nat) (st : State I.chapterSetting) (q : Query Ty) : Option Obligation :=
  let term := fun k => literalCapture part k <|> symTerm part.body j st k
  let base := fun p => placeTerm part.body j st p
  match q with
  | .ne x y => cmpObligation .ne (term x) (term y)
  | .lt x y => cmpObligation .lt (term x) (term y)
  | .le x y => cmpObligation .le (term x) (term y)
  | .ltLen i p => lenObligation I.chapterSetting .lt (term i) (base p)
  | .leLen i p => lenObligation I.chapterSetting .le (term i) (base p)
  | .ltPageCount _ i p => pageCountObligation I.chapterSetting (term i) (base p)
  | _ => none

def Points.answers (ps : Points) (b : Built) (o : Outer) (I : ChapterInput) :
    Nat → Nat → Query Ty → Bool :=
  let prm := ps.code.base.params
  let c := srcCode prm (stateParams b o prm I) b.source
  let states := statesOf c ObligationProblem.derives
  let heads := fun fn j => (ps.sourcePoint fn j).map fun pt => s!"L{pt.pos}"
  let atNode := fun fn j => (ps.sourcePoint fn j).bind fun pt => states.lookup (SPt.of pt)
  let raw := stateAnswers I heads ps.bodies.prog atNode
  fun fn j q =>
    raw fn j q || match ps.bodies.parts[fn]?, atNode fn j with
      | some (_, some part), some st =>
        (captureObligation I part j st q).any (ObligationProblem.derives st)
      | _, _ => false

/-- Identify the occurrence within the point, without using an ownership
event to choose the callee, actuals or call kind. -/
def Points.callOccurrence (ps : Points) (pt : SourcePt) : Option (Nat × Nat × Nat) := do
  let (fn, _) ← ps.code.nodeOf ps.bodies pt
  let (part, js) ← ps.bodies.nodesOf pt
  js.findSome? fun j => do
    let node ← part.body.nodes[j]?
    let prior ← node.evs.findIdx? fun
      | .call .. | .update .. | .start .. => true
      | _ => false
    return (fn, j, prior)

def Points.callUse (ps : Points) (r : RecordBody) (o : Outer) (pt : SourcePt) :
    Option CallUse :=
  match ps.callOccurrence pt, ps.bodies.nodesOf pt, r.statement pt.pos, r.built.boundary? r.caller with
  | some (fn, j, prior), some (part, _), some (i, _), some self =>
    let b := r.built
    let I := chapterInput b o ps.code.base.params
    let raw := ps.answers b o I fn
    let flow := boundaryFacts b I self part.body [] raw
    let captures := part.captures.filterMap fun (k, pos, phase, a) =>
      if pos == pt.pos && phase == pt.phase then (b.siteOf a).map (·, k) else none
    r.atUse I flow pt.pos i j prior [] captures (raw j)
  | _, _, _, _ => none

end Kernel.ReadProgram
