import Whitefoot.ReadProgram.Calls
import Whitefoot.ReadBodies.Launches
import Whitefoot.ReadBodies.Releases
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

def readPoints (b : Built) (o : Outer) (sites : List SourceSite) : Option Points := do
  let prm := rowInputs b o (selectedOf b)
  let inp ← bodyInputs b o prm (chapterInput b o prm)
  let bodies ← (if sites.isEmpty then ReadBodies.readBodies inp else
    ReadBodies.readLaunched inp sites).toOption
  return ⟨bodies, ⟨⟨b.source, bodies.params inp.tc prm⟩, sites⟩⟩

def Points.layout (ps : Points) (b : Built) (o : Outer) : PointLayout SourcePt :=
  pointLayout b o fun pt => (ps.code.nodeOf ps.bodies pt).map Prod.snd

/-- All subnodes of a source point share its incoming symbolic state.
The state answer judgment itself restricts which symbols are available. -/
def Points.sourcePoint (ps : Points) (fn j : Nat) : Option SourcePt := do
  let (name, some part) ← ps.bodies.parts[fn]? | none
  guard (j < part.body.nodes.length)
  let ((pos, phase), _) ← part.points.reverse.find? (fun p => p.2 ≤ j)
  return { fn := name, pos, phase }

def Points.answers (ps : Points) (b : Built) (o : Outer) (I : ChapterInput) :
    Nat → Nat → Query Ty → Bool :=
  let prm := ps.code.base.params
  let c := srcCode prm (stateParams b o prm I) b.source
  let states := statesOf c ObligationProblem.derives
  let heads := fun fn j => (ps.sourcePoint fn j).map fun pt => s!"L{pt.pos}"
  stateAnswers I heads ps.bodies.prog fun fn j =>
    (ps.sourcePoint fn j).bind fun pt => states.lookup (SPt.of pt)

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
