import Whitefoot.Judge
import Whitefoot.ReadProgram.Boundaries

/-!
# The arguments and paths of a call (FN-2, EFF-5)

The record names a call by its original span within its caller instance.
Supplied functions use the very application that links the rows, including
type arguments inferred at a window call. A construction, operation or
exchange has no call boundary.
-/

namespace Kernel.ReadProgram

open Modules (Inst CallW PlaceW AtomW)

def callTarget (b : Built) (o : Outer) (caller : Inst) (call : CallW) : Option String :=
  let fn := b.parts.name caller
  match o.calls.find? fun c => c.caller == fn && c.site == call.site with
  | some c => some (match c.called with
    | .inl (a, _) => a.id
    | .inr h => h.name)
  | none => do
    let i ← ReadRecords.calledInstance b.parts.given.modules b.parts.typed caller call.site
    let name := b.parts.name i
    guard (b.callable? name).isSome
    return name

/-- The paths a place selects, the reads of its offsets and the key sets
on which the selection depends [REF-1, PRE-1]. -/
structure ActualPlaces where
  paths : List CodePath
  offsets : List CodePath := []
  selectors : List CodePath := []

/-- One argument at the point where its value has been captured. A copied
place can have several targets. All are reads, whereas a move consumes the
one place it names. A constant folded to a literal has no storage path. -/
def argumentAt (read : PlaceW → Option ActualPlaces) (value : AtomW → Option String)
    (mode : PassMode) (a : AtomW) : Option (CallArg × List CodePath) := do
  if mode != .owned then
    let p ← match a with
      | .read p | .borrow p => read p
      | _ => none
    guard (!p.paths.isEmpty)
    return (.ref p.paths, p.selectors)
  let v ← value a
  match a with
  | .lit .. => return (.byValue false none [] v, [])
  | .borrow _ => none
  | .read p | .move p =>
    let actual ← read p
    guard (!a.isMove || actual.paths.length == 1)
    return (.byValue a.isMove actual.paths.head? (actual.paths.drop 1 ++ actual.offsets) v, [])

/-- Arguments are already in parameter order [GRAM-8]. Each key-set read
keeps its argument's ordinal, including where two arguments use one set. -/
def callAt (target : String) (callee : Boundary Ty RelClause) (c : CallW)
    (read : PlaceW → Option ActualPlaces) (value : AtomW → Option String) : Option CallSite := do
  guard (c.args.length == callee.params.length)
  let args ← (callee.params.zip c.args).mapM fun (formal, _, a) => argumentAt read value formal.mode a
  return { callee := target, args := args.map (·.1)
           selectors := (Modules.indexed args).flatMap fun (i, _, sets) => sets.map (i, ·) }

/-! ## From the names in a substituted path to the locations of OWN-7 -/

/-- The ordinal or captured position of a step from a given type. -/
def locationStep (I : ChapterInput) (capture : String → Option Sym) (t : Ty) : RStep → Option (StepR Ty)
  | .field x => (I.field (.owned t) x).map fun f => .field f.1
  | .payload v x => do
    let k ← (I.variants (.owned t)).bind (indexIn v)
    let (i, _) ← I.payloadField (.owned t) v x
    return .payload k i
  | .measure m => ((I.measureCell (.owned t) m).bind MeasureCell.part).map .measure
  | .part w => some (.part t w)
  | .page i => (capture i).map (.page t)
  | .range lo hi => do return .range t (← capture lo) (← capture hi)
  | .index i => do
    let k ← capture i
    if I.cells.keyed t then return .key k
    if I.cells.segmented t then return .segment t k
    return .index t k
  | .below .. => none

/-- A loop header supplies the type below its known prefix and remembers
whether a path it summarized crossed a measure. A missing capture or type
leaves the path unresolved. OWN-7 then grants no separation. -/
def resolvePath (I : ChapterInput) (rootTy : SRoot → Option Ty) (capture : String → Option Sym)
    (summary : Nat → String → Option (Ty × Bool)) (p : CodePath) : Option (Loc Ty) := do
  let ty ← rootTy p.root
  let start : Loc Ty := .path ⟨p.root, []⟩
  let (loc, _) ← p.steps.foldlM (init := (start, ty)) fun (loc, t) s => do
    match s with
    | .below head holder =>
      let .path anchor := loc | none
      let (u, measured) ← summary head holder
      return (.cover anchor (head, holder) [] measured, u)
    | _ =>
      let step ← locationStep I capture t s
      let u ← l3Step I.inv t s
      return (loc.extend [step], u)
  return loc

end Kernel.ReadProgram
