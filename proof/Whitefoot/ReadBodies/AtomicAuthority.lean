import Whitefoot.ReadBodies.AtomicWrites
import Whitefoot.SourceViews

/-! # Atomic binding permissions at the source judgment [SHARE-2] -/

namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

/-- The ordinal is local to the statement in this function instance.
Keep the phase and event number when two writes have one statement. -/
def ReadBodies.bindingSites (r : ReadBodies Ty) (inp : Inputs Ty)
    (pr : Nat → Nat → Query Ty → Bool) (fn : String) (pos : SPos) (i : Nat) :
    Option (Bool × List String) := do
  let outside ← inp.externalSettling { fn, pos } i
  let ws ← r.locatedAtomicWrites inp.tc pr inp.src fn pos i
  return (outside, ws.map fun (pt, w) =>
    s!"{pt.fn} {pt.pos} phase {pt.phase} node {w.node} event {w.event}")

/-- Assemble the two fields consumed by atomicStmtAt. The source walk
enumerates all binding keys. Failure at any key leaves the whole reading
unavailable, including when the handle is writable. -/
def ReadBodies.atomicTyping (r : ReadBodies Ty) (inp : Inputs Ty)
    (pr : Nat → Nat → Query Ty → Bool) (ty : SourceTyping) : Option SourceTyping := do
  let keys := inp.src.fns.flatMap fun f => f.positions.flatMap fun p =>
    match stmtAt f.body p with
    | some t => if t.stmt.prod == "atomic_stmt" then
        (atomicTargets t.stmt).zipIdx.map fun (_, i) => (f.name, p, i)
      else []
    | none => []
  let sites ← keys.mapM fun (fn, pos, i) => do
    let pt : SourcePt := { fn, pos }
    let once ← inp.prm.settles inp.src pt i
    let ro ← inp.prm.readOnlyTarget inp.src pt i
    guard (once == ty.settles fn pos i && ro == (ty.handle fn pos i == .sharedRead))
    let data ← r.bindingSites inp pr fn pos i
    return ((fn, pos, i), data)
  return { ty with
    atomicWrites := fun fn p i => ((sites.lookup (fn, p, i)).map Prod.snd).getD []
    externalState := fun fn p i => (sites.lookup (fn, p, i)).any Prod.fst }

end Kernel.ReadBodies
