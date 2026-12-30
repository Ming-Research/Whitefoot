import Fixtures.FirstCaseStates
import Whitefoot.DescribeProof.Others.Open
import Whitefoot.OwnProofs.StrandLocal

/-!
# The objects of the first concurrent case's atomic statements

`root_open` (`Whitefoot/DescribeProof/Others/Roots.lean`) says that a state of
the symbolic code has the root of an atomic statement's object only where the
statement is open, and `placed_at` (`Whitefoot/DescribeProof/Others/Places.lean`)
that a strand reads the states of the objects it holds alone. Both are decided
here of the first case, at each point of its code that has a state and at each
machine of its first execution.

The control is the same code without its roots' scope ends: main's state then
keeps the object's root after the statement, at a point where it is not open,
and that root is at the state of an object main no longer holds.
`Fixtures/OwnPlaces.lean` has the control of a reference parameter, whose
referent is read in the store of the activation's entry.
-/

namespace OpenObjectsProbe

open Kernel FirstCaseProbe FirstCaseStates Kernel.DescribeProof

instance (body : List Tree) (a pos : SPos) (phase : Nat) : Decidable (AtomicPoints.Open body a pos phase) := by
  unfold AtomicPoints.Open AtomicPoints.Around AtomicPoints.AtomicAt
  infer_instance

instance (s : StrandId) (held : List ObjId) : (r : Root) → Decidable (StrandLocal.Readable id s held r)
  | .binding a _ => inferInstanceAs (Decidable (a.1 = s))
  | .constant _ => inferInstanceAs (Decidable True)
  | .state o => inferInstanceAs (Decidable (o ∈ held))
  | .frozen _ => inferInstanceAs (Decidable False)
  | .word _ => inferInstanceAs (Decidable False)

/-- The case's atomic statements: main's and the started context's. -/
def statements : List (String × SPos × String) := [("main", [1, 0, 2], "value"), ("wait_until_set", [0], "value")]

/-- Each point of the code whose state has the root of an atomic statement's
object, and whether the statement is open there. -/
def rootPoints (c : SrcCode σ1) : List (SPt × Bool) :=
  statements.flatMap fun (fn, a, x) =>
    match firstCaseSource.fn? fn with
    | none => []
    | some f => c.table.filterMap fun (q, _) => do
        guard (q.fn == fn)
        let st ← stateAt c firstCaseDerives q
        let _ ← st.rootVer (referentName (binderName x (a ++ [0])))
        return (q, decide (AtomicPoints.Open f.body a q.pos q.phase))

#guard (rootPoints firstCaseSym).all (·.2) && statements.all fun s => (rootPoints firstCaseSym).any (·.1.fn == s.1)
-- Without the scope ends the root is in the state at the statement's exit.
#guard (rootPoints noLeave).any fun x => x.1 == SPt.of (sp "main" [1, 0, 2] 8) && !x.2

/-- Each root of a ready strand's state that is placed at an object's state, by
the strand's point, and whether the strand can read it there. -/
def objectsRead (c : SrcCode σ1) (ms : List (Machine SourcePt)) : List (SourcePt × Bool) :=
  (ms.zip (arrivalRecords c.joinOf c.preds c.opens ms)).flatMap fun (m, w) =>
    (readyOf m).flatMap fun (s, f) =>
      let r := w.get (recordKey s f)
      let place := placesAt ((r.map (·.entry)).getD m.store) ((r.map (·.opened)).getD []) f.readAct referentBinding
      let held := ((m.strand? s).map (·.holding)).getD []
      let roots := ((stateIn c f.point).map fun (st : State σ1) => st.roots.map (·.1)).getD []
      roots.filterMap fun x => do
        let p ← place x
        let .state _ := p.root | none
        return (f.point, decide (StrandLocal.Readable id s held p.root))

#guard (objectsRead firstCaseSym firstMachines).all (·.2) &&
  statements.all fun s => (objectsRead firstCaseSym firstMachines).any (·.1.fn == s.1)
-- Without the scope ends main still has the root once it has left the object.
#guard (objectsRead noLeave firstMachines).any fun x => x.1 == sp "main" [1, 0, 2] 8 && !x.2

end OpenObjectsProbe
