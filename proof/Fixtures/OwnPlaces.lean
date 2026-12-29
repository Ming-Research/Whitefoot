import Fixtures.EdgesTaken
import Fixtures.OverlapStates

/-!
# The roots placed in the bindings of the activation that reads them

`OthersKeep.placed` (`Whitefoot/DescribeStatements.lean`) says that a root of a
state that is placed in a binding of its own activation, or where the store
holds a reference, is that binding. The runs here are those where another
binding might have been read for one:

- a function assigns its reference parameter, and the parameter then refers to
  a binding of the function's own, while the referent's root stays in the state;
- a context is inside an atomic block, whose state is a root;
- a site's members run in order and are read as the activation that reached it.

Each run is asked at every machine for the roots the statement is false of. The
control reads the referent of a parameter in the store the machine has now, and
not in the one at the activation's entry, and the statement is then false.
-/

namespace OwnPlacesProbe

open Kernel Fixture DeclaredPlaces

/-- What one root of a state at an arrival has: whether its place is outside
the bindings of the activation it is read in, whether the store holds a
reference there, and whether the statement holds. -/
structure Placed where
  fn : String
  pos : SPos
  phase : Nat
  root : String
  outside : Bool
  refers : Bool
  holds : Bool
  deriving BEq, Repr

/-- Every placed root at every ready strand of the machines `ms`, from the
start. `entry` gives the store the parameters' referents are read in, from that
at the activation's entry and the one now. -/
def placed {σ : StateSetting} (F : FactsSpec σ) (ms : List (Machine SourcePt))
    (entry : Store → Store → Store := fun first _ => first) : List Placed :=
  (ms.zip (arrivalRecords F.sym.joinOf F.sym.preds F.sym.opens ms)).flatMap fun (m, w) =>
    (readyOf m).flatMap fun (s, f) =>
      let r := w.get (recordKey s f)
      let first := (r.map (·.entry)).getD m.store
      let place := placesAt (entry first m.store) ((r.map (·.opened)).getD []) f.readAct F.referent
      match stateAt F.sym F.derives (SPt.of f.point) with
      | none => [{ fn := f.point.fn, pos := f.point.pos, phase := f.point.phase, root := "no state", outside := false, refers := false, holds := false }]
      | some st => st.roots.filterMap fun (x, _) => (place x).map fun p =>
          let own := match p.root with
            | .binding act _ => act == f.readAct
            | _ => false
          let refers := (m.store.get? p).any fun h => !h.targets.isNone
          { fn := f.point.fn, pos := f.point.pos, phase := f.point.phase, root := x, outside := !own, refers
            holds := !own && !refers || p == Place.binding f.readAct x }

/-- The same of the run of a program's `main`. -/
def placedOf (text : String) (entry : Store → Store → Store := fun first _ => first) : List Placed :=
  (treeOf text).toList.flatMap fun tree =>
    let F : FactsSpec (sourceStateSettingOf (typeDeclsOf tree)) :=
      { src := readSource tree, sym := symOf tree, derives := srcDerives, hist := fun _ => (), referent := referentBinding }
    placed F (DeclaredPlaces.machines { source := readSource tree, params := DeclaredPlaces.params }) entry

/-- Fails with the roots the statement is false of, or where no root `met` asks
for is among those read. -/
def check (what : String) (ps : List Placed) (met : Placed → Bool) : IO Unit := do
  let bad := ps.filter (!·.holds)
  unless bad.isEmpty do throw (IO.userError s!"{what}: {repr bad}")
  unless ps.any met do throw (IO.userError s!"{what}: no such root among {repr (ps.map fun p => (p.pos, p.phase, p.root))}")

/-! ## A reference parameter assigned in the body -/

/-- `rebind` writes through the reference it is given, and then has the
parameter refer to a binding of its own. -/
def rebound : String := program ("fn rebind(slot: &u64) -> made: u64 writes(slot) {\n  let own = 7_u64;\n" ++
    "  set slot^ = 5_u64;\n  set slot = &own;\n  let seen = slot^;\n  return seen;\n}\n\n")
  ["  let a = 1_u64;", "  let b = rebind(slot: &a);", "  let c = b;"]

/-- The referent's root, after the parameter was assigned. -/
def referentAfter (p : Placed) : Bool := p.fn == "rebind" && p.pos == [4] && p.root == referentName "slot" && p.outside

#eval check "a parameter assigned" (placedOf rebound) referentAfter
-- Read where the parameter refers to now, the referent is another binding.
#guard (placedOf rebound (entry := fun _ now => now)).any fun p => p.pos == [4] && p.root == referentName "slot" && !p.holds

/-- The parameter's own binding holds the reference: the statement asks of a
root that holds one that it is that binding, and not that there is none. -/
def parameterItself (p : Placed) : Bool := p.fn == "rebind" && p.pos == [4] && p.root == "slot" && p.refers && !p.outside

#eval check "a parameter that holds a reference" (placedOf rebound) parameterItself

/-! ## Inside an atomic block -/

/-- The state of the shared object is a root outside the activation. -/
def stateRoot (p : Placed) : Bool := p.fn == "main" && p.pos == [1, 0, 2, 0, 0] && p.outside

#eval check "an atomic block" (placed firstCaseFactsSpec (RowActsInstances.Guard.carried.map (·.prev))) stateRoot

/-! ## A site's members in order -/

/-- The facts of the overlap case's program. -/
def overlapFacts : FactsSpec firstCaseStateSetting :=
  { src := overlapCaseSource, sym := OverlapStatesProbe.sym, derives := firstCaseDerives, hist := ValidityDigest.ofTrace
    referent := referentBinding }

/-- Every member's entry and return is read at the bindings of the activation
that reached the site. -/
def ofMember (p : Placed) : Bool := p.pos == [3] && !p.outside

#eval check "members in order" (placed overlapFacts (OverlapStatesProbe.inOrder overlapCaseCode)) ofMember

end OwnPlacesProbe
