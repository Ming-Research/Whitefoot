import Fixtures.Calls
import Fixtures.Lowering
import Fixtures.SelectedReferences
import Fixtures.States
import Whitefoot.FirstCaseBodies
import Whitefoot.FirstCaseState
import Whitefoot.SecondCaseBodies

/-!
# Which writes the views have to list

`WriteActsListed` relates the acts of the symbolic code, read from source text,
to an event of chapter 7's body and a path of chapter 9's. The events and paths
here are written by hand from the source. The premise holds of the two whole
programs, the first of which writes through the binding of an atomic statement and
the second through a reference parameter in `fill`, of a function that writes so and ends a binding of its own as it returns, and of a write through a run
no binding holds. It fails
where the views name another parameter or another field, though the place written
has the same type, and there the function's row does not declare the write
(`attributedWrite`). `CallWritesListed`, which speaks of what a call writes,
holds of a call that passes on a part of what a parameter refers to, and fails
where chapter 9's paths name another parameter, another field or a read.
-/

namespace WriteActs

open Kernel OwnFixture StatementInstances ArrivalMoments SelectedReferences
open DeclaredPlaces (program pairDecl releasing)

/-! ## The two whole programs -/

/-- The nodes with an edge whose acts write through a reference, and those with
an edge that is not listed, of these nodes with the edges that leave the point of
each. -/
def summary {σ : StateSetting} (prog : OwnProgram String) (written : Nat → Nat → List CodePath)
    (edges : List ((Nat × Nat) × Option (State σ) × List (Act σ))) : List (Nat × Nat) × List (Nat × Nat) :=
  let judged := edges.filterMap fun ((fn, j), st, acts) => st.map fun st =>
    ((fn, j), acts.any (fun | .through .. => true | _ => false),
      ((prog[fn]?).bind (·.nodes[j]?)).any fun node => writesListed node.evs (written fn j) st acts)
  (((judged.filter (·.2.1)).map (·.1)).eraseDups, ((judged.filter (!·.2.2)).map (·.1)).eraseDups)

private def firstEdges : List ((Nat × Nat) × Option (State firstCaseStateSetting) × List (Act firstCaseStateSetting)) :=
  let transfers := firstCaseSym.transfers firstCaseDerives
  firstCaseNodes.flatMap fun (pt, node) => (transfers.filter (·.1 == SPt.of pt)).map fun t => (node, t.2)

-- The object's state is no reference parameter's referent, so no path is asked.
#guard summary firstCaseBodies (fun _ _ => []) firstEdges == ([(0, 6), (1, 1)], [])
#guard summary (firstCaseBodies.map fun b => { b with nodes := b.nodes.map fun n => { n with evs := [] } })
  (fun _ _ => []) firstEdges == ([(0, 6), (1, 1)], [(0, 6), (1, 1)])

private def secondEdges :
    List ((Nat × Nat) × Option (State secondCaseStateSetting) × List (Act secondCaseStateSetting)) :=
  let transfers := secondCaseSym.transfers secondCaseDerives
  secondCaseProg.zipIdx.flatMap fun (b, fn) => (List.range b.nodes.length).flatMap fun j =>
    (transfers.filter fun t => some t.1 == secondCasePointOf (fn, j)).map fun t => ((fn, j), t.2)

/-- The path `fill` writes at its statement `set values^[i] = v`. -/
def filled : Nat → Nat → List CodePath
  | 1, 3 => [⟨.refParam "values", [.index "i"]⟩]
  | _, _ => []

#guard summary secondCaseProg filled secondEdges == ([(1, 3)], [])
-- Without the path, and without the event, the write is not listed.
#guard summary secondCaseProg (fun _ _ => []) secondEdges == ([(1, 3)], [(1, 3)])
#guard summary (secondCaseProg.map fun b => { b with nodes := b.nodes.map fun n => { n with evs := [] } }) filled
  secondEdges == ([(1, 3)], [(1, 3)])

/-! ## Small programs -/

/-- The edges of the function `fn` whose acts write through a reference
(`true`) or end a binding's value (`false`), with whether the edge is listed by
the events and paths `at_` gives for its statement. -/
def edgesOf (prm : RowParams) (text fn : String) (at_ : SPos → List (Ev T) × List CodePath) :
    Except String (List (Bool × Bool)) := do
  let r ← followRun prm text
  return ((r.sym.transfers (ObligationProblem.derives (σ := tracedOf r.d))).filterMap fun (p, st, acts) =>
    let writes := acts.any fun | .through .. => true | _ => false
    let ends := acts.any fun | .write _ [] .consumed _ => true | _ => false
    if p.fn == fn && (writes || ends) then
      st.map fun st => (writes, writesListed (at_ p.pos).1 (at_ p.pos).2 st acts)
    else none)

/-- Whether each edge of `fn` with a write through a reference is listed by these
events and paths. -/
def listedIn (text fn : String) (evs : List (Ev T)) (written : List CodePath) : Except String (List Bool) :=
  (edgesOf DeclaredPlaces.params text fn fun _ => (evs, written)).map (·.map (·.2))

/-- Whether the write `place` steps below the referent of the parameter `x` is
under the row of the function `fn` where it is entered. -/
def attributedIn (text fn x : String) (place : Path) : Except String Bool := do
  let r ← followRun DeclaredPlaces.params text
  let some (k, f) := r.carries.findSome? fun (k : FactsCarry) =>
      (StatementInstances.atPoint k.prev).bind fun f => if f.point.fn == fn then some (k, f) else none
    | .error s!"{fn} is not entered"
  let st ← r.stateOf f
  let a := r.read k f
  let some root := (st.roots.map (·.1)).find? fun r => (st.formal? r).any (·.parameter == x)
    | .error s!"no parameter {x}"
  let some (.ref p _) := (st.formal? root).bind a.capture | .error s!"{x} holds no reference"
  return attributedWrite st a root (p.below place) true

private def two := ["  let p = make_pair(first: 1_u64);", "  let q = make_pair(first: 2_u64);",
  "  let a = put(x: &p, y: &q);", "  let b = a;"]

/-- `put` writes `y^.left` under this row. -/
private def put (row : String) : String := program (pairDecl ++
  s!"fn put(x: &Pair, y: &Pair) -> made: u64 {row} " ++
  "{\n  set y^.left = 9_u64;\n  let z = y^.right;\n  return z;\n}\n\n") two

/-- The event of a write of the first field of what a parameter refers to, and
its path. -/
private def writes (x : String) : List (Ev T) := [.assign (via x [.field 0]) (.leaf (lit (u 9)))]
private def path (x field : String) : CodePath := ⟨.refParam x, [.field field]⟩

private def declared := put "reads(y.right), writes(y.left)"
private def undeclared := put "reads(y.right), writes(x.left)"

#eval expectRun "a write the views list" (· == [true]) (listedIn declared "put" (writes "y") [path "y" "left"])
#eval expectRun "a write under the row" (· == true) (attributedIn declared "put" "y" [0])
-- The row names the other parameter, and so does the path chapter 9 reads.
#eval expectRun "a write listed as another parameter's" (· == [false])
  (listedIn undeclared "put" (writes "y") [path "x" "left"])
#eval expectRun "a write under another parameter's row" (· == false) (attributedIn undeclared "put" "y" [0])
#eval expectRun "an event through another parameter" (· == [false])
  (listedIn declared "put" (writes "x") [path "y" "left"])
#eval expectRun "a write listed as another field's" (· == [false])
  (listedIn declared "put" (writes "y") [path "y" "right"])
-- A path that goes on below a loop's descendant is compared up to it.
#eval expectRun "a path below a loop's descendant" (· == [true])
  (listedIn declared "put" (writes "y") [⟨.refParam "y", [.below 0 "r"]⟩])
#eval expectRun "a path below a descendant of another field" (· == [false])
  (listedIn declared "put" (writes "y") [⟨.refParam "y", [.field "right", .below 0 "r"]⟩])

/-! ## A return that ends the function's own binding

The end is an act and no event that writes a place: a premise that asked for one
of every write would fail of this function. -/

#eval expectRun "a write through a parameter, and a binding's end at the return" (· == [(true, true), (false, true)])
  (edgesOf (releasing ["t"])
    (program ("fn keep(slot: &u64) -> made: u64 writes(slot) " ++
        "{\n  let t = 9_u64;\n  set slot^ = t;\n  return 1_u64;\n}\n\n")
      ["  let c = 0_u64;", "  let a = keep(slot: &c);", "  let b = a;"])
    "keep" fun
      | [1] => ([.assign (via "slot") (.leaf (lit (u 9)))], [⟨.refParam "slot", []⟩])
      | _ => ([.scopeExit [["t"]], .ret [.leaf (lit (u 1))] none], []))

/-! ## A run no binding holds -/

private def runs (row : List RStep → List RStep) : Except String (List Bool) :=
  listedIn (program ("fn patch(v: &Array<u64, 4>) -> result: unit writes(v) " ++
      "{\n  set v^[1_u64..3_u64][0_u64] = 9_u64;\n  return unit;\n}\n\n")
      ["  let w = array_filled::<u64, 4>(value: 1_u64);", "  patch(v: &w);", "  let a = w[1_u64];", "  let b = a;"])
    "patch" [.assign (via "v" [.range "Array<u64>" 0 1, .index "u64" 2]) (.leaf (lit (u 9)))]
    [⟨.refParam "v", row [.range "lo" "hi", .index "i"]⟩]

#eval expectRun "a write through a run no binding holds" (· == [true]) (runs id)
-- The element is one of the run's, not of the array's.
#eval expectRun "a write listed without the run" (· == [false]) (runs (·.drop 1))

/-! ## What a call writes

`pass` calls `mark`, which writes what it is passed, with the first field of
`p^`. Chapter 9's paths are those it substitutes for the call (`callAccesses`),
from a callee's row and a caller's argument written here. -/

private def passing := program (pairDecl ++
  "fn mark(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 1_u64;\n}\n\n" ++
  "fn pass(p: &Pair, q: &Pair) -> made: u64 writes(p.left) {\n  let a = mark(slot: &p^.left);\n  return a;\n}\n\n")
  ["  let c = make_pair(first: 1_u64);", "  let d = make_pair(first: 2_u64);",
   "  let e = pass(p: &c, q: &d);", "  let g = e;"]

/-- Whether each call of `fn` is listed by the paths chapter 9 has for a call of
a function of one reference with this row, passed a reference to `arg`. -/
private def callsListed (text fn : String) (row : List Kernel.Entry) (arg : CodePath) :
    Except String (List Bool) := do
  let r ← followRun DeclaredPlaces.params text
  let contributed := ((callAccesses (Probe.Calls.bnd [Probe.Calls.refP "slot"] row) [.ref [arg]]).filter
    (·.access.write)).map (·.access.path)
  return (r.sym.calls (ObligationProblem.derives (σ := tracedOf r.d))).filterMap fun (p, st, info) =>
    if p.fn == fn then st.map fun st => info.writesListed st contributed else none

private def listed (calls : List Bool) : Bool := !calls.isEmpty && calls.all id
private def unlisted (calls : List Bool) : Bool := !calls.isEmpty && calls.all (!·)

private def marks : List Kernel.Entry := [Probe.Calls.ent .writes "slot" []]

#eval expectRun "a call's write chapter 9 lists" listed (callsListed passing "pass" marks (path "p" "left"))
#eval expectRun "a call's write listed as another parameter's" unlisted
  (callsListed passing "pass" marks (path "q" "left"))
#eval expectRun "a call's write listed as another field's" unlisted
  (callsListed passing "pass" marks (path "p" "right"))
-- The callee's row in chapter 9 reads what the state counts as written.
#eval expectRun "a call's write listed as a read" unlisted
  (callsListed passing "pass" [Probe.Calls.ent .reads "slot" []] (path "p" "left"))
-- `main` passes bindings of its own, for which no path of a parameter is asked.
#eval expectRun "a call that writes the caller's own binding" listed
  (callsListed passing "main" [] (path "p" "left"))

/-! A contribution at another node does not list the call's write. -/

namespace AtNode

abbrev setting : StateSetting :=
  { StateProbe.stSetting with rowWrites := fun _ => [("slot", { path := [.field "left"] })] }

def point : SourcePt := { fn := "pass", pos := [] }

def caller : State setting :=
  entryRoots setting
    { fn := "pass", params := [("p", RelProbe.T.ref .pair, true)],
      ctx := { params := [("p", RelProbe.T.ref .pair)] },
      contract := { params := ["p"], result := "r", requires := [], ensures := [] } }

def info : CallInfo setting :=
  { callee := "mark", refs := [("slot", "&p")], values := [], result := "r", resultTy := RelProbe.u64,
    site := "call", contract := { params := ["slot"], result := "r", requires := [], ensures := [] } }

/-- A body of two nodes, the second of which the call stands at. -/
def bodies : OwnProgram Nat := [{ nodes := [{}, {}] }]

def ListedAt (where_ : Nat) : Prop :=
  CallWritesListed [(SPt.of point, some caller, info)] (fun _ => false) (fun _ => some (0, 1)) bodies
    (fun _ j => if j == where_ then [path "p" "left"] else [])

theorem here : ListedAt 1 := by
  intro p st call mem pt at_ fn j node
  cases List.mem_singleton.mp mem
  cases node
  exact ⟨1, fun _ => rfl, ⟨pt, at_, rfl⟩, ⟨_, _, rfl, rfl⟩, rfl⟩

theorem elsewhere : ¬ ListedAt 2 := by
  intro listed
  obtain ⟨k, same, _, _, ok⟩ := listed _ _ _ (List.mem_singleton_self _) point rfl 0 1 rfl
  obtain rfl : k = 1 := same rfl
  change false = true at ok
  cases ok

end AtNode

/-- The steps of an entry that ends in this selection. -/
private def code (selection : SRowSelection) : List RStep :=
  ((RowRegion.code { path := [.field "left"], selection }).getD []).map RStep.duringCall

private def names (steps : List RStep) (selection : SRowSelection) : Bool :=
  CodePath.isAt ⟨.refParam "v", steps.map RStep.duringCall⟩ (code selection) true

-- A body's row that names the last element has every filled slot written.
#guard names [.field "left", .part .last] (.window (reachedPart "last"))
#guard names [.field "left", .part .next] (.window (reachedPart "next"))
#guard !names [.field "left", .part .next] (.window (reachedPart "last"))
#guard names [.field "left", .measure "len"] (.measure "len")
#guard !names [.field "left", .part .next] (.measure "len")
#guard names [.field "left", .index "i"] (.segment "j")
#guard !names [.field "left"] (.window "free")

end WriteActs
