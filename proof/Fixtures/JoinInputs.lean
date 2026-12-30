import Fixtures.SelectedReferences

/-!
# The inputs a run took, where it has gone on since

`SelectedTargetsKept` (`Whitefoot/DescribeStatements/References.lean`) says that a state's joins
record each input that a reference's selected target names, wherever the run went
after the join. The runs of `SelectedReferences.lean` have a returning arm and nested
joins. Here a run goes on past a loop's header, by a call whose body runs, by an
atomic statement and by the wait for another strand, a callee has a join of its
caller's join's name, and a loop is left by two ways after one join, so that the state
has two records of it.

At each point looked at, a reference variable has its target by an input of a join, so
the check is not empty, and it fails where that input is taken out of the records.
-/

namespace JoinInputs

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences

private def fourDecl : String := "fn four() -> made: u64 pure {\n  return 4_u64;\n}\n\n"

/-- What `enteredAt` gives each time the run is at a point. -/
private def at_ (fn : String) (pos : SPos) (found : List (SourcePt × List Entered)) : List Entered :=
  (found.filter fun x => x.1.fn == fn && x.1.pos == pos).flatMap (·.2)

private def inputs (es : List Entered) : List Nat := (es.map (·.took.input)).eraseDups

private def everywhere (found : List (SourcePt × List Entered)) : Bool := keptWhereRecorded (found.flatMap (·.2))

/-! ## After a loop's header -/

/-- A join before a loop that does not bind the reference again. The header is passed
as the loop is entered, gone round and left. -/
def beforeLoop : String := program (pairDecl ++ fourDecl)
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let z = four();", "  let p = &s.left;", "  if z == 4_u64 {",
   "    set p = &s.right;", "  } else {", "    set p = &s.left;", "  }", "  for (i in 0_u64..2_u64) {", "    let b = p^;",
   "  }", "  let e = p^;"]

#eval expect "beforeLoop" (·.isEmpty) (failures DeclaredPlaces.params beforeLoop)
#eval expectRun "entered beforeLoop"
  (fun found => everywhere found && (at_ "main" [4, 0, 0] found).length == 2 && !(at_ "main" [5] found).isEmpty)
  (enteredAt DeclaredPlaces.params beforeLoop)

/-! ## After a call -/

/-- A join each passage of a loop takes by another input, before a call. -/
def beforeCall : String := program (pairDecl ++ fourDecl)
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let q = &s.left;", "  for (i in 0_u64..2_u64) {",
   "    if i == 0_u64 {", "      set q = &s.right;", "    } else {", "      set q = &s.left;", "    }",
   "    let c = four();", "    let b = q^;", "  }", "  let e = q^;"]

#eval expect "beforeCall" (·.isEmpty) (failures DeclaredPlaces.params beforeCall)
#eval expectRun "entered beforeCall"
  (fun found => everywhere found && (inputs (at_ "main" [2, 0, 2] found)).length == 2)
  (enteredAt DeclaredPlaces.params beforeCall)

/-- `main` and `pick` each have a join after their fourth statement. `main` takes it
from the first arm and `pick`, which it calls there, from the second. -/
def oneName : String := program (pairDecl ++ fourDecl ++
  "fn pick(k: u64) -> made: u64 pure {\n  let a = 1_u64;\n  let b = 2_u64;\n  let r = &a;\n  if k == 5_u64 {\n" ++
  "    set r = &a;\n  } else {\n    set r = &b;\n  }\n  let c = r^;\n  return c;\n}\n\n")
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let z = four();", "  let p = &s.left;", "  if z == 4_u64 {",
   "    set p = &s.right;", "  } else {", "    set p = &s.left;", "  }", "  let c = pick(k: z);", "  let d = p^;",
   "  let e = d;"]

#eval expect "oneName" (·.isEmpty) (failures DeclaredPlaces.params oneName)
#eval expectRun "entered oneName"
  (fun found =>
    let caller := at_ "main" [5] found
    let callee := at_ "pick" [4] found
    everywhere found && inputs caller == [0] && inputs callee == [1] &&
      (caller ++ callee).all fun e => (caller ++ callee).all fun e' => e.took.join == e'.took.join)
  (enteredAt DeclaredPlaces.params oneName)

/-! ## After a wait -/

/-- An atomic statement after a join, whose guard the strand waits at. -/
def beforeAtomic : String := waiting fourDecl ["  let k = 1_u64;", "  let j = 2_u64;", "  let p = &k;", "  let z = four();",
  "  if z == 4_u64 {", "    set p = &j;", "  } else {", "    set p = &k;", "  }",
  "  let cell = shared_new::<u64>(value: 3_u64);", "  atomic value = &cell {", "    set value^ = 5_u64;", "  }",
  "  let a = p^;", "  let e = a;"]

#eval expectRun "entered beforeAtomic" (fun found => everywhere found && !(at_ "main" [7] found).isEmpty)
  (enteredAt (LeavingAtomic.withVariants [("main", binderName "cell" [5])]) beforeAtomic)

/-- A started call after a join, whose result the strand waits for. -/
def beforeWait : String := waiting fourDecl ["  let k = 1_u64;", "  let j = 2_u64;", "  let p = &k;", "  let z = four();",
  "  if z == 4_u64 {", "    set p = &j;", "  } else {", "    set p = &k;", "  }", "  let n = spawn four();",
  "  let m = n;", "  let a = p^;", "  let e = a;"]

#eval expectRun "entered beforeWait" (fun found => everywhere found && !(at_ "main" [7] found).isEmpty)
  (enteredAt (LeavingAtomic.withVariants []) beforeWait)

/-! ## Two records of one join -/

/-- A loop left by two `break`s after one join, or at its header, where no state has
the join's record. The state after the loop has the record once for each `break`,
under that way out. -/
def twoBreaks : String := program (pairDecl ++ fourDecl)
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let q = &s.left;", "  let z = four();", "  let y = four();",
   "  for (i in 0_u64..2_u64) {", "    if z == 4_u64 {", "      set q = &s.right;", "    } else {",
   "      set q = &s.left;", "    }", "    if i == 1_u64 {", "      break;", "    }", "    if y == 5_u64 {",
   "      break;", "    }", "  }", "  let a = q^;", "  let e = a;"]

#eval expect "twoBreaks" (·.isEmpty) (failures DeclaredPlaces.params twoBreaks)
#eval expectRun "entered twoBreaks" (fun found => everywhere found && (at_ "main" [5] found).any (·.varied))
  (enteredAt DeclaredPlaces.params twoBreaks)
#eval expectRun "the code of these programs" (·.isEmpty)
  (.ok (unfinished "beforeLoop" beforeLoop ++ unfinished "beforeCall" beforeCall ++ unfinished "oneName" oneName ++
    unfinished "twoBreaks" twoBreaks))

/-! ## One join under different conditions -/

/-- A loop left by two `break`s after one join: the first stands in an arm with it, and
the second after the conditional of that arm. The ways out have the join's record under
different conditions. Each record applies only on the way that took it [STATE-4]. -/
def nestedBreaks : String := program (pairDecl ++ fourDecl)
  ["  let s = Pair(left: 1_u64, right: 2_u64);", "  let q = &s.left;", "  let z = four();", "  let y = four();",
   "  for (i in 0_u64..2_u64) {", "    if z == 4_u64 {", "      if y == 4_u64 {", "        set q = &s.right;",
   "      } else {", "        set q = &s.left;", "      }", "      if i == 1_u64 {", "        break;", "      }",
   "    } else {", "      set q = &s.left;", "    }", "    if y == 5_u64 {", "      break;", "    }", "  }",
   "  let a = q^;", "  let e = a;"]

#eval expectRun "the code of nestedBreaks" (·.isEmpty) (.ok (unfinished "nestedBreaks" nestedBreaks))

/-- At the read after the loop, compare the selected field with the value
the machine reads. Removing the inner choice from the opposite target
must admit that target at this very arrival. -/
private def fieldRead (text field other : String) (expected : Int) : Except String Bool := do
  let run ← followRun DeclaredPlaces.params text
  let some k := run.carries.find? (fun k => (atPoint k.prev).any fun f =>
    f.point.fn == "main" && f.point.pos == [5] && f.point.phase == 0) | .error "no loop exit"
  let some f := atPoint k.prev | .error "no frame"
  let st ← run.stateOf f
  let some ver := st.rootVer (binderName "q" [1]) | .error "no q"
  let v := run.value k f
  let memo := evalAll (tracedOf run.d) v st
  let targets := st.targetsOf st.nodes.length ver
  let selected := st.selectedReadTargets ver v memo
  let right := fun (t : RefTarget) => t.root == binderName "s" [0] && t.path == [.field field]
  -- Isolate target guards from the independent origin test. Store both
  -- targets under one origin and erase just one literal on the wrong one.
  let some ty := st.tyOf ver | .error "missing reference type"
  let [actual] := selected | .error "expected one selected field"
  let pick := fun (t : RefTarget) =>
    let copy := st.addNode "field control" (.val (.ref [actual, t])) ty
    copy.selectedReadTargets "field control" v memo
  let wrong := targets.any fun t =>
    t.root == binderName "s" [0] && t.path == [.field other] && !t.selected v memo &&
      (pick t).length == 1 && (pick t).all right && t.cond.any fun w =>
        let loose := { t with cond := t.cond.erase w }
        loose.selected v memo && (pick loose).any (fun u => u.root == t.root && u.path == t.path)
  return selected.length == 1 && selected.all right && wrong &&
    (versions st (run.read k f) v).contains (binderName "q" [1], ver, true) && endHolds text "e" [6] expected

#eval expectRun "right after both joins" id (fieldRead nestedBreaks "right" "left" 2)
#eval expectRun "left after both joins" id
  (fieldRead (nestedBreaks.replace "if y == 4_u64" "if y == 3_u64") "left" "right" 1)

end JoinInputs
