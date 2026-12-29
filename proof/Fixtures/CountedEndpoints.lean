import Fixtures.EdgesTaken

/-!
# The order of evaluation in a row and in its edge

A counted loop evaluates both endpoints and then copies their values
[GRAM-13]. A destructuring and a `match` that move their operand read it whole,
consume it, and then make the bindings of its parts [OWN-13, WIN-3]. The row
and the edge of each do so in this order: the condition
`ExpressionsTake.values` puts on a walk (`KeepsComplete`) asks that the
arrival's store has the complete values the row can read, so an earlier write
of the row that the edge makes later would keep the walk from being used.

Each guard has a control in which the order is another.
-/

namespace CountedEndpoints

open Kernel Fixture DeclaredPlaces

/-! ## A counted loop -/

/-- What a row that only reads and writes does, in order: whether it writes,
and where. -/
def accesses {P : Type} : Row P → Store → List (Bool × Place)
  | .read p k, s =>
    match s.get? p with
    | some h => (false, p) :: accesses (k h) s
    | none => []
  | .write p v next, s =>
    match s.put p (some v) with
    | some t => (true, p) :: accesses next t
    | none => []
  | _, _ => []

/-- A loop whose upper endpoint reads a binding. -/
def counted : String := program "" ["  let n = 2_u64;", "  for (i in 0_u64..n) {", "    let t = i;", "  }"]

def currentEntry (code : SourceCode) (f : Frame SourcePt) : Row SourcePt :=
  Code.rowAt code f.point f.act

/-- The former entry row specialized to `0_u64..n`. Writing the lower
capture before reading `n` leaves both captures correct in this program. -/
def oldEntry (_ : SourceCode) (f : Frame SourcePt) : Row SourcePt :=
  let lower := Place.binding f.act (hiddenName "lower" [1])
  let upper := Place.binding f.act (hiddenName "upper" [1])
  let binder := Place.binding f.act (binderName "i" [1, 0])
  .write lower (.owned (.int 64 false 0)) (.read (Place.binding f.act (binderName "n" [0])) fun u =>
    match u with
    | .owned (.int 64 false _) =>
      .write upper u (.read lower fun b => .write binder b (.finish (.goto { f.point with phase := 2 })))
    | _ => .outside "a counted loop endpoint that is no u64")

/-- The accesses of the row at the loop's entry in the run, by the names of
their bindings. -/
def enteredAt (text : String) (pos : SPos) (inputs : List String)
    (entry : SourceCode → Frame SourcePt → Row SourcePt) : List (List (Bool × String)) :=
  (treeOf text).toList.flatMap fun tree =>
    let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
    (DeclaredPlaces.machines code).filterMap fun m => do
      let f ← StatementInstances.atPoint m
      guard (f.point.pos == pos && f.point.phase == 0)
      let names := inputs ++ [hiddenName "lower" pos, hiddenName "upper" pos, binderName "i" (pos ++ [0])]
      return (accesses (entry code f) m.store).map fun (write, p) =>
        (write, (names.find? fun x => Place.binding f.act x == p).getD "")

def entered := enteredAt counted [1] [binderName "n" [0]]

-- The upper endpoint is read first, and then the three bindings are written,
-- the last from the first.
def expected : List (List (Bool × String)) :=
  [[(false, binderName "n" [0]), (true, hiddenName "lower" [1]), (true, hiddenName "upper" [1]),
    (false, hiddenName "lower" [1]), (true, binderName "i" [1, 0])]]

#guard entered currentEntry == expected
#guard entered oldEntry != expected
#guard entered oldEntry == [[(true, hiddenName "lower" [1]), (false, binderName "n" [0]),
  (true, hiddenName "upper" [1]), (false, hiddenName "lower" [1]), (true, binderName "i" [1, 0])]]

/-- Whether that row leaves 0 in the lower capture and `upper` in the upper
one. -/
def captured (entry : SourceCode → Frame SourcePt → Row SourcePt) (upper : Int) : List Bool :=
  (treeOf counted).toList.flatMap fun tree =>
    let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
    (DeclaredPlaces.machines code).filterMap fun m => do
      let f ← StatementInstances.atPoint m
      guard (f.point.pos == [1] && f.point.phase == 0)
      let strand ← m.strand? []
      let .ok store _ _ := execRow strand.reach (entry code f) m.store [] | none
      return [("lower", 0), ("upper", upper)].all fun (x, n) =>
        sameHeld (store.get? (Place.binding f.act (hiddenName x [1]))) (some (.owned (.int 64 false n)))

-- The upper capture has the value `n` had.
#guard captured currentEntry 2 == [true]
#guard captured currentEntry 0 == [false]
#guard captured oldEntry 2 == [true]

-- Even an empty interval reads both endpoints once, lower first [GRAM-13].
-- Distinct bindings expose a reversed read and a premature capture.
def descending : String := program "" ["  let lo = 3_u64;", "  let hi = 1_u64;", "  for (i in lo..hi) {", "  }"]

#guard enteredAt descending [2] [binderName "lo" [0], binderName "hi" [1]] currentEntry ==
  [[(false, binderName "lo" [0]), (false, binderName "hi" [1]),
    (true, hiddenName "lower" [2]), (true, hiddenName "upper" [2]),
    (false, hiddenName "lower" [2]), (true, binderName "i" [2, 0])]]

/-! ## An operand that is moved and taken apart -/

section Order

variable {σ : StateSetting}

/-- Whether an act consumes a place. -/
def consumes : Act σ → Bool
  | .write _ _ .consumed _ => true
  | _ => false

/-- Whether an act declares a binding of the program. -/
def binds : Act σ → Bool
  | .declare x .. => !x.startsWith "%"
  | _ => false

/-- Whether an act reads a part of a value. -/
def readsPart : Act σ → Bool
  | .read _ _ path => !path.isEmpty
  | _ => false

/-- The acts read parts, then consume once, then declare the parts' bindings. -/
def inOrder (acts : List (Act σ)) : Bool :=
  let before := acts.takeWhile fun a => !consumes a
  let after := (acts.dropWhile fun a => !consumes a).drop 1
  (acts.filter consumes).length == 1 && before.any readsPart && !before.any binds && after.any binds &&
    !after.any readsPart

/-- The acts with the consumption after all others. -/
def consumedLast (acts : List (Act σ)) : List (Act σ) :=
  acts.filter (fun a => !consumes a) ++ acts.filter consumes

end Order

/-- For each edge of a statement of `main` that declares a binding, whether
its acts, as `change` gives them, are in order. -/
def ordered (text : String) (pos : SPos) (change : ∀ {σ : StateSetting}, List (Act σ) → List (Act σ) := id) :
    List Bool :=
  (treeOf text).toList.flatMap fun tree =>
    let src := readSource tree
    ((src.fn? "main").toList.flatMap fun fn =>
      symEdgesOf DeclaredPlaces.params (declaredParams tree none) src fn { fn := "main", pos, phase := 0 }).filterMap
        fun e => if e.acts.any binds then some (inOrder (change e.acts)) else none

def destructured : String := program purseDecl ["  let s = make_purse(first: 6_u64);",
  "  let Purse(count: c, token: t) = move s;", "  let x = c;"]

def matched : String := program
  ("nocopy enum Ticket {\n  Blank();\n  Issued(serial: u64, seat: u64);\n}\n\n" ++
    "fn make_ticket(first: u64) -> made: Ticket pure {\n  return Ticket::Issued(serial: first, seat: 7_u64);\n}\n\n")
  ["  let o = make_ticket(first: 6_u64);", "  let k = 0_u64;",
  "  match move o {", "    Blank() => {", "      set k = 1_u64;", "    }", "    Issued(serial: n, seat: w) => {",
  "      set k = w;", "      set k = n;", "    }", "  }", "  let e = k;"]

#guard ordered destructured [1] == [true]
#guard ordered matched [2] == [true]
-- The order in which the bindings are made before the operand is consumed.
#guard ordered destructured [1] (change := consumedLast) == [false]
#guard ordered matched [2] (change := consumedLast) == [false]

/-! ## A destructuring that binds nothing

`let Pair(..) = v[i];` evaluates `v[i]` [OWN-13], so its index is judged
[OP-4]. The state decides an index by the act that reads below it, and with no
field bound only the read of the whole place does. -/

/-- Whether an act reads below a subscript. -/
def readsElement {σ : StateSetting} : Act σ → Bool
  | .read _ _ (.index _ :: _) => true
  | _ => false

/-- For each edge of a statement of `main`, whether `keep` leaves an act that
reads below a subscript. -/
def elementsRead (text : String) (pos : SPos) (keep : ∀ {σ : StateSetting}, Act σ → Bool := fun _ => true) : List Bool :=
  (treeOf text).toList.flatMap fun tree =>
    let src := readSource tree
    ((src.fn? "main").toList.flatMap fun fn =>
      symEdgesOf DeclaredPlaces.params (declaredParams tree none) src fn { fn := "main", pos, phase := 0 }).map
        fun e => (e.acts.filter keep).any readsElement

def unbound (fields : String) : String := program pairDecl ["  let p = make_pair(first: 1_u64);",
  "  let v = array_filled::<Pair, 2>(value: p);", "  let i = 1_u64;", s!"  let Pair({fields}) = v[i];", "  let x = i;"]

/-- Whether an act is not the read of a whole element. -/
def ofPart {σ : StateSetting} : Act σ → Bool
  | .read _ _ [.index _] => false
  | _ => true

#guard elementsRead (unbound "..") [3] == [true]
#guard elementsRead (unbound "left: a, ..") [3] == [true]
-- Without the read of the whole place only a bound field has such an act.
#guard elementsRead (unbound "..") [3] (keep := ofPart) == [false]
#guard elementsRead (unbound "left: a, ..") [3] (keep := ofPart) == [true]

-- The arm with no binders still consumes the same owner exactly once
-- [OWN-13]. The order checks above select only edges with binders.
def armMoves : List (Nat × List String) :=
  (treeOf matched).toList.flatMap fun tree =>
    let src := readSource tree
    (src.fn? "main").toList.flatMap fun fn =>
      (symEdgesOf DeclaredPlaces.params (declaredParams tree none) src fn { fn := "main", pos := [2], phase := 0 }).map
        fun e => (e.k, e.acts.filterMap fun
          | .write root [] .consumed _ => some root
          | _ => none)

#guard armMoves == [(0, [binderName "o" [0]]), (1, [binderName "o" [0]])]

end CountedEndpoints

namespace PlaceEdgeCheck
open Kernel Fixture DeclaredPlaces

def text (fields : String) : String := program pairDecl [
  "  let a = make_pair(first: 1_u64);",
  "  let v = array_filled::<Pair, 2>(value: a);",
  "  let i = 1_u64;",
  "  let p = &v[0_u64..1_u64];",
  "  if i == 1_u64 {", "    set p = &v[1_u64..2_u64];", "  }",
  s!"  let Pair({fields}) = p^[i];", "  let x = i;"]

def readBack (fields : String) : Option (List Bool) := do
  let tree ← treeOf (text fields)
  let src := readSource tree
  let f ← src.fn? "main"
  let pt : SourcePt := { fn := "main", pos := [5] }
  let s ← stmtAt f.body pt.pos
  guard ((formOf s.stmt).any (·.2 == "destructure"))
  let [e] := symEdgesOf DeclaredPlaces.params (declaredParams tree none) src f pt | none
  let .read r _ [] :: .read i _ [] :: rest := e.acts | none
  return rest.filterMap fun
    | .readThrough _ x (.index j :: tail) => if x == r && i == j then some tail.isEmpty else none
    | _ => none

#guard readBack ".." == some [true]
#guard readBack "left: a1, .." == some [true, false]

theorem known_on_read {σ : StateSetting} {st : State σ} {n ref i : String}
    (ok : (Act.readThrough n ref [.index i] : Act σ).formedIn st = true) :
    st.placesKnown ref = true := by
  simp only [Act.formedIn, Bool.and_eq_true] at ok
  exact ok.2

end PlaceEdgeCheck

namespace ProjectedReads
open Kernel Fixture DeclaredPlaces

-- [MSR-1, OWN-13] Both matches copy the same integer. The second
-- measurement must follow the rebound reference through the field on both edges.
private def nested := program "struct Batch {\n  cells: Array<u64, 3>;\n}\n\n" [
  "  let v = array_filled::<u64, 3>(value: 7_u64);",
  "  let b = Batch(cells: v);", "  let r = &b;",
  "  let x = match b.cells.len {", "    3_u64 => {", "      give 1_u64;", "    }",
  "    else => {", "      give 2_u64;", "    }", "  }",
  "  let other = Batch(cells: v);", "  set r = &other;",
  "  let y = match r^.cells.len {", "    3_u64 => {", "      give x;", "    }",
  "    else => {", "      give 2_u64;", "    }", "  }", "  let z = y;"]

private def routes (pos : SPos) : List (List Bool) :=
  (treeOf nested).toList.flatMap fun tree =>
    let src := readSource tree
    (src.fn? "main").toList.flatMap fun f =>
      (symEdgesOf DeclaredPlaces.params (declaredParams tree none) src f { fn := "main", pos }).map fun e =>
        e.acts.filterMap fun
          | .measureAt _ _ [.field "cells"] "len" => some false
          | .measureThrough _ _ [.field "cells"] "len" => some true
          | _ => none

#guard routes [3] == [[false], [false]]
#guard routes [6] == [[true], [true]]
#guard endHolds nested "x" [3] 1
#guard endHolds nested "z" [7] 1

-- [GRAM-8, OWN-13] Copy both fields in declaration order. Distinct values
-- and reversed alphabetical binder order make transposition observable.
private def copied := program pairDecl [
  "  let p = Pair(left: 4_u64, right: 9_u64);",
  "  let Pair(left: z, right: a) = p;", "  let k = p.right;"]

private def orderedCopy : Bool := (treeOf copied).any fun tree =>
  let src := readSource tree
  (src.fn? "main").any fun f =>
    match symEdgesOf DeclaredPlaces.params (declaredParams tree none) src f { fn := "main", pos := [1] } with
    | [e] =>
      match e.acts with
      | [.read _ p [], .read l q [.field "left"], .read r t [.field "right"],
         .declare "z" _ u _, .declare "a" _ v _] => p == q && p == t && l == u && r == v && l != r
      | _ => false
    | _ => false

#guard endHolds copied "z" [1] 4 && endHolds copied "a" [1] 9 && endHolds copied "k" [2] 9
#guard orderedCopy

end ProjectedReads
