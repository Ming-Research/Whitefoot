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

/-- The accesses of the row at the loop's entry in the run, by the names of
their bindings. -/
def entered : List (List (Bool × String)) :=
  (treeOf counted).toList.flatMap fun tree =>
    let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
    (DeclaredPlaces.machines code).filterMap fun m => do
      let f ← StatementInstances.atPoint m
      guard (f.point.pos == [1] && f.point.phase == 0)
      let names := [binderName "n" [0], hiddenName "lower" [1], hiddenName "upper" [1], binderName "i" [1, 0]]
      return (accesses (Code.rowAt code f.point f.act) m.store).map fun (write, p) =>
        (write, (names.find? fun x => Place.binding f.act x == p).getD "")

-- The upper endpoint is read first, and then the three bindings are written,
-- the last from the first.
#guard entered == [[(false, binderName "n" [0]), (true, hiddenName "lower" [1]), (true, hiddenName "upper" [1]),
  (false, hiddenName "lower" [1]), (true, binderName "i" [1, 0])]]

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

def matched : String := program folderDecl ["  let o = make_ticket(first: 6_u64);", "  let k = 0_u64;",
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

end CountedEndpoints
