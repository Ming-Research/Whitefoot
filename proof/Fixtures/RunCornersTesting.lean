import Fixtures.TakenTags

/-!
# Corners of runs along executed programs [REF-4, REF-1, OP-12, OWN-17]

- The absolute start of each run, worked out by hand from the source: the start of what it is
  taken of plus its lower endpoint, also with no element and at the end of the storage.
- `DividedRootsHeld` and `ReferencesLive.runs` (`RunStands`), premises of the step for places
  that no proof supplies yet, decided at each act of these programs that divides a root, divides
  a run or reads its length: a root with a part replaced and one built again, a payload, an
  empty run at the end and a part of it, one bound again in a loop.
- `PartsTagged` where something else than the function's own assignment gave the enum its
  variant: a callee, an earlier round of a loop, and for an enum inside an array.
-/

namespace RunCornersTesting

open Kernel Fixture DeclaredPlaces StatementInstances ArrivalMoments SelectedReferences DescribeProof PlacePremises
open TakenTags (takenIn)

variable {d : TypeDecls}

/-! ## The programs -/

def four : String := "  let v = array_filled::<u64, 4>(value: 1_u64);"

/-- The last place a run of four elements can start at. -/
def atEnd : String := program "" [four, "  let a = &v[4_u64..4_u64];", "  let b = &a^[0_u64..0_u64];", "  let n = b^.len;"]

/-- An empty part at the end of a run that does not start the array. -/
def inner : String := program "" [four, "  let a = &v[1_u64..3_u64];", "  let b = &a^[2_u64..2_u64];",
  "  let n = b^[0_u64..0_u64].len;"]

/-- Another empty run at each round, each divided again. -/
def moving : String := program "" [four, "  let r = &v[4_u64..4_u64];", "  for (i in 0_u64..2_u64) {",
  "    let m = r^[0_u64..0_u64].len;", "    set r = &v[1_u64..1_u64];", "  }"]

/-- The part beside the array is moved out twice. The first time the statement puts a new one in
its place, so `s` stays live [OP-12]. The second time `s` is dead until it is built again
[OWN-17], and only then divided. -/
def rebuilt : String := program ("nocopy struct Token {\n  number: u64;\n}\n\n" ++
  "nocopy struct Slip {\n  cells: Array<u64, 4>;\n  part: Token;\n}\n\n" ++
  "fn renew(old: Token) -> made: Token pure {\n  let next = Token(number: 5_u64);\n  return move next;\n}\n\n")
  [four, "  let t = Token(number: 1_u64);", "  let s = Slip(cells: v, part: move t);",
   "  set s.part = renew(old: move s.part);", "  let n = s.cells[0_u64..2_u64].len;",
   "  let q = &s.cells;", "  let e = q^[2_u64..2_u64].len;", "  let u = move s.part;",
   "  set s = Slip(cells: v, part: move u);", "  let m = s.cells[1_u64..4_u64].len;"]

def crate : String := "enum Crate {\n  Bare();\n  Full(cells: Array<u64, 3>, rank: u64);\n}\n\n"

/-- An empty run of the payload of a local enum. -/
def payload : String := program crate ["  let v = array_filled::<u64, 3>(value: 1_u64);",
  "  let m = Full(cells: v, rank: 1_u64);", "  let r = &m;", "  match r^ {", "    Bare() => {", "    }",
  "    Full(cells: c, rank: k) => {", "      let n = c^[3_u64..3_u64].len;", "    }", "  }"]

/-! ## What is found -/

/-- The start and the number of elements of each run the acts form, as the state has it. -/
def starts (text : String) : Except String (List (Option Nat × Nat)) := do
  let ⟨d, cuts, stops⟩ ← cutsAlong text
  unless stops.isEmpty do throw s!"not taken: {stops}"
  let found ← (cuts.filter fun c => formsRun c.act).mapM fun c => show Except String (Option Nat × Nat) from do
    let some name := mainName c.act | throw "no name"
    let after := c.st.perform c.act
    let some (.range b es _) := contentIn (evalAll (tracedOf d) c.next after) (after.canon name) | throw s!"no run {name}"
    unless c.namesRun do throw s!"{name} is another run than the row's"
    return (b.start, es.length)
  return found

/-- `DividedRootsHeld`, at an act that divides a root which is no parameter's referent. -/
def divided (c : Cut d) : Option Bool :=
  match c.act with
  | .formRange _ _ root _ _ (.interval _ _ _ none) _ =>
    if (c.st.formal? root).isSome then none else
      some ((c.v.place root).any fun p => (ownedAt c.a.store p).isSome)
  | _ => none

/-- `RunStands`, at an act that divides a run or reads its length, with the run's size.
A run whose place the source fixes is divided by a `formRange` that names it as the parent,
any other by a `slice`. -/
def stands (c : Cut d) : Option (Nat × Bool) := do
  let ref ← match c.act with
    | .slice _ _ ref .. | .lengthOf _ ref | .formRange _ _ _ _ _ (.interval _ _ _ (some ref)) _ => some ref
    | _ => none
  let .range b es ks ← contentIn c.memo (c.st.canon ref) | none
  let named := !(c.st.holdersOf ref).isEmpty || c.st.temporaryReference (c.st.canon ref)
  let refers := (c.st.tyOf (c.st.canon ref)).bind (tracedOf d).referent
  let captured := refers.any fun ty => [RangeKind.contiguous, .run].any fun mode =>
    captureTyped (tracedOf d) ty (some mode) c.a.store b.toPlace (.range b es ks)
  let [t] := (c.st.targetsOf c.st.nodes.length ref).filter (RefTarget.selected c.v c.memo) | some (es.length, false)
  let there := t.path.isEmpty || (c.a.store.root? b.toPlace.root).isSome
  return (es.length, named && captured && there)

def emptied (c : Cut d) : Cut d := { c with a := { c.a with store := { c.a.store with roots := [] } } }

/-- At how many acts a root is divided, and the size of each run that is divided or measured.
A premise that fails is an error, and so is one that holds with nothing in the store: for a
run, where it has an element to miss. -/
def premises (text : String) : Except String (Nat × List Nat) := do
  let ⟨_, cuts, stops⟩ ← cutsAlong text
  unless stops.isEmpty do throw s!"not taken: {stops}"
  let roots := cuts.filterMap divided
  let runs := cuts.filterMap stands
  unless roots.all id do throw "a divided root holds nothing"
  unless runs.all (·.2) do throw s!"a run that does not stand: {repr runs}"
  if (cuts.filterMap fun c => divided (emptied c)).any id then throw "a root of an empty store is held"
  if (cuts.filterMap fun c => stands (emptied c)).any fun x => x.1 != 0 && x.2 then throw "a run of an empty store stands"
  return (roots.length, runs.map (·.1))

#eval expectRun "the end of an array" (· == [(some 4, 0), (some 4, 0)]) (starts atEnd)
#eval expectRun "the end of a run" (· == [(some 1, 2), (some 3, 0), (some 3, 0)]) (starts inner)
#eval expectRun "another run at each round"
  (· == [(some 4, 0), (some 4, 0), (some 1, 0), (some 1, 0), (some 1, 0)]) (starts moving)
#eval expectRun "an owner built again" (· == [(some 0, 2), (some 2, 0), (some 1, 3)]) (starts rebuilt)
#eval expectRun "the end of a payload" (· == [(some 3, 0)]) (starts payload)

-- `a` is divided, and the length of `b` read.
#eval expectRun "premises at the end of an array" (· == (1, [0, 0])) (premises atEnd)
-- `a` with its two elements is divided, then `b`, and the length of that part read.
#eval expectRun "premises at the end of a run" (· == (1, [2, 0, 0])) (premises inner)
-- Each round divides the run `r` has and takes the length of the part.
#eval expectRun "premises in a loop" (· == (3, [0, 0, 0, 0])) (premises moving)
#eval expectRun "premises of an owner built again" (· == (3, [2, 0, 3])) (premises rebuilt)
#eval expectRun "premises at a payload" (· == (1, [0])) (premises payload)

/-! ## The variant given elsewhere -/

def filled (x value : String) : String := s!"let {x} = array_filled::<u64, 3>(value: {value}_u64);"

/-- Takes the length of a part of the payload, through a reference that a local array is put
in where `i` is zero. -/
def measure (place indent : String) : String := String.join (([
  s!"match {place} " ++ "{", "  Bare() => {", "  }", "  Full(cells: c, rank: k) => {", "    let r = c;",
  "    if i == 0_u64 {", "      set r = &z;", "    }", "    set n = r^[1_u64..3_u64].len;", "  }", "}"] : List String).map
    fun line => indent ++ line ++ "\n")

/-- A callee gives the enum its variant. -/
def byCallee : String := program (crate ++
  "fn fill(p: &Crate) -> r: unit writes(p) {\n  " ++ filled "y" "5" ++ "\n  set p^ = Full(cells: y, rank: 2_u64);\n" ++
  "  return unit;\n}\n\nfn sample(p: &Crate, i: u64) -> n: u64 writes(p) {\n  " ++ filled "z" "6" ++
  "\n  let n = 0_u64;\n  fill(p: p);\n" ++ measure "p^" "  " ++ "  return n;\n}\n\n")
  ["  let w = Bare();", "  let x = sample(p: &w, i: 1_u64);"]

/-- The enum has another variant at the second round, and the payload again at the third. -/
def byRounds : String := program (crate ++
  "fn sample(p: &Crate) -> n: u64 writes(p) {\n  " ++ filled "z" "6" ++ "\n  let n = 0_u64;\n" ++
  "  for (i in 0_u64..3_u64) {\n" ++ measure "p^" "    " ++
  "    if i == 0_u64 {\n      set p^ = Bare();\n    } else {\n      set p^ = Full(cells: z, rank: i);\n    }\n  }\n" ++
  "  return n;\n}\n\n")
  ["  " ++ filled "v" "1", "  let w = Full(cells: v, rank: 1_u64);", "  let x = sample(p: &w);"]

/-- The enum is an element, and the function empties the one before it first. -/
def inArray : String := program (crate ++
  "fn sample(p: &Array<Crate, 2>, i: u64) -> n: u64 writes(p) {\n  " ++ filled "z" "6" ++ "\n  let n = 0_u64;\n" ++
  "  set p^[0_u64] = Bare();\n" ++ measure "p^[1_u64]" "  " ++ "  return n;\n}\n\n")
  ["  " ++ filled "v" "1", "  let w = Full(cells: v, rank: 1_u64);",
   "  let a = array_filled::<Crate, 2>(value: w);", "  let x = sample(p: &a, i: 1_u64);"]

#eval expectRun "a variant a callee gives" (· == [("slice", true, 1)]) (takenIn byCallee)
-- The first round takes the local array, and the third the payload written at the second.
#eval expectRun "a variant an earlier round gives" (· == [("slice", false, 0), ("slice", true, 1)]) (takenIn byRounds)
-- The array's slots, the element and the payload are above the cells.
#eval expectRun "a variant inside an array" (· == [("slice", true, 3)]) (takenIn inArray)

end RunCornersTesting
