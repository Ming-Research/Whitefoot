import Fixtures.MapMeasures
import Fixtures.OwnershipStuckRows
import Whitefoot.TypeProof.Storage

/-!
# The length of an ordinary range read by value [MSR-1, OP-15, REF-4]

`run^.len` of a reference `run` to a run of elements is the count the
reference captured, and reading it reads only the reference. The programs that
read one meet every premise of the statements of part L4 and run realized
(`coveredRun`); the number each reads is checked beside it. An effect row
still lists the read of `run.len`, and an array's length read through a
reference is still a read of the array's own word.
-/

namespace RangeMeasures

open Kernel OwnFixture OwnCounter MeasureReferences
open MapMeasures (stmt store ask heldN missedCover)

private def byte (n : Nat) : Owned := .int 8 false n
private def main : ActId := ([], 0)

/-- `run^.len`. -/
def count : RPlace T := via "run" [.measure Layout.len]
/-- `arr^.len`, `arr` a reference to an array. -/
def arrayCount : RPlace T := via "arr" [.measure Layout.len]

def names : List (String × T × BindMode) :=
  [("bytes", "Array<u8>", .own), ("run", "Range<u8>", .ref), ("part", "Range<u8>", .ref), ("arr", "Array<u8>", .ref),
   ("cell", "Cell", .own), ("pair", "Pair", .own), ("n", "u64", .own), ("r", "u64", .ref)]

/-- `run = &bytes[lo..hi]` of four bytes at node 1, then `steps`, a node each
from node 2. -/
def rangeMain (lo hi : Nat) (steps : List (List (Ev T))) (others : List (Body T) := [])
    (patch : List (Pt × (Row Pt → Row Pt)) := []) : Lowered :=
  { prog := { locals := names,
              nodes := [nd [.init "bytes" (.leaf (lit (full [byte 7, byte 97, byte 255, byte 0])))] [1],
                  nd [.formRange "run" (B "bytes") lo hi] [2]] ++
                (steps.zipIdx.map fun (evs, i) => stmt evs (i + 3)) ++
                [nd [.scopeExit [names.map (·.1)]] [steps.length + 3], nd [retStatus 0] []] } :: others,
    facts := [(0, .le lo hi), (0, .leLen hi (B "bytes")), (0, .le 0 1)] ++
      if lo < hi then [(0, .leLen 1 (at_ "bytes" [.range "Array<u8>" lo hi]))] else [],
    patch }

/-! ## Read -/

/-- `fn(run) { let n = run^.len; return n; }` with the effect row `row`. -/
def size (row : List RowEntry := [rowReads "run" [.measure Layout.len]]) : Body T :=
  { params := [("run", "Range<u8>", .ref)], row, locals := [("n", "u64", .own)], result := some "u64",
    nodes := [nd [store count] [1], nd [.ret (some (.leaf (bare (B "n")))) none] []] }

/-- `fn(run) { return run^.len; }` -/
def sizeReturned : Body T :=
  { size with locals := [], nodes := [nd [.ret (some (.leaf (bare count))) none] []] }

/-- `fn(run) { let n = same(run^.len); return n; }`, where function 2 is `same`. -/
def sizePassed : Body T :=
  { size with nodes := [nd [.call 2 [.own (bare count)] [] (some "n") false] [1],
      nd [.ret (some (.leaf (bare (B "n")))) none] []] }

/-- `run = &bytes[1..3]` or an empty one, and the statements that lead to `n`,
the functions they call and the number `n` then holds. -/
def reads : List (String × Lowered × Nat × Nat) :=
  let of := fun (lo hi : Nat) (steps : List (List (Ev T))) (others : List (Body T)) (want : Nat) =>
    (rangeMain lo hi steps others, steps.length + 2, want)
  [("stored", of 1 3 [[store count]] [] 2),
   ("read and left", of 1 3 [[.read count], [store count]] [] 2),
   ("of an empty range", of 1 1 [[store count]] [] 0),
   ("as an owned argument", of 1 3 [[ask [.own (bare count)]]] [same] 2),
   ("of a parameter, stored", of 1 3 [[ask [.ref (via "run")]]] [size] 2),
   ("of a parameter, returned", of 1 3 [[ask [.ref (via "run")]]] [sizeReturned] 2),
   ("of a parameter, as an owned argument", of 1 3 [[ask [.ref (via "run")]]] [sizePassed, same] 2),
   ("in a computed value", of 1 3 [[.init "cell" (.op "Cell" [bare count])], [store (at_ "cell" [.field 0])]] [] 2),
   ("in an aggregate", of 1 3 [[.init "pair" (.agg false 0 [lit (u 9), bare count])],
     [store (at_ "pair" [.field 1])]] [] 2),
   ("of a range of the range", of 1 3 [[.formRange "part" (via "run") 0 1],
     [store (via "part" [.measure Layout.len])]] [] 1),
   ("of a whole array through a reference", of 1 3 [[.formRef "arr" (B "bytes")], [store arrayCount]] [] 4)]

#eval expectEq "programs that read a range's length by value"
  (reads.filterMap fun (n, L, j, want) =>
    if coveredRun L && heldN L j == some want then none else some (n, missedCover L, heldN L j))
  []

/-- `run` names one byte before a loop and three from its body on; `n` takes
its length at the loop's head. -/
def renewed : Lowered :=
  { prog := [{
      locals := [("bytes", "Array<u8>", .own), ("run", "Range<u8>", .ref), ("n", "u64", .own), ("more", "bool", .own)],
      nodes := [
        nd [.init "bytes" (.leaf (lit (full [byte 7, byte 97, byte 255, byte 0]))), .init "n" (.leaf (lit (u 9))),
          .init "more" (.leaf (lit (bool true)))] [1],
        nd [.formRange "run" (B "bytes") 1 2] [2],
        nd [.assign (B "n") (.leaf (bare count)), .scopeExit []] [3],
        nd [.branch (B "more")] [4, 6],
        nd [.formRange "run" (B "bytes") 0 3] [5],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [.scopeExit [["bytes", "run", "n", "more"]]] [7],
        nd [retStatus 0] []] }],
    facts := [(0, .le 1 2), (0, .leLen 2 (B "bytes")), (0, .le 0 3), (0, .leLen 3 (B "bytes"))] }

#eval expectEq "a reference that names runs of two lengths in turn"
  (coveredRun renewed, missedCover renewed, heldN renewed 3, heldN renewed 6)
  (true, ([], [], some 0, []), some 1, some 3)

/-! ## The two lists -/

/-- The written places the reads of `n = run^.len` are at, with the widths
`kw`; the read of the reference is at none. -/
private def listed (kw : ReadWidths) : Option (List (Option (RPlace T))) := do
  let L := rangeMain 1 3 [[store count]]
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 2
  return ((nodeAccesses kw c a node.evs).filter (·.kind == .read)).map (·.place)

#guard listed oneRead == some [none, some count]
#guard listed (keyWidths Sym.own) == some [none]

/-! ## Rows that depart from the program -/

/-- `n = run^.len` at node 2 with the row `row`. -/
private def departing (row : Row Pt) : Lowered := rangeMain 1 3 [[store count]] [] [((0, 2), fun _ => row)]

/-- Go on to the node after `j` once `x` holds `v`. -/
private def keep (x : String) (v : Owned) (j : Nat) : Row Pt :=
  .write (Place.binding main x) (.owned v) (.finish (.goto (0, j + 1)))

private def readRef (x : String) (next : Row Pt) : Row Pt := .read (Place.binding main x) fun _ => next
private def readWord (next : Row Pt) : Row Pt := .read ((Place.binding main "bytes").below [Layout.len]) fun _ => next

/-- Whether the first step that does not realize its node is at node `j`. -/
private def unrealizedAt (L : Lowered) (j : Nat) : Bool :=
  (firstUnrealized L).any (·.startsWith s!"function 0 node {j}")

#guard firstUnrealized (departing (readRef "run" (keep "n" (u 2) 2))) == none
#eval expectEq "another number, the reference read twice, and the array's own length read too"
  ([readRef "run" (keep "n" (u 4) 2), readRef "run" (readRef "run" (keep "n" (u 2) 2)),
    readRef "run" (readWord (keep "n" (u 2) 2)), keep "n" (u 2) 2].map fun row => unrealizedAt (departing row) 2)
  [true, true, true, true]

/-- `use` of `arr^.len` at node 3, `arr = &bytes`, with the row `row`. -/
private def ofArray (use : Ev T) (row : Row Pt) : Lowered :=
  rangeMain 1 3 [[.formRef "arr" (B "bytes")], [use]] [] [((0, 3), fun _ => row)]

private def computed : Ev T := .init "cell" (.op "Cell" [bare arrayCount])

-- The array's word is read; a row that leaves the read out does not realize
-- the node though it gives the right number, also where the value is computed
-- and only its type is checked.
#eval expectEq "an array's length whose word is read, and is not"
  ([(store arrayCount, readRef "arr" (readWord (keep "n" (u 4) 3))), (store arrayCount, readRef "arr" (keep "n" (u 4) 3)),
    (computed, readRef "arr" (readWord (keep "cell" (strct [u 4]) 3))),
    (computed, readRef "arr" (keep "cell" (strct [u 4]) 3))].map fun (use, row) =>
      (firstUnrealized (ofArray use row) == none, unrealizedAt (ofArray use row) 3))
  [(true, false), (false, true), (true, false), (false, true)]

/-- Whether the row at the use attempts its node's accesses. -/
private def attempts (row : Row Pt) : Option Bool := do
  let L := departing row
  let (m, _, _) ← stepAt L (0, 2)
  return OwnStuck.attemptsAt L m

#eval expectEq "the accesses attempted, and the array's length read first"
  [attempts (readRef "run" (keep "n" (u 2) 2)), attempts (readWord (readRef "run" (keep "n" (u 2) 2)))]
  [some true, some false]

/-! ## In a guard -/

/-- An atomic statement at node 3 whose guard reads `run^.len` and is
evaluated by `test`. -/
private def guarded (test : Test) : Lowered :=
  { prog := [{
      locals := [("bytes", "Array<u8>", .own), ("run", "Range<u8>", .ref), ("h", "Shared", .own), ("v", "u64", .ref)],
      nodes := [
        nd [.init "bytes" (.leaf (lit (full [byte 7, byte 97, byte 255, byte 0])))] [1],
        nd [.formRange "run" (B "bytes") 1 3] [2],
        nd [.share "h" (.leaf (lit (u 1))) "u64"] [3],
        nd [.atomicBegin "v" (B "h") { guard := [count] }] [4],
        nd [.atomicEnd "v"] [5],
        nd [.scopeExit [["v"]]] [6],
        nd [.scopeExit [["bytes", "run", "h"]]] [7],
        nd [retStatus 0] []] }],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes"))],
    patch := [((0, 3), fun _ =>
      .read (Place.binding main "h") fun
        | .owned (.handle o) =>
          .write (Place.binding main "v") (.ref ⟨.state o, []⟩) (.finish (.atomicBegin o { test := fun _ => test } (0, 4)))
        | _ => .outside "a handle's place that holds no handle")] }

/-- The reference read, and whether it names two elements. -/
private def two : Test := .read (Place.binding main "run") fun
  | .range _ es _ => .result (es.length == 2)
  | _ => .result false

private def wordFirst : Test := .read ((Place.binding main "bytes").below [Layout.len]) fun _ => two
private def wordAfter : Test := .read (Place.binding main "run") fun _ =>
  .read ((Place.binding main "bytes").below [Layout.len]) fun _ => .result true
private def twice : Test := .read (Place.binding main "run") fun _ => two

/-- Whether some machine of the run evaluates the guard, and whether every
read it attempts is its statement's (`OwnStuck.guardsAt`). -/
private def guardReadsMatch (L : Lowered) : Bool × Bool :=
  let ms := (List.range 40).filterMap (OwnStuck.after L)
  (ms.any fun m => m.strands.any fun st => match st.mode with
    | .atomic .. => true
    | _ => false, ms.all (OwnStuck.guardsAt L))

#eval expectEq "a guard that reads a range's length: rejections, premises, its reads, exit"
  (let L := guarded two
   (rejectionsOf L, premisesMissed L, guardReadsMatch L, (checkRun L).exit))
  ([], [], (true, true), some 0)
#eval expectEq "a guard that also reads the array's length, before or after, or reads the reference twice"
  ([wordFirst, wordAfter, twice].map fun test => guardReadsMatch (guarded test)) (List.replicate 3 (true, false))

/-- The written places the guard's reads are at, as in `listed`. -/
private def guardListed (kw : ReadWidths) : Option (List (Option (RPlace T))) := do
  let L := guarded two
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 3
  return (guardReads kw c a node).map (·.place)

#guard guardListed oneRead == some [none, some count]
#guard guardListed (keyWidths Sym.own) == some [none]

/-! ## Refused -/

#eval expectEq "a row that lists the length, and one that does not"
  ([[rowReads "run" [.measure Layout.len]], []].map fun row =>
    let L := rangeMain 1 3 [[ask [.ref (via "run")]]] [size row]
    (rejectionsOf L, premisesMissed L))
  [([], []), ([], ["rowsCover"])]

#eval expectEq "a borrow of the length, and a write of it"
  ([[Ev.formRef "r" count], [.assign count (.leaf (lit (u 1)))]].map fun use =>
    let L := rangeMain 1 3 [use]
    (rejectionsOf L, premisesMissed L, (checkRun L).exit))
  [([], [], none), (["TYPE-2 at node 2"], [], none)]

/-! ## The construct row over the type table's cells -/

namespace ConstructRow

local instance : DecidableEq Ty := Ty.decEq

private def runPlace : Place := .binding main "run"
private def bytes : Place := .binding main "bytes"

/-- A body whose `run` is a reference to the type `t`. -/
private def ctx (t : Ty) : Ctx Ty :=
  { tc := L3.actualCells (Inventory.of []) fun _ => none, pr := fun _ _ => false, node := 0,
    body := { locals := [("run", t, .ref)] } }

private def operand : Leaf Ty := .use ⟨.binding "run", [.deref, .measure Layout.len]⟩ .bare

private def realized (t : Ty) : List (SAccess Ty) := leafAccesses (keyWidths Sym.own) (ctx t) {} operand

/-- `run` names two of four bytes. -/
private def memory : Store :=
  { acts := [main], roots := [(bytes.root, .owned (full [byte 7, byte 97, byte 255, byte 0])),
      (runPlace.root, .range bytes.run [bytes.below [Layout.slots, 1], bytes.below [Layout.slots, 2]] [])] }

/-- What the row of the operand `run^.len` gives, and its accesses. -/
private def row : Option (Option Held × List Access) :=
  MapMeasures.atomRow .elements main memory "run" (.node "atom" [MapMeasures.lenTree "run"])

-- The row makes the one read the realized list has, and gives the value the
-- node's operand has.
#guard (realized (.run false Ty.u8)).map (fun sa => (sa.kind, sa.locs)) == [(.read, [bindingLoc "run"])]
#guard row.map (fun (h, as) => (h, as.map fun a => (a.kind, a.place))) ==
  some (some (.owned (u 2)), [(.read, runPlace)])
#guard row.map (fun (_, as) =>
    leafValue (keyWidths Sym.own) (ctx (.run false Ty.u8)) {} (fun _ => some memory) as 0 operand) ==
  some (some (.owned (u 2)))
-- Of an array the same operand has the read of its word too.
#guard (realized (Ty.prelude "Array" [Ty.u8])).length == 2

end ConstructRow

end RangeMeasures
