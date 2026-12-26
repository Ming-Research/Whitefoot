import Fixtures.MeasureReferences

/-!
# The length of an ordinary range read by value [MSR-1, OP-15, REF-4]

`run^.len` of a reference `run` to a run of elements is the count the
reference captured, and reading it reads only the reference. The rows here
are given by hand: each reads the reference and stores the count.
-/

namespace RangeMeasures

open Kernel OwnFixture OwnCounter MeasureReferences

private def byte (n : Nat) : Owned := .int 8 false n
private def main : ActId := ([], 0)

/-- `run^.len`. -/
def count : RPlace T := via "run" [.measure Layout.len]

/-- `run = &bytes[1..3]`, then `use` at node 2 with the row `row`. -/
def ranged (use : List (Ev T)) (row : Option (Row Pt) := none) (others : List (Body T) := []) : Lowered :=
  { prog := { locals := [("bytes", "Array<u8>", .own), ("run", "Range<u8>", .ref), ("n", "u64", .own), ("r", "u64", .ref)],
              nodes := [
                nd [.init "bytes" (.leaf (lit (full [byte 7, byte 97, byte 255, byte 0])))] [1],
                nd [.formRange "run" (B "bytes") 1 3] [2],
                nd use [3],
                nd [.scopeExit [["bytes", "run", "n", "r"]]] [4],
                nd [retStatus 0] []] } :: others,
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes"))],
    patch := row.toList.map fun r => ((0, 2), fun _ => r) }

/-- The row of `n = run^.len`: the reference read, and its count stored. -/
private def counted : Row Pt :=
  .read (Place.binding main "run") fun
    | .range _ es _ => .write (Place.binding main "n") (.owned (u es.length)) (.finish (.goto (0, 3)))
    | _ => .outside "no range"

def stored : Lowered := ranged [.init "n" (.leaf (bare count))] (some counted)

/-- What a program shows: its rejections, the premises it misses, its exit
and the steps that do not realize their nodes. -/
private def shown (L : Lowered) : List String × List String × Option Nat × List String :=
  let r := checkRun L
  (rejectionsOf L, premisesMissed L, r.exit, r.of "realizes")

#eval expectEq "a range's length by value" (shown stored) ([], [], some 0, ["function 0 node 2"])

/-- `fn(run) { let n = run^.len; return n; }` with the effect row `row`. -/
def size (row : List RowEntry) : Body T :=
  { params := [("run", "Range<u8>", .ref)], row, locals := [("n", "u64", .own)], result := some "u64",
    nodes := [nd [.init "n" (.leaf (bare count))] [1], nd [.ret (some (.leaf (bare (B "n")))) none] []] }

private def asked (row : List RowEntry) : Lowered :=
  ranged [.call 1 [.ref (via "run")] [] (some "n") false] none [size row]

#eval expectEq "a row that lists the length, and one that does not"
  ([[rowReads "run" [.measure Layout.len]], []].map fun row => (rejectionsOf (asked row), premisesMissed (asked row)))
  [([], []), ([], ["rowsCover"])]

#eval expectEq "a borrow of the length, and a write of it"
  ([[Ev.formRef "r" count], [.assign count (.leaf (lit (u 1)))]].map fun use =>
    let L := ranged use
    (rejectionsOf L, premisesMissed L, (checkRun L).exit))
  [([], [], none), (["TYPE-2 at node 2"], [], none)]

end RangeMeasures
