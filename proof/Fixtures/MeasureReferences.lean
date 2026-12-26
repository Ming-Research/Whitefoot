import Fixtures.OwnershipCounterexamples

/-!
# References to a storage's measures [TYPE-2, REF-1]

A program may form a reference to a storage's length, capacity or head, bind,
choose, carry and pass it, and read through it, and writes nothing through it.
The programs of the first section only read theirs: each meets every premise
of the statements of part L4, every step realizes its node and every frame
agrees with the analysis at every machine (`coveredRun`, which also checks
`lenRead`). Those of the second write through one and are refused by TYPE-2
alone, and those of the third rebind the reference to an ordinary place before
the write. The measures no statement speaks of yet are in
`Fixtures/MapPlaces.lean` (`keySetMeasuresOutside`, `entriesLengthOutside`).
-/

namespace MeasureReferences

open Kernel OwnFixture OwnCounter

/-- A full window of two. -/
def window : Ev T := .init "w" (.leaf (lit (full [u 1, u 2])))

/-- A full ring of two whose head is slot 1. -/
def ring : Ev T := .init "w" (.leaf (lit (storage 2 2 1 [some (u 1), some (u 2)])))

def length : RPlace T := at_ "w" [.measure Layout.len]
def head : RPlace T := at_ "w" [.measure Layout.head]

/-- An assignment of 1 through `r`. -/
def writeR : Ev T := .assign (via "r") (.leaf (lit (u 1)))

/-- A function that reads its parameter. -/
def readsParam : Body T :=
  { params := [("p", "u64", .ref)], row := [rowReads "p"],
    nodes := [nd [.read (via "p"), .scopeExit []] [1], nd [retUnit] []] }

/-- A function that writes its parameter. -/
def writesParam : Body T :=
  { params := [("p", "u64", .ref)], row := [rowWrites "p"],
    nodes := [nd [.assign (via "p") (.leaf (lit (u 1))), .scopeExit []] [1], nd [retUnit] []] }

/-! ## Read only -/

/-- `r = &w.len`, read before and after an end take of `w`, which writes the
length: the reference still names the word. The end take is the one node event
that writes a descriptor word; the model has none for an append. -/
def acrossTake : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("r", "u64", .ref), ("y", "u64", .own)],
      nodes := [
        nd [window] [1],
        nd [.formRef "r" length] [2],
        nd [.read (via "r")] [3],
        nd [.pop (B "w") "y"] [4],
        nd [.read (via "r")] [5],
        nd [.scopeExit [["w", "r", "y"]]] [6],
        nd [retStatus 0] []] }] }

/-- `r = &w.len`, then a loop that reads `r^` and binds `r = &w.head`; the
head describes `r` by a cover at `w`, and `r^` is read after the loop too. -/
def carried : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("more", "bool", .own), ("r", "u64", .ref)],
      nodes := [
        nd [ring] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "r" length] [3],
        nd [.read (via "r"), .branch (B "more")] [4, 6],
        nd [.formRef "r" head] [5],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.read (via "r")] [7],
        nd [.scopeExit [["w", "more", "r"]]] [8],
        nd [retStatus 0] []] }] }

/-- `r` is `&x` or `&w.len` by `first`, then `last` runs. -/
def chosen (first : Bool) (last : Ev T) : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("x", "u64", .own), ("c", "bool", .own), ("r", "u64", .ref)],
      nodes := [
        nd [window, .init "x" (.leaf (lit (u 7))), .init "c" (.leaf (lit (bool first)))] [1],
        nd [.branch (B "c")] [2, 3],
        nd [.formRef "r" (B "x")] [4],
        nd [.formRef "r" length] [4],
        nd [last] [5],
        nd [.scopeExit [["w", "x", "c", "r"]]] [6],
        nd [retStatus 0] []] }] }

/-- `f(&w.len)`, where `f` passes its parameter on to a reader. -/
def passedOn : Lowered :=
  { prog := [(lenRead.prog.getD 0 {}),
    { params := [("q", "u64", .ref)], row := [rowReads "q"],
      nodes := [nd [.call 2 [.ref (via "q")] [] none false] [1], nd [.scopeExit []] [2], nd [retUnit] []] },
    readsParam] }

/-- `f(&w)`, where `f` binds `r = &p^.len` and reads `r^`. -/
def belowParam : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own)],
      nodes := [
        nd [ring] [1],
        nd [.call 1 [.ref (B "w")] [] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Ring<u64>", .ref)], row := [rowReads "p" [.measure Layout.len]],
      locals := [("r", "u64", .ref)],
      nodes := [
        nd [.formRef "r" (via "p" [.measure Layout.len])] [1],
        nd [.read (via "r")] [2],
        nd [.scopeExit [["r"]]] [3],
        nd [retUnit] []] }] }

/-- `f(&b)` of a boxed window, where `f` binds `r = &p^.inner.len` and passes
it on to a reader. -/
def belowBox : Lowered :=
  { prog := [{
      locals := [("b", "Box<Slots<u8>>", .own)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (empty 4))))] [1],
        nd [.call 1 [.ref (B "b")] [] none false] [2],
        nd [.scopeExit [["b"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Box<Slots<u8>>", .ref)], row := [rowReads "p" [.field 0, .measure Layout.len]],
      locals := [("r", "u64", .ref)],
      nodes := [
        nd [.formRef "r" (via "p" [.field 0, .measure Layout.len])] [1],
        nd [.call 2 [.ref (via "r")] [] none false] [2],
        nd [.scopeExit [["r"]]] [3],
        nd [retUnit] []] },
    readsParam] }

/-- The programs that only read their measure references. -/
def readOnly : List (String × Lowered) :=
  [("across an end take", acrossTake), ("carried by a loop", carried),
   ("chosen, the ordinary place", chosen true (.read (via "r"))),
   ("chosen, the length", chosen false (.read (via "r"))),
   ("passed on", passedOn), ("below a parameter", belowParam), ("below a box", belowBox),
   ("as an argument, of a ring", ringLenArg)]

#eval expectEq "programs that only read a measure through a reference: premises, exit and findings"
  (readOnly.filterMap fun (n, L) =>
    if coveredRun L then none else
      let r := checkRun L
      some (n, rejectionsOf L, premisesMissed L, r.exit, r.findings.take 3))
  []

/- The head of `carried`'s loop holds the cover the third clause is of. -/
#guard coveredAt carried 0 6 "r"
#guard coveredRun carried

/-! ## Written -/

/-- `r = &w.len`, then `e`. -/
def straight (e : Ev T) (others : List (Body T) := []) : Lowered :=
  { prog := { locals := [("w", "Slots<u64>", .own), ("x", "u64", .own), ("r", "u64", .ref)],
              nodes := [
                nd [window, .init "x" (.leaf (lit (u 7)))] [1],
                nd [.formRef "r" length] [2],
                nd [e] [3],
                nd [.scopeExit [["w", "x", "r"]]] [4],
                nd [retStatus 0] []] } :: others }

/-- A function that returns its argument, for an update. -/
def same : Body T :=
  { params := [("old", "u64", .own)], result := some "u64",
    nodes := [nd [.ret (some (.leaf (bare (B "old")))) none] []] }

/-- `r = &x`; an outer loop whose body binds `r = &w.len` and runs an inner
loop that binds `r = &w.head`; then `r^ = 1`. Only the inner head's cover
reaches the outer head with a place of `w`, so the outer head knows from that
cover alone that `r` may name a measure [REF-1]. -/
def nested : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("x", "u64", .own), ("more", "bool", .own), ("c", "bool", .own),
        ("r", "u64", .ref)],
      nodes := [
        nd [ring, .init "x" (.leaf (lit (u 7))), .init "more" (.leaf (lit (bool true))),
            .init "c" (.leaf (lit (bool true)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.branch (B "more")] [3, 7],
        nd [.formRef "r" length] [4],
        nd [.branch (B "c")] [5, 6],
        nd [.formRef "r" head, .assign (B "c") (.leaf (lit (bool false))), .scopeExit []] [] (some 4),
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [writeR] [8],
        nd [.scopeExit [["w", "x", "more", "c", "r"]]] [9],
        nd [retStatus 0] []] }] }

/-- `r = &w.len`; a loop that binds `r = &w.head`; a second loop that binds
`r = &x`; then `r^ = 1`. The first head's cover enters the second head, which
gives it its own identity and keeps that `r` may name a measure [REF-1]. -/
def twoLoops : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("x", "u64", .own), ("more", "bool", .own), ("c", "bool", .own),
        ("r", "u64", .ref)],
      nodes := [
        nd [ring, .init "x" (.leaf (lit (u 7))), .init "more" (.leaf (lit (bool true))),
            .init "c" (.leaf (lit (bool true)))] [1],
        nd [.formRef "r" length] [2],
        nd [.branch (B "more")] [3, 5],
        nd [.formRef "r" head] [4],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [.branch (B "c")] [6, 7],
        nd [.formRef "r" (B "x"), .assign (B "c") (.leaf (lit (bool false))), .scopeExit []] [] (some 5),
        nd [writeR] [8],
        nd [.scopeExit [["w", "x", "more", "c", "r"]]] [9],
        nd [retStatus 0] []] }] }

/-- The programs that write a measure through a reference variable, and the
node of the write. A direct write, an exchange, an argument written `&w.len`
and a write after one loop are `headWrite`, `headSwap`, `lenRef` and
`summarizedMeasure`. -/
def written : List (String × Lowered × Nat) :=
  [("assigned", straight writeR, 2), ("updated", straight (.update (via "r") 1 [] []) [same], 2),
   ("exchanged", straight (.swap (B "x") (via "r")), 2),
   ("passed to a writer", straight (.call 1 [.ref (via "r")] [via "r"] none false) [writesParam], 2),
   ("written after a choice", chosen true writeR, 4), ("written after nested loops", nested, 7),
   ("written after two loops", twoLoops, 7)]

#eval expectEq "writes of a measure through a reference: what the judgment says and the form"
  (written.filterMap fun (n, L, j) => if writesWordAt L [j] then none else some (n, rejectionsOf L)) []

/-- What the analysis says of each location of `r` on entry to the write of
`nested`: its root and whether it may name a measure. -/
def nestedLocations : List (SRoot × Bool) :=
  (locationsAt nested 7 "r").map fun l => (l.root, l.throughMeasure)

#guard nestedLocations == [(.binding "x", false), (.binding "w", true)]

/-! ## Rebound to an ordinary place -/

/-- `r = &w.len`, then `r = &x` on each path, then `r^ = 1`. -/
def rebound (first : Bool) : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("x", "u64", .own), ("y", "u64", .own), ("c", "bool", .own),
        ("r", "u64", .ref)],
      nodes := [
        nd [window, .init "x" (.leaf (lit (u 7))), .init "y" (.leaf (lit (u 8))),
            .init "c" (.leaf (lit (bool first)))] [1],
        nd [.formRef "r" length, .branch (B "c")] [2, 3],
        nd [.formRef "r" (B "x")] [4],
        nd [.formRef "r" (B "y")] [4],
        nd [writeR, .scopeExit []] [5],
        nd [.scopeExit [["w", "x", "y", "c", "r"]]] [6],
        nd [retStatus 0] []] }] }

#eval expectEq "a reference rebound from a measure to an ordinary place and written"
  ([false, true].map fun b =>
    let r := checkRun (rebound b)
    (coveredRun (rebound b), rejectionsOf (rebound b), premisesMissed (rebound b), r.exit, r.findings.take 3))
  [(true, [], [], some 0, []), (true, [], [], some 0, [])]

/- A cover whose formations are all at elements is written through. -/
#guard coveredRun (coveredElement false false)

end MeasureReferences
