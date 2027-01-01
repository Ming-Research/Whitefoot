import Fixtures.ReadCover

/-!
# Views and rows of a read that name another place (#2065)

The specification gives what each body here reads: a measure read reads the measure
[MSR-1], forming `&s^[i]` reads `s[i].len` and selecting a page reads `p.len`
[REF-4], and a row states every access its body exhibits [EFF-2]. A view that
says something else is not one of the program, whether or not the word the
machine reads is also one a position of the view's path reads.
-/

namespace ReadCoverTesting

open Kernel OwnFixture ViewsFixture Probe.Calls FormedElements

/-- Whether some clause of the views' agreement refuses a program. -/
def refused (x : ViewsFixture.Both) : Bool := !x.refusedBy.isEmpty

/-! ## A capacity read, told as a read of an element -/

/-- `f(r: &Ring<u64>, i: u64)`, whose body reads `r^.cap` and whose view says it
reads `r^[i]`. -/
def capacityAsElement : ViewsFixture.Both where
  low := { prog := [ringCaller,
      { params := [("r", "Ring<u64>", .ref), ("i", "u64", .own)], locals := [("x", "u64", .own)],
        row := [rowReads "r"], syms := [(.at 100, "i")],
        nodes := [
          nd [.init "x" (.leaf (bare (via "r" [.measure Layout.cap])))] [1],
          nd [.scopeExit [["x", "i"]]] [2],
          nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"], litArg], [2], []), step 3, done],
    fn 1 (bnd [refP "r" "Ring<u64>", valP "i" "u64"] readsElement) [step 1 elementRead, step 2, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

/- A row `reads(r[i])` does not cover a read of `r.cap` [EFF-2], so a view
that hides the read lets chapter 9 accept a function the specification refuses. -/
#eval expectEq "a ring's capacity read, a view that says an element is read: refused" (refused capacityAsElement) true

/-! ## The length a segment's reference captures -/

/-- `f(s: &Segments<u64>, i: u64, j: u64)`, whose body forms `&s^[i]`. Its row
in chapter 9 and what its view says the formation reads are at `seen`. The
program is judged and not run: the lowering has no segment step. -/
def segmentFormed (row : RowEntry) (row9 : EffRow) (seen : List PathAccess) : ViewsFixture.Both where
  tc := OwnTesting.SegmentCall.table false
  low := { prog := [{
      locals := [("run", "Box<Segments<u64>>", .own)],
      nodes := [
        nd [.init "run" (.leaf (lit (boxed (segmentRunOf 2 [0, 1, 2] [u 0, u 0]))))] [1],
        nd [.call 1 [.ref (at_ "run" [.field 0]), .own (lit (u 0)), .own (lit (u 1))] [] [] false] [2],
        nd [.scopeExit [["run"]]] [3],
        nd [retStatus 0] []] },
      { params := [("s", "Segments<u64>", .ref), ("i", "u64", .own), ("j", "u64", .own)],
        locals := [("a", "Range<u64>", .ref)], row := [row], syms := [(.at 100, "i"), (.at 101, "j")],
        capturedFrom := [(.at 100, some (B "i")), (.at 101, some (B "j"))],
        nodes := [
          nd [.formRef "a" (via "s" [.segment "Segments<u64>" (.at 100)])] [1],
          nd [.scopeExit [["a", "i", "j"]]] [2],
          nd [retUnit] []] }],
           facts := [(1, .ltLen (.at 100) (via "s"))] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "run" [.field "0"]], litArg, litArg "one"], [2], []), step 3, done],
    fn 1 (bnd [refP "s" "Segments<u64>", valP "i" "u64", valP "j" "u64"] row9) [step 1 seen, step 2, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

/-- `segmentFormed` where the row and the view name one path. -/
def segmentAs (steps : List RStep) (known : List RowStep := []) : ViewsFixture.Both :=
  segmentFormed (rowReads "s" known) [ent .reads "s" steps] [rd (par "s" steps)]

#eval expectEq "a segment formed, its length read" (segmentAs [.index "i", .measure "len"]).refusedBy []
#eval expectEq "a segment formed, no read in the view"
  (segmentFormed (rowReads "s") [ent .reads "s" [.index "i", .measure "len"]] []).refusedBy ["accesses", "formations"]
#eval expectEq "a segment formed, the count of segments read in the view: refused"
  (refused (segmentAs [.measure "len"] [.measure Layout.len])) true
#eval expectEq "a segment formed, another segment's length read in the view: refused"
  (refused (segmentAs [.index "j", .measure "len"])) true

/- `reads(s.len)` covers no segment's length, in either chapter [EFF-2]. -/
#eval expectEq "a segment formed under a row that names the count of segments"
  (let x := segmentFormed (rowReads "s" [.measure Layout.len]) [ent .reads "s" [.measure "len"]]
      [rd (par "s" [.index "i", .measure "len"])]
   (x.refusedBy, rowsCover x.tc x.pr x.low.prog,
     x.prog.filterMap fun f => (fnCheck x.prog (x.states f.name) f).map ReadCover.ruleOf))
  ([], false, ["EFF-2"])

/-! ## The length a page's reference captures -/

/-- `f(p: &Paged<u64>, i: u64) reads(p.len)`, whose body forms `&p^.pages[i]`. -/
def pageFormed (seen : List PathAccess) : ViewsFixture.Both where
  low := { prog := [{
      locals := [("w", "Paged<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 1 4 0 [some (u 3), none, none, none])))] [1],
        nd [.call 1 [.ref (B "w"), .own (lit (u 0))] [] [] false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
      { params := [("p", "Paged<u64>", .ref), ("i", "u64", .own)], locals := [("a", "Range<u64>", .ref)],
        row := [rowReads "p" [.measure Layout.len]], syms := [(.at 100, "i")],
        nodes := [
          nd [.formRef "a" (via "p" [.page "Paged<u64>" (.at 100)])] [1],
          nd [.scopeExit [["a", "i"]]] [2],
          nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"], litArg], [2], []), step 3, done],
    fn 1 (bnd [refP "p" "Paged<u64>", valP "i" "u64"] [ent .reads "p" [.measure "len"]]) [step 1 seen, step 2, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

#eval expectEq "a page formed: the length read, the page alone read, nothing read"
  ([[rd (par "p" [.measure "len"])], [rd (par "p" [.page "i"])], []].map fun seen => (pageFormed seen).refusedBy)
  [[], ["accesses"], ["accesses"]]

/-! ## The length of selected map entries -/

/-- `f(es: &Entries<u8>, i: u64)`, whose body reads `es^.len` [PRE-1, MSR-1],
called with `&table[keys]`. The row and the view name one path. -/
def entriesCounted (row : List RowEntry) (row9 : EffRow) (seen : List PathAccess) : ViewsFixture.Both where
  low := { prog := [{
      locals := [("table", "Map<u8>", .own), ("keys", "KeySet", .own), ("picked", "Entries<u8>", .ref)],
      syms := [(9, "keys")],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0))),
          .init "keys" (.leaf (lit (Prelude.KeySet.owned ⟨5, 37, [[], [0, 255]]⟩)))] [1],
        nd [.formEntries "picked" (B "table") (B "keys") 9] [2],
        nd [.call 1 [.ref (via "picked"), .own (lit (u 0))] [] [] false] [3],
        nd [.scopeExit [["table", "keys", "picked"]]] [4],
        nd [retStatus 0] []] },
      { params := [("es", "Entries<u8>", .ref), ("i", "u64", .own)], locals := [("n", "u64", .own)], row,
        syms := [(.at 100, "i")],
        nodes := [
          nd [.init "n" (.leaf (bare (via "es" [.measure Layout.len])))] [1],
          nd [.scopeExit [["n", "i"]]] [2],
          nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, step 2,
      (callTo 1 [.ref [own "table" [.index "keys"]], litArg] 0 [(0, own "keys")], [3], []), step 4, done],
    fn 1 (bnd [refP "es" "Entries<u8>", valP "i" "u64"] row9) [step 1 seen, step 2, done]]
  nodes := [[0, 1, 2, 3, 4], [0, 1, 2]]

def countRead : List PathAccess := [rd (par "es" [.measure "len"])]

/- The run reads the one number, under the path that names it, whether the row
says `es.len` or `es` [EFF-1]. -/
#eval expectEq "the length of selected entries read: under `reads(es.len)`, under `reads(es)`"
  ([entriesCounted [rowReads "es" [.measure Layout.len]] [ent .reads "es" [.measure "len"]] countRead,
    entriesCounted [rowReads "es"] [ent .reads "es" []] countRead].map fun x => ReadCover.verdicts x)
  (List.replicate 2 ([], [], true, [], some (1, 1, 1)))
#eval expectEq "the length of selected entries read, a view that says an entry is read"
  (entriesCounted [rowReads "es"] [ent .reads "es" [.index "i"]] [rd (par "es" [.index "i"])]).refusedBy ["accesses"]
#eval expectEq "the length of selected entries read under an empty row"
  (ReadCover.rowVerdicts (entriesCounted [] [] countRead)) ([], false, ["EFF-2"])

/-! ## The same hidden in a guard and below a loop's target -/

/-- `ReadCover.guardedElement` whose guard reads `r^.cap` in place of `r^[i]`. -/
def guardedCapacity : ViewsFixture.Both :=
  let x := ReadCover.guardedElement elementRead
  let swapped : Ev T → Ev T := fun
    | .atomicBegin v h _ => .atomicBegin v h { guard := [via "v", via "r" [.measure Layout.cap]] }
    | e => e
  { x with low := { x.low with prog := x.low.prog.map fun b =>
      { b with nodes := b.nodes.map fun n => { n with evs := n.evs.map swapped } } } }

#eval expectEq "a guard reads a ring's capacity, a view that says an element is read: refused" (refused guardedCapacity) true
#eval expectEq "a capacity read through a reference a loop moves, a view that says an element is read: refused"
  (refused (ReadCover.cursorAt (.measure Layout.cap) (.index "i"))) true

/-! ## Reads by name where the reading differs in form -/

/-- `guardedCapacity` whose view says that the guard reads `r.cap`. -/
def guardedCapacityNamed : ViewsFixture.Both :=
  let named : Fn T Clause → Fn T Clause := fun f =>
    { f with body := f.body.map fun b =>
        { b with contributes := fun i => (b.contributes i).map fun _ => rd (par "r" [.measure "cap"]) } }
  { guardedCapacity with prog := guardedCapacity.prog.map named }

#eval expectEq "a guard reads a ring's capacity, a view that says so" guardedCapacityNamed.refusedBy []

/-- `f2(r^.cap)`, a copied argument, in a function with the row `reads(r[i])`.
Chapter 9's call says that it copies the path `told`. -/
def capacityCopied (told : CodePath) : ViewsFixture.Both :=
  ringFn [rowReads "r"] readsElement (.call 2 [.own (bare (via "r" [.measure Layout.cap]))] [] [] false)
    (callTo 2 [copyArg told]) elementRead [nd [.scopeExit [["i"]]] [2], nd [retUnit] []] [step 2, done]
    [({ params := [("x", "u64", .own)], nodes := [nd [.scopeExit [["x"]]] [1], nd [retUnit] []] },
      fn 2 (bnd [valP "x" "u64"] []) [step 1, done])]

/- The call itself contributes the read of what it copies (`callAccesses`), so
the row that names only the element is refused by chapter 9 [EFF-2]. -/
#eval expectEq "a capacity copied as an argument: named, told as an element"
  ([par "r" [.measure "cap"], par "r" [.index "i"]].map fun told =>
    let x := capacityCopied told
    (refused x, x.prog.filterMap fun f => (fnCheck x.prog (x.states f.name) f).map ReadCover.ruleOf))
  [(false, ["EFF-2"]), (true, [])]

/-- `segmentFormed` where `&s^[i]` is an argument of a function with an empty row. -/
def segmentPassed (seen : List PathAccess) : ViewsFixture.Both :=
  let x := segmentFormed (rowReads "s") [ent .reads "s" [.index "i", .measure "len"]] seen
  let passes : Ev T → Ev T := fun
    | .formRef _ p => .call 2 [.ref p] [] [] false
    | e => e
  { x with
    low := { x.low with prog := (x.low.prog.map fun b =>
        { b with nodes := b.nodes.map fun n => { n with evs := n.evs.map passes } }) ++
      [{ params := [("a", "Range<u64>", .ref)], nodes := [nd [.scopeExit [["a"]]] [1], nd [retUnit] []] }] }
    prog := x.prog.take 1 ++ [
      fn 1 (bnd [refP "s" "Segments<u64>", valP "i" "u64", valP "j" "u64"] [ent .reads "s" [.index "i", .measure "len"]])
        [(.call { callee := fnName 2, args := [.ref [par "s" [.index "i"]]], borrowOffsets := [(0, own "i")] } 0, [1], seen), step 2, done],
      fn 2 (bnd [refP "a" "Range<u64>"] []) [step 1, done]]
    nodes := x.nodes ++ [[0, 1]] }

/-- `ReadCover.cursorAll` where the loop forms `&cur^[i]`. -/
def cursorSegment (seen : List PathAccess) : ViewsFixture.Both :=
  let x := ReadCover.cursorAll seen
  let segment : Ev T → Ev T := fun
    | .formRef "a" _ => .formRef "a" (via "cur" [.segment "Segments<u64>" (.at 100)])
    | e => e
  { x with low := { x.low with prog := x.low.prog.map fun b =>
      { b with nodes := b.nodes.map fun n => { n with evs := n.evs.map segment } } } }

#eval expectEq "a segment passed as an argument: its length, another's, none"
  ([[rd (par "s" [.index "i", .measure "len"])], [rd (par "s" [.index "j", .measure "len"])], []].map fun seen =>
    refused (segmentPassed seen)) [false, true, true]
#eval expectEq "a segment formed through a reference a loop moves: its length, another's, the count, none"
  ([[rd (par "t" [.below 2 "cur", .index "i", .measure "len"])], [rd (par "t" [.below 2 "cur", .index "j", .measure "len"])],
    [rd (par "t" [.below 2 "cur", .measure "len"])], []].map fun seen => refused (cursorSegment seen))
  [false, true, true, true]

/-! ## The words a position lists -/

/-- The descriptor words `resolveAccesses` reads for a place of `main`, and those
`Loc.positionReads` lists for its locations. -/
def words (tc : TypeCells T) (p : RPlace T) : Option (List Nat × List Nat) := do
  let L : Lowered := { prog := [{
    locals := [("w", "Ring<u64>", .own), ("p", "Paged<u64>", .own), ("s", "Slots<u64>", .own),
      ("run", "Segments<u64>", .own)],
    nodes := [nd [retStatus 0] []] }] }
  let (c, st, _) ← nodeAt? tc L.prog L.pr 0 0
  let word := fun (q : RPlace T) => match q.steps.getLast? with
    | some (.measure w) => some w
    | _ => none
  return ((resolveAccesses oneRead c st p).filterMap fun a => a.place.bind word,
    ((resolve st p).flatMap (·.positionReads tc)).filterMap fun l => word l.known)

/- The list holds each word read but a length, which a page and a window part
read and the specification attributes to `len` itself [REF-4, WIN-2]. -/
#eval expectEq "words read and listed: a ring's element and last part, a slot, a page"
  ([at_ "w" [.index "Ring<u64>" 0], at_ "w" [.part "Ring<u64>" .last], at_ "s" [.index "Slots<u64>" 0],
    at_ "p" [.page "Paged<u64>" 0]].map (words cells))
  [some ([Layout.head, Layout.cap], [Layout.head, Layout.cap]),
    some ([Layout.len, Layout.head, Layout.cap], [Layout.head, Layout.cap]), some ([], []), some ([Layout.len], [])]
#eval expectEq "words read and listed: a segment, all of a run"
  ([at_ "run" [.segment "Segments<u64>" 0], at_ "run" [.segAll "Segments<u64>"]].map
    (words (OwnTesting.SegmentCall.table false)))
  [some ([Layout.bounds], [Layout.bounds]), some ([Layout.cap], [Layout.cap])]

/-! ## Several operations of one node, under the paths of the view -/

/-- `ReadCover.twoTakes` in both views: each take writes `r.last` and `r.len`
[OP-10]. -/
def takenTwice : ViewsFixture.Both where
  low := ReadCover.twoTakes
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"]], [2], []), step 3, done],
    fn 1 (bnd [refP "r" "Ring<u64>"] [ent .writes "r" []])
      [step 1 [wr (par "r" [.part .last]), wr (par "r" [.measure "len"])], step 2, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

/- Four writes, two of an element and two of the length. In the store before
the step `r.last` is not the second element taken; in the store before the
access it is. The reads are of `len`, `head` and `cap` twice. -/
#eval expectNone "two takes in one node" takenTwice.failures
#eval expectEq "two takes in one node: the writes and the reads under the view's paths"
  ((checkRun takenTwice.low).findings.take 3, ReadCover.accessesUnder takenTwice 0 true, ReadCover.accessesUnder takenTwice)
  ([], some (4, 3, 4), some (6, 2, 6))

/-- `f(r: &Ring<u64>, i: u64, j: u64) reads(r[i], r[j])`: one node reads both. -/
def readTwice : ViewsFixture.Both where
  low := { prog := [{
      locals := [("w", "Ring<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 3 4 1 [none, some (u 3), some (u 4), some (u 5)])))] [1],
        nd [.call 1 [.ref (B "w"), .own (lit (u 0)), .own (lit (u 1))] [] [] false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
      { params := [("r", "Ring<u64>", .ref), ("i", "u64", .own), ("j", "u64", .own)], locals := [("p", "Pair", .own)],
        row := [rowReads "r"], syms := [(.at 100, "i"), (.at 101, "j")],
        nodes := [
          nd [.init "p" (.agg false 0 [bare (via "r" [.index "Ring<u64>" (.at 100)]),
            bare (via "r" [.index "Ring<u64>" (.at 101)])])] [1],
          nd [.scopeExit [["p", "i", "j"]]] [2],
          nd [retUnit] []] }],
           facts := [(1, .ltLen (.at 100) (via "r")), (1, .ltLen (.at 101) (via "r"))] }
  prog := [
    fn 0 (bnd [] []) [step 1, (callTo 1 [.ref [own "w"], litArg, litArg "one"], [2], []), step 3, done],
    fn 1 (bnd [refP "r" "Ring<u64>", valP "i" "u64", valP "j" "u64"] [ent .reads "r" [.index "i"], ent .reads "r" [.index "j"]])
      [step 1 [rd (par "r" [.index "i"]), rd (par "r" [.index "j"])], step 2, done]]
  nodes := [[0, 1, 2, 3], [0, 1, 2]]

#eval expectNone "two elements read in one node" readTwice.failures
#eval expectEq "two elements read in one node: the reads under the view's paths"
  ((checkRun readTwice.low).findings.take 3, ReadCover.accessesUnder readTwice) ([], some (6, 2, 6))

/-! ## A write told as a read, and a guard under an empty row -/

#eval expectEq "a callee's write of a state, told as a read"
  ((ReadCover.stateWritten [rd (par "x")]).refusedBy, ReadCover.accessesUnder (ReadCover.stateWritten [rd (par "x")]) 0 true)
  (["accesses"], some (1, 0, 0))

/-- `ReadCover.guardedElement` with an empty row. -/
def guardUndeclared : ViewsFixture.Both :=
  let x := ReadCover.guardedElement elementRead
  { x with
    low := { x.low with prog := x.low.prog.map fun b => { b with row := [] } }
    prog := x.prog.map fun f => { f with boundary := { f.boundary with row := [] } } }

#eval expectEq "a guard's read of an element under an empty row" (ReadCover.rowVerdicts guardUndeclared) ([], false, ["EFF-2"])

end ReadCoverTesting
