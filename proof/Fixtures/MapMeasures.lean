import Whitefoot.TypingWalk
import Fixtures.MeasureReferences

/-!
# A key set's measures and the length of selected entries [PRE-1, MSR-1, REF-2]

A program may read by value or borrow `keys.len` and `keys.bytes` of a key set
and `entries^.len` of a selection of map entries. The number of selected
entries lies in the map's own table of numbers (`Layout.lengths`), so a
reference to it names one place, and it stays valid for as long as the key set
that selected the entries is not written. The programs that only read meet
every premise of the statements of part L4 and run realized (`coveredRun`);
the value each reads is checked beside it. The writes are refused by TYPE-2
alone.
-/

namespace MapMeasures

open Kernel OwnFixture OwnCounter MeasureReferences

/-- An empty key and the key of the bytes 0 and 255, whose `len` is 2 and
whose `bytes` is 37. -/
def twoKeys : Prelude.KeySet := ⟨5, 37, [[], [0, 255]]⟩
def oneKey : Prelude.KeySet := ⟨1, 9, [[97]]⟩

def some7 : Src T := .leaf (lit (.agg false 1 (.full (.int 8 false 7) .nil)))

/-- `keys.len` for 0 and `keys.bytes` for 1. -/
def word (i : Nat) : RPlace T := at_ "keys" [.measure i]
/-- `picked^.len`. -/
def count : RPlace T := via "picked" [.measure Layout.len]
/-- `picked^[0]`. -/
def firstEntry : RPlace T := via "picked" [.index "Entries<u8>" 0]
/-- `picked = &table[keys]`. -/
def pick : Ev T := .formEntries "picked" (B "table") (B "keys") 9
def borrow (p : RPlace T) : Ev T := .formRef "r" p
/-- `n = p`. -/
def store (p : RPlace T) : Ev T := .init "n" (.leaf (bare p))

def names : List (String × T × BindMode) :=
  [("table", "Map<u8>", .own), ("keys", "KeySet", .own), ("other", "KeySet", .own),
   ("picked", "Entries<u8>", .ref), ("n", "u64", .own), ("r", "u64", .ref), ("one", "Option<u8>", .ref)]

/-- A node of a statement, which ends with its releases unless a call does. -/
def stmt (evs : List (Ev T)) (next : Nat) : Node T :=
  match evs.getLast? with
  | some (.call ..) => nd evs [next]
  | _ => nd (evs ++ [.scopeExit []]) [next]

/-- An empty map and the key sets `keys` and `other`, then `steps`, a node
each from node 1. -/
def mapMain (keys : Prelude.KeySet) (steps : List (List (Ev T))) (others : List (Body T) := []) : Lowered :=
  { prog := { locals := names, syms := [(9, "keys")],
              nodes := [nd [.init "table" (.leaf (lit (.emptyMap 0))), .init "keys" (.leaf (lit keys.owned)),
                  .init "other" (.leaf (lit oneKey.owned))] [1]] ++
                (steps.zipIdx.map fun (evs, i) => stmt evs (i + 2)) ++
                [nd [.scopeExit [names.map (·.1)]] [steps.length + 2], nd [retStatus 0] []] } :: others }

/-- The number `n` holds in the entry frame where it is about to step at
node `j`. -/
def heldN (L : Lowered) (j : Nat) : Option Nat :=
  match rootFrame (checkRunUntil L (· == (0, j))).machine with
  | some (_, f) => ((checkRunUntil L (· == (0, j))).machine.store.root? (.binding f.act "n")).map natOf
  | none => none

/-- `fn(m, ks) { let picked = &m^[ks^]; let n = picked^.len; return n; }` -/
def counting : Body T :=
  { params := [("m", "Map<u8>", .ref), ("ks", "KeySet", .ref)], row := [rowReads "m", rowReads "ks"],
    locals := [("picked", "Entries<u8>", .ref), ("n", "u64", .own)], syms := [(9, "ks")], result := some "u64",
    nodes := [
      nd [.formEntries "picked" (via "m") (via "ks") 9] [1],
      nd [store count] [2],
      nd [.scopeExit [["picked"]]] [3],
      nd [.ret (some (.leaf (bare (B "n")))) none] []] }

/-- `es^.len` of an entries parameter. -/
def paramCount : RPlace T := via "es" [.measure Layout.len]

/-- `fn(es) { let n = es^.len; return n; }`, with the effect row `row`. -/
def size (row : List RowEntry := [rowReads "es" [.measure Layout.len]]) : Body T :=
  { params := [("es", "Entries<u8>", .ref)], row, locals := [("n", "u64", .own)], result := some "u64",
    nodes := [nd [store paramCount] [1], nd [.ret (some (.leaf (bare (B "n")))) none] []] }

/-- `fn(es) { let n = same(es^.len); return n; }`, where function 2 is `same`. -/
def sizePassed : Body T :=
  { size with nodes := [nd [.call 2 [.own (bare paramCount)] [] (some "n") false] [1],
      nd [.ret (some (.leaf (bare (B "n")))) none] []] }

/-- `fn(es) { let r = &es^.len; let n = r^; return n; }` -/
def sizeBorrowed : Body T :=
  { size with
    locals := [("n", "u64", .own), ("r", "u64", .ref)],
    nodes := [nd [borrow paramCount] [1], nd [store (via "r")] [2], nd [.scopeExit [["r"]]] [3],
      nd [.ret (some (.leaf (bare (B "n")))) none] []] }

/-- `fn(p: &u64) { return p^; }` -/
def fetch : Body T :=
  { params := [("p", "u64", .ref)], row := [rowReads "p"], result := some "u64",
    nodes := [nd [.ret (some (.leaf (bare (via "p")))) none] []] }

/-- A call of function 1 whose result `n` holds. -/
def ask (args : List (Arg T)) : Ev T := .call 1 args [] (some "n") false

/-- The programs with the statements that lead to `n`, the functions they
call and the number `n` then holds, by the key set `keys`. -/
def reads (keys : Prelude.KeySet) : List (String × List (List (Ev T)) × List (Body T) × Nat) :=
  let len := keys.keys.length
  [("keys.len by value", [[store (word 0)]], [], len),
   ("keys.bytes by value", [[store (word 1)]], [], keys.bytes),
   ("keys.len borrowed", [[borrow (word 0)], [store (via "r")]], [], len),
   ("keys.bytes borrowed", [[borrow (word 1)], [store (via "r")]], [], keys.bytes),
   ("keys.bytes passed as &u64", [[ask [.ref (word 1)]]], [fetch], keys.bytes),
   ("entries^.len by value", [[pick], [store count]], [], len),
   ("entries^.len stored and returned", [[ask [.ref (B "table"), .ref (B "keys")]]], [counting], len),
   ("entries^.len of a parameter stored and returned", [[pick], [ask [.ref (via "picked")]]], [size], len),
   ("entries^.len as an owned argument", [[pick], [ask [.own (bare count)]]], [same], len),
   ("entries^.len of a parameter as an owned argument", [[pick], [ask [.ref (via "picked")]]],
     [sizePassed, same], len),
   ("entries^.len borrowed", [[pick], [borrow count], [store (via "r")]], [], len),
   ("entries^.len of a parameter borrowed", [[pick], [ask [.ref (via "picked")]]], [sizeBorrowed], len),
   ("&entries^.len passed as &u64", [[pick], [ask [.ref count]]], [fetch], len),
   ("the reference passed as &u64", [[pick], [borrow count], [ask [.ref (via "r")]]], [fetch], len)]

/-- What a program that should be covered shows where it is not. -/
def missedCover (L : Lowered) : List String × List String × Option Nat × List Finding :=
  let r := checkRun L
  (rejectionsOf L, premisesMissed L, r.exit, r.findings.take 3)

#eval expectEq "programs that read a key set's measures or the length of selected entries"
  ([twoKeys, {}].flatMap fun keys => (reads keys).filterMap fun (n, steps, others, want) =>
    let L := mapMain keys steps others
    if coveredRun L && heldN L (steps.length + 1) == some want then none
    else some (n, missedCover L, heldN L (steps.length + 1)))
  []

/-! ## In a loop -/

/-- `r = &x`, then two rounds that each select the entries again, bind
`r = &picked^.len`, write the first entry and read `r^`; `n = r^` after the
loop. -/
def renewed (keys : Prelude.KeySet) : Lowered :=
  { prog := [{
      locals := names ++ [("x", "u64", .own), ("more", "bool", .own), ("again", "bool", .own)],
      syms := [(9, "keys")],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0))), .init "keys" (.leaf (lit keys.owned)),
          .init "other" (.leaf (lit oneKey.owned)), .init "x" (.leaf (lit (u 5))),
          .init "more" (.leaf (lit (bool true))), .init "again" (.leaf (lit (bool true)))] [1],
        nd [borrow (B "x")] [2],
        nd [.branch (B "more")] [3, 7],
        nd [pick] [4],
        nd [borrow count] [5],
        nd [.read (via "r")] [6],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .assign (B "again") (.leaf (lit (bool false))),
          .scopeExit [["picked"]]] [] (some 2),
        nd [store (via "r")] [8],
        nd [.scopeExit [(names.map (·.1)) ++ ["x", "more", "again"]]] [9],
        nd [retStatus 0] []] }] }

#eval expectEq "a length formed again in each round"
  ([twoKeys, {}].map fun keys => (coveredRun (renewed keys), missedCover (renewed keys), heldN (renewed keys) 8))
  [(true, ([], [], some 0, []), some 2), (true, ([], [], some 0, []), some 0)]

/-- `es` names entries of one map of a pair before a loop and of the other in
it. After the loop `r = &es^.len`, then `es^[0] = Some(7)`, then `n = r^`: one
cover describes the selection both are taken of. -/
def coveredSelection : Lowered :=
  { prog := [{
      locals := [("pair", "MapPair", .own), ("keys", "KeySet", .own), ("es", "Entries<u8>", .ref),
        ("more", "bool", .own), ("r", "u64", .ref), ("n", "u64", .own)],
      syms := [(8, "keys"), (9, "keys")],
      nodes := [
        nd [.init "pair" (.leaf (lit (strct [.emptyMap 0, .emptyMap 0]))),
          .init "keys" (.leaf (lit twoKeys.owned)), .init "more" (.leaf (lit (bool true)))] [1],
        nd [.formEntries "es" (at_ "pair" [.field 0]) (B "keys") 9] [2],
        nd [.branch (B "more")] [3, 5],
        nd [.formEntries "es" (at_ "pair" [.field 1]) (B "keys") 8] [4],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [borrow paramCount] [6],
        nd [.assign (via "es" [.index "Entries<u8>" 0]) some7, .scopeExit []] [7],
        nd [store (via "r")] [8],
        nd [.scopeExit [["pair", "keys", "es", "more", "r", "n"]]] [9],
        nd [retStatus 0] []] }] }

#guard coveredAt coveredSelection 0 5 "es" && coveredAt coveredSelection 0 6 "r"
#eval expectEq "a length and a written entry under one cover"
  (coveredRun coveredSelection, missedCover coveredSelection, heldN coveredSelection 8)
  (true, ([], [], some 0, []), some 2)

/-- `m` names one map of a pair before a loop and the other in it. After the
loop `es = &m^[keys]`, `r = &es^.len`, then `e`, then `n = r^`: one cover
describes the map, and the length and the entries each go on from it by the
selecting step. -/
def coveredMap (e : Ev T) (others : List (Body T) := []) : Lowered :=
  { prog := [{
      locals := [("pair", "MapPair", .own), ("keys", "KeySet", .own), ("m", "Map<u8>", .ref),
        ("es", "Entries<u8>", .ref), ("more", "bool", .own), ("r", "u64", .ref), ("n", "u64", .own)],
      syms := [(9, "keys")],
      nodes := [
        nd [.init "pair" (.leaf (lit (strct [.emptyMap 0, .emptyMap 0]))),
          .init "keys" (.leaf (lit twoKeys.owned)), .init "more" (.leaf (lit (bool true)))] [1],
        nd [.formRef "m" (at_ "pair" [.field 0])] [2],
        nd [.branch (B "more")] [3, 5],
        nd [.formRef "m" (at_ "pair" [.field 1])] [4],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [.formEntries "es" (via "m") (B "keys") 9] [6],
        nd [borrow paramCount] [7],
        stmt [e] 8,
        nd [store (via "r")] [9],
        nd [.scopeExit [["pair", "keys", "m", "es", "more", "r", "n"]]] [10],
        nd [retStatus 0] []] }] ++ others }

def entryOfMap : Lowered := coveredMap (.assign (via "es" [.index "Entries<u8>" 0]) some7)

#guard coveredAt entryOfMap 0 6 "es" && coveredAt entryOfMap 0 7 "r"
#eval expectEq "a length and a written entry of a map under one cover"
  (coveredRun entryOfMap, missedCover entryOfMap, heldN entryOfMap 9)
  (true, ([], [], some 0, []), some 2)

/-! ## What ends a reference to a length -/

/-- `r = &picked^.len`, then `e`, then `n = r^`. -/
def across (e : Ev T) : Lowered := mapMain twoKeys [[pick], [borrow count], [e], [store (via "r")]]

def writeSet (x : String) : Ev T := .assign (B x) (.leaf (lit oneKey.owned))

#eval expectEq "a length across a write of another key set and of a selected entry"
  ([writeSet "other", .assign firstEntry some7].map fun e =>
    (coveredRun (across e), missedCover (across e), heldN (across e) 5))
  [(true, ([], [], some 0, []), some 2), (true, ([], [], some 0, []), some 2)]
#eval expectEq "a length after a write of the key set that selected the entries"
  (rejectionsOf (across (writeSet "keys"))) ["REF-2 at node 4"]
#eval expectEq "a key set's length after a write of the set"
  (rejectionsOf (mapMain twoKeys [[borrow (word 0)], [writeSet "keys"], [store (via "r")]])) ["REF-2 at node 3"]

/-! ## A run written as a whole

A call whose row writes a run writes a proper prefix of the path of the run's
length and of each of its elements, which ends a reference to one [EFF-5,
REF-2]. A reference to the run itself stays valid. -/

/-- `fn(es) writes(es) { }`, `es` a reference to a run of the type `t`. -/
def writesRun (t : T) : Body T :=
  { params := [("es", t, .ref)], row := [rowWrites "es"], nodes := [nd [.scopeExit []] [1], nd [retUnit] []] }

def fill (x : String) : Ev T := .call 1 [.ref (via x)] [via x] none false

/-- Through `view = &bytes[lo..hi]`: `one = &view^[0]`, or `one = &bytes[0]`
beside it, then a call that writes `view`, then a read of `p`. -/
def rangeWritten (one : RPlace T) (p : RPlace T) : Lowered :=
  { prog := [{
      locals := [("bytes", "Array<u8>", .own), ("view", "Range<u8>", .ref), ("one", "u8", .ref)],
      nodes := [
        nd [.init "bytes" (.leaf (lit (full [.int 8 false 7, .int 8 false 97])))] [1],
        nd [.formRange "view" (B "bytes") 0 2] [2],
        nd [.formRef "one" one] [3],
        nd [fill "view"] [4],
        nd [.read p] [5],
        nd [.scopeExit [["bytes", "view", "one"]]] [6],
        nd [retStatus 0] []] }, writesRun "Range<u8>"],
    facts := [(0, .le 0 2), (0, .leLen 2 (B "bytes")), (0, .ltLen 0 (B "bytes"))] }

#eval expectEq "what a call that writes a run ends"
  ([("the entries' length", mapMain twoKeys [[pick], [borrow count], [fill "picked"], [store (via "r")]]),
    ("one entry", mapMain twoKeys [[pick], [.formRef "one" firstEntry], [fill "picked"], [.read (via "one")]]),
    ("the entries", mapMain twoKeys [[pick], [fill "picked"], [store count]])].map fun (n, L) =>
      (n, rejectionsOf { L with prog := L.prog ++ [writesRun "Entries<u8>"] }))
  [("the entries' length", ["REF-2 at node 4"]), ("one entry", ["REF-2 at node 4"]), ("the entries", [])]
#eval expectEq "a length under a cover of the map after a call that writes the entries"
  (rejectionsOf (coveredMap (fill "es") [writesRun "Entries<u8>"])) ["REF-2 at node 8"]
#eval expectEq "what a call that writes an ordinary range ends"
  [rejectionsOf (rangeWritten (via "view" [.index "Range<u8>" 0]) (via "one")),
    rejectionsOf (rangeWritten (at_ "bytes" [.index "Array<u8>" 0]) (via "one")),
    rejectionsOf (rangeWritten (at_ "bytes" [.index "Array<u8>" 0]) (via "view" [.index "Range<u8>" 0]))]
  [["REF-2 at node 4"], ["REF-2 at node 4"], []]

/-- Whether the judgment, told nothing of any offset, may take the run `w` of
a storage of segments for a proper prefix of `t`. -/
def segmentsAbove (w t : List (StepR T)) : Bool :=
  mayProperPrefix segCells (fun _ => false) (.path (at_ "w" w)) (.path (at_ "w" t))

/-- Every segment, a range of all their elements, one segment, a range in it,
an element of it and an element reached through every segment. -/
def segmentRuns : List (List (StepR T)) :=
  [[.segAll "Slots<u64>"], [.segAll "Slots<u64>", .range "Range<u64>" 0 1], [.segment "Slots<u64>" 0],
   [.segment "Slots<u64>" 0, .range "Range<u64>" 0 1], [.segment "Slots<u64>" 0, .index "Range<u64>" 0],
   [.segAll "Slots<u64>", .index "Range<u64>" 0]]

-- A run of all elements is above a segment, that above a range in it, and each
-- of these above every element, however the element is reached; nothing is
-- above itself or the other way round. The compiler keeps a reference to an
-- element reached through every segment across a write of one segment or of a
-- range in it; the element may lie in that segment, so REF-2, judged
-- conservatively, ends it.
#guard (segmentRuns.map fun w => segmentRuns.map (segmentsAbove w)) ==
  [[false, false, true, true, true, true], [false, false, true, true, true, true],
   [false, false, false, true, true, true], [false, false, false, false, true, true],
   List.replicate 6 false, List.replicate 6 false]

/-! ## Written -/

#eval expectEq "writes through a reference to a length: what the judgment says and the form"
  (([("keys.len", [[borrow (word 0)], [writeR]], 2), ("keys.bytes", [[borrow (word 1)], [writeR]], 2),
     ("entries^.len", [[pick], [borrow count], [writeR]], 3)] : List (String × List (List (Ev T)) × Nat)).filterMap
    fun (n, steps, j) =>
      if writesWordAt (mapMain twoKeys steps) [j] then none else some (n, rejectionsOf (mapMain twoKeys steps)))
  []

/-! ## Rows that depart from the program -/

/-- `n = picked^.len` at node 2, whose row stores 1. -/
def wrongNumber : Lowered :=
  { mapMain twoKeys [[pick], [store count]] with patch := [((0, 2), patchRow (fun _ _ => .owned (u 1)) id)] }
#guard firstUnrealized wrongNumber == some "function 0 node 2: what it writes"

/-- `r = &picked^.len` at node 2, whose row forms the place of another number. -/
def wrongPlace : Lowered :=
  { mapMain twoKeys [[pick], [borrow count], [store (via "r")]] with
    patch := [((0, 2), patchRow (fun p h => match p.root, h with
      | .binding act _, .ref _ ks => .ref ((Place.binding act "table").below [Layout.lengths, 1]) ks
      | _, h => h) id)] }
#guard (firstUnrealized wrongPlace).isSome

/-- Whether the effect row of a function that reads `es^.len` covers it. -/
def sizeWith (row : List RowEntry) : List String :=
  premisesMissed (mapMain twoKeys [[pick], [ask [.ref (via "picked")]]] [size row])
#guard sizeWith [] == ["rowsCover"]
#guard sizeWith [rowReads "es" [.measure Layout.len]] == []

/-! ## The map's table of numbers and page captures -/

/-- A map holds at `n` the number `n` and fits its type whatever its entries
hold. No other number can be put there, and with none there the map does not
fit. -/
def tableUntouched : Bool :=
  let entry := [Layout.slots, Sparse.index [97]]
  match (Owned.emptyMap 0).setAt entry (some (.agg false 1 (.full (.int 8 false 7) .nil))) with
  | some m => fitsTy cells "Map<u8>" m && m.at? [Layout.lengths, 3] == some (u 3) &&
      m.setAt [Layout.lengths, 3] (some (u 4)) == none &&
      ((m.setAt [Layout.lengths, 3] none).any fun bad => !fitsTy cells "Map<u8>" bad)
  | none => false
#guard tableUntouched

/-- A page captured before an end take still matches the present page, and a
selection of entries matches only all of its entries. -/
def capturedShorter (base : RunBase) : Bool :=
  let q : Place := base.toPlace
  Sel.matchesCapture (.elems base [q.below [Layout.slots, 0], q.below [Layout.slots, 1]])
    ([.page "Paged<u64>" 0] : List (StepR T)) [q.below [Layout.slots, 0]] (some base)
#guard capturedShorter (Place.mk (.constant "w") []).run
#guard !capturedShorter (Place.mk (.constant "w") []).keyedBase

/-! ## The construct rows -/

private def leaf (s : String) : Tree := .leaf { shape := .punct, text := s, start := 0, stop := 0 }

/-- `x^.len` as a place's tree. -/
def lenTree (x : String) : Tree :=
  .node "place" [.node "pbase" [leaf x], .node "pstep" [leaf "^"], .node "pstep" [leaf ".", leaf "len"]]

private def measuredParams (kind : MeasureRead) : RowParams :=
  { operation := fun _ _ _ => .error "none", callee := fun _ _ => .unresolved "none", release := fun _ _ _ => [],
    step := fun _ _ => none, outcome := fun _ _ => .error "none", measure := fun _ _ => some kind }

/-- What an atom gives on `st`, and its row's accesses before the write that
keeps the value. A length in the atom is one of the reference variable `x` and
the kind `kind`. -/
def atomRow (kind : MeasureRead) (act : ActId) (st : Store) (x : String) (atom : Tree) :
    Option (Option Held × List Access) :=
  let row : Row Unit := withAtom (measuredParams kind) default act [(x, x)] 20 atom fun h =>
    .write (.binding act "n") h (.finish (.goto ()))
  match execRow {} row st [] with
  | .ok s es _ => some (s.root? (.binding act "n"), (RowEvent.accesses es).dropLast)
  | .stuck _ => none

private def act : ActId := ([], 0)
private def map : Place := .binding act "table"
private def keysPlace : Place := .binding act "keys"
private def entriesPlace : Place := .binding act "entries"

/-- What an atom of `entries^.len` gives on a store whose `entries` selects two
entries, and the places its row reads. -/
private def atomGives (atom : Tree) : Option (Option Held × List Place) :=
  let st : Store := { acts := [act], roots := [(map.root, .owned (.emptyMap 0)), (keysPlace.root, .owned twoKeys.owned),
    (entriesPlace.root, .range map.keyedBase [map.entry [], map.entry [0, 255]] [keysPlace])] }
  (atomRow .entries act st "entries" atom).map fun (h, as) =>
    (h, (as.filter (·.kind == .read)).map (·.place))

#guard atomGives (.node "atom" [lenTree "entries"]) ==
  some (some (.owned (u 2)), [entriesPlace, map.below [Layout.lengths, 2]])
#guard atomGives (.node "atom" [.node "borrow_expr" [leaf "&", lenTree "entries"]]) ==
  some (some (.ref (map.below [Layout.lengths, 2]) [keysPlace]), [entriesPlace])

/-- The kind the typing walk gives such an atom, whose length is one of the kind
`kind`, where its reads give the kinds of a tape, or how the walk ends. -/
private def atomKind (kind : MeasureRead) (atom : Tree) (tape : Tape T) : Option (Kind T) ⊕ TypeWalkEnd :=
  let types : SourceTypes T :=
    { literal := fun _ => none, truth := "bool", row := fun _ _ _ => none, construction := fun _ => none,
      runs := fun _ _ => none }
  match StateT.run (Walk.atom types cells (measuredParams kind) default [("entries", "entries")] 20 atom) tape with
  | .ok (κ, []) => .inl (some κ)
  | .ok _ => .inl none
  | .error e => .inr e

#guard atomKind .entries (.node "atom" [lenTree "entries"]) [some (.run true), some (.value "u64")] ==
  .inl (some (.value "u64"))
#guard atomKind .entries (.node "atom" [.node "borrow_expr" [leaf "&", lenTree "entries"]]) [some (.run true)] ==
  .inl (some .ref)
-- No place holds the number of a run of consecutive elements, and the row that
-- reads one stops at it.
#guard atomKind .entries (.node "atom" [lenTree "entries"]) [some (.run false), some (.value "u64")] == .inr .fault
#guard atomKind .entries (.node "atom" [.node "borrow_expr" [leaf "&", lenTree "entries"]]) [some (.run false)] ==
  .inr .fault
-- The length a range reference keeps comes with the one read of the reference.
#guard atomKind .elements (.node "atom" [lenTree "entries"]) [some (.run false)] == .inl (some (.value "u64"))

end MapMeasures
