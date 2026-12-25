import Fixtures.MeasureReferences

/-!
# The length of selected entries against the draft's own rules and cases

The references are the draft (`spec/next/`) and its conformance cases, named
at each program. A reference to `entries^.len` ends as any reference to a
place below `entries^` does [REF-2], is an argument like any other [EFF-5,
FN-10], carries the key sets that selected the entries [PRE-1], and is never
written through [TYPE-2]. `Fixtures/MapMeasures.lean` has the plain programs;
these go through calls, joins, loops, an object's state and a map in a map.
-/

namespace MapMeasuresTesting

open Kernel OwnFixture OwnCounter MeasureReferences

def twoKeys : Prelude.KeySet := ⟨5, 37, [[], [0, 255]]⟩
def oneKey : Prelude.KeySet := ⟨1, 9, [[97]]⟩
def some7 : Src T := .leaf (lit (.agg false 1 (.full (.int 8 false 7) .nil)))
def entriesTy : T := "Entries<u8>"

def lenOf (x : String) : RPlace T := via x [.measure Layout.len]
def entryOf (x : String) : RPlace T := via x [.index entriesTy 0]
def word (i : Nat) : RPlace T := at_ "keys" [.measure i]
def pick : Ev T := .formEntries "picked" (B "table") (B "keys") 9
def borrow (p : RPlace T) : Ev T := .formRef "r" p
def store (p : RPlace T) : Ev T := .init "n" (.leaf (bare p))
def writeSet (x : String) : Ev T := .assign (B x) (.leaf (lit oneKey.owned))

def names : List (String × T × BindMode) :=
  [("table", "Map<u8>", .own), ("keys", "KeySet", .own), ("other", "KeySet", .own), ("x", "u64", .own),
   ("c", "bool", .own), ("more", "bool", .own), ("again", "bool", .own), ("taken", "KeySet", .own),
   ("bytes", "Array<u8>", .own), ("k", "Range<u8>", .ref),
   ("picked", entriesTy, .ref), ("n", "u64", .own), ("r", "u64", .ref)]

/-- An empty map, `keys` of two keys, `other` of one key, and `x` holding 5. -/
def first (c : Bool := true) : List (Ev T) :=
  [.init "table" (.leaf (lit (.emptyMap 0))), .init "keys" (.leaf (lit twoKeys.owned)),
   .init "other" (.leaf (lit oneKey.owned)), .init "x" (.leaf (lit (u 5))), .init "c" (.leaf (lit (bool c))),
   .init "more" (.leaf (lit (bool true))), .init "again" (.leaf (lit (bool true))),
   .init "bytes" (.leaf (lit (full [.int 8 false 7, .int 8 false 97])))]

/-- A node of a statement, which ends with its releases unless a call does. -/
def stmt (evs : List (Ev T)) (next : Nat) : Node T :=
  match evs.getLast? with
  | some (.call ..) | some (.update ..) => nd evs [next]
  | _ => nd (evs ++ [.scopeExit []]) [next]

/-- `first`, then `steps`, a node each from node 1. -/
def line (steps : List (List (Ev T))) (others : List (Body T) := []) (facts : List (Nat × Query T) := [])
    (scope : List String := names.map (·.1)) : Lowered :=
  { prog := { locals := names, syms := [(9, "keys"), (5, "k")],
              nodes := [nd first [1]] ++ (steps.zipIdx.map fun (evs, i) => stmt evs (i + 2)) ++
                [nd [.scopeExit [scope]] [steps.length + 2], nd [retStatus 0] []] } :: others,
    facts }

/-- The number `n` holds in the entry frame where it is about to step at
node `j`. -/
def heldN (L : Lowered) (j : Nat) : Option Nat :=
  match rootFrame (checkRunUntil L (· == (0, j))).machine with
  | some (_, f) => ((checkRunUntil L (· == (0, j))).machine.store.root? (.binding f.act "n")).map natOf
  | none => none

/-- What a program that should be covered, with `n` holding `want` at node
`j`, shows where it is not. -/
def uncovered (ps : List (String × Lowered × Nat × Nat)) :
    List (String × List String × List String × Option Nat × List Finding × Option Nat) :=
  ps.filterMap fun (name, L, j, want) =>
    if coveredRun L && heldN L j == some want then none else
      let r := checkRun L
      some (name, rejectionsOf L, premisesMissed L, r.exit, r.findings.take 3, heldN L j)

/-- The programs whose rejections are not `want`. -/
def misjudged (ps : List (String × Lowered × List String)) : List (String × List String) :=
  ps.filterMap fun (name, L, want) => if rejectionsOf L == want then none else some (name, rejectionsOf L)

/-! ## Functions -/

def retN : Node T := nd [.ret (some (.leaf (bare (B "n")))) none] []

/-- `fn(es) writes(es) { es^[0] = Some(7); }` -/
def fill : Body T :=
  { params := [("es", entriesTy, .ref)], row := [rowWrites "es"],
    nodes := [nd [.assign (entryOf "es") some7, .scopeExit []] [1], nd [retUnit] []] }

/-- `fn(m) writes(m) { m^ = map_new(); }`, what `map_clear` declares. -/
def clear : Body T :=
  { params := [("m", "Map<u8>", .ref)], row := [rowWrites "m"],
    nodes := [nd [.assign (via "m") (.leaf (lit (.emptyMap 0))), .scopeExit []] [1], nd [retUnit] []] }

/-- `fn(p: &u64) reads(p) { return p^; }` -/
def fetch : Body T :=
  { params := [("p", "u64", .ref)], row := [rowReads "p"], result := some "u64",
    nodes := [nd [.ret (some (.leaf (bare (via "p")))) none] []] }

/-- `fn(q: &u64) reads(q) { let n = fetch(q); return n; }`, `fetch` being
function 2. -/
def relay : Body T :=
  { params := [("q", "u64", .ref)], row := [rowReads "q"], locals := [("n", "u64", .own)], result := some "u64",
    nodes := [nd [.call 2 [.ref (via "q")] [] (some "n") false] [1], retN] }

/-- `fn(p: &u64, y) reads(p), writes(y) { let n = p^; y^ = value; return n; }` -/
def beside (t : T) (target : List (StepR T)) (value : Src T) : Body T :=
  { params := [("p", "u64", .ref), ("y", t, .ref)], row := [rowReads "p", rowWrites "y"],
    locals := [("n", "u64", .own)], result := some "u64",
    nodes := [nd [store (via "p")] [1], nd [.assign (via "y" target) value, .scopeExit []] [2], retN] }

/-- `fn(es, e) reads(es.len), writes(e) { let n = es^.len; e^ = Some(7); return n; }` -/
def lengthBesideEntry : Body T :=
  { params := [("es", entriesTy, .ref), ("e", "Option<u8>", .ref)],
    row := [rowReads "es" [.measure Layout.len], rowWrites "e"], locals := [("n", "u64", .own)], result := some "u64",
    nodes := [nd [store (lenOf "es")] [1], nd [.assign (via "e") some7, .scopeExit []] [2], retN] }

def ask (args : List (Arg T)) (writes : List (RPlace T) := []) : Ev T := .call 1 args writes (some "n") false

/-! ## What ends the reference [REF-2] -/

/-- `r = &picked^.len`, then `e`, then `n = r^`. -/
def across (e : List (Ev T)) (others : List (Body T) := []) (scope : List String := names.map (·.1)) : Lowered :=
  line [[pick], [borrow (lenOf "picked")], e, [store (via "r")]] others [] scope

/-- `fill(picked)`, whose row writes `es`. -/
def fillPicked : List (Ev T) := [.call 1 [.ref (via "picked")] [via "picked"] none false]

-- The substituted write is of `table[keys]`, a proper prefix of the path
-- `table[keys].len` of `r`, which it ends [REF-2, EFF-5 clause 3]. The
-- compiler orders the two so too (`storage_depth` in `compiler/src/semantic/places.rs`).
#eval expectEq "a length after a call whose row writes the selected entries"
  (misjudged [("fill(picked)", across fillPicked [fill], ["REF-2 at node 4"])]) []

/-- `fn(es) writes(es) { let r = &es^.len; fill(es); let n = r^; ... }` -/
def fillParam : Lowered :=
  { prog := [
      { params := [("es", entriesTy, .ref)], row := [rowWrites "es"],
        locals := [("r", "u64", .ref), ("n", "u64", .own)],
        nodes := [nd [borrow (lenOf "es")] [1], nd [.call 1 [.ref (via "es")] [via "es"] none false] [2],
          nd [store (via "r")] [3], nd [.scopeExit [["r"], ["n"]]] [4], nd [retUnit] []] },
      fill] }

/-- `es` names entries of one map of a pair before a loop and of the other in
it. After the loop `r = &es^.len`, then `fill(es)`, then `n = r^`: a cover
describes both references. -/
def fillCovered : Lowered :=
  { prog := [{
      locals := [("pair", "MapPair", .own), ("keys", "KeySet", .own), ("es", entriesTy, .ref),
        ("more", "bool", .own), ("r", "u64", .ref), ("n", "u64", .own)],
      syms := [(8, "keys"), (9, "keys")],
      nodes := [
        nd [.init "pair" (.leaf (lit (strct [.emptyMap 0, .emptyMap 0]))), .init "keys" (.leaf (lit twoKeys.owned)),
          .init "more" (.leaf (lit (bool true)))] [1],
        nd [.formEntries "es" (at_ "pair" [.field 0]) (B "keys") 9] [2],
        nd [.branch (B "more")] [3, 5],
        nd [.formEntries "es" (at_ "pair" [.field 1]) (B "keys") 8] [4],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [borrow (lenOf "es")] [6],
        nd [.call 1 [.ref (via "es")] [via "es"] none false] [7],
        nd [store (via "r")] [8],
        nd [.scopeExit [["pair", "keys", "es", "more", "r", "n"]]] [9],
        nd [retStatus 0] []] }, fill] }

-- The controls: the same call where a cover describes the entries and where
-- they are a parameter, a write of the whole map
-- (`share-neg-map-clear-invalidates-entries`), a move of the key set, and its
-- scope's end (`ref2-neg-entries-length-after-its-key-set-leaves-scope`).
#eval expectEq "events that end a length"
  (misjudged [("fill(es) of a parameter", fillParam, ["REF-2 at node 2"]),
    ("fill(es) under a cover", fillCovered, ["REF-2 at node 7"]),
    ("clear(&table)", across [.call 1 [.ref (B "table")] [B "table"] none false] [clear], ["REF-2 at node 4"]),
    ("move keys", across [.init "taken" (.leaf (mv (B "keys")))], ["REF-2 at node 4"]),
    ("keys leave scope", across [.scopeExit [["keys"]]] [] ((names.map (·.1)).filter (· != "keys")),
      ["REF-2 at node 4"])]) []

/-- `share2-pos-entries-length-after-a-write-through-one-key`:
`table[k^] = Some(7)` while `r` is held. -/
def throughOneKey : Lowered :=
  line [[.formRange "k" (B "bytes") 1 2], [pick], [borrow (lenOf "picked")], [.assign (at_ "table" [.key 5]) some7],
    [store (via "r")]] [] [(0, .le 1 2), (0, .leLen 2 (B "bytes"))]

#eval expectEq "a length across a write through one key" (uncovered [("one key", throughOneKey, 6, 2)]) []

/-! ## In calls [EFF-5, FN-10] -/

/-- `fn(m, length, more) { if more { keys = ...; fresh = &m^[keys]; return
walk(m, &fresh^.len, false); } return length^; }`, the self call of
`share2-pos-entries-length-over-a-local-set-through-self-call-one-object`. -/
def walk : Body T :=
  { params := [("m", "Map<u8>", .ref), ("length", "u64", .ref), ("more", "bool", .own)],
    row := [rowReads "m", rowReads "length"], syms := [(9, "keys")], result := some "u64",
    locals := [("keys", "KeySet", .own), ("fresh", entriesTy, .ref), ("n", "u64", .own)],
    nodes := [
      nd [.branch (B "more")] [1, 6],
      nd [.init "keys" (.leaf (lit twoKeys.owned))] [2],
      nd [.formEntries "fresh" (via "m") (B "keys") 9] [3],
      nd [.call 1 [.ref (via "m"), .ref (lenOf "fresh"), .own (lit (bool false))] [] (some "n") false] [4],
      nd [.scopeExit [["keys", "fresh"]]] [5],
      retN,
      nd [.ret (some (.leaf (bare (via "length")))) none] []] }

/-- `fn(es, length, more) { if more { musttail self(es, &es^.len, false); }
return length^; }` -/
def tail : Body T :=
  { params := [("es", entriesTy, .ref), ("length", "u64", .ref), ("more", "bool", .own)],
    row := [rowReads "es", rowReads "length"], result := some "u64",
    nodes := [
      nd [.branch (B "more")] [1, 3],
      nd [.call 1 [.ref (via "es"), .ref (lenOf "es"), .own (lit (bool false))] [] none true,
        .scopeExit [["es", "length", "more"]]] [2],
      nd [.transfer 1 3] [],
      nd [.ret (some (.leaf (bare (via "length")))) none] []] }

/-- `share2-pos-entries-length-reference-across-loop-rounds-one-object`,
which returns the length bound in the last round: `second`'s. -/
def rounds : Body T :=
  { params := [("m", "Map<u8>", .ref), ("first", "KeySet", .ref), ("second", "KeySet", .ref)],
    row := [rowReads "m", rowReads "first", rowReads "second"], syms := [(8, "first"), (9, "chosen")],
    locals := [("chosen", "KeySet", .ref), ("before", entriesTy, .ref), ("fresh", entriesTy, .ref),
      ("length", "u64", .ref), ("seen", "u64", .own), ("more", "bool", .own), ("again", "bool", .own)],
    result := some "u64",
    nodes := [
      nd [.formRef "chosen" (via "first")] [1],
      nd [.formEntries "before" (via "m") (via "first") 8] [2],
      nd [.formRef "length" (lenOf "before")] [3],
      nd [.init "seen" (.leaf (lit (u 0))), .init "more" (.leaf (lit (bool true))),
        .init "again" (.leaf (lit (bool true)))] [4],
      nd [.branch (B "more")] [5, 9],
      nd [.formEntries "fresh" (via "m") (via "chosen") 9] [6],
      nd [.assign (B "seen") (.leaf (bare (via "length"))), .scopeExit []] [7],
      nd [.formRef "length" (lenOf "fresh"), .formRef "chosen" (via "second")] [8],
      nd [.assign (B "more") (.leaf (bare (B "again"))), .assign (B "again") (.leaf (lit (bool false))),
        .scopeExit [["fresh"]]] [] (some 4),
      nd [.ret (some (.leaf (bare (via "length")))) none] []] }

#eval expectEq "a length passed on, over calls and rounds"
  (uncovered [
    ("through two calls", line [[pick], [ask [.ref (lenOf "picked")]]] [relay, fetch], 3, 2),
    ("keys.bytes through two calls", line [[ask [.ref (word 1)]]] [relay, fetch], 2, 37),
    ("a self call over a local key set",
      line [[ask [.ref (B "table"), .ref (B "x"), .own (lit (bool true))]]] [walk], 2, 2),
    ("a self-tail call", line [[pick], [ask [.ref (via "picked"), .ref (B "x"), .own (lit (bool true))]]] [tail], 3, 2),
    ("rounds over two key sets",
      line [[ask [.ref (B "table"), .ref (B "keys"), .ref (B "other")]]] [rounds], 2, 1)]) []

-- `eff5-pos-entries-length-by-value-beside-the-written-key-set`, and a length
-- beside a written entry of the same selection, which are apart [OWN-7].
#eval expectEq "a length beside what the same call writes"
  (uncovered [
    ("by value beside the written key set",
      line [[pick], [ask [.own (bare (lenOf "picked")), .ref (B "keys")] [B "keys"]]]
        [{ params := [("count", "u64", .own), ("ks", "KeySet", .ref)], row := [rowWrites "ks"], result := some "u64",
           nodes := [nd [.assign (via "ks") (.leaf (lit oneKey.owned)), .scopeExit []] [1],
             nd [.ret (some (.leaf (bare (B "count")))) none] []] }], 3, 2),
    ("&picked^.len beside &picked^[0]",
      line [[pick], [ask [.ref (lenOf "picked"), .ref (entryOf "picked")] [entryOf "picked"]]]
        [beside "Option<u8>" [] some7], 3, 2),
    ("picked beside &picked^[0]",
      line [[pick], [ask [.ref (via "picked"), .ref (entryOf "picked")] [entryOf "picked"]]] [lengthBesideEntry], 3, 2)])
  []

/-- The call conditions a program with `picked` and one call misses. -/
def callMisses (e : Ev T) (f : Body T) : List String := premisesMissed (line [[pick], [e]] [f])

-- The length lies below the entries, and its reference depends on the key set
-- (`eff5-neg-key-set-replaced-beside-a-length-read`, `...-released-...`).
#eval expectEq "a length beside a write of the entries or of the key set"
  [callMisses (ask [.ref (lenOf "picked"), .ref (via "picked")] [via "picked"])
      (beside entriesTy [.index entriesTy 0] some7),
    callMisses (ask [.ref (lenOf "picked"), .ref (B "keys")] [B "keys"])
      (beside "KeySet" [] (.leaf (lit oneKey.owned))),
    callMisses (ask [.ref (lenOf "picked"), .own (mv (B "keys"))])
      { params := [("p", "u64", .ref), ("ks", "KeySet", .own)], row := [rowReads "p"], locals := [("n", "u64", .own)],
        result := some "u64", nodes := [nd [store (via "p")] [1], nd [.scopeExit [["ks"]]] [2], retN] }]
  (List.replicate 3 ["refArgsApart"])

/-! ## Effect rows [EFF-2] -/

/-- `fn(ks: &KeySet) { let r = &ks^.len; let n = r^; return n; }` and the same
of `es^.len`, with the effect row `row`. -/
def readsThrough (x : String) (t : T) (row : List RowEntry) : Lowered :=
  line [[pick], [ask [.ref (if x == "ks" then B "keys" else via "picked")]]]
    [{ params := [(x, t, .ref)], row, locals := [("n", "u64", .own), ("r", "u64", .ref)], result := some "u64",
       nodes := [nd [borrow (lenOf x)] [1], nd [store (via "r")] [2], nd [.scopeExit [["r"]]] [3], retN] }]

#eval expectEq "a length read through a reference in the row"
  (uncovered [("ks^.len", readsThrough "ks" "KeySet" [rowReads "ks" [.measure Layout.len]], 3, 2),
    ("es^.len", readsThrough "es" entriesTy [rowReads "es" [.measure Layout.len]], 3, 2)]) []
#eval expectEq "a length read through a reference left out of the row"
  [premisesMissed (readsThrough "ks" "KeySet" [rowReads "ks" [.measure 1]]),
    premisesMissed (readsThrough "es" entriesTy [])]
  [["rowsCover"], ["rowsCover"]]

/-! ## Joined with an ordinary `u64` [REF-1, TYPE-2] -/

/-- `r` is `&x` or `&picked^.len` by `c`, then `e`, then `n = r^`. -/
def joined (c : Bool) (e : List (Ev T)) : Lowered :=
  { prog := [{
      locals := names,
      syms := [(9, "keys")],
      nodes := [
        nd (first c) [1], nd [pick] [2], nd [.branch (B "c")] [3, 4],
        nd [borrow (B "x")] [5], nd [borrow (lenOf "picked")] [5],
        stmt e 6, nd [store (via "r")] [7],
        nd [.scopeExit [names.map (·.1)]] [8], nd [retStatus 0] []] }] }

/-- `r = &x`, then two rounds of `e`, a selection and `r = &picked^.len`; then
`after` and `n = r^`. -/
def looped (e after : List (Ev T)) : Lowered :=
  { prog := [{
      locals := names,
      syms := [(9, "keys")],
      nodes := [
        nd first [1], nd [borrow (B "x")] [2], nd [.branch (B "more")] [3, 7],
        stmt e 4, nd [pick] [5], nd [borrow (lenOf "picked")] [6],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .assign (B "again") (.leaf (lit (bool false))),
          .scopeExit [["picked"]]] [] (some 2),
        stmt after 8, nd [store (via "r")] [9],
        nd [.scopeExit [names.map (·.1)]] [10], nd [retStatus 0] []] }] }

def look : List (Ev T) := [.read (via "r")]

#eval expectEq "a length joined with an ordinary number and read"
  (uncovered [("chosen, the number", joined true look, 7, 5), ("chosen, the length", joined false look, 7, 2),
    ("chosen, across a written entry", joined false [.assign (entryOf "picked") some7], 7, 2),
    ("carried by a loop", looped look look, 9, 2)]) []

-- The last three: `ref2-neg-entries-length-after-its-key-set-is-written-in-the-next-round`,
-- `...-is-moved-after-the-loop`, and TYPE-2 through a loop's description.
#eval expectEq "a length joined with an ordinary number and ended or written"
  (misjudged [("chosen, written", joined true [writeR], ["TYPE-2 at node 5"]),
    ("chosen, the key set written", joined true [writeSet "keys"], ["REF-2 at node 6"]),
    ("the key set written in the next round", looped ([writeSet "keys"] ++ look) look, ["REF-2 at node 3"]),
    ("the key set moved after the loop", looped look [.init "taken" (.leaf (mv (B "keys")))], ["REF-2 at node 8"]),
    ("written after the loop", looped look [writeR], ["TYPE-2 at node 7"])]) []

/-! ## Every kind of write [TYPE-2] -/

/-- The writes through `r`: an exchange, an update and a call of a writer. -/
def writers : List (Ev T × List (Body T)) :=
  [(.swap (B "x") (via "r"), []), (.update (via "r") 1 [] [], [same]),
   (.call 1 [.ref (via "r")] [via "r"] none false, [writesParam])]

#eval expectEq "writes of a length by an exchange, an update and a call, and with no reference"
  (([word 0, word 1, lenOf "picked"].flatMap fun p =>
      (writers.map fun (e, fs) => (line [[pick], [borrow p], [e]] fs, 3)) ++
        [(line [[pick], [.assign p (.leaf (lit (u 1)))]], 2)]).zipIdx.filterMap fun ((L, j), i) =>
    if writesWordAt L [j] then none else some (i, rejectionsOf L)) []

/-! ## In the state of a shared object and in a map in a map -/

/-- An atomic statement over a shared map: `picked = &t^[keys]`, `r =
&picked^.len`, `picked^[0] = Some(7)`, `n = r^`; `late` reads `r` after the
statement's end instead [SHARE-3]. -/
def inState (late : Bool) : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Map<u8>>", .own), ("keys", "KeySet", .own), ("t", "Map<u8>", .ref),
        ("picked", entriesTy, .ref), ("r", "u64", .ref), ("n", "u64", .own)],
      syms := [(9, "keys")],
      nodes := [
        nd [.share "h" (.leaf (lit (.emptyMap 0))) "Map<u8>"] [1],
        nd [.init "keys" (.leaf (lit twoKeys.owned))] [2],
        nd [.atomicBegin "t" (B "h") []] [3],
        nd [.formEntries "picked" (via "t") (B "keys") 9] [4],
        nd [borrow (lenOf "picked")] [5],
        nd [.assign (entryOf "picked") some7, .scopeExit []] [6]] ++
        (if late then [nd [.atomicEnd "t"] [7], nd [store (via "r")] [8], nd [.scopeExit [["picked", "r"]]] [9]]
         else [nd [store (via "r")] [7], nd [.scopeExit [["picked", "r"]]] [8], nd [.atomicEnd "t"] [9]]) ++ [
        nd [.scopeExit [["t"]]] [10],
        nd [.scopeExit [["h", "keys", "n"]]] [11],
        nd [retStatus 0] []] }] }

#eval expectEq "a length in a shared object's state" (uncovered [("inside", inState false, 10, 2)]) []
#eval expectEq "a length of a state after the statement's end" (misjudged [("after", inState true, ["REF-2 at node 7"])]) []

def groupsTy : T := "Entries<Map<u8>>"

/-- A map that holds an empty map under the key 97. -/
def outerMap : Owned :=
  ((Owned.emptyMap 0).setAt [Layout.slots, Sparse.index [97]]
    (some (.agg false 1 (.full (.emptyMap 0) .nil)))).getD .unit

/-- `groups = &outer[other]`, `m = &groups^[0].Some.value`, `picked =
&m^[keys]`, `r = &picked^.len`, `e`, then `n = p`. -/
def nested (e : List (Ev T)) (p : RPlace T := via "r") : Lowered :=
  { prog := [{
      locals := [("outer", "Map<Map<u8>>", .own), ("keys", "KeySet", .own), ("other", "KeySet", .own),
        ("x", "u64", .own), ("groups", groupsTy, .ref), ("m", "Map<u8>", .ref), ("picked", entriesTy, .ref),
        ("r", "u64", .ref), ("n", "u64", .own)],
      syms := [(8, "other"), (9, "keys")],
      nodes := [
        nd [.init "outer" (.leaf (lit outerMap)), .init "keys" (.leaf (lit twoKeys.owned)),
          .init "other" (.leaf (lit oneKey.owned)), .init "x" (.leaf (lit (u 5)))] [1],
        nd [.formEntries "groups" (B "outer") (B "other") 8] [2],
        nd [.formRef "m" (via "groups" [.index groupsTy 0, .payload 1 0])] [3],
        nd [.formEntries "picked" (via "m") (B "keys") 9] [4],
        nd [borrow (lenOf "picked")] [5],
        stmt e 6,
        nd [store p] [7],
        nd [.scopeExit [["outer", "keys", "other", "x", "groups", "m", "picked", "r", "n"]]] [8],
        nd [retStatus 0] []] }],
    facts := [(0, .variant (at_ "outer" [.keys 8, .index groupsTy 0]) 1)] }

#eval expectEq "a length of a map in a map"
  (uncovered [("the inner selection", nested [.assign (entryOf "picked") some7], 7, 2),
    ("the outer selection", nested look (lenOf "groups"), 7, 1)]) []
#eval expectEq "what ends a length of a map in a map"
  (misjudged [("the inner key set written", nested [writeSet "keys"], ["REF-2 at node 6"]),
    ("the outer key set written", nested [writeSet "other"], ["REF-2 at node 6"]),
    ("the outer entry replaced",
      nested [.assign (via "groups" [.index groupsTy 0]) (.leaf (lit (.agg false 0 .nil)))], ["REF-2 at node 6"])]) []

/-! ## A run a call writes and what lies beside or below it [REF-2, REF-4]

The place a run names lies above its elements, and only what may lie among
those ends: the draft judges prefix and overlap by OWN-7. The compiler gives
the same verdicts on the same programs. -/

/-- `fn(run) writes(run) { }` over a run of the type `t`. -/
def writesRun (t : T) : Body T :=
  { params := [("run", t, .ref)], row := [rowWrites "run"], nodes := [nd [.scopeExit []] [1], nd [retUnit] []] }

/-- `w = v`, then `formed`, then a call that writes `run`, then a read of
`held`. -/
def runWritten (t : T) (v : Owned) (runTy heldTy : T) (formed : List (Ev T)) (facts : List (Query T)) : Lowered :=
  { prog := [{
      locals := [("w", t, .own), ("whole", runTy, .ref), ("run", runTy, .ref), ("held", heldTy, .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit v))] [1],
        nd formed [2],
        nd [.call 1 [.ref (via "run")] [via "run"] none false] [3],
        nd [.read (via "held")] [4],
        nd [.scopeExit [["w", "whole", "run", "held"]]] [5],
        nd [retStatus 0] []] }, writesRun runTy],
    facts := facts.map (0, ·) }

def overBytes (heldTy : T) (formed : List (Ev T)) (facts : List (Query T)) : Lowered :=
  runWritten "Array<u8>" (full [.int 8 false 7, .int 8 false 8, .int 8 false 9]) "Range<u8>" heldTy formed
    ([.le 0 1, .le 0 2, .le 0 3, .leLen 1 (B "w"), .leLen 2 (B "w"), .leLen 3 (B "w"), .ltLen 0 (B "w"),
      .ltLen 2 (B "w"), .leLen 1 (at_ "w" [.range "Array<u8>" 0 3])] ++ facts)

def byte (i : Sym) : Ev T := .formRef "held" (at_ "w" [.index "Array<u8>" i])
/-- `whole = &w[0..3]`, then `x = &whole^[0..1]`. -/
def half (x : String) : List (Ev T) := [.formRange "whole" (B "w") 0 3, .formRange x (via "whole") 0 1]

#eval expectEq "an ordinary range written beside and below other references"
  (misjudged [
    ("an element past the range", overBytes "u8" [.formRange "run" (B "w") 0 2, byte 2] [.le 2 2], []),
    ("an element not known to be past it", overBytes "u8" [.formRange "run" (B "w") 0 2, byte 2] [], ["REF-2 at node 3"]),
    ("an element of the range above it",
      overBytes "u8" (half "run" ++ [.formRef "held" (via "whole" [.index "Range<u8>" 0])]) [], ["REF-2 at node 3"]),
    ("a range in the written one", overBytes "Range<u8>" (half "held" ++ [.formRef "run" (via "whole")]) [], []),
    ("the storage's length",
      runWritten "Slots<u64>" (full [u 7]) "Range<u64>" "u64"
        [.formRange "run" (B "w") 0 1, .formRef "held" (at_ "w" [.measure Layout.len])]
        [.le 0 1, .leLen 1 (B "w")], [])]) []

/-- Page `i` of `w`, and its first element. -/
def page (i : Sym) : RPlace T := at_ "w" [.page "Paged<u64>" i]
def onPage (i : Sym) : RPlace T := (page i).extend [.index "Range<u64>" 0]
def overPages (held : RPlace T) : Lowered :=
  runWritten "Paged<u64>" (full [u 1, u 2, u 3, u 4, u 5]) "Range<u64>" "u64"
    [.formRef "run" (page 0), .formRef "held" held] [.ne 0 1]

#eval expectEq "a page written beside its element and another page's"
  (misjudged [("its element", overPages (onPage 0), ["REF-2 at node 3"]), ("another page's", overPages (onPage 1), [])]) []

/-- The rejections over a run of segments, `Slots<u64>` under `segCells`. -/
def overSegments (run : StepR T) (i : Sym) : List String :=
  let L := runWritten "Slots<u64>" (segmentRunOf 2 [0, 1, 2] [u 1, u 2]) "Range<u64>" "u64"
    [.formRef "run" (at_ "w" [run]),
     .formRef "held" (at_ "w" [.segment "Slots<u64>" i, .index "Range<u64>" 0])] [.ne 0 1]
  (checkOwnership segCells L.pr L.prog).map fun r => s!"{r.rule} at node {r.node}"

#eval expectEq "a segment or every segment written beside a segment's element"
  [overSegments (.segment "Slots<u64>" 0) 0, overSegments (.segment "Slots<u64>" 1) 0,
    overSegments (.segAll "Slots<u64>") 0]
  [["REF-2 at node 3"], [], ["REF-2 at node 3"]]

/-- The rejections where a call writes `run` and `held` names another run of
the segments. -/
def besideSegments (run held : List (StepR T)) (facts : List (Query T) := []) : List String :=
  let L := runWritten "Slots<u64>" (segmentRunOf 2 [0, 1, 2] [u 1, u 2]) "Range<u64>" "Range<u64>"
    [.formRef "run" (at_ "w" run), .formRef "held" (at_ "w" held)] facts
  (checkOwnership segCells L.pr L.prog).map fun r => s!"{r.rule} at node {r.node}"

-- `&s[i]` names `s` extended by an index step and `&s.all` names it extended
-- by a range step [REF-4], so a write of `s.all` ends `&s[i]` as a write of
-- `x[lo..hi]` ends `&x[k]`, and a write of `s[i]` keeps `&s.all`.
#eval expectEq "every segment written beside one segment, and one beside every"
  [besideSegments [.segAll "Slots<u64>"] [.segment "Slots<u64>" 0],
    besideSegments [.segment "Slots<u64>" 0] [.segAll "Slots<u64>"]]
  [["REF-2 at node 3"], []]

/-- Segment `i`, and its first element as a range. -/
def seg (i : Sym) : List (StepR T) := [.segment "Slots<u64>" i]
def part (i : Sym) : List (StepR T) := seg i ++ [.range "Range<u64>" 0 1]
def partFacts : List (Query T) := [.le 0 1, .leLen 1 (at_ "w" (seg 0)), .leLen 1 (at_ "w" (seg 1)), .ne 0 1]

-- A range in `s[i]` lies among the elements of `s[i]`, so a write of the
-- segment ends a reference to it, and not the other way round; another
-- segment's range is apart.
#eval expectEq "a range in a segment beside its segment, every segment and another segment"
  [besideSegments (seg 0) (part 0) partFacts, besideSegments (part 0) (seg 0) partFacts,
    besideSegments [.segAll "Slots<u64>"] (part 0) partFacts, besideSegments (part 0) [.segAll "Slots<u64>"] partFacts,
    besideSegments (seg 1) (part 0) partFacts]
  [["REF-2 at node 3"], [], ["REF-2 at node 3"], [], []]

/-- `fill(es)` in a program whose function 1 is `fill`. -/
def fillOf (x : String) : List (Ev T) := [.call 1 [.ref (via x)] [via x] none false]

/-- `picked = &table[keys]`, `also = &table[other]`, `held = p`, then a call
that writes `also`, then a read of `held`. -/
def otherSelection (t : T) (p : RPlace T) : Lowered :=
  { prog := [{
      locals := names ++ [("also", entriesTy, .ref), ("held", t, .ref)],
      syms := [(8, "other"), (9, "keys"), (5, "k")],
      nodes := [
        nd first [1], nd [.formRange "k" (B "bytes") 1 2] [2], nd [pick] [3],
        nd [.formEntries "also" (B "table") (B "other") 8] [4], nd [.formRef "held" p] [5],
        nd (fillOf "also") [6], nd [.read (via "held")] [7],
        nd [.scopeExit [names.map (·.1) ++ ["also", "held"]]] [8], nd [retStatus 0] []] }, fill],
    facts := [(0, .le 1 2), (0, .leLen 2 (B "bytes"))] }

-- Indices below two formations, or below a formation and a key, separate
-- nothing [PRE-1].
#eval expectEq "entries written through another selection of the map"
  (misjudged [("the length", otherSelection "u64" (lenOf "picked"), ["REF-2 at node 6"]),
    ("an entry", otherSelection "Option<u8>" (entryOf "picked"), ["REF-2 at node 6"]),
    ("the entry of one key", otherSelection "Option<u8>" (at_ "table" [.key 5]), ["REF-2 at node 6"]),
    ("the selection itself", otherSelection entriesTy (via "picked"), [])]) []

/-- `nested` with `fill` as its function 1. -/
def nestedFill (p : RPlace T) : Lowered :=
  let L := nested (fillOf "picked") p
  { L with prog := L.prog ++ [fill] }

#eval expectEq "the entries of a map in a map written"
  (misjudged [("their length", nestedFill (via "r"), ["REF-2 at node 6"]),
    ("the outer length", nestedFill (lenOf "groups"), [])]) []

end MapMeasuresTesting
