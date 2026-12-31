import Whitefoot.RootNames
import Fixtures.OwnershipCounterexamples
import Fixtures.OwnershipTesting
import Fixtures.OwnershipStuckRows

/-!
# The reads of a map's key and of a segment's index

A map's subscript evaluates its key when the place is resolved: it reads the
reference the key is written as, then each byte the reference names, in order
[OP-4]. A step realizes its node with exactly these reads, a row covers them
[EFF-1], and a key read through an invalid reference is refused [REF-2]. Each
program here writes or references the entry of `table` under a run of
`bytes`, whose elements are 7, 97, 255 and 0. A segment step reads the
binding its index is written as; the last programs form a reference to a
segment of `run`.
-/

namespace KeyReads

open Kernel OwnFixture OwnCounter

private def byte (n : Nat) : Owned := .int 8 false n
private def some7 : Owned := .agg false 1 (.full (byte 7) .nil)
private def written : Leaf T := lit some7
private def source : Owned := full [byte 7, byte 97, byte 255, byte 0]

/-- The entry the key names, `table[k^]`. -/
private def entry : RPlace T := at_ "table" [.key 5]

/-- What a program does with the entry: form a reference to it, or assign it. -/
inductive Use where
  | form | assign
  deriving DecidableEq

private def Use.events : Use → List (Ev T)
  | .form => [.formRef "e" entry]
  | .assign => [.assign entry (.leaf written), .scopeExit []]

/-- `k = &bytes[lo..hi]`, then, after the events `between`, one use of
`table[k^]`. `syms` gives the binding the key's symbol is captured from, and
`extra` further bindings, the owned ones initialized by `first`. -/
def keyed (use : Use) (lo hi : Nat) (between : List (Ev T) := []) (syms : List (Sym × String) := [(5, "k")])
    (extra : List (String × T × BindMode) := []) (first : List (Ev T) := []) : Lowered :=
  { prog := [{
      locals := [("table", "Map<u8>", .own), ("bytes", "Array<u8>", .own), ("k", "Range<u8>", .ref),
        ("e", "Option<u8>", .ref)] ++ extra,
      syms,
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0)))] [1],
        nd (.init "bytes" (.leaf (lit source)) :: first) [2],
        nd [.formRange "k" (B "bytes") lo hi] [3],
        nd (between ++ [.scopeExit []]) [4],
        nd use.events [5],
        nd [.scopeExit [["table", "bytes", "k", "e"] ++ extra.map (·.1)]] [6],
        nd [retStatus 0] []] }],
    facts := [(0, .le lo hi), (0, .leLen hi (B "bytes"))] }

/-- The entry of a map the caller passes, under a key it passes, assigned by
a function whose row reads the key or leaves that out. -/
def passed (readsKey : Bool) : Lowered :=
  { prog := [{
      locals := [("table", "Map<u8>", .own), ("bytes", "Array<u8>", .own)],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0)))] [1],
        nd [.init "bytes" (.leaf (lit source))] [2],
        nd [.call 1 [.ref (B "table"), .ref (at_ "bytes" [.range "Array<u8>" 1 3])] [B "table"] [] false] [3],
        nd [.scopeExit [["table", "bytes"]]] [4],
        nd [retStatus 0] []] },
    { params := [("m", "Map<u8>", .ref), ("k", "Range<u8>", .ref)],
      row := rowWrites "m" :: (if readsKey then [rowReads "k"] else []),
      syms := [(5, "k")],
      nodes := [
        nd [.assign (via "m" [.key 5]) (.leaf written), .scopeExit [["m", "k"]]] [1],
        nd [retUnit] []] }],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes"))] }

/-- The referenced element must be a byte, and a reference to an
array does not itself denote a byte run. -/
private def savedOrigin (t : T) (syms : List (Sym × String)) : Bool :=
  keysTyped cells { params := [("k", t, .ref)], syms } entry

#eval expectEq "a saved key needs one capture of a contiguous byte run"
  [savedOrigin "Range<u8>" [(5, "k")], savedOrigin "Range<u64>" [(5, "k")],
   savedOrigin "Array<u8>" [(5, "k")], savedOrigin "Range<u8>" [],
   savedOrigin "Range<u8>" [(5, "k"), (5, "k")], savedOrigin "Range<u8>" [(5, "k"), (6, "k")]]
  [true, false, false, false, false, true]

/-- Keep the layout identical in every dependency test. The nested
operand selects the array inside a present map entry. No event uses
the table, so event-only checks would accept even a cycle. -/
private def originsOk (defs : List (Sym × RPlace T)) (saved : List (Sym × String) := []) : Bool :=
  let tc : TypeCells T := { cells with
    keyed := fun t => t == "Map<Array>" || cells.keyed t
    elem := fun t => if t == "Map<Array>" then some "Option<Array>" else cells.elem t
    variants := fun t => if t == "Option<Array>" then [[], ["Array<u8>"]] else cells.variants t }
  callsTyped tc [{ locals := [("table", "Map<Array>", .own), ("bytes", "Array<u8>", .own),
    ("k", "Range<u8>", .ref)], syms := saved, directKeys := defs }]

private def emptySlice : RPlace T := at_ "bytes" [.range "Array<u8>" 1 1]
private def nestedSlice (i : Sym) : RPlace T :=
  at_ "table" [.key i, .payload 1 0, .range "Array<u8>" 1 3]

#eval expectEq "a key may use earlier direct keys or separate captures of a saved run"
  [originsOk [(5, emptySlice)], originsOk [(5, emptySlice), (6, nestedSlice 5)],
   originsOk [(6, nestedSlice 5), (8, nestedSlice 7)] [(5, "k"), (7, "k")]]
  [true, true, true]

#eval expectEq "even unused origins reject cycles, forward or missing keys, duplicates and collisions"
  [originsOk [(5, nestedSlice 5)], originsOk [(5, nestedSlice 6), (6, nestedSlice 5)],
   originsOk [(6, nestedSlice 5), (5, emptySlice)], originsOk [(6, nestedSlice 5)],
   originsOk [(5, emptySlice), (5, emptySlice)], originsOk [(5, emptySlice)] [(5, "k")],
   originsOk [(6, nestedSlice 5)] [(5, "k"), (5, "k")]]
  [false, false, false, false, false, false, false]

-- Reading a computed offset must not replace the read of a saved
-- binding or reuse the symbol of an already captured key.
private def offsetOrigins (ids : List Sym) : Bool :=
  callsTyped cells [{
    locals := [("k", "Range<u8>", .ref), ("bytes", "Array<u8>", .own), ("n", "u64", .own)]
    syms := [(3, "k")]
    directKeys := [(5, emptySlice)]
    inlineOffsets := ids.map fun i => (i, B "n") }]

#eval expectEq "computed offsets have distinct capture symbols"
  ([[6,7], [3], [5], [6,6]].map offsetOrigins)
  [true, false, false, false]

/-- The outer table remains live in every case. Only the inner
operand changes validity, even when it supplies an empty key. -/
private def nestedIssue (saved live : Bool) : Option String :=
  let b : Body T := {
    locals := [("table", "Map<Array>", .own), ("bytes", "Array<u8>", .own), ("k", "Range<u8>", .ref)]
    syms := if saved then [(5, "k")] else []
    directKeys := (if saved then [] else [(5, emptySlice)]) ++ [(6, nestedSlice 5)] }
  let c := ctxAt cells (fun _ _ => false) b 0
  let st : AState T := {
    live := if live then ["table", "bytes"] else ["table"]
    holders := [{ name := "k", targets := [], invalid := if live then none else some "expired" }] }
  (keyRejection c st (at_ "table" [.key 6])).map (·.rule)

#eval expectEq "a nested key checks the inner binding at the use"
  [nestedIssue false true, nestedIssue false false, nestedIssue true true, nestedIssue true false]
  [none, some "OWN-17", none, some "REF-2"]

/-! ## The reads the source alone gives -/

/-- Check the entire prefix and the guard's final value read. The
inner selector reads its index and extent even at width zero. -/
private def expanded (selector : StepR T) (extent : Nat) (indexed saved : Bool)
    (kw : ReadWidths) : Bool × Bool :=
  let inner := at_ "data" [selector]
  let outer := nestedSlice 5
  let target := at_ "result" [.key 6]
  let b : Body T := {
    locals := [("k", "Range<u8>", .ref), ("i", "u64", .own)]
    syms := (9, "i") :: (if saved then [(5, "k")] else [])
    directKeys := (if saved then [] else [(5, inner)]) ++ [(6, outer)] }
  let c := ctxAt cells (fun _ _ => false) b 0
  let bytes := fun (i : Sym) (x : Option String) (p : RPlace T) =>
    (List.range (kw.key i)).map fun n =>
      (⟨.read, resolve {} p, false, none, some (.key ⟨x, i, some n⟩)⟩ : SAccess T)
  let first : List (SAccess T) := if saved then
      ⟨.read, [bindingLoc "k"], false, none, some (.key ⟨some "k", 5, none⟩)⟩ ::
        bytes 5 (some "k") (keyPlace "k")
    else
      (if indexed then [⟨.read, [bindingLoc "i"], false, none, none⟩] else []) ++
        [wordRead (resolve {} (B "data")) (B "data") extent] ++ bytes 5 none inner
  let expected := first ++ bytes 6 none outer
  let same := fun (xs ys : List (SAccess T)) =>
    xs.length == ys.length && (xs.zip ys).all fun (x, y) =>
      x.kind == .read && !x.updateTarget && x.place == y.place &&
        decide (x.locs = y.locs) && decide (x.subject = y.subject)
  let guardEvent : Ev T := .atomicBegin "v" (B "h") { guard := [target] }
  (same (originAccesses kw c {} 6) expected,
    same (resolveAccesses kw c {} target) expected &&
    same (guardEvent.guardAccesses kw c {})
      (expected ++ [⟨.read, resolve {} target, false, some target, none⟩]))

#eval expectEq "nested operands in places and guards precede the outer bytes"
  ([oneRead, ⟨fun i => if i == 5 then 0 else 2, false⟩,
    ⟨fun i => if i == 5 then 2 else 0, false⟩].map fun kw =>
    [expanded (.segment "Segments<u8>" 9) Layout.bounds true false kw,
     expanded (.segAll "Segments<u8>") Layout.cap false false kw,
     expanded (.page "Paged<u8>" 9) Layout.len true false kw,
     expanded (.segment "Segments<u8>" 9) Layout.bounds true true kw])
  (List.replicate 3 (List.replicate 4 (true, true)))

/-- The locations and the key reads of the first `n` accesses of the use's
node, with `kw` reads of each key's bytes. -/
private def listed (kw : ReadWidths) (use : Use) (n : Nat) : Option (List (List (Loc T) × Option (Subject T))) := do
  let L := keyed use 1 3
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 4
  let first := (nodeAccesses kw c a node.evs).take n
  guard (first.all (·.kind == .read))
  return first.map fun s => (s.locs, s.subject)

private def binding : List (Loc T) × Option (Subject T) := ([bindingLoc "k"], some (.key ⟨some "k", 5, none⟩))
private def keyByte (n : Nat) : List (Loc T) × Option (Subject T) :=
  ([.path (at_ "bytes" [.range "Array<u8>" 1 3])], some (.key ⟨some "k", 5, some n⟩))

-- The static list holds the reference and one read of what it names.
#guard [Use.form, .assign].all fun use => listed oneRead use 2 == some [binding, keyByte 0]
#guard [Use.form, .assign].all fun use =>
  listed (keyWidths fun _ => Sparse.index [97, 255]) use 3 == some [binding, keyByte 0, keyByte 1]
-- An empty key has no byte to read: the next access is not a read.
#guard listed (keyWidths fun _ => Sparse.index []) .form 1 == some [binding]
#guard (listed (keyWidths fun _ => Sparse.index []) .form 2).isNone

/-! ## Accepted programs whose rows make the reads -/

#eval expectEq "a key of two bytes, and an empty key: rejections, premises missed, first unrealized step, exit"
  ([keyed .form 1 3, keyed .assign 1 3, keyed .form 1 1, keyed .assign 1 1, passed true].map fun L =>
    (rejectionsOf L, premisesMissed L, firstUnrealized L, (checkRun L).exit))
  (List.replicate 5 ([], [], none, some 0))

#eval expectEq "a key of two bytes, and an empty key: findings"
  ([keyed .form 1 3, keyed .assign 1 3, keyed .form 1 1, keyed .assign 1 1, passed true].flatMap fun L =>
    (checkRun L).findings) []

/-- The places the row at `pt` reads. -/
private def readsAt (L : Lowered) (pt : Pt) : Option (List Place) := do
  let (_, _, .ok _ rows _) ← stepAt L pt | none
  return ((RowEvent.accesses rows).filter (·.kind == .read)).map (·.place)

private def main : ActId := ([], 0)
private def element (i : Nat) : Place := (Place.binding main "bytes").below [Layout.slots, i]

#eval expectEq "the reads of a formation under a key of two bytes" (reprStr (readsAt (keyed .form 1 3) (0, 4)))
  (reprStr (some [Place.binding main "k", element 1, element 2]))
#eval expectEq "the reads of a formation under an empty key" (reprStr (readsAt (keyed .form 1 1) (0, 4)))
  (reprStr (some [Place.binding main "k"]))

/-! ## Steps that make other reads -/

/-- The row with the reads of its two-byte key made by `reads`, from their
places and what follows them. -/
private def withReads (reads : Place → Place → (Held → Held → Row Pt) → Row Pt) : Row Pt → Row Pt
  | .read k f => .read k fun h =>
    match f h with
    | .read p g =>
      match g (.owned (byte 97)) with
      | .read q _ => reads p q fun x y =>
        match g x with
        | .read _ rest => rest y
        | row => row
      | row => row
    | row => row
  | row => row

/-- The row that reads the reference and goes on as for an empty key. -/
private def asEmpty : Row Pt → Row Pt
  | .read k f => .read k fun h =>
    match h with
    | .range base _ deps => f (.range base [] deps)
    | h => f h
  | row => row

/-- Whether the step at the use of the entry realizes its node, where the
key's symbol has the code of `key`. -/
private def realizedAs (use : Use) (key : List (Fin 256)) (patch : Row Pt → Row Pt) : Option Bool := do
  let L := { keyed use 1 3 with patch := [((0, 4), patch)] }
  let (m, f, res) ← stepAt L (0, 4)
  let (st, _) ← rootFrame m
  let val : Valuation := fun s => if s == 5 then Sparse.index key else s.own
  return stepRealizes cells val L.prog { node := some } L.pr 0 4 m.store f.act (stepStoreBefore L m) st.frames res

private def both (key : List (Fin 256)) (patch : Row Pt → Row Pt) : List (Option Bool) :=
  [realizedAs .form key patch, realizedAs .assign key patch]

#eval expectEq "each byte once, in order"
  (both [97, 255] (withReads fun p q k => .read p fun x => .read q (k x))) [some true, some true]
#eval expectEq "a byte not read"
  (both [97, 255] (withReads fun p _ k => .read p fun x => k x (.owned (byte 255)))) [some false, some false]
#eval expectEq "a byte past the key read"
  (both [97, 255] (withReads fun p q k => .read p fun x => .read q fun y => .read (element 3) fun _ => k x y))
  [some false, some false]
#eval expectEq "the bytes read in another order"
  (both [97, 255] (withReads fun p q k => .read q fun y => .read p fun x => k x y)) [some false, some false]
-- The place agrees with the symbol's value and not with the bytes read.
#eval expectEq "the entry of a key other than the bytes read"
  (both [97, 9] (withReads fun p q k => .read p fun x => .read q fun _ => k x (.owned (byte 9))))
  [some false, some false]
#eval expectEq "no byte read, and the entry of the empty key" (both [] asEmpty) [some false, some false]
#eval expectEq "no byte read, and the entry of the empty key under the key's own value" (both [97, 255] asEmpty)
  [some false, some false]

/-! ## The row covers the key's bytes -/

#eval expectEq "a row that leaves out the key read: rejections and premises missed"
  (rejectionsOf (passed false), premisesMissed (passed false)) ([], ["rowsCover"])

/-! ## A key read through an invalid reference -/

/-- The whole array is written after the key's reference to part of it is formed. -/
private def staleKey (use : Use) : Lowered := keyed use 1 3 [.assign (B "bytes") (.leaf (lit source))]

#eval expectEq "a key whose reference a write ended: rejections" ([Use.form, .assign].map (rejectionsOf ∘ staleKey))
  [["REF-2 at node 4"], ["REF-2 at node 4"]]

/-! ## The operand a key step takes

The checker accepts each of these programs, and `keysTyped` alone makes them
miss `callsTyped`. No other premise judges a symbol captured from no binding
or from a reference that names something else. A symbol captured from an own
binding misses `rowsCover` too: that binding holds no reference, so the place
of the bytes read keeps its referent step. -/

/-- The uses under a key symbol captured from no binding, from a reference to
a number, from a reference to a range whose elements are not primitive, from
an own number and from an own array of bytes. -/
private def otherOperands (use : Use) : List Lowered :=
  let number : List (Ev T) := [.init "i" (.leaf (lit (u 7)))]
  let outers : List (Ev T) := [.init "outers" (.leaf (lit (full [strct [strct [u 1], u 2]])))]
  let ranged := keyed use 1 3 [.formRange "r" (B "outers") 0 1] [(5, "r")]
    [("outers", "Array<Outer>", .own), ("r", "Range<Outer>", .ref)] outers
  [keyed use 1 3 [] [],
   keyed use 1 3 [.formRef "r" (B "i")] [(5, "r")] [("i", "u64", .own), ("r", "u64", .ref)] number,
   { ranged with facts := ranged.facts ++ [(0, .le 0 1), (0, .leLen 1 (B "outers"))] },
   keyed use 1 3 [] [(5, "i")] [("i", "u64", .own)] number,
   keyed use 1 3 [] [(5, "bytes")]]

#eval expectEq "a key captured from no reference to bytes: rejections and premises missed"
  ([Use.form, .assign].map fun use => (otherOperands use).map fun L => (rejectionsOf L, premisesMissed L))
  (List.replicate 2 (List.replicate 3 ([], ["callsTyped"]) ++ List.replicate 2 ([], ["callsTyped", "rowsCover"])))

/-- An atomic statement whose guard reads the entry the key names, after the
events `between`. -/
private def guarded (syms : List (Sym × String)) (between : List (Ev T) := []) : Lowered :=
  { prog := [{
      locals := [("table", "Map<u8>", .own), ("bytes", "Array<u8>", .own), ("k", "Range<u8>", .ref),
        ("h", "Shared", .own), ("v", "u64", .ref)],
      syms,
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0)))] [1],
        nd [.init "bytes" (.leaf (lit source))] [2],
        nd [.formRange "k" (B "bytes") 1 3] [3],
        nd (between ++ [.scopeExit []]) [4],
        nd [.share "h" (.leaf (lit (u 1))) "u64"] [5],
        nd [.atomicBegin "v" (B "h") { guard := [entry] }] [6],
        nd [.atomicEnd "v"] [7],
        nd [.scopeExit [["v"]]] [8],
        nd [.scopeExit [["table", "bytes", "k", "h"]]] [9],
        nd [retStatus 0] []] }],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes"))] }

#eval expectEq "a guard's key captured from a reference to bytes, and from no binding"
  ([[(5, "k")], []].map fun syms => (rejectionsOf (guarded syms), premisesMissed (guarded syms)))
  [([], []), ([], ["callsTyped"])]

/-! ## What a row or a guard attempts with a key

A row that is stuck is compared with its node up to the access it is stuck
at, so the reads of a key are compared there as in a completed row. -/

/-- Whether the row at the use of the entry attempts its node's accesses. -/
private def attempts (use : Use) (patch : Row Pt → Row Pt) : Option Bool := do
  let L := { keyed use 1 3 with patch := [((0, 4), patch)] }
  let (m, _, _) ← stepAt L (0, 4)
  return OwnStuck.attemptsAt L m fun _ s => if s == 5 then Sparse.index [97, 255] else s.own

#eval expectEq "each byte attempted once, in order"
  ([Use.form, .assign].map fun use => attempts use (withReads fun p q k => .read p fun x => .read q (k x)))
  [some true, some true]
#eval expectEq "the bytes attempted in another order"
  ([Use.form, .assign].map fun use => attempts use (withReads fun p q k => .read q fun y => .read p fun x => k x y))
  [some false, some false]

/-- Whether a read of `place` is held to be the read of byte `n` of the key
`key`, where the reference names the elements 1 and 2 of `bytes`, whose values
are 97 and 255, and the place `gone` was emptied. -/
private def byteHeld (place : Place) (n : Nat) (key : List (Fin 256) := [97, 255]) (gone : Option Place := none) :
    Option Bool := do
  let L := keyed .form 1 3
  let (m, f, _) ← stepAt L (0, 4)
  let (st, _) ← rootFrame m
  let (c, _, _) ← nodeAt? cells L.prog L.pr 0 4
  let now ← match gone with
    | none => some m.store
    | some p => m.store.put p none
  return accessHeld c (fun s => if s == 5 then Sparse.index key else s.own) m.store now
    (stackRootTy L.prog { node := some } st.frames now) f.act [] { kind := .read, place }
    ⟨.read, [], false, none, some (.key ⟨some "k", 5, some n⟩)⟩

/-- The same store, but the bracket names the slice of bytes directly.
Removing its capture must not silently select the saved range in k. -/
private def directHits : Option (List Bool) := do
  let L := keyed .form 1 3
  let (m, f, _) ← stepAt L (0, 4)
  let (st, _) ← rootFrame m
  let (c, _, _) ← nodeAt? cells L.prog L.pr 0 4
  let q := at_ "bytes" [.range "Array<u8>" 1 3]
  let body := { c.body with syms := [], directKeys := [(5, q)] }
  let v : Valuation := fun i => if i == 5 then Sparse.index [97, 255] else i.own
  let check (b : Body T) (n : Nat) (p : Place) :=
    accessHeld { c with body := b } v m.store m.store
      (stackRootTy L.prog { node := some } st.frames m.store) f.act [] { kind := .read, place := p }
      ⟨.read, [], false, none, some (.key ⟨none, 5, some n⟩)⟩
  return [check body 0 (element 1), check body 1 (element 2), check body 1 (element 1),
    check { body with directKeys := [] } 0 (element 1)]

#eval expectEq "a direct key checks the captured slice and each byte position"
  directHits (some [true, true, false, false])

private def renamedBytes : Option (List Bool) := do
  let L := keyed .form 1 3
  let (m, f, _) ← stepAt L (0, 4)
  let (st, _) ← rootFrame m
  let (c, _, _) ← nodeAt? cells L.prog L.pr 0 4
  let base : ActId := ([7], 0)
  let g := swapOwner base (fun _ => f.act)
  let t := m.store.renamed g
  let types := stackRootTy L.prog { node := some } st.frames m.store
  let v : Valuation := fun s => if s == 5 then Sparse.index [97, 255] else s.own
  return [element 1, element 2, element 1].zipIdx.map fun (p, i) =>
    accessHeld c v t t (types ∘ g) base [] { kind := .read, place := p.renamed g }
      ⟨.read, [], false, none, some (.key ⟨some "k", 5, some (min i 1)⟩)⟩

#eval expectEq "renamed key, first and second byte, first place reused for second"
  renamedBytes (some [true, true, false])

#eval expectEq "a byte read at its place" [byteHeld (element 1) 0, byteHeld (element 2) 1] [some true, some true]
-- The comparison is of the place alone where it holds no value.
#eval expectEq "a byte read at its place, which holds no value"
  [byteHeld (element 1) 0 (gone := element 1), byteHeld (element 2) 1 (gone := element 2)] [some true, some true]
#eval expectEq "a byte read at another place, which holds a value or none"
  [byteHeld (element 2) 0, byteHeld (element 2) 0 (gone := element 2), byteHeld (element 3) 0,
    byteHeld (element 3) 0 (gone := element 3)] (List.replicate 4 (some false))
#eval expectEq "a byte other than the key's, and one past the key, which holds a value or none"
  [byteHeld (element 1) 0 [9, 255], byteHeld (element 3) 2, byteHeld (element 3) 2 (gone := element 3)]
  (List.replicate 3 (some false))

-- A valid reference holds the key, though no reference is a live owner. The
-- checker refuses a guard's key read through an invalid one, and so does the
-- premise.
#eval expectEq "a key's reference before and after a write that ends it"
  ([keyed .form 1 3, guarded [(5, "k")], guarded [(5, "k")] [.assign (B "bytes") (.leaf (lit source))]].map fun L =>
    (rejectionsOf L, programPlacesNamed cells L.pr L.prog))
  [([], true), ([], true), (["REF-2 at node 5"], false)]

/-! ## The reads of forming a reference to a segment or to `all` [REF-4] -/

/-- Cells whose `Segments<u64>` of two elements has two segments of one. -/
private def segments : TypeCells T := OwnTesting.SegmentCall.table false

/-- `s = &run[i]` with `i` 1. The lowering has no segment step, so the row is
given here: `reads` goes on from the index it reads at the place of `i`, given
the run, and the row then binds `s` to the one element of that segment. -/
private def segmentFormed (reads : Place → Place → (Nat → Row Pt) → Row Pt) : Lowered :=
  { prog := [{
      locals := [("run", "Box<Segments<u64>>", .own), ("i", "u64", .own), ("s", "Range<u64>", .ref)],
      syms := [(5, "i")],
      nodes := [
        nd [.init "run" (.leaf (lit (boxed (segmentRunOf 2 [0, 1, 2] [u 0, u 0]))))] [1],
        nd [.init "i" (.leaf (lit (u 1)))] [2],
        nd [.formRef "s" (at_ "run" [.field 0, .segment "Segments<u64>" 5])] [3],
        nd [.scopeExit [["run", "i", "s"]]] [4],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 5 (at_ "run" [.field 0]))],
    patch := [((0, 2), fun _ =>
      let run := (Place.binding main "run").below [0]
      reads (Place.binding main "i") run fun n => .write (Place.binding main "s") (.range run.run [run.below [Layout.slots, n]] []) (.finish (.goto (0, 3))))] }

/-- The index, then the run's boundaries. -/
private def segmentReads : Place → Place → (Nat → Row Pt) → Row Pt :=
  fun i run k => .read i fun h => .read (run.below [Layout.bounds]) fun _ => k (natOf h)

#eval expectEq "a segment formed: rejections and premises missed"
  ((checkOwnership segments (segmentFormed segmentReads).pr (segmentFormed segmentReads).prog).map (·.rule),
    (dischargedPremises (segmentFormed segmentReads) segments).filterMap fun (p, ok) => if ok then none else some p)
  ([], [])
#eval expectEq "a segment formed: exit and findings"
  (let r := checkRun (segmentFormed segmentReads) (cells := segments); (r.exit, r.findings)) (some 0, [])

/-- Whether the run's first step that does not realize its node is the
formation at node 2. -/
private def formationUnrealized (L : Lowered) : Bool :=
  (((checkRun L (cells := segments)).of "realizes").head?).any (·.startsWith "function 0 node 2")

private def segmentUnrealized (reads : Place → Place → (Nat → Row Pt) → Row Pt) : Bool :=
  formationUnrealized (segmentFormed reads)

#eval expectEq "a segment's index not read"
  (segmentUnrealized fun _ run k => .read (run.below [Layout.bounds]) fun _ => k 1) true
#eval expectEq "a segment's index read twice"
  (segmentUnrealized fun i run k => .read i fun _ => segmentReads i run k) true
#eval expectEq "a segment other than the index read"
  (segmentUnrealized fun i run k => segmentReads i run fun _ => k 0) true
#eval expectEq "a segment's boundaries not read"
  (segmentUnrealized fun i _ k => .read i fun h => k (natOf h)) true
#eval expectEq "a segment's boundaries read before its index"
  (segmentUnrealized fun i run k => .read (run.below [Layout.bounds]) fun _ => .read i fun h => k (natOf h)) true
#eval expectEq "the segment count read in place of a segment's boundaries"
  (segmentUnrealized fun i run k => .read i fun h => .read (run.below [Layout.len]) fun _ => k (natOf h)) true

/-- `s = &run.all`, whose row makes `reads` of the run and then binds `s` to
its two elements. -/
private def allFormed (reads : Place → Row Pt → Row Pt) : Lowered :=
  { prog := [{
      locals := [("run", "Box<Segments<u64>>", .own), ("i", "u64", .own), ("s", "Range<u64>", .ref)],
      nodes := [
        nd [.init "run" (.leaf (lit (boxed (segmentRunOf 2 [0, 1, 2] [u 0, u 0]))))] [1],
        nd [.init "i" (.leaf (lit (u 1)))] [2],
        nd [.formRef "s" (at_ "run" [.field 0, .segAll "Segments<u64>"])] [3],
        nd [.scopeExit [["run", "i", "s"]]] [4],
        nd [retStatus 0] []] }],
    patch := [((0, 2), fun _ =>
      let run := (Place.binding main "run").below [0]
      reads run (.write (Place.binding main "s")
        (.range run.run [run.below [Layout.slots, 0], run.below [Layout.slots, 1]] []) (.finish (.goto (0, 3)))))] }

private def allRead : Lowered := allFormed fun run k => .read (run.below [Layout.cap]) fun _ => k

#eval expectEq "`all` formed: rejections and premises missed"
  ((checkOwnership segments allRead.pr allRead.prog).map (·.rule),
    (dischargedPremises allRead segments).filterMap fun (p, ok) => if ok then none else some p) ([], [])
#eval expectEq "`all` formed: exit and findings"
  (let r := checkRun allRead (cells := segments); (r.exit, r.findings)) (some 0, [])
#eval expectEq "the element total not read, and the boundaries read in its place"
  (([fun _ k => k, fun run k => .read (run.below [Layout.bounds]) fun _ => k] : List (Place → Row Pt → Row Pt)).map
    fun reads => formationUnrealized (allFormed reads)) [true, true]

/-- The parts of the run that resolving `run` followed by `steps` reads. -/
private def partsRead (steps : List (StepR T)) : Option (List Nat) := do
  let L := segmentFormed segmentReads
  let (c, a, _) ← nodeAt? segments L.prog L.pr 0 2
  return (resolveAccesses oneRead c a (at_ "run" (.field 0 :: steps))).filterMap fun sa =>
    match sa.place.bind (·.steps.getLast?) with
    | some (.measure w) => some w
    | _ => none

-- Selecting a segment as the base of an element, a range or a measure forms
-- no reference to it and reads no length [OP-4].
#eval expectEq "the lengths read by a segment, `all`, an element, a range and a segment's length"
  ([[.segment "Segments<u64>" 5], [.segAll "Segments<u64>"], [.segment "Segments<u64>" 5, .index "Range<u64>" 0],
    [.segment "Segments<u64>" 5, .range "Range<u64>" 0 1], [.segment "Segments<u64>" 5, .measure Layout.len]].map partsRead)
  [some [Layout.bounds], some [Layout.cap], some [], some [], some []]

end KeyReads
