import Fixtures.OwnershipCounterexamples

/-!
# The reads of a map's key

A map's subscript evaluates its key when the place is resolved: it reads the
reference the key is written as, then each byte the reference names, in order
[OP-4]. A step realizes its node with exactly these reads, a row covers them
[EFF-1], and a key read through an invalid reference is refused [REF-2]. Each
program here writes or references the entry of `table` under a run of
`bytes`, whose elements are 7, 97, 255 and 0.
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
`table[k^]`. -/
def keyed (use : Use) (lo hi : Nat) (between : List (Ev T) := []) : Lowered :=
  { prog := [{
      locals := [("table", "Map<u8>", .own), ("bytes", "Array<u8>", .own), ("k", "Range<u8>", .ref),
        ("e", "Option<u8>", .ref)],
      syms := [(5, "k")],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0)))] [1],
        nd [.init "bytes" (.leaf (lit source))] [2],
        nd [.formRange "k" (B "bytes") lo hi] [3],
        nd (between ++ [.scopeExit []]) [4],
        nd use.events [5],
        nd [.scopeExit [["table", "bytes", "k", "e"]]] [6],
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
        nd [.call 1 [.ref (B "table"), .ref (at_ "bytes" [.range "Array<u8>" 1 3])] [B "table"] none false] [3],
        nd [.scopeExit [["table", "bytes"]]] [4],
        nd [retStatus 0] []] },
    { params := [("m", "Map<u8>", .ref), ("k", "Range<u8>", .ref)],
      row := rowWrites "m" :: (if readsKey then [rowReads "k"] else []),
      syms := [(5, "k")],
      nodes := [
        nd [.assign (via "m" [.key 5]) (.leaf written), .scopeExit [["m", "k"]]] [1],
        nd [retUnit] []] }],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes"))] }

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

#eval expectEq "the reads of a formation under a key of two bytes" (readsAt (keyed .form 1 3) (0, 4))
  (some [Place.binding main "k", element 1, element 2])
#eval expectEq "the reads of a formation under an empty key" (readsAt (keyed .form 1 1) (0, 4))
  (some [Place.binding main "k"])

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
  return stepRealizes cells val L.prog some L.pr 0 4 m.store f.act (stepStoreBefore L m) st.frames res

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

end KeyReads
