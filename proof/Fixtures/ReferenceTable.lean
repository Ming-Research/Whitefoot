import Fixtures.OwnershipCases

/-! # The reference table's cells in the ownership model [REF-2, OP-10]

`tests/conformance/reference-table.jsonl` says which conformance case covers
each way an event can end a reference. Here the same cells are judged by
`evStep`: every pair of spellings of one element, under a replacement of the
element and under each kind of window operation, and every form of `Ev`. Each
refusal has a neighbour that differs in the storage the event reaches, or in
one proved fact, and is accepted.

`join` and `transfer` read no place and end no reference, and `storeRef` is
refused whatever the reference is [REF-3]. The take of an update's target
before its later arguments is judged in `Fixtures/MapReferencesTesting.lean`.
EFF-5's comparison of a call's own accesses, which refuses a window passed
through `all`, is no part of `evStep`. -/

namespace ReferenceTable
open Kernel OwnFixture

private def more : List TRow := [
  { name := "Slots<Cell>", elem := some "Cell", window := true, rangeKind := some .contiguous },
  { name := "Slots<Slots<u64>>", elem := some "Slots<u64>", window := true, rangeKind := some .contiguous },
  { name := "Paged<Cell>", elem := some "Cell", window := true, rangeKind := some .run, pageSize := 4 },
  { name := "Paged<Slots<u64>>", elem := some "Slots<u64>", window := true, rangeKind := some .run, pageSize := 4 },
  { name := "Ring<Cell>", elem := some "Cell", window := true, ring := true },
  { name := "Segments<Cell>", elem := some "Cell", segmented := true, rangeKind := some .contiguous },
  { name := "Segments<Slots<u64>>", elem := some "Slots<u64>", segmented := true, rangeKind := some .contiguous },
  { name := "Option<Cell>", variants := [[], ["Cell"]] },
  { name := "Map<Cell>", elem := some "Option<Cell>", keyed := true, releaseAction := true },
  { name := "Option<Slots<u64>>", variants := [[], ["Slots<u64>"]] },
  { name := "Map<Slots<u64>>", elem := some "Option<Slots<u64>>", keyed := true, releaseAction := true },
  { name := "KeySet" }, { name := "KeyHolder", fields := ["KeySet"] }, { name := "Flag", fields := ["bool"] }]

private def rowOf (t : T) : TRow := (more.find? (·.name == t)).getD (row t)

private def tc : TypeCells T := { cells with
  copy := fun t => (rowOf t).copy
  fields := fun t => (rowOf t).fields
  variants := fun t => (rowOf t).variants
  elem := fun t => (rowOf t).elem
  window := fun t => (rowOf t).window
  rangeKind := fun t => (rowOf t).rangeKind
  pageSize := fun t => (rowOf t).pageSize
  segmented := fun t => (rowOf t).segmented
  releaseAction := fun t => (rowOf t).releaseAction
  keyed := fun t => (rowOf t).keyed }

/-- What the derivation proves: what a formation needs, the order of a range's
own endpoints included, and by `held` a window's length above an offset, by
`told` two offsets distinct. The rest tells no two places apart. -/
private def facts (held told : Bool) : Query T → Bool
  | .le (.at a) (.at b) => decide (10 ≤ a) && a % 2 == 0 && b == a + 1
  | .leLen .. | .ltPageCount .. | .variant .. => true
  | .ltLen .. => held
  | .ne i j => told && i != j
  | _ => false

/-- The rules that refuse the events, in order. -/
private def rules (b : Body T) (evs : List (Ev T)) (held told : Bool := false) : List String :=
  let c : Ctx T := { tc, pr := fun _ => facts held told, body := b, node := 0 }
  (evs.foldl (fun (s, rs) e => let (t, r) := evStep c s e; (t, rs ++ r.map (·.rule)))
    (entryState b, ([] : List String))).2

/-! ## Spellings of one element -/

/-- A way to name an element of a storage: the selection a reference variable
holds, if any, and the offset in it. -/
private inductive Spelling where
  | index | range | subrange | page | segment | segmentRange | all | allRange | key | keySet
  deriving Repr

/-- The steps of the selection; `n` tells the captures of two spellings apart. -/
private def Spelling.selection (t : T) (n : Nat) : Spelling → List (StepR T)
  | .index | .key | .keySet => []
  | .range => [.range t (.at (10 * n)) (.at (10 * n + 1))]
  | .subrange => [.range t (.at (10 * n)) (.at (10 * n + 1)), .range t (.at (10 * n + 2)) (.at (10 * n + 3))]
  | .page => [.page t (.at (10 * n + 4))]
  | .segment => [.segment t (.at (10 * n + 5))]
  | .segmentRange => [.segment t (.at (10 * n + 5)), .range t (.at (10 * n)) (.at (10 * n + 1))]
  | .all => [.segAll t]
  | .allRange => [.segAll t, .range t (.at (10 * n)) (.at (10 * n + 1))]

/-- The events that form the selection as `v`, and the element's place. -/
private def Spelling.element (s : Spelling) (x v : String) (t : T) (n : Nat) : List (Ev T) × RPlace T :=
  match s with
  | .index => ([], at_ x [.index t (.at n)])
  | .key => ([], at_ x [.key (.at n), .payload 1 0])
  | .keySet => ([.formEntries v (B x) (B "set") (.at (10 * n + 6))], via v [.index t (.at n), .payload 1 0])
  | s => ([.formRef v (at_ x (s.selection t n))], via v [.index t (.at n)])

private inductive Change where
  | write | take | removingRow | insertingRow
  deriving BEq, Repr

private def rowCall (p : RPlace T) (parts : List WinPart) : Ev T :=
  .call 1 [.ref p] (parts.map (fun w => p.extend [.part "Slots<u64>" w]) ++ [p.extend [.measure Layout.len]]) none false

private def Change.event (p : RPlace T) : Change → Ev T
  | .write => .assign p (.leaf (lit (strct [u 0])))
  | .take => .pop p "taken"
  | .removingRow => rowCall p [.last]
  | .insertingRow => rowCall p [.filled, .next]

/-- The rules that refuse a read through a reference below the element `ref`
names in `x`, after the change of the element `by_` names in `target`. The
reference names a field of a replaced element and a slot of a changed window. -/
private def pair (storage : String) (by_ ref : Spelling) (change : Change) (target : String := "x")
    (held told : Bool := false) : List String :=
  let t : T := storage ++ (if change == .write then "<Cell>" else "<Slots<u64>>")
  let b : Body T :=
    { params := [("x", t, .own), ("y", t, .own), ("set", "KeySet", .own), ("taken", "u64", .own)]
      locals := [("a", t, .ref), ("b", t, .ref), ("r", "u64", .ref)] }
  let (formed, element) := ref.element "x" "b" t 1
  let (formed', changed) := by_.element target "a" t 2
  let below : StepR T := if change == .write then .field 0 else .index "Slots<u64>" 3
  rules b (formed ++ [.formRef "r" (element.extend [below])] ++ formed' ++ [change.event changed, .read (via "r")])
    held told

private def shapes : List (String × List Spelling) := [
  ("Slots", [.index, .range, .subrange]),
  ("Paged", [.index, .range, .page]),
  ("Ring", [.index]),
  ("Segments", [.segment, .segmentRange, .all, .allRange]),
  ("Map", [.key, .keySet])]

/-- The pairs whose answer under a change is not `expected`. -/
private def otherwise (change : Change) (expected : List String) (target : String := "x") (held : Bool := false) :
    List String :=
  shapes.flatMap fun (storage, spellings) => spellings.flatMap fun by_ => spellings.filterMap fun ref =>
    let got := pair storage by_ ref change target held
    if got == expected then none else some s!"{storage} {reprStr by_} {reprStr ref}: {got}"

-- Every pair of spellings of one storage may name one element, so the change
-- ends the reference; in the other storage it ends none.
#eval expectEq "a replaced element" (otherwise .write ["REF-2"]) []
#eval expectEq "a replaced element of another storage" (otherwise .write [] "y") []
#eval expectEq "a slot taken from a window" (otherwise .take ["REF-2"]) []
#eval expectEq "a slot taken from a window of another storage" (otherwise .take [] "y") []
#eval expectEq "a call that may remove slots" (otherwise .removingRow ["REF-2"]) []
#eval expectEq "a call that may remove slots of another storage" (otherwise .removingRow [] "y") []
#eval expectEq "a call that may insert among the slots" (otherwise .insertingRow ["REF-2"]) []
#eval expectEq "a call that may insert among another storage's slots" (otherwise .insertingRow [] "y") []

-- OP-10: a call keeps the reference whose bound the state after it proves; an
-- end take ends it all the same.
#eval expectEq "a proved bound after a removing call" (otherwise .removingRow [] (held := true)) []
#eval expectEq "a proved bound after an inserting call" (otherwise .insertingRow [] (held := true)) []
#eval expectEq "a proved bound after an end take" (otherwise .take ["REF-2"] (held := true)) []

-- OWN-7: offsets proved distinct separate two elements of one storage, and
-- nothing separates two keys.
#guard pair "Slots" .index .index .write (told := true) == []
#guard pair "Slots" .index .index .take (told := true) == []
#guard pair "Ring" .index .index .removingRow (told := true) == []
#guard pair "Segments" .segment .segment .write (told := true) == []
#guard pair "Paged" .page .page .take (told := true) == []
#guard pair "Map" .key .key .write (told := true) == ["REF-2"]
-- Two spellings that differ are not told apart by their offsets.
#guard pair "Segments" .segment .all .write (told := true) == ["REF-2"]
#guard pair "Slots" .index .range .removingRow (told := true) == ["REF-2"]

/-! ## Forms of event -/

private def owned (names : List String) (t : T) : List (String × T × BindMode) := names.map fun x => (x, t, .own)

private def body : Body T :=
  { params := owned ["x", "y", "z"] "Deep" ++ owned ["c", "d"] "TokenOrCell" ++ owned ["w", "v"] "Slots<Cell>" ++
      owned ["shelf", "shelf2"] "Shelf" ++ owned ["ks", "ks2"] "KeyHolder" ++ owned ["es", "es2"] "PairE" ++
      owned ["flag", "flag2"] "Flag" ++ owned ["hs", "hs2"] "BoxHandle" ++ owned ["m"] "Map<Cell>" ++
      owned ["taken"] "Cell"
    locals := [("new", "Deep", .own), ("p", "Token", .own), ("f0", "Outer", .own), ("f1", "u64", .own),
      ("h", "Shared", .own), ("st", "u64", .ref), ("r", "u64", .ref), ("s", "u64", .ref),
      ("kept", "Slots<u64>", .ref), ("slice", "Slots<u64>", .ref), ("found", "Map<Cell>", .ref)] }

private def value : Src T := .leaf (lit (strct [strct [strct [u 0], u 0], u 0]))
private def inside : RPlace T := at_ "x" [.field 0, .field 0]

/-- The event ends the reference `r` to `target` where it reaches its storage,
and leaves it valid where it reaches another. -/
private def ends (target : RPlace T) (e : String → Ev T) (here there : String) : Bool :=
  let after := fun x => rules body [.formRef "r" target, e x, .read (via "r")]
  after here == ["REF-2"] && after there == []

#guard ends inside (fun x => .init "new" (.leaf (mv (B x)))) "x" "y"
#guard ends inside (fun x => .assign (B x) value) "x" "y"
#guard ends inside (fun x => .update (B x) 1 [] []) "x" "y"
#guard ends inside (fun x => .swap (B x) (B "z")) "x" "y"
#guard ends inside (fun x => .swap (B "z") (B x)) "x" "y"
#guard ends inside (fun x => .call 1 [.ref (B x)] [B x] none false) "x" "y"
#guard ends inside (fun x => .call 1 [.own (mv (B x))] [] none false) "x" "y"
#guard ends inside (fun x => .call 1 [] [] (some x) false) "x" "y"
#guard ends inside (fun x => .destructure (mv (B x)) [("f0", 0), ("f1", 1)] []) "x" "y"
#guard ends inside (fun x => .share "h" (.leaf (mv (B x))) "Deep") "x" "y"
#guard ends inside (fun x => .start 1 [mv (B x)] none) "x" "y"
#guard ends inside (fun x => .joinOne x) "x" "y"
#guard ends inside (fun x => .scopeExit [[x]]) "x" "y"
#guard ends (at_ "c" [.payload 0 0]) (fun c => .select (mv (B c)) 0 [("p", 0)] []) "c" "d"
#guard ends (at_ "w" [.index "Slots<Cell>" 1]) (fun w => .pop (B w) "taken") "w" "v"
#guard ends ⟨.state "st", [.field 0]⟩ (fun s => .atomicEnd s) "st" "other"

/-! ## Forms of use

Each reads through a reference, or forms through it, after its owner or
another binding of its type was replaced. A `ret` ends the body, so it is
judged as a use alone. -/

private def uses (owner other : String) (path : List (StepR T)) (e : Ev T) (r : String := "r") : Bool :=
  let after := fun x => rules body [.formRef r (at_ owner path), .assign (B x) value, e]
  after owner == ["REF-2"] && after other == []

#guard uses "x" "y" [.field 0] (.read (via "r"))
#guard uses "x" "y" [.field 0] (.formRef "s" (via "r" [.field 0]))
#guard uses "x" "y" [.field 0] (.assign (via "r" [.field 0]) value)
#guard uses "x" "y" [.field 0] (.update (via "r") 1 [] [])
#guard uses "x" "y" [.field 0] (.swap (via "r") (at_ "z" [.field 0]))
#guard uses "x" "y" [.field 0] (.call 1 [.ref (via "r")] [] none false)
#guard uses "x" "y" [.field 1] (.ret (some (.leaf (bare (via "r")))) none)
-- A range is formed only over a base of a type that has one.
#guard uses "shelf" "shelf2" [.field 0] (.formRange "slice" (via "kept") 10 11) (r := "kept")
#guard uses "ks" "ks2" [.field 0] (.formEntries "found" (B "m") (via "r") 1)
#guard uses "es" "es2" [.field 0] (.test (via "r") 0)
#guard uses "es" "es2" [.field 0] (.selectRef (via "r") 0 [("s", 0)])
#guard uses "flag" "flag2" [.field 0] (.branch (via "r"))
#guard uses "hs" "hs2" [.field 1] (.handle "h" (via "r"))
#guard uses "hs" "hs2" [.field 1] (.atomicBegin "st" (via "r") [])
#guard uses "hs" "hs2" [.field 1] (.atomicBegin "st" (at_ "hs" [.field 1]) [via "r"])

end ReferenceTable
