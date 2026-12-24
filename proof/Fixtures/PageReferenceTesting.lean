import Fixtures.OwnershipProbes

/-!
# Tests of references into a window after a call or an end take, against the draft

Each body's verdict is what `spec/next/kernel-spec.md` gives it. A call of a
user function whose row writes a window's `last` or `filled` part ends a
reference into the window whose bound is not proved in the state after the
call, and no other. An end take ends every reference into the window, whatever
bound it was formed under. After either, a reference to the window itself
stays valid, whether or not its index is proved equal to the one the operation
names [OP-10, OWN-7]. A reference variable's target is the union of what its
incoming edges name, and every check holds for each member; a variable a loop
rebinds has the header's identities [REF-1]. These bodies reach what the straight-line probes of
`OwnershipProbes.lean` do not: joins, loops, aliases, windows inside pages,
calls that change two windows, and insertions.

A body's derivation is given by what it does not prove. No two captured values
are distinct or ordered unless a body says so.
-/

namespace PageReferenceTest

open Kernel OwnFixture OwnProbe

/-- The rules the model rejects by, where the derivation proves the orders
`les`, every question of a page's extent, an element or a range that `filled`
accepts by its base and part, and every other bound that `bound` accepts by its
base. -/
def rules (L : Lowered) (filled : RPlace T → Sym → PagePart T → Bool := fun _ _ _ => true)
    (les : List (Sym × Sym) := []) (bound : RPlace T → Bool := fun _ => true) : List String :=
  (checkOwnership pcells (fun _ _ q => match q with
    | .ne .. | .lt .. | .apart .. => false
    | .le a b => a == b || les.contains (a, b)
    | .pageFilled _ k part b => filled b k part
    | .ltLen _ b | .leLen _ b => bound b
    | _ => true) L.prog).map (·.rule)

/-- The rules are `want`, and the header summaries of the body settle. -/
def expect (name : String) (L : Lowered) (got want : List String) : IO Unit := do
  expectRules name got want
  expectSettled name L

def page (k : Sym) : StepR T := .page "Paged<u64>" k
def elem (i : Sym) : StepR T := .index "Range<u64>" i

/-- The writes of a function that may take back elements of the window `w`. -/
def takes (w : RPlace T) : List (RPlace T) := [w.extend [.part "Paged<u64>" .last], w.extend [.measure Layout.len]]

def window : Leaf T := lit (storage 2 3 0 [some (u 1), some (u 2), none])

/-- A callee of `n` windows. -/
def callee (n : Nat) : Body T :=
  { params := (List.range n).map fun i => (s!"p{i}", "Paged<u64>", .ref), nodes := [nd [retUnit] []] }

/-- A body over two windows `w` and `v`, a condition and the references `held`
and `other`, whose first node starts the locals; `nodes` follow it. -/
def body (nodes : List (Node T)) (n : Nat := 1) : Lowered := { prog := [
  { locals := [("w", "Paged<u64>", .own), ("v", "Paged<u64>", .own), ("go", "bool", .own),
      ("held", "Range<u64>", .ref), ("other", "Range<u64>", .ref)],
    nodes := nd [.init "w" (.leaf window), .init "v" (.leaf window), .init "go" (.leaf (lit (bool true)))] [1] :: nodes },
  callee n] }

def ending (at' : Nat) : List (Node T) :=
  [nd [.scopeExit [["w", "v", "go", "held", "other"]]] [at' + 1], nd [retStatus 0] []]

/-- A take on `w`, one on `v`, and one call that may do both. -/
def takeW : Ev T := .call 1 [.ref (B "w")] (takes (B "w")) none false
def takeV : Ev T := .call 1 [.ref (B "v")] (takes (B "v")) none false
def takeBoth : Ev T := .call 1 [.ref (B "w"), .ref (B "v")] (takes (B "w") ++ takes (B "v")) none false

def readHeld : Ev T := .read (via "held" [elem 9])
def readOther : Ev T := .read (via "other" [elem 9])

/-! ## A variable that may name two pages [REF-1, OP-10] -/

/-- `held` is page 1 of `w` on one path and page 2 of `second` on the other;
then `call` and a read through it. -/
def joined (second : String) (call : Ev T) (n : Nat := 1) : Lowered :=
  body ([nd [.branch (B "go")] [2, 3],
    nd [.formRef "held" (at_ "w" [page 1])] [4],
    nd [.formRef "held" (at_ second [page 2])] [4],
    nd [call] [5],
    nd [readHeld] [6]] ++ ending 6) n

def onW (b : RPlace T) : Bool := b.root == .binding "w"

#eval expect "either of two pages, both proved filled" (joined "w" takeW) (rules (joined "w" takeW)) []
#eval expect "either of two pages, the second not proved filled" (joined "w" takeW)
  (rules (joined "w" takeW) fun _ k _ => k == 1) ["REF-2"]
#eval expect "either of two pages, the first not proved filled" (joined "w" takeW)
  (rules (joined "w" takeW) fun _ k _ => k == 2) ["REF-2"]
-- The call reaches only `w`: what `held` may name in `v` keeps its bound.
#eval expect "a page of either window, the changed one's proved filled" (joined "v" takeW)
  (rules (joined "v" takeW) fun b _ _ => onW b) []
#eval expect "a page of either window, the changed one's not proved filled" (joined "v" takeW)
  (rules (joined "v" takeW) fun b _ _ => !onW b) ["REF-2"]

/-! ## A call that changes two windows [OP-10] -/

#eval expect "a page of either window, both changed and proved filled" (joined "v" takeBoth 2)
  (rules (joined "v" takeBoth 2)) []
#eval expect "a page of either window, both changed and the first not proved filled" (joined "v" takeBoth 2)
  (rules (joined "v" takeBoth 2) fun b _ _ => !onW b) ["REF-2"]
#eval expect "a page of either window, both changed and the second not proved filled" (joined "v" takeBoth 2)
  (rules (joined "v" takeBoth 2) fun b _ _ => onW b) ["REF-2"]

/-- `held = &w.pages[1]` and `other = &v.pages[2]`, the call, one read. -/
def apartWindows (read : Ev T) : Lowered :=
  body ([nd [.formRef "held" (at_ "w" [page 1]), .formRef "other" (at_ "v" [page 2])] [2],
    nd [takeBoth] [3],
    nd [read] [4]] ++ ending 4) 2
#eval expect "one call ends the page of the window not proved filled" (apartWindows readHeld)
  (rules (apartWindows readHeld) fun b _ _ => !onW b) ["REF-2"]
#eval expect "one call keeps the page of the window proved filled" (apartWindows readOther)
  (rules (apartWindows readOther) fun b _ _ => !onW b) []

/-! ## Aliases [REF-1]: an alias keeps the path it was given -/

/-- `held = &w.pages[1]`, `other = &held^`, `held` formed again at page 2, a
take, one read. -/
def rebound (read : Ev T) : Lowered :=
  body ([nd [.formRef "held" (at_ "w" [page 1]), .formRef "other" (via "held"),
      .formRef "held" (at_ "w" [page 2])] [2],
    nd [takeW] [3],
    nd [read] [4]] ++ ending 4)
#eval expect "an alias keeps the page its source left" (rebound readOther)
  (rules (rebound readOther) fun _ k _ => k == 1) []
#eval expect "the source rebound to a page not proved filled ends" (rebound readHeld)
  (rules (rebound readHeld) fun _ k _ => k == 1) ["REF-2"]

/-- `other = &held^[2..3]`, a range of the page `held` names, and a take. -/
def reslice (read : Ev T) : Lowered :=
  body ([nd [.formRef "held" (at_ "w" [page 1]), .formRange "other" (via "held") 2 3] [2],
    nd [takeW] [3],
    nd [read] [4]] ++ ending 4)
#eval expect "a range of a page variable is kept by its own end" (reslice readOther)
  (rules (reslice readOther) (fun _ k p => k == 1 && p == .upto 3) [(2, 3)]) []
#eval expect "and the page it was taken of ends" (reslice readHeld)
  (rules (reslice readHeld) (fun _ k p => k == 1 && p == .upto 3) [(2, 3)]) ["REF-2"]

/-! ## Loops [REF-1] -/

/-- `held = &w.pages[1]`; each iteration does `first`, then forms `held` again
at page 2, then does `last`; a read through `held` follows the loop if
`after`. -/
def looped (first last : List (Ev T)) (after : Bool) : Lowered :=
  body ([nd [.formRef "held" (at_ "w" [page 1])] [2],
    nd [.branch (B "go")] [3, 6],
    nd first [4],
    nd [.formRef "held" (at_ "w" [page 2])] [5],
    nd last [] (some 2),
    nd (if after then [readHeld] else []) [7]] ++ ending 7)
def isHeader : Sym → Bool | .header .. => true | _ => false

#eval expect "a page formed again after each take" (looped [readHeld, takeW] [] true)
  (rules (looped [readHeld, takeW] [] true) fun _ _ _ => false) []
-- The take meets the page an earlier iteration formed, under the header's identity.
#eval expect "a page carried into the loop, proved filled" (looped [takeW, readHeld] [] false)
  (rules (looped [takeW, readHeld] [] false) fun _ k _ => isHeader k) []
#eval expect "a page carried into the loop, not proved filled" (looped [takeW, readHeld] [] false)
  (rules (looped [takeW, readHeld] [] false) fun _ k _ => !isHeader k) ["REF-2"]
#eval expect "a page carried around the loop, proved filled" (looped [readHeld] [takeW] true)
  (rules (looped [readHeld] [takeW] true)) []
#eval expect "a page a backedge ends, read after the head" (looped [readHeld] [takeW] true)
  (rules (looped [readHeld] [takeW] true) fun _ _ _ => false).eraseDups ["REF-2"]

/-! ## Insertions and placements [OP-10] -/

/-- `held = &w.pages[1]`, then a call that writes `parts` and `len`. -/
def placing (parts : List WinPart) (direct : Bool := false) : Lowered :=
  let L := body ([nd [.formRef "held" (at_ "w" [page 1])] [2],
    nd [.call 1 [.ref (B "w")] (parts.map (fun p => at_ "w" [.part "Paged<u64>" p]) ++ [at_ "w" [.measure Layout.len]])
      none false] [3],
    nd [readHeld] [4]] ++ ending 4)
  { L with prog := L.prog.map fun b => { b with rowCalls := if direct then [2] else [] } }
#eval expect "a function's insertion keeps a page proved filled" (placing [.filled, .next]) (rules (placing [.filled, .next])) []
#eval expect "a function's insertion ends a page not proved filled" (placing [.filled, .next])
  (rules (placing [.filled, .next]) fun _ _ _ => false) ["REF-2"]
#eval expect "insert_at itself keeps a page proved filled" (placing [.filled, .next] true) (rules (placing [.filled, .next] true)) []
#eval expect "an end placement keeps a page and asks nothing" (placing [.next])
  (rules (placing [.next]) fun _ _ _ => false) []

/-! ## Windows inside pages [REF-2, OWN-7, OP-10] -/

/-- A reference formed at `path 1 2 3` below the parameter `x` of type `t`,
with a take on the window at `call`, then a read. -/
def nested (t : T) (formed called : List (StepR T)) (w heldTy : T) (read : List (StepR T)) : Lowered := { prog := [
  { params := [("x", t, .ref)], row := [rowWrites "x"], locals := [("held", heldTy, .ref)],
    nodes := [
      nd [.formRef "held" (via "x" formed)] [1],
      nd [.call 1 [.ref (via "x" called)]
        [via "x" (called ++ [.part w .last]), via "x" (called ++ [.measure Layout.len])] none false] [2],
      nd [.read (via "held" read)] [3],
      nd [.scopeExit [["x", "held"]]] [4],
      nd [retUnit] []] },
  { params := [("p", w, .ref)], nodes := [nd [retUnit] []] }] }

def outer : T := "Paged<Paged<u64>>"
/-- The window that is element `i` of page `k` of a window of windows. -/
def inner (k i : Sym) : List (StepR T) := [.page outer k, .index "Range<Paged<u64>>" i]
/-- Only the extents of the inner windows' pages are proved filled, or only the
outer window's elements. -/
def ofInner (b : RPlace T) : Bool := !b.steps.isEmpty

def innerPage := nested outer (inner 1 2 ++ [page 3]) (inner 1 2) "Paged<u64>" "Range<u64>" [elem 9]
#eval expect "a page of a window in a page, that window changed and the page proved filled" innerPage
  (rules innerPage fun b _ _ => ofInner b) []
#eval expect "a page of a window in a page, that window changed and the page not proved filled" innerPage
  (rules innerPage fun b _ _ => !ofInner b) ["REF-2"]
def innerAgain := nested outer (inner 1 2 ++ [page 3]) (inner 4 5) "Paged<u64>" "Range<u64>" [elem 9]
#eval expect "the same with the page and the index written again and proved equal" innerAgain
  (rules innerAgain (les := [(1, 4), (4, 1), (2, 5), (5, 2)])) []
def innerWindow := nested outer (inner 1 2) [] outer "Paged<u64>" [.measure Layout.len]
#eval expect "a window in a page, its slot of the outer window proved filled" innerWindow
  (rules innerWindow fun _ k p => k == 1 && p == .index 2) []
-- The callee may replace the outer window's last element whole, a proper
-- prefix of the path, so no bound keeps the reference [REF-2, WIN-2].
def innerPageOuter := nested outer (inner 1 2 ++ [page 3]) [] outer "Range<u64>" [elem 9]
#eval expect "a page of a window in a page, the outer window changed" innerPageOuter (rules innerPageOuter) ["REF-2"]

def rows : T := "Range<Box<Paged<u64>>>"
def row (i : Sym) : List (StepR T) := [.index rows i, .field 0]
/-- `held` below `x^[1..2][3].inner`, the take at `x^[4..5][6].inner`. -/
def ranged := nested rows (.range rows 1 2 :: row 3 ++ [page 7]) (.range rows 4 5 :: row 6) "Paged<u64>" "Range<u64>" [elem 9]
#eval expect "a page below a range written again, each endpoint proved equal" ranged
  (rules ranged (les := [(1, 2), (4, 5), (1, 4), (4, 1), (2, 5), (5, 2), (3, 6), (6, 3)])) []

/-! ## An index of the window not proved equal to the one written again

OP-10 ends "every such reference whose bound is not proved in the state after
the call", and the bound is the reference's own: that its page is still filled
in the window it was formed into. The state after the call may prove it of
`x^[1].inner` where nothing relates 1 and 2, as a postcondition over both does.
A reference to a window itself "names the window and stays valid": the two
paths are equal or disjoint [OWN-7], so `held` names the changed window or one
the call does not reach. -/

/-- Whether a bound is about no window at index 2: the derivation proves
nothing of the window the call names. -/
def notOfCalled (b : RPlace T) : Bool := !b.steps.any fun | .index _ (.at 2) => true | _ => false

def besideWindow := nested rows (row 1) (row 2) "Paged<u64>" "Paged<u64>" [.measure Layout.len]
def besidePage := nested rows (row 1 ++ [page 3]) (row 2) "Paged<u64>" "Range<u64>" [elem 9]
def besideElement := nested rows (row 1 ++ [.index "Paged<u64>" 3]) (row 2) "Paged<u64>" "u64" []
#eval expect "a reference to a window itself, the changed window's index not proved equal" besideWindow
  (rules besideWindow) []
#eval expect "a page proved filled in its own window, the changed window's index not proved equal" besidePage
  (rules besidePage (fun b _ _ => notOfCalled b) (bound := notOfCalled)) []
#eval expect "an element proved filled in its own window, the changed window's index not proved equal" besideElement
  (rules besideElement (bound := notOfCalled)) []
-- A range of the elements that hold the windows is above them, whatever bound is proved.
def besideRange := nested rows [.range rows 1 3] (row 2) "Paged<u64>" rows [.index rows 9, .field 0, .measure Layout.len]
#eval expect "a range of the elements that hold the changed window" besideRange
  (rules besideRange (les := [(1, 3)])) []
-- The control of the page: only the bound in the window the call names is proved.
#eval expect "a page proved filled only in the window the call names" besidePage
  (rules besidePage fun b _ _ => !notOfCalled b) ["REF-2"]

/-! ## Two windows reached by steps of different kinds

`x^[5..6][1]` and `x^[2]` are elements of one storage at one depth, as are
`x^.pages[4][1]` and `x^[2]`, so each path shows which of its places is the
window, and the bound is again the reference's own [OP-10, OWN-7]. -/

/-- `L` is accepted where after the call the bounds of the window `held` was
formed into, at index 1, are proved, and `held` ends where only those of the
window the call names, at index 2, are. -/
def expectOwn (name : String) (L : Lowered) : IO Unit := do
  expect s!"{name}, its own window's bound proved" L (rulesWhereAfter 1 L [(5, 6)]) []
  expect s!"{name}, the called window's bound proved" L (rulesWhereAfter 2 L [(5, 6)]) ["REF-2"]

def throughRange (i : Sym) : List (StepR T) := .range rows 5 6 :: row i
def third : StepR T := .index "Paged<u64>" 3
#eval expectOwn "a page through a range, the call written directly"
  (nested rows (throughRange 1 ++ [page 3]) (row 2) "Paged<u64>" "Range<u64>" [elem 9])
#eval expectOwn "an element through a range, the call written directly"
  (nested rows (throughRange 1 ++ [third]) (row 2) "Paged<u64>" "u64" [])
#eval expectOwn "a page written directly, the call through a range"
  (nested rows (row 1 ++ [page 3]) (throughRange 2) "Paged<u64>" "Range<u64>" [elem 9])
#eval expectOwn "an element written directly, the call through a range"
  (nested rows (row 1 ++ [third]) (throughRange 2) "Paged<u64>" "u64" [])
#eval expectOwn "a page of a window in a page, the call at its flat index"
  (nested outer (inner 4 1 ++ [page 3]) [.index outer 2] "Paged<u64>" "Range<u64>" [elem 9])
#eval expectOwn "a page of a window at a flat index, the call at a window in a page"
  (nested outer [.index outer 1, page 3] (inner 4 2) "Paged<u64>" "Range<u64>" [elem 9])

/-! ## Windows below several ranges, segments and pages

A step after a range, a segment, `all` or a page selects among the elements
that step selected, so it goes no deeper in storage [REF-4, OWN-7]. In each
body the derivation proves after the call the bounds of one exact place:
the reference's own window keeps the reference, and the window the call names
does not [OP-10]. -/

/-- The rules the model rejects by, where the derivation proves every bound up
to the call, and after it only those of the place `x^` followed by `at'`. -/
def rulesAt (at' : List (StepR T)) (L : Lowered) : List String :=
  (checkOwnership pcells (fun _ j q => match q with
    | .ne .. | .lt .. | .apart .. => false
    | .le a b => a == b || [(5, 6), (7, 8)].contains (a, b)
    | .pageFilled _ _ _ b | .ltLen _ b | .leLen _ b => decide (j < 2) || b.steps == at'
    | _ => true) L.prog).map (·.rule)

/-- A page and an element of the window at `own`, with the call at `called`. -/
def expectWindows (name : String) (t : T) (own called : List (StepR T)) : IO Unit := do
  for (kind, below, heldTy, read) in
      [("a page", page 3, "Range<u64>", [elem 9]), ("an element", third, "u64", [])] do
    let L := nested t (own ++ [below]) called "Paged<u64>" heldTy read
    expect s!"{kind}, {name}, its own window's bound proved" L (rulesAt own L) []
    expect s!"{kind}, {name}, the called window's bound proved" L (rulesAt called L) ["REF-2"]
  -- A reference to the window itself needs no bound [OP-10].
  let L := nested t own called "Paged<u64>" "Paged<u64>" [.measure Layout.len]
  expect s!"the window itself, {name}" L (rulesAt called L) []

def twoRanges (i : Sym) : List (StepR T) := .range rows 5 6 :: .range rows 7 8 :: row i
#eval expectWindows "through a range of a range, the call written directly" rows (twoRanges 1) (row 2)
#eval expectWindows "written directly, the call through a range of a range" rows (row 1) (twoRanges 2)
#eval expectWindows "through one range, the call through a range of another" rows (throughRange 1) (twoRanges 2)

def boxes : T := "Segments<Box<Paged<u64>>>"
def inSegment (i : Sym) : List (StepR T) := .segment boxes 4 :: row i
def inAll (i : Sym) : List (StepR T) := .segAll boxes :: row i
#eval expectWindows "in a segment, the call through all" boxes (inSegment 1) (inAll 2)
#eval expectWindows "through all, the call in a segment" boxes (inAll 1) (inSegment 2)

def deep : T := "Paged<Paged<Paged<u64>>>"
def deepPage (k i : Sym) : List (StepR T) := [.page deep k, .index "Range<Paged<Paged<u64>>>" i]
#eval expectWindows "in a page of a window in a page, the call at flat indices" deep
  (deepPage 4 1 ++ inner 7 8) [.index deep 2, .index outer 9]
#eval expectWindows "at flat indices, the call in a page of a window in a page" deep
  [.index deep 1, .index outer 9] (deepPage 4 2 ++ inner 7 8)
#eval expectWindows "through a range of a paged window, the call in a page" outer
  [.range outer 5 6, .index outer 1] (inner 4 2)

/-- A page of the outer window holds inner windows and is no reference into
one, so a take on an inner window asks nothing of it. -/
def pageAbove := nested outer [.page outer 4] [.index outer 2] "Paged<u64>" "Range<Paged<u64>>"
  [.index "Range<Paged<u64>>" 9, .measure Layout.len]
#eval expect "a page of windows, a take on a window it may hold" pageAbove (rulesAt [.index outer 2] pageAbove) []
/-- An element of the middle window, a take on an innermost one below it. -/
def windowAbove := nested deep (deepPage 4 1) [.index deep 2, .index outer 9] "Paged<u64>" outer [.measure Layout.len]
#eval expect "a window of windows, a take on a window it may hold" windowAbove (rulesAt [] windowAbove) []

/-! ## A row that removes elements, applied by the body itself, at an unrelated index [OP-10] -/

def direct (L : Lowered) : Lowered := { L with prog := L.prog.map fun b => { b with rowCalls := [1] } }
#eval expect "take_back on a window that may be the page's own" (direct besidePage) (rules (direct besidePage)) ["REF-2"]
#eval expect "take_back on a window that may be the element's own" (direct besideElement)
  (rules (direct besideElement)) ["REF-2"]
#eval expect "take_back beside a reference to a window itself" (direct besideWindow) (rules (direct besideWindow)) []
#eval expect "take_back beside a range of the elements that hold the windows" (direct besideRange)
  (rules (direct besideRange) (les := [(1, 3)])) []

/-! ## An end take written as a place operation, at an index written again [OP-10, OWN-7]

The place form of `take_back` removes the last element of the window it names.
It ends every reference into that window formed before it, whatever bound
still holds, and a reference to the window itself stays valid. Two index paths
of one shape name one place or disjoint ones, so a reference to the window at
`x^[1].inner` is never into the one at `x^[2].inner`. -/

/-- `held` formed at `formed` below the parameter `x` of type `t`, an end take
at `called`, then a read through `held`. -/
def taken (t : T) (formed called : List (StepR T)) (heldTy : T) (read : List (StepR T)) : Lowered := { prog := [
  { params := [("x", t, .ref)], row := [rowWrites "x"],
    locals := [("held", heldTy, .ref), ("last", "u64", .own)],
    nodes := [
      nd [.formRef "held" (via "x" formed)] [1],
      nd [.pop (via "x" called) "last"] [2],
      nd [.read (via "held" read)] [3],
      nd [.scopeExit [["x", "held", "last"]]] [4],
      nd [retUnit] []] }] }

/-- The verdict is `want` both where nothing relates the two indices and where
the derivation proves them equal. -/
def expectTaken (name : String) (L : Lowered) (want : List String) : IO Unit := do
  expect name L (rules L (les := [(5, 6), (7, 8)])) want
  expect s!"{name}, the indices proved equal" L
    (rules L (les := [(5, 6), (7, 8), (1, 2), (2, 1)])) want

def len : List (StepR T) := [.measure Layout.len]
#eval expectTaken "an end take beside a reference to a window itself"
  (taken rows (row 1) (row 2) "Paged<u64>" len) []
#eval expectTaken "an end take beside a reference to the element that holds a window"
  (taken rows [.index rows 1] (row 2) "Box<Paged<u64>>" (.field 0 :: len)) []
#eval expectTaken "an end take beside a range of the elements that hold the windows"
  (taken rows [.range rows 5 6] (row 2) rows ([.index rows 9, .field 0] ++ len)) []
#eval expectTaken "an end take beside a window reached through a range"
  (taken rows (throughRange 1) (row 2) "Paged<u64>" len) []
#eval expectTaken "an end take through a range beside a window written directly"
  (taken rows (row 1) (twoRanges 2) "Paged<u64>" len) []
#eval expectTaken "an end take at a flat index beside a window in a page"
  (taken outer (inner 4 1) [.index outer 2] "Paged<u64>" len) []
#eval expectTaken "an end take beside a page of the windows"
  (taken outer [.page outer 4] [.index outer 2] "Range<Paged<u64>>" (.index "Range<Paged<u64>>" 9 :: len)) []

-- The controls: a reference that may be into the window ends, whatever bound is proved.
#eval expectTaken "an end take beside an element of a window at another index"
  (taken rows (row 1 ++ [third]) (row 2) "u64" []) ["REF-2"]
#eval expectTaken "an end take beside a page of a window at another index"
  (taken rows (row 1 ++ [page 3]) (row 2) "Range<u64>" [elem 9]) ["REF-2"]
#eval expectTaken "an end take beside a range of a window at another index"
  (taken rows (row 1 ++ [.range "Paged<u64>" 7 8]) (row 2) "Range<u64>" [elem 9]) ["REF-2"]
#eval expectTaken "an end take beside an empty range of a window at another index"
  (taken rows (row 1 ++ [.range "Paged<u64>" 7 7]) (row 2) "Range<u64>" len) ["REF-2"]
#eval expectTaken "an end take beside an element of a window reached through a range"
  (taken rows (throughRange 1 ++ [third]) (row 2) "u64" []) ["REF-2"]
#eval expectTaken "an end take beside a page of a window in a page"
  (taken outer (inner 4 1 ++ [page 3]) [.index outer 2] "Range<u64>" [elem 9]) ["REF-2"]

/-! ## A cursor whose target a loop leaves unknown [REF-1, REF-2] -/

/-- `cursor` descends the nodes from `root.inner`; after the loop `held` is
formed at `place`, a function takes from the cursor's window, and `read` follows. -/
def cursorTake (place : RPlace T) (heldTy : T) (read : RPlace T) : Lowered := { prog := [
  { locals := [("root", "Box<Node>", .own), ("go", "bool", .own), ("cursor", "Node", .ref), ("held", heldTy, .ref)],
    nodes := [
      nd [.init "root" (.leaf (lit (boxed (strct [storage 0 1 0 [none]]))))] [1],
      nd [.init "go" (.leaf (lit (bool false))), .formRef "cursor" (at_ "root" [.field 0])] [2],
      nd [.branch (B "go")] [3, 4],
      nd [.formRef "cursor" (via "cursor" [.field 1, .field 0])] [] (some 2),
      nd [.formRef "held" place] [5],
      nd [.call 1 [.ref (via "cursor" [.field 0])]
        [via "cursor" [.field 0, .part "Slots<u64>" .last], via "cursor" [.field 0, .measure Layout.len]] none false] [6],
      nd [.read read] [7],
      nd [.scopeExit [["root", "go", "cursor", "held"]]] [8],
      nd [retStatus 0] []] },
  { params := [("p", "Slots<u64>", .ref)], nodes := [nd [retUnit] []] }] }
def slot : StepR T := .index "Slots<u64>" 3
def cursorWindow := cursorTake (via "cursor" [.field 0]) "Slots<u64>" (via "held" [.measure Layout.len])
def cursorSelf := cursorTake (via "cursor" [.field 0]) "Slots<u64>" (via "cursor" [.field 0, .measure Layout.len])
def cursorSlot := cursorTake (via "cursor" [.field 0, slot]) "u64" (via "held")
def rootSlot := cursorTake (at_ "root" [.field 0, .field 0, slot]) "u64" (via "held")
#eval expect "the window of a cursor, taken from through it" cursorWindow (rules cursorWindow (bound := fun _ => false)) []
#eval expect "the cursor itself" cursorSelf (rules cursorSelf (bound := fun _ => false)) []
#eval expect "a slot of the cursor's window, its bound not proved" cursorSlot
  (rules cursorSlot (bound := fun _ => false)) ["REF-2"]
#eval expect "a slot of a window the cursor may have reached, its bound not proved" rootSlot
  (rules rootSlot (bound := fun _ => false)) ["REF-2"]

end PageReferenceTest
