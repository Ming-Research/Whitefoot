import Fixtures.OwnershipCases

/-!
# Probes of the ownership model's judgments of references

Each probe is a body chapter 7 judges and the verdict the specification
gives it, checked against `checkOwnership` (or, for a body the construct
table never produces, against `programFormed`); a probe that fails stops the
build with the verdict the model gave. They pin judgments the transcribed
cases do not reach: a payload selected before and carried around a loop, an
end take beside a reference to the window itself, a call whose row may remove
or insert elements of a window beside a reference to an element, a range or a
page of it, a counted binder written through a reference to it, a
write of an element through a range reference, a range formed through a
summarized location, a reference below a cursor at a loop that rebinds
neither, and a reference variable used as a value.
-/

namespace OwnProbe

open Kernel OwnFixture

/-- The types these probes add to the fixtures' table. -/
def extraRows : List TRow := [
  { name := "Chain", variants := [[], ["u64", "Box<Chain>"]] },
  { name := "Box<Chain>", fields := ["Chain"], cell := true, releaseAction := true },
  { name := "Slots<Slots<u64>>", elem := some "Slots<u64>", window := true, rangeKind := some .contiguous },
  { name := "Node", fields := ["Slots<u64>", "Box<Node>"] },
  { name := "Box<Node>", fields := ["Node"], cell := true, releaseAction := true },
  { name := "Pair", fields := ["u64", "Slots<u64>", "Box<Pair>"] },
  { name := "Box<Pair>", fields := ["Pair"], cell := true, releaseAction := true },
  { name := "Box<Paged<u64>>", fields := ["Paged<u64>"], cell := true, releaseAction := true },
  { name := "Range<Box<Paged<u64>>>", elem := some "Box<Paged<u64>>", rangeKind := some .contiguous },
  { name := "Paged<Paged<u64>>", elem := some "Paged<u64>", window := true, rangeKind := some .run, pageSize := 4 },
  { name := "Range<Paged<u64>>", elem := some "Paged<u64>", rangeKind := some .contiguous },
  { name := "Paged<Paged<Paged<u64>>>", elem := some "Paged<Paged<u64>>", window := true, rangeKind := some .run,
    pageSize := 4 },
  { name := "Range<Paged<Paged<u64>>>", elem := some "Paged<Paged<u64>>", rangeKind := some .contiguous },
  { name := "Segments<Box<Paged<u64>>>", elem := some "Box<Paged<u64>>", segmented := true, rangeKind := some .contiguous }]

/-- The row of a type, from these probes' rows and the fixtures'. -/
def prow (t : T) : TRow := ((extraRows ++ rows).find? (·.name == t)).getD { name := t }

/-- The cells chapter 7 reads, from `prow`. -/
def pcells : TypeCells T where
  copy t := (prow t).copy
  dropStatus t := (prow t).dropStatus
  fields t := (prow t).fields
  variants t := (prow t).variants
  elem t := (prow t).elem
  window t := (prow t).window
  subscript := subscriptOf
  rangeKind t := (prow t).rangeKind
  pageSize t := (prow t).pageSize
  segmentExtent _ _ _ := none
  segmented t := (prow t).segmented
  handle t := (prow t).handle
  primitive t := (prow t).primitive
  scalar := scalarOf
  cell t := (prow t).cell
  releaseAction t := (prow t).releaseAction
  word := "u64"
  size t := (prow t).size
  noValue t := (prow t).run
  run t := (prow t).run

/-- A rejection, for a failing probe's message. -/
def showRejection (r : OwnRejection) : String := r.rule ++ " at node " ++ toString r.node ++ ": " ++ r.payload

/-- The header summaries of every body of the program settle. -/
def expectSettled (name : String) (L : Lowered) : IO Unit :=
  let fs := unsettledIn pcells L
  if fs.isEmpty then pure ()
  else throw (IO.userError s!"probe fails: {name}, the header summaries of functions {fs} do not settle")

/-- The model accepts the program (`want = none`) or gives a rejection of the
rule `want`, and the header summaries of its bodies settle. -/
def expectVerdict (name : String) (L : Lowered) (want : Option String) : IO Unit := do
  let got := checkOwnership pcells L.pr L.prog
  let ok : Bool := match want with
    | none => got.isEmpty
    | some r => got.any (·.rule == r)
  if !ok then
    throw (IO.userError ("probe fails: " ++ name ++ ", want " ++ want.getD "acceptance" ++ ", got " ++
      toString (got.map showRejection)))
  expectSettled name L

/-- Whether the program's nodes are formed is `want`, and the header
summaries of its bodies settle. -/
def expectFormed (name : String) (L : Lowered) (want : Bool) : IO Unit := do
  if programFormed pcells L.pr L.prog != want then
    throw (IO.userError s!"probe fails: {name}, formed {!want}, want {want}")
  expectSettled name L

/-! ## A payload selected before, carried around a loop [REF-1, REF-2] -/

/-- `ref1-pos-iterative-owned-link-descent`, a run case: a cursor descends a
chain of boxed links, each iteration selecting the payload of the current
link by a match arm and rebinding the cursor below it. The loop head's
summary makes the cursor a cover whose retained suffix holds the arm's payload
step; the formation `&rest^.inner` newly writes only a field. -/
def probeDescent : Lowered := { prog := [{
    locals := [("end", "Chain", .own), ("root", "Box<Chain>", .own), ("i", "u64", .own), ("item", "Chain", .own),
      ("cursor", "Chain", .ref), ("total", "u64", .own), ("value", "u64", .ref), ("rest", "Box<Chain>", .ref)],
    nodes := [
      nd [.init "end" (.leaf (lit (strct [])))] [1],
      nd [.init "root" (.agg true 0 [mv (B "end")])] [2],
      nd [.init "i" (.leaf (lit (u 0)))] [3],
      nd [] [4, 6] none (some "i"),
      nd [.init "item" (.agg false 1 [bare (B "i"), mv (B "root")])] [5],
      nd [.assign (B "root") (.agg true 0 [mv (B "item")]), .scopeExit [["item"]]] [] (some 3),
      nd [.scopeExit [["i"]]] [7],
      nd [.formRef "cursor" (at_ "root" [.field 0])] [8],
      nd [.init "total" (.leaf (lit (u 0)))] [9],
      nd [.test (via "cursor") 0] [10, 11],
      nd [] [13],
      nd [.selectRef (via "cursor") 1 [("value", 0), ("rest", 1)]] [12],
      nd [.read (via "value"), .assign (B "total") (.leaf (lit (u 0))),
          .formRef "cursor" (via "rest" [.field 0]), .scopeExit [["value", "rest"]]] [] (some 9),
      nd [.scopeExit [["end", "root", "cursor", "total"]]] [14],
      nd [retStatus 0] []] }] }
#eval expectVerdict "ref1-pos-iterative-owned-link-descent" probeDescent none

/-! ## End takes [OP-10] -/

/-- `msr3-pos-entry-written-reference-ensures`, accepted under the specification: an
end take through a reference parameter, then the parameter passed on. A
reference to the window itself names the window and stays valid. -/
def probePopKeeps : Lowered := { prog := [
    { nodes := [nd [retStatus 0] []] },
    { params := [("window", "Slots<u64>", .ref)], locals := [("last", "u64", .own)],
      nodes := [
        nd [.pop (via "window") "last"] [1],
        nd [.call 2 [.ref (via "window"), .own (bare (B "last"))] [via "window"] [] false] [2],
        nd [.scopeExit [["last"]]] [3],
        nd [retUnit] []] },
    { params := [("window", "Slots<u64>", .ref), ("value", "u64", .own)],
      nodes := [nd [.scopeExit [["value"]]] [1], nd [retUnit] []] }] }
#eval expectVerdict "msr3-pos-entry-written-reference-ensures (keep)" probePopKeeps none

/-- An end take ends an element reference into the window, whatever bound it
was formed under: `0 < s.len` is proved, and the take still ends it. -/
def probePopEnds : Lowered := {
  prog := [{
    locals := [("s", "Slots<u64>", .own), ("observed", "u64", .ref), ("y", "u64", .own), ("seen", "u64", .own)],
    nodes := [
      nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [1],
      nd [.formRef "observed" (at_ "s" [.index "Slots<u64>" 0])] [2],
      nd [.pop (B "s") "y"] [3],
      nd [.init "seen" (.leaf (bare (via "observed")))] [4],
      nd [.scopeExit [["s", "observed", "y", "seen"]]] [5],
      nd [retStatus 0] []] }],
  facts := [(0, .ltLen 0 (B "s"))] }
#eval expectVerdict "an end take ends an element reference" probePopEnds (some "REF-2")

/-! ## Calls whose rows may remove elements [OP-10, WIN-2] -/

/-- `ref2-neg-element-reference-after-range-row-pop`: the row of `pop_at`,
substituted, writes `outer[0..2][1].last` and `outer[0..2][1].len`, which may
take back the slot `observed = &outer[1][0]` names; nothing proves its bound
after the call. -/
def probeRangeRowPop : Lowered := {
  prog := [{
      locals := [("outer", "Slots<Slots<u64>>", .own), ("observed", "u64", .ref), ("got", "u64", .own),
        ("seen", "u64", .own)],
      nodes := [
        nd [.init "outer" (.leaf (lit (storage 2 3 0
          [some (storage 0 4 0 [none, none, none, none]), some (storage 1 4 0 [some (u 5), none, none, none]), none])))] [1],
        nd [.formRef "observed" (at_ "outer" [.index "Slots<Slots<u64>>" 1, .index "Slots<u64>" 0])] [2],
        nd [.call 1 [.ref (at_ "outer" [.range "Slots<Slots<u64>>" 0 2]), .own (lit (u 1))]
            [at_ "outer" [.range "Slots<Slots<u64>>" 0 2, .index "Slots<Slots<u64>>" 1, .part "Slots<u64>" .last],
             at_ "outer" [.range "Slots<Slots<u64>>" 0 2, .index "Slots<Slots<u64>>" 1, .measure Layout.len]]
            ["got"] false] [3],
        nd [.init "seen" (.leaf (bare (via "observed")))] [4],
        nd [.scopeExit [["outer", "observed", "got", "seen"]]] [5],
        nd [retStatus 0] []] },
    { params := [("part", "Range<Slots<u64>>", .ref), ("i", "u64", .own)],
      nodes := [nd [.ret [.leaf (lit (u 0))] none] []] }],
  facts := [(0, .le 0 2), (0, .leLen 2 (B "outer"))] }
#eval expectVerdict "ref2-neg-element-reference-after-range-row-pop" probeRangeRowPop (some "REF-2")

/-- `observed = &w[0]`, then a call whose row is that of `take_back` (`w.last`
and `w.len`) or of `remove_at` (`w.filled` and `w.len`). With `direct` the call
applies the window row itself, which ends the reference whatever bound still
holds, as `pop` does. Otherwise it calls a function that declares the row,
which keeps the reference exactly where `0 < w.len` is proved after the call,
as in `ref2-pos-slot-reference-after-user-length-ensures` and
`ref2-neg-reference-after-user-remove` [OP-10]. -/
def probeRowRemoves (atIndex direct proved : Bool) : Lowered := {
  prog := [{
      rowCalls := if direct then [2] else []
      locals := [("w", "Slots<u64>", .own), ("observed", "u64", .ref), ("got", "u64", .own), ("seen", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 3 4 0 [some (u 1), some (u 2), some (u 3), none])))] [1],
        nd [.formRef "observed" (at_ "w" [.index "Slots<u64>" 0])] [2],
        nd [.call 1 [.ref (B "w")]
            [at_ "w" [.part "Slots<u64>" (if atIndex then .filled else .last)], at_ "w" [.measure Layout.len]]
            ["got"] false] [3],
        nd [.init "seen" (.leaf (bare (via "observed")))] [4],
        nd [.scopeExit [["w", "observed", "got", "seen"]]] [5],
        nd [retStatus 0] []] },
    { params := [("window", "Slots<u64>", .ref)], nodes := [nd [.ret [.leaf (lit (u 0))] none] []] }],
  facts := if proved then [(0, .ltLen 0 (B "w"))] else [] }
#eval expectVerdict "an end take ends a reference whose bound still holds"
  (probeRowRemoves false true true) (some "REF-2")
#eval expectVerdict "a removal at an index ends a reference whose bound still holds"
  (probeRowRemoves true true true) (some "REF-2")
#eval expectVerdict "a function that may take back keeps a reference whose bound is proved"
  (probeRowRemoves false false true) none
#eval expectVerdict "a function that may remove keeps a reference whose bound is proved"
  (probeRowRemoves true false true) none
#eval expectVerdict "a function that may take back ends a reference whose bound is not proved"
  (probeRowRemoves false false false) (some "REF-2")
#eval expectVerdict "a function that may remove ends a reference whose bound is not proved"
  (probeRowRemoves true false false) (some "REF-2")

/-- `held`, a reference into the window `w` or below its element 0, then a
call whose row writes `w`'s `last` or `filled` part and `w.len`, then a read
through `held`. `facts` are what the derivation proves at the nodes of the
body: 1 forms the reference, 2 calls, and 3 reads in the state after the
call. -/
def probeRowCall (t : T) (slot : Owned) (form : Ev T) (heldTy : T) (read : RPlace T) (part : WinPart)
    (direct : Bool) (nodeFacts : List (Pt × Query T)) : Lowered := {
  prog := [{
      rowCalls := if direct then [2] else []
      locals := [("w", t, .own), ("held", heldTy, .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 3 0 [some slot, some slot, none])))] [1],
        nd [form] [2],
        nd [.call 1 [.ref (B "w")] [at_ "w" [.part t part], at_ "w" [.measure Layout.len]] [] false] [3],
        nd [.init "seen" (.leaf (bare read))] [4],
        nd [.scopeExit [["w", "held", "seen"]]] [5],
        nd [retStatus 0] []] },
    { params := [("window", t, .ref)], nodes := [nd [retUnit] []] }],
  nodeFacts := nodeFacts }

/-- `held = &w[0..2]`, its bound `2 <= w.len` proved at the nodes given. -/
def probeRangeRowCall (part : WinPart) (direct : Bool) (nodes : List Nat) : Lowered :=
  probeRowCall "Slots<u64>" (u 1) (.formRange "held" (B "w") 0 2) "Range<u64>"
    (via "held" [.index "Range<u64>" 0]) part direct
    ([1, 2, 3].map (fun j => ((0, j), .le 0 2)) ++ nodes.map fun j => ((0, j), .leLen 2 (B "w")))

-- A range is kept or ended as an element is, by `hi <= w.len` after the call.
#eval expectVerdict "a function that may take back keeps a range whose end is proved filled"
  (probeRangeRowCall .last false [1, 2, 3]) none
#eval expectVerdict "a function that may remove keeps a range whose end is proved filled"
  (probeRangeRowCall .filled false [1, 2, 3]) none
#eval expectVerdict "a removal at an index ends a range whose end is still proved filled"
  (probeRangeRowCall .filled true [1, 2, 3]) (some "REF-2")
-- The bound is the state's after the call: its proof before the call is none.
#eval expectVerdict "a range's bound proved only before a function's take keeps nothing"
  (probeRangeRowCall .last false [1, 2]) (some "REF-2")
#eval expectVerdict "a range's bound proved only before a function's removal keeps nothing"
  (probeRangeRowCall .filled false [1, 2]) (some "REF-2")

/-- `held = &w[0]`, its bound proved at the nodes given. -/
def probeElementRowCall (part : WinPart) (nodes : List Nat) : Lowered :=
  probeRowCall "Slots<u64>" (u 1) (.formRef "held" (at_ "w" [.index "Slots<u64>" 0])) "u64" (via "held")
    part false (nodes.map fun j => ((0, j), .ltLen 0 (B "w")))
#eval expectVerdict "an element's bound proved only before a function's take keeps nothing"
  (probeElementRowCall .last [1, 2]) (some "REF-2")
#eval expectVerdict "an element's bound proved after a function's take keeps the reference"
  (probeElementRowCall .last [1, 3]) none

/-- As `expectVerdict`, where the derivation proves every question asked of
it: what the model still ends, no fact after the call could keep. -/
def expectWhereProved (name : String) (L : Lowered) (want : Option String) : IO Unit := do
  let got := (checkOwnership pcells (fun _ _ _ => true) L.prog).map (·.rule)
  if got != want.toList then
    throw (IO.userError s!"probe fails: {name}, want {want.toList}, got {got}")

/-- `held = &w.pages[0]`, as in `ref2-pos-page-reference-after-user-length-ensures`,
or with `below` `held = &w.pages[0][0]`, as in
`ref2-pos-page-reference-element-after-user-length-ensures`. -/
def probePageRowCall (part : WinPart) (direct below : Bool) : Lowered :=
  let page : StepR T := .page "Paged<u64>" 0
  let first : StepR T := .index "Range<u64>" 0
  probeRowCall "Paged<u64>" (u 1) (.formRef "held" (at_ "w" (if below then [page, first] else [page])))
    (if below then "u64" else "Range<u64>") (if below then via "held" else via "held" [first]) part direct []
#eval expectWhereProved "a function's take keeps an element whose bound is proved" (probeElementRowCall .last []) none
#eval expectWhereProved "a function's take keeps a page whose extent is proved filled"
  (probePageRowCall .last false false) none
#eval expectWhereProved "a function's removal keeps a page whose extent is proved filled"
  (probePageRowCall .filled false false) none
#eval expectWhereProved "a function's take keeps an element of a page whose slot is proved filled"
  (probePageRowCall .last false true) none
#eval expectWhereProved "a removal at an index ends a page whose extent is proved filled"
  (probePageRowCall .filled true false) (some "REF-2")

/-- The question each reference is kept by, proved only at the node given. -/
def probePageFact (below : Bool) (node : Nat) : Lowered :=
  { probePageRowCall .last false below with
    facts := [(0, .ltPageCount "Paged<u64>" 0 (B "w")), (0, .ltLen 0 (at_ "w" [.page "Paged<u64>" 0])),
      (0, .ltLen 0 (via "held"))]
    nodeFacts := [((0, node), .pageFilled "Paged<u64>" 0 (if below then .index 0 else .whole (via "held")) (B "w"))] }
#eval expectVerdict "a page's extent proved filled after a take" (probePageFact false 3) none
#eval expectVerdict "a page's extent proved filled only before a take" (probePageFact false 2) (some "REF-2")
#eval expectVerdict "a page's element proved filled after a take" (probePageFact true 3) none
#eval expectVerdict "a page's element proved filled only before a take" (probePageFact true 2) (some "REF-2")

/-- `held` formed at or below a window of a parameter, then a function's take
on the window, whose path is written again with `window 2` where `held` was
formed with `window 1`, and then a read through `held`. -/
def probeWindowCall (params : List (String × T × BindMode)) (syms : List (Sym × String))
    (window : Nat → List (StepR T) → RPlace T) (below : List (StepR T)) (heldTy : T) (read : List (StepR T)) :
    Lowered :=
  { prog := [
      { params, syms, row := [rowWrites ((params.map (·.1)).headD "")],
        locals := [("held", heldTy, .ref), ("seen", "u64", .own)],
        nodes := [
          nd [.formRef "held" (window 1 below)] [1],
          nd [.call 1 [.ref (window 2 [])] [window 2 [.part "Paged<u64>" .last], window 2 [.measure Layout.len]]
            [] false] [2],
          nd [.init "seen" (.leaf (bare (via "held" read)))] [3],
          nd [.scopeExit [params.map (·.1) ++ ["held", "seen"]]] [4],
          nd [retUnit] []] },
      { params := [("window", "Paged<u64>", .ref)], nodes := [nd [retUnit] []] }] }

/-- `held` at or below `rows^[0].inner`, as in
`ref2-pos-run-element-page-reference-after-user-length-ensures`: each writing
of the index has its own symbol, 1 and 2. -/
def probeRewrittenIndex : List (StepR T) → T → List (StepR T) → Lowered :=
  probeWindowCall [("rows", "Range<Box<Paged<u64>>>", .ref)] []
    fun i s => via "rows" ([.index "Range<Box<Paged<u64>>>" (.at i), .field 0] ++ s)
/-- `held = &window^.pages[number]`, as in
`ref2-pos-page-reference-symbolic-index-after-user-length-ensures`. -/
def symbolicPage : Lowered :=
  probeWindowCall [("window", "Paged<u64>", .ref), ("number", "u64", .own)] [(3, "number")]
    (fun _ s => via "window" s) [.page "Paged<u64>" 3] "Range<u64>" [.index "Range<u64>" 4]
/-- `held = &p.inner.pages[0]` in a box, as in
`ref2-pos-box-held-page-reference-after-user-length-ensures`. -/
def boxedPage : Lowered :=
  probeWindowCall [("p", "Box<Paged<u64>>", .ref)] []
    (fun _ s => via "p" ([.field 0] ++ s)) [.page "Paged<u64>" 3] "Range<u64>" [.index "Range<u64>" 4]
/-- The rules the model rejects by, where the derivation proves every bound up
to the call, and after it only those of the window at index `own`. No two
values are distinct, and only the pairs `les` are ordered. -/
def rulesWhereAfter (own : Sym) (L : Lowered) (les : List (Sym × Sym) := []) : List String :=
  (checkOwnership pcells (fun _ j q => match q with
    | .ne .. | .lt .. | .apart .. => false
    | .le a b => a == b || les.contains (a, b)
    | .pageFilled _ _ _ b | .ltLen _ b | .leLen _ b =>
      decide (j < 2) || b.steps.all fun | .index _ i => i == own | _ => true
    | _ => true) L.prog).map (·.rule)
def expectRules (name : String) (got want : List String) : IO Unit := do
  if got != want then throw (IO.userError s!"probe fails: {name}, want {want}, got {got}")
def rewrittenPage := probeRewrittenIndex [.page "Paged<u64>" 3] "Range<u64>" [.index "Range<u64>" 4]
def rewrittenElement := probeRewrittenIndex [.index "Paged<u64>" 3] "u64" []
-- The bound is asked of the window the reference was formed into, at index 1.
#eval expectRules "a page filled in its own window, the index written again" (rulesWhereAfter 1 rewrittenPage) []
#eval expectRules "a page not proved filled in its own window" (rulesWhereAfter 2 rewrittenPage) ["REF-2"]
#eval expectRules "an element not proved filled in its own window" (rulesWhereAfter 2 rewrittenElement) ["REF-2"]

/-- The rules the model rejects by, where of the questions about a page the
derivation proves those `filled` accepts, and also every bound and `4 <= 5`. -/
def rulesWhereFilled (filled : PagePart T → Bool) (L : Lowered) : List String :=
  (checkOwnership pcells (fun _ _ q => match q with
    | .ne .. | .lt .. | .apart .. => false
    | .le a b => a == 4 && b == 5
    | .pageFilled _ _ part _ => filled part
    | _ => true) L.prog).map (·.rule)
def isWhole : PagePart T → Bool | .whole _ => true | _ => false
#eval expectRules "a page at a symbolic index proved filled" (rulesWhereFilled isWhole symbolicPage) []
#eval expectRules "a page at a symbolic index not proved filled" (rulesWhereFilled (fun _ => false) symbolicPage) ["REF-2"]
#eval expectRules "a page of a boxed window proved filled" (rulesWhereFilled isWhole boxedPage) []
#eval expectRules "a page of a boxed window not proved filled" (rulesWhereFilled (fun _ => false) boxedPage) ["REF-2"]
#eval expectRules "a page not proved filled after a function's removal"
  (rulesWhereFilled (fun _ => false) (probePageRowCall .filled false false)) ["REF-2"]

/-- `held = &w.pages[0][lo..hi]`, then a function's take. -/
def pageRange : Lowered :=
  probeRowCall "Paged<u64>" (u 1) (.formRange "held" (at_ "w" [.page "Paged<u64>" 3]) 4 5) "Range<u64>"
    (via "held" [.index "Range<u64>" 6]) .last false []
#eval expectRules "a range of a page proved filled to its end" (rulesWhereFilled (· == .upto 5) pageRange) []
#eval expectRules "a range of a page not proved filled to its end"
  (rulesWhereFilled (· != .upto 5) pageRange) ["REF-2"]

/-- `a = &w.pages[0]`, then `b = &w.pages[0]` formed again, each with its own
symbol, then a function's take that proves only the extent `a` captured
filled, and a read through `read`. -/
def probePageTwice (read : String) : List String :=
  let page (k : Nat) := at_ "w" [.page "Paged<u64>" (.at k)]
  let L : Lowered := { prog := [
    { locals := [("w", "Paged<u64>", .own), ("a", "Range<u64>", .ref), ("b", "Range<u64>", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 3 0 [some (u 1), some (u 2), none])))] [1],
        nd [.formRef "a" (page 1)] [2],
        nd [.formRef "b" (page 2)] [3],
        nd [.call 1 [.ref (B "w")] [at_ "w" [.part "Paged<u64>" .last], at_ "w" [.measure Layout.len]] [] false] [4],
        nd [.init "seen" (.leaf (bare (via read [.index "Range<u64>" 4])))] [5],
        nd [.scopeExit [["w", "a", "b", "seen"]]] [6],
        nd [retStatus 0] []] },
    { params := [("window", "Paged<u64>", .ref)], nodes := [nd [retUnit] []] }] }
  rulesWhereFilled (· == .whole (via "a")) L
#eval expectRules "the page captured first stays" (probePageTwice "a") []
#eval expectRules "the page captured again ends" (probePageTwice "b") ["REF-2"]

/-- A window of length `n` beside a reference holding page `k`'s extent as
captured at length `was`; the fixture's pages hold four elements. -/
def pageQueryOf (was held n k : Nat) (part : PagePart T) : Bool :=
  let window (n : Nat) := storage n 8 0 ((List.range 8).map fun i => if i < n then some (u i) else none)
  let store (n : Nat) : Store := (({} : Store).setRoot (.binding ([], 0) "w") (some (.owned (window n))))
  match selStep pcells Sym.own (store was) (.one (Place.binding ([], 0) "w")) (.page "Paged<u64>" (.at held)) with
  | some (.elems q es) => (Query.pageFilled "Paged<u64>" (.at k) part (B "w")).holds pcells Sym.own
      ((store n).setRoot (.binding ([], 0) "held") (some (.range q es []))) ([], 0)
  | _ => false
def pageQuery (was n k : Nat) (part : PagePart T) : Bool := pageQueryOf was k n k part
-- A variable that may name page 0 or page 1 and holds the full page 0 owes page
-- 1 nothing, and page 0 its four elements.
#guard pageQueryOf 5 0 5 1 (.whole (via "held")) && pageQueryOf 5 0 5 0 (.whole (via "held"))
#guard !pageQueryOf 5 0 3 0 (.whole (via "held")) && !pageQueryOf 5 1 4 1 (.whole (via "held"))
-- The extent [0, 2) is filled at length 2 and not at 1. A full page 0, captured
-- at length 6, stays filled at 4 though the window is shorter than it was.
#guard pageQuery 2 2 0 (.whole (via "held")) && !pageQuery 2 1 0 (.whole (via "held"))
#guard pageQuery 6 4 0 (.whole (via "held")) && !pageQuery 6 3 0 (.whole (via "held"))
#guard pageQuery 6 6 1 (.whole (via "held")) && !pageQuery 6 5 1 (.whole (via "held"))
-- An element and a range below page 1 reach offsets 4 and 6 of the window.
#guard pageQuery 6 5 1 (.index 0) && !pageQuery 6 4 1 (.index 0)
#guard pageQuery 6 6 1 (.upto 2) && !pageQuery 6 5 1 (.upto 2)

/-- `held = &w[0][0]` or `held = &w[0]` in a window of windows, `0 < w.len`
proved throughout. The call may replace the element 0 whole, a proper prefix
of the first path, so the proved bound does not keep it [REF-2]; the element's
own reference stays. -/
def probeBelowElement (part : WinPart) (below : Bool) : Lowered :=
  let elem : StepR T := .index "Slots<Slots<u64>>" 0
  probeRowCall "Slots<Slots<u64>>" (storage 1 2 0 [some (u 5), none])
    (.formRef "held" (at_ "w" (if below then [elem, .index "Slots<u64>" 0] else [elem])))
    (if below then "u64" else "Slots<u64>")
    (if below then via "held" else via "held" [.measure Layout.len]) part false
    ([1, 2, 3].flatMap fun j => [((0, j), .ltLen 0 (B "w")), ((0, j), .ltLen 0 (at_ "w" [elem]))])
#eval expectVerdict "a function's take ends a reference below an element it may replace"
  (probeBelowElement .last true) (some "REF-2")
#eval expectVerdict "a function's removal ends a reference below an element it may replace"
  (probeBelowElement .filled true) (some "REF-2")
#eval expectVerdict "a function's take keeps a reference to the element" (probeBelowElement .last false) none

/-- Two calls with one removing row, the first on `w`, which `held = &w[0]`
points into, the second on `v` where `apart` and on `w` otherwise. Every bound
is proved, and only the call at `direct` applies the window row itself. -/
def probeTwoRowCalls (apart : Bool) (direct : Nat) : Lowered :=
  let row (x : String) : Ev T :=
    .call 1 [.ref (B x)] [at_ x [.part "Slots<u64>" .filled], at_ x [.measure Layout.len]] [] false
  let two := lit (storage 2 3 0 [some (u 1), some (u 2), none])
  { prog := [{
      rowCalls := [direct]
      locals := [("w", "Slots<u64>", .own), ("v", "Slots<u64>", .own), ("held", "u64", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf two), .init "v" (.leaf two)] [1],
        nd [.formRef "held" (at_ "w" [.index "Slots<u64>" 0])] [2],
        nd [row "w"] [3],
        nd [row (if apart then "v" else "w")] [4],
        nd [.init "seen" (.leaf (bare (via "held")))] [5],
        nd [.scopeExit [["w", "v", "held", "seen"]]] [6],
        nd [retStatus 0] []] },
      { params := [("window", "Slots<u64>", .ref)], nodes := [nd [retUnit] []] }],
    facts := [(0, .ltLen 0 (B "w")), (0, .ltLen 0 (B "v"))] }
#eval expectVerdict "a window row applied to another window leaves the function's call its own answer"
  (probeTwoRowCalls true 3) none
#eval expectVerdict "a window row applied after a function's call ends the reference"
  (probeTwoRowCalls false 3) (some "REF-2")
#eval expectVerdict "a function's call after a window row restores nothing" (probeTwoRowCalls false 2) (some "REF-2")

/-- A callee of `insert_at`'s row. -/
def insertFn : Body T := {
  params := [("window", "Slots<u64>", .ref), ("index", "u64", .own), ("value", "u64", .own)],
  nodes := [nd [.scopeExit [["index", "value"]]] [1], nd [retUnit] []] }

/-- `observed = &w[1]`, then a call whose row is `insert_at`'s, writing
`w.filled`, `w.next` and `w.len`, then a read through `observed`. As in
`op10-pos-slot-reference-survives-insert-at`, the reference survives where the
state after the call proves `1 < w.len`, as `insert_at`'s result facts do;
without that fact it does not. -/
def probeInsert (carried : Bool) : Lowered := {
  prog := [{
      locals := [("w", "Slots<u64>", .own), ("observed", "u64", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 4 0 [some (u 1), some (u 2), none, none])))] [1],
        nd [.formRef "observed" (at_ "w" [.index "Slots<u64>" 1])] [2],
        nd [.call 1 [.ref (B "w"), .own (lit (u 0)), .own (lit (u 9))]
            [at_ "w" [.part "Slots<u64>" .filled], at_ "w" [.part "Slots<u64>" .next], at_ "w" [.measure Layout.len]]
            [] false] [3],
        nd [.init "seen" (.leaf (bare (via "observed")))] [4],
        nd [.scopeExit [["w", "observed", "seen"]]] [5],
        nd [retStatus 0] []] },
    insertFn],
  facts := if carried then [(0, .ltLen 1 (B "w"))] else [] }
#eval expectVerdict "a reference survives a row that may remove, its bound proved after" (probeInsert true) none
#eval expectVerdict "a reference ends at a row that may remove, its bound not proved after" (probeInsert false)
  (some "REF-2")

/-- `observed = &w[1]`, then a call whose row is `place_back`'s, writing
`w.next` and `w.len`: an end placement removes nothing and keeps the
reference, with no fact about the length after it. -/
def probePlaceKeeps : Lowered := {
  prog := [{
      locals := [("w", "Slots<u64>", .own), ("observed", "u64", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 4 0 [some (u 1), some (u 2), none, none])))] [1],
        nd [.formRef "observed" (at_ "w" [.index "Slots<u64>" 1])] [2],
        nd [.call 1 [.ref (B "w"), .own (lit (u 0)), .own (lit (u 9))]
            [at_ "w" [.part "Slots<u64>" .next], at_ "w" [.measure Layout.len]] [] false] [3],
        nd [.init "seen" (.leaf (bare (via "observed")))] [4],
        nd [.scopeExit [["w", "observed", "seen"]]] [5],
        nd [retStatus 0] []] },
    insertFn] }
#eval expectVerdict "an end placement keeps a reference into the window" probePlaceKeeps none

/-! ## A counted binder written through a reference [OWN-11] -/

/-- A callee whose row writes its parameter. -/
def bumpFn : Body T := { params := [("x", "u64", .ref)], nodes := [nd [retUnit] []] }

/-- A loop counted by `i` passes `&i`, or `r = &i`, to a callee whose row
writes it. -/
def probeCounted (throughAlias : Bool) : Lowered := { prog := [{
    locals := [("i", "u64", .own), ("r", "u64", .ref)],
    nodes := [
      nd [.init "i" (.leaf (lit (u 0)))] [1],
      nd [] [2, 4] none (some "i"),
      nd [.formRef "r" (B "i")] [3],
      nd (if throughAlias then [.call 1 [.ref (via "r")] [via "r"] [] false, .scopeExit [["r"]]]
          else [.call 1 [.ref (B "i")] [B "i"] [] false, .scopeExit [["r"]]]) [] (some 1),
      nd [.scopeExit [["i"]]] [5],
      nd [retStatus 0] []] },
    bumpFn] }
#eval expectVerdict "OWN-11 via &i" (probeCounted false) (some "OWN-11")
#eval expectVerdict "OWN-11 via r = &i" (probeCounted true) (some "OWN-11")

/-! ## A write of an element through a range reference [REF-2] -/

/-- `part = &outer[0..2]`, `observed = &outer[1][0]`, then
`set part^[1] = slots`: the write replaces the element `outer[1]`, a proper
prefix of `observed`'s path one level above it, though the written place
spells two steps. -/
def probeRangeElementReplaced : Lowered := {
  prog := [{
      locals := [("outer", "Slots<Slots<u64>>", .own), ("observed", "u64", .ref),
        ("part", "Slots<Slots<u64>>", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "outer" (.leaf (lit (storage 2 3 0
          [some (storage 0 4 0 [none, none, none, none]), some (storage 1 4 0 [some (u 5), none, none, none]), none])))] [1],
        nd [.formRef "observed" (at_ "outer" [.index "Slots<Slots<u64>>" 1, .index "Slots<u64>" 0]),
            .formRange "part" (B "outer") 0 2] [2],
        nd [.assign (via "part" [.index "Slots<Slots<u64>>" 1]) (.leaf (lit (storage 0 4 0 [none, none, none, none])))] [3],
        nd [.init "seen" (.leaf (bare (via "observed")))] [4],
        nd [.scopeExit [["outer", "observed", "part", "seen"]]] [5],
        nd [retStatus 0] []] }],
  facts := [(0, .le 0 2), (0, .leLen 2 (B "outer"))] }
#eval expectVerdict "a write of an element through a range reference ends a reference below it"
  probeRangeElementReplaced (some "REF-2")

/-! ## A range formed through a summarized location [REF-4] -/

/-- A cursor descends nodes, each holding a window, and forms
`&cursor^.items[0..1]` in each iteration. Around the loop the cursor is a
cover of `root.inner`; the bound `1 <= len` is the written base
`cursor^.items`'s, proved here, and not the anchor's, which is no window. -/
def probeCoverRange : Lowered := {
  prog := [{
      locals := [("root", "Box<Node>", .own), ("go", "bool", .own), ("cursor", "Node", .ref),
        ("part", "Slots<u64>", .ref)],
      nodes := [
        nd [.init "root" (.leaf (lit (boxed (strct [storage 1 2 0 [some (u 1), none]]))))] [1],
        nd [.init "go" (.leaf (lit (bool false))), .formRef "cursor" (at_ "root" [.field 0])] [2],
        nd [.branch (B "go")] [3, 4],
        nd [.formRange "part" (via "cursor" [.field 0]) 0 1, .formRef "cursor" (via "cursor" [.field 1, .field 0]),
            .scopeExit [["part"]]] [] (some 2),
        nd [.scopeExit [["root", "go", "cursor"]]] [5],
        nd [retStatus 0] []] }],
  facts := [(0, .le 0 1), (0, .leLen 1 (at_ "root" [.field 0, .field 0])), (0, .leLen 1 (via "cursor" [.field 0]))] }
#eval expectVerdict "a range through a cover is bounded by its written base" probeCoverRange none

/-! ## An exchange of a possible ancestor through a cursor [OP-11] -/

/-- The shape of `op11-neg-wildcard-ancestor-exchange`: a cursor descends
nodes from `root.inner`, so around the loop it is a cover of `root.inner`, and
`swap(&root.inner, cursor)` exchanges a place with one that may lie below it,
as `swap(cursor, &root.inner)` does with the operands turned round
(`cursorFirst`). Chapter 7 alone accepts the body: it judges both operands in
the state before the exchange. [OP-11] rejects it in either order, because the
pair may be a place and a proper ancestor of it, and the argument premise
requires the same of the pair (`exchangeTargetsApart`). -/
def probeAncestorExchange (cursorFirst : Bool) : Lowered := {
  prog := [{
      locals := [("root", "Box<Node>", .own), ("go", "bool", .own), ("cursor", "Node", .ref)],
      nodes := [
        nd [.init "root" (.leaf (lit (boxed (strct [storage 1 2 0 [some (u 1), none]]))))] [1],
        nd [.init "go" (.leaf (lit (bool false))), .formRef "cursor" (at_ "root" [.field 0])] [2],
        nd [.branch (B "go")] [3, 4],
        nd [.formRef "cursor" (via "cursor" [.field 1, .field 0])] [] (some 2),
        nd [if cursorFirst then .swap (via "cursor") (at_ "root" [.field 0])
            else .swap (at_ "root" [.field 0]) (via "cursor"), .scopeExit []] [5],
        nd [.scopeExit [["root", "go", "cursor"]]] [6],
        nd [retStatus 0] []] }] }

#eval expectVerdict "an exchange with a possible descendant is chapter 7's to accept" (probeAncestorExchange false) none
#eval expectVerdict "an exchange with a possible ancestor is chapter 7's to accept" (probeAncestorExchange true) none
#eval expectNone "exchanges through a cursor the argument premise does not refuse"
  ([false, true].filterMap fun first =>
    let L := probeAncestorExchange first
    if programArgsApart pcells L.pr L.prog then some s!"cursor first: {first}" else none)

/-! ## A reference below a cursor, at a loop that rebinds neither [REF-1, REF-2] -/

/-- `r = &root^`; an outer loop whose body forms `k = &r^.key`, holds an inner
loop that replaces `r^.val` and reads `k^`, and then descends
`r = &r^.next^`. -/
def probeInnerKeeps : Lowered := { prog := [{
    locals := [("root", "Box<Pair>", .own), ("go", "bool", .own), ("again", "bool", .own), ("r", "Pair", .ref),
      ("k", "u64", .ref)],
    nodes := [
      nd [.init "root" (.leaf (lit (boxed (strct [u 1, storage 0 1 0 [none]]))))] [1],
      nd [.init "go" (.leaf (lit (bool false))), .init "again" (.leaf (lit (bool false))),
          .formRef "r" (at_ "root" [.field 0])] [2],
      nd [.branch (B "go")] [3, 7],
      nd [.formRef "k" (via "r" [.field 0])] [4],
      nd [.branch (B "again")] [5, 6],
      nd [.assign (via "r" [.field 1]) (.leaf (lit (storage 0 1 0 [none]))), .read (via "k")] [] (some 4),
      nd [.formRef "r" (via "r" [.field 2, .field 0]), .scopeExit [["k"]]] [] (some 2),
      nd [.scopeExit [["root", "go", "again", "r"]]] [8],
      nd [retStatus 0] []] }] }

/-- `r = &root^`; a loop that descends `r = &r^.next^`; `k = &r^.key`; a
second loop that replaces `r^.val` and reads `k^`. -/
def probeLaterKeeps : Lowered := { prog := [{
    locals := [("root", "Box<Pair>", .own), ("go", "bool", .own), ("again", "bool", .own), ("r", "Pair", .ref),
      ("k", "u64", .ref)],
    nodes := [
      nd [.init "root" (.leaf (lit (boxed (strct [u 1, storage 0 1 0 [none]]))))] [1],
      nd [.init "go" (.leaf (lit (bool false))), .init "again" (.leaf (lit (bool false))),
          .formRef "r" (at_ "root" [.field 0])] [2],
      nd [.branch (B "go")] [3, 4],
      nd [.formRef "r" (via "r" [.field 2, .field 0])] [] (some 2),
      nd [.formRef "k" (via "r" [.field 0])] [5],
      nd [.branch (B "again")] [6, 7],
      nd [.assign (via "r" [.field 1]) (.leaf (lit (storage 0 1 0 [none]))), .read (via "k")] [] (some 5),
      nd [.scopeExit [["root", "go", "again", "r", "k"]]] [8],
      nd [retStatus 0] []] }] }

/- A loop that rebinds neither `r` nor `k` has no description of its own for
them [REF-1]: its head holds what enters it. Around the first loop both are
that header's cover of `r`, `k` with the retained suffix `.key` beside the
written `.val`, and the write ends nothing [REF-2]. -/
#eval expectVerdict "a reference below a cursor, at an inner loop that rebinds neither" probeInnerKeeps none
#eval expectVerdict "a reference below a cursor, at a later loop that rebinds neither" probeLaterKeeps none

/-! ## A reference variable used as a value [REF-1, REF-3] -/

/-- `let y = r` written as a copy of the reference variable `r`, a body the
construct table never produces: a rebinding is a formation through `r`. -/
def probeRefAsValue : Lowered := { prog := [{
    locals := [("x", "u64", .own), ("r", "u64", .ref), ("y", "u64", .own)],
    nodes := [
      nd [.init "x" (.leaf (lit (u 1)))] [1],
      nd [.formRef "r" (B "x")] [2],
      nd [.init "y" (.leaf (bare (B "r")))] [3],
      nd [.scopeExit [["x", "r", "y"]]] [4],
      nd [retStatus 0] []] }] }
#eval expectFormed "a reference variable used as a value" probeRefAsValue false

end OwnProbe
