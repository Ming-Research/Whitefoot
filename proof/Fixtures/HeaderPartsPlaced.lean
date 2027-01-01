import Whitefoot.Front
import Fixtures.SourceStates
import Fixtures.HeaderPartsSaved

/-!
# Where a loop's header places the reference its holder saved

A header's location gives the shape of a holder's place below a root, or a
known prefix of it, and the header lists what the iteration writes below that
shape [REF-1, STATE-5]. Each arrival here comes over the back edge of a loop
that writes through its holder: where the holder's place has the location's
shape the header's version follows the store, and where it has another, the
write is at a place the header does not list, and the valuation covers no
arrival (`RefTarget.placed`). A loop that writes through a reference formed
before it is the same: where its enum has another variant by then, the place
is none the reference's location names (`RangeSource.within`). And a reference to
an ordinary array names no slot of a table: a write goes into a map only through the
entries a key set selected (`RangeSource.entryWithin`).
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace HeaderPartsPlaced

open HeaderPartsSaved (nodes node kid)

/-- A loop that writes through its holder at `path` below the location. The
parameter `w` has `passed`, the cell it refers to holds `before` at the
function's entry and `enters` where the loop is entered, and `run` is the run
the holder is first bound below. A loop that binds no holder (`rebound`) writes
through the reference `e` formed before it. -/
structure Case (σ : StateSetting) where
  entering : State σ
  loc : HeaderLoc
  path : SPath
  passed : Held
  run : Held
  before : Owned
  history : σ.History
  rebound : Bool := true
  enters : Owned := before

variable {σ : StateSetting}

def Case.loop (c : Case σ) : HeaderInfo :=
  { name := "H"
    writes := (if c.rebound then [("p", { path := [] })] else []) ++ (c.loc.changed { path := c.path }).toList
    summaries := if c.rebound then [("p", [c.loc])] else [] }
def Case.atHeader (c : Case σ) : State σ := header σ (fun _ _ => false) c.entering c.loop
def Case.body (c : Case σ) : List (Act σ) :=
  [.through (if c.rebound then "H p summary" else "e") c.path (.value "nine") "put"]
def Case.input (c : Case σ) : State σ := c.atHeader.applyAll c.body

def Case.arrival (c : Case σ) (held : Held) (now : Owned) : ArrivalAt σ :=
  { store := storeOf [("cell", .owned now), ("w", c.passed), ("p", held)]
    entry := storeOf [("cell", .owned c.before), ("w", c.passed)]
    history := c.history, took := fun _ => none
    place := fun r => some (pl (if r == "w^" then "cell" else r)) }

/-- What the cell's reference gives where the cell holds `now`. -/
def Case.content (c : Case σ) (held : Held) (now : Owned) : Option Held :=
  rootContent c.entering (c.arrival held now) "w^"

def Case.valued (c : Case σ) (held : Held) (now : Owned) : SValuation :=
  { base := fun x => if x == "entry w^" then ownedOf (c.content held c.before) else none
    own := fun x =>
      if x == "H w^" then c.content held now
      else if x == "size" then some (.owned (u 1))
      else if x == "run" then some c.run
      else if x == "&w" then some c.passed
      else if x == "fresh" then some (.owned c.enters)
      else some held
    took := fun _ => none, place := (c.arrival held now).place }

def Case.formed (c : Case σ) : Bool :=
  c.entering.WellFormed && c.loop.formedIn c.entering [c.input] && c.atHeader.actsFormed c.body && c.input.WellFormed &&
    Fixture.listsExactly c.loop c.entering (·.applyAll c.body)

/-- What `HeaderPartsFollow` asks at an arrival over the back edge, whose
iteration wrote `now` through a holder of `held`, and whether the header's
versions then follow the store. -/
def Case.follows (c : Case σ) (held : Held) (now : Owned) : Bool × Bool :=
  let v := c.valued held c.enters
  let w := c.valued held now
  let a := c.arrival held now
  ((checkCovers σ c.input a v fun _ => "").problems.isEmpty && versionsFollow σ c.input v a &&
      (checkCovers σ c.atHeader a w fun _ => "").problems.isEmpty,
    versionsFollow σ c.atHeader w a)

def cell : Place := pl "cell"
def made : List Root := ["cell", "w", "p"].map rootOf
def reference (p : Place) : Held := .ref p

-- A direct write to an ordinary local. The check must also work when
-- the root is absent from the shortened list and has no formal's row.
#guard
  let st := ({} : State nodes).applyAll
    [.lit "n" (node 1 []) T.pair, .declare "x" "x" "n" "x0", .lit "nine" (u 9) u64]
  let h : HeaderInfo := { name := "H", writes := [("x", { path := [.field "f"] })] }
  let head := header nodes (fun _ _ => false) st h
  let put : Act nodes := .write "x" [.field "f"] (.value "nine") "x1"
  let next := head.perform put
  let less := { h with writes := [] }
  let base := header nodes (fun _ _ => false) st less
  st.WellFormed && put.formedIn head && next.WellFormed && h.formedIn st [next] &&
    h.keptByNexts st [next] && Fixture.listsExactly h st (·.perform put) &&
    (less.unlisted st base, less.unlisted st (base.perform put)) == ([], ["x"]) &&
    !Fixture.listsExactly h st id

/-! ## Below a run -/

/-- The nodes of the cell's array, the second with an array of its own. -/
def below (first second deep : Int) : Owned := node 1 [node first [], node second [node deep []]]
def item (k : Nat) (p : Place) : Place := p.below [1, Layout.slots, k]

def inNode (steps : List ShapeStep) (cover : Bool) (mode : Option RangeMode) (path : SPath) : Case nodes :=
  { entering := if mode.isSome then HeaderPartsSaved.Prefix.entering else HeaderPartsSaved.entering
    loc := { root := "w^", steps, cover, mode }, path, history := made
    passed := .ref cell, run := .range (cell.below [1]).run [item 0 cell], before := below 2 3 4 }

def kids : ShapeStep := .place (.field "kids")
def any : ShapeStep := .place (.index "*")
def element := inNode [kids, .run .range, any] false none [.field "f"]
def slice := inNode [kids, .run .range] false (some .contiguous) [.index "i0", .field "f"]
def nodeBelow := inNode [kids] true none [.field "f"]
def runBelow := inNode [kids, .run .range, any] true (some .contiguous) [.index "i0", .field "f"]
/-- The holder is at or below the array of an element of the run. -/
def belowElement := inNode [kids, .run .range, any, kids] true none [.field "f"]

#guard [element, slice, nodeBelow, runBelow, belowElement].all Case.formed
#guard element.follows (reference (item 1 cell)) (below 2 9 4) == (true, true)
#guard slice.follows (.range (cell.below [1]).run [item 1 cell]) (below 2 9 4) == (true, true)
#guard nodeBelow.follows (reference (item 1 cell)) (below 2 9 4) == (true, true)
#guard nodeBelow.follows (reference (item 0 (item 1 cell))) (below 2 3 9) == (true, true)
#guard runBelow.follows (.range ((item 1 cell).below [1]).run [item 0 (item 1 cell)]) (below 2 3 9) == (true, true)
#guard belowElement.follows (reference (item 0 (item 1 cell))) (below 2 3 9) == (true, true)
-- The holder is the run's element itself, above the array the prefix ends at.
#guard belowElement.follows (reference (item 1 cell)) (below 2 9 4) == (false, false)

/-! ## Below a payload -/

/-- An enum whose first two variants hold an array of nodes. -/
def trees : StateSetting :=
  { nodes with
    toRelSetting := { nodes.toRelSetting with
      payloadField := fun t vn _ =>
        if setting.sameTy t T.insn && (vn == "Jump" || vn == "Branch") then some (0, T.arr T.pair) else none }
    partSteps := fun t =>
      if setting.sameTy t T.insn then [(.payload "Jump" "t", T.arr T.pair), (.payload "Branch" "t", T.arr T.pair)]
      else nodes.partSteps t
    typed := fun w t =>
      if setting.sameTy t T.insn then
        match w with
        | .agg false k (.full kids .nil) => decide (k ≤ 1) && kids.arraySlots.isSome
        | _ => false
      else nodes.typed w t }

def tree (variant : Nat) (f : Int) : Owned := .agg false variant (.full (.fullArray [node f []]) .nil)
def leaf : Place := cell.below [0, Layout.slots, 0]

def treeSig : EntrySig trees :=
  { fn := "f", params := [("w", T.ref T.insn, true)], ctx := { params := [("w", T.ref T.insn)] },
    contract := { params := ["w"], result := "result", requires := [], ensures := [] } }

/-- The run of the second variant's array, and a holder of an element. -/
def payload (variant : Nat) : Case trees :=
  { entering := (stateAtEntry trees treeSig).applyAll
      [.lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "nine" (u 9) u64,
       .formRange "run" "size" "w^" [.payload "Branch" "t"] (T.ref (T.arr T.pair))
         (.interval .contiguous "i0" "i1" none) (lit 1),
       .refPart "e" "run" [.index "i0"] (T.ref T.pair), .declare "p" "p" "e" "p0"]
    loc := { root := "w^", steps := [.place (.payload "Branch" "t"), .run .range, any] }
    path := [.field "f"], passed := .ref cell, run := .range (cell.below [0]).run [leaf], before := tree variant 2
    history := made }

#guard (payload 1).formed
#guard (payload 1).follows (reference leaf) (tree 1 9) == (true, true)
-- The cell holds the other variant, whose parts the location does not name.
#guard (payload 0).follows (reference leaf) (tree 0 9) == (false, false)

/-- A run formed below the first variant's payload before a loop that writes
through an element of it, where the cell holds `variant` when the loop is
entered: the variant `first` the run was formed in, or one written since. -/
def staleRun (first variant : Nat) : Case trees :=
  { entering := (stateAtEntry trees treeSig).applyAll
      ([.lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "nine" (u 9) u64,
        .formRange "run" "size" "w^" [.payload "Branch" "t"] (T.ref (T.arr T.pair))
          (.interval .contiguous "i0" "i1" none) (lit 1),
        .refPart "e" "run" [.index "i0"] (T.ref T.pair)] ++
        if first == variant then [] else [.own "fresh" T.insn, .write "w^" [] (.value "fresh") "again"])
    loc := { root := "w^", steps := [.place (.payload "Branch" "t"), .run .range, any] }
    path := [.field "f"], passed := .ref cell, run := .range (cell.below [0]).run [leaf]
    before := tree first 5, enters := tree variant 5, history := made, rebound := false }

#guard [staleRun 1 1, staleRun 1 0, staleRun 0 0].all fun c => c.entering.WellFormed && c.formed
#guard (staleRun 1 1).follows (reference leaf) (tree 1 9) == (true, true)
-- The enum was written with the other variant after the run was formed.
#guard (staleRun 1 0).follows (reference leaf) (tree 0 9) == (false, false)
-- The run was formed where the enum held the other variant.
#guard (staleRun 0 0).follows (reference leaf) (tree 0 9) == (false, false)

/-! ## The two arms select payloads at the same offset -/

namespace JoinedPayload

def fork := (staleRun 1 1).entering.perform (.declare "r" "r" "run" "initial")

def other := fork.applyAll
  [.own "jump" T.insn, .write "w^" [] (.value "jump") "setJump",
   .formRange "other" "len" "w^" [.payload "Jump" "t"] (T.ref (T.arr T.pair))
     (.interval .contiguous "i0" "i1" none) (lit 1),
   .write "r" [] (.value "other") "rebound"]

def joined := join trees "choice" fork [fork, other]

def selected := joined.applyAll
  [.read "picked" "r" [], .refPart "item" "picked" [.index "i0"] (T.ref T.pair)]

def call : CallInfo trees :=
  { callee := "f", site := "site", result := "out", resultTy := u64
    contract := { params := ["w"], result := "result", requires := [], ensures := [] }
    refs := [("w", "item")], values := [] }

/-- Choose one arm, optionally replace the enum with the opposite variant,
then use the same element for a direct write and a call writing the node. -/
def check (arm : Nat) (replace : Bool) : Nat × Bool × Bool × Bool × Bool :=
  let variant := if replace then arm else 1 - arm
  let st := if replace then selected.applyAll
    [.own "replacement" T.insn, .write "w^" [] (.value "replacement") "switched"] else selected
  let c := staleRun 1 1
  let a := c.arrival (reference leaf) (tree variant 5)
  let v : SValuation := { c.valued (reference leaf) c.before with
    took := fun _ => some arm
    own := fun x =>
      if x == "jump" then some (.owned (tree 0 5))
      else if x == "replacement" then some (.owned (tree variant 5))
      else if x == "other" || x == "run" then some c.run
      else if x == "size" || x == "len" then some (.owned (u 1))
      else if x == "&w" then some c.passed
      else some (.owned (tree variant 9)) }
  let memo := evalAll trees v st
  let ts := (st.targetsOf st.nodes.length "item").filter (RefTarget.selected v memo)
  let path := [SStep.field "f"]
  let written := st.perform (.through "item" path (.value "nine") "write")
  let called := callWritten trees st call
  let after := fun (s : State trees) => (s.rootVer "w^").bind (contentValue (evalAll trees v s))
  (ts.length, ts.any (fun t => (throughPlace trees st v a.store "item" t path).isSome),
   ts.any (fun t => (rowPlaces trees st v a.store "item" t { path := [] }).isSome),
   if replace then (after written).isSome else after written == some (tree variant 9),
   if replace then (after called).isSome else after called == some (tree variant 9))

#guard joinFormed "choice" fork [fork, other] && selected.WellFormed
#guard ["Branch", "Jump"].all fun tag =>
  (selected.locations (fun _ => none) "item").any fun l => l.path == [.payload tag "t"]
#guard [0, 1].all fun i => check i false == (1, true, true, true, true)
#guard [0, 1].all fun i => check i true == (1, false, false, false, false)

end JoinedPayload

/-! ## A place of another type below a prefix -/

/-- A node with a third field, a record whose one number has another name. -/
def records : StateSetting :=
  { nodes with
    toRelSetting := { nodes.toRelSetting with
      variants := fun t => if setting.sameTy t T.insn then none else setting.variants t
      field := fun t f =>
        if setting.sameTy t T.insn then (if f == "g" then some (0, u64) else none)
        else if setting.sameTy t T.pair && f == "side" then some (2, T.insn)
        else nodes.field t f }
    partSteps := fun t =>
      if setting.sameTy t T.insn then [(.field "g", u64)]
      else if setting.sameTy t T.pair then nodes.partSteps t ++ [(.field "side", T.insn)]
      else nodes.partSteps t
    typed := fun w t =>
      if setting.sameTy t T.pair then
        match w with
        | .agg false 0 (.full _ (.full _ (.full _ .nil))) => true
        | _ => false
      else if setting.sameTy t T.insn then
        match w with
        | .agg false 0 (.full _ .nil) => true
        | _ => false
      else nodes.typed w t }

def record (f g : Int) (kids : List Owned) : Owned :=
  .agg false 0 (.full (u f) (.full (.fullArray kids) (.full (.agg false 0 (.full (u g) .nil)) .nil)))
def both (f g : Int) : Owned := record 1 g [record f 5 []]

def recordSig : EntrySig records :=
  { fn := "f", params := [("w", T.ref T.pair, true)], ctx := { params := [("w", T.ref T.pair)] },
    contract := { params := ["w"], result := "result", requires := [], ensures := [] } }

def anywhere : Case records :=
  { entering := (stateAtEntry records recordSig).applyAll
      [.lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "nine" (u 9) u64,
       .formRange "run" "size" "w^" [.field "kids"] (T.ref (T.arr T.pair))
         (.interval .contiguous "i0" "i1" none) (lit 1),
       .refPart "e" "run" [.index "i0"] (T.ref T.pair), .declare "p" "p" "e" "p0"]
    loc := { root := "w^", steps := [], cover := true }
    path := [.field "f"], passed := .ref cell, run := .range (cell.below [1]).run [item 0 cell], before := both 2 3
    history := made }

#guard anywhere.formed
#guard anywhere.follows (reference (item 0 cell)) (both 9 3) == (true, true)
-- The holder of a node has the place of the record, whose number is the part
-- a node's `f` is.
#guard anywhere.follows (reference (cell.below [2])) (both 2 9) == (false, false)

/-! ## Below a range parameter -/

/-- The nodes, where a parameter's run of them is a value too. -/
def runs : StateSetting :=
  { nodes with typed := fun w t =>
      if setting.sameTy t (T.projection T.pair) then
        match w with
        | .agg false 0 _ => true
        | _ => false
      else nodes.typed w t }

def runSig : EntrySig runs :=
  { fn := "f", params := [("w", T.ref (T.arr T.pair), true)], ranges := [("w", .contiguous)],
    ctx := { params := [("w", T.ref (T.arr T.pair))] },
    contract := { params := ["w"], result := "result", requires := [], ensures := [] } }

def first : Place := cell.below [Layout.slots, 0]
def passed (es : List Place) : Held := .range cell.run es

/-- A holder of a part of the parameter's run, or of an element of that part. -/
def ofRun (whole : Bool) : Case runs :=
  { entering := (stateAtEntry runs runSig).applyAll
      ([.lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "nine" (u 9) u64,
        .slice "run" "size" "&w" .contiguous "i0" "i1" (T.ref (T.arr T.pair)) (lit 1)] ++
       if whole then [.declare "p" "p" "run" "p0"]
       else [.refPart "e" "run" [.index "i0"] (T.ref T.pair), .declare "p" "p" "e" "p0"])
    loc := { root := "w^", steps := [.run .range] ++ if whole then [] else [any]
             mode := if whole then some .contiguous else none }
    path := (if whole then [.index "i0"] else []) ++ [.field "f"]
    passed := passed [first], run := passed [first], before := .fullArray [node 2 [node 3 []]]
    history := made }

#guard (ofRun true).formed && (ofRun false).formed
#guard (ofRun true).follows (passed [first]) (.fullArray [node 9 [node 3 []]]) == (true, true)
#guard (ofRun false).follows (reference first) (.fullArray [node 9 [node 3 []]]) == (true, true)
-- An element of the run, or the holder, is one array deeper.
#guard (ofRun true).follows (passed [item 0 first]) (.fullArray [node 2 [node 9 []]]) == (false, false)
#guard (ofRun false).follows (reference (item 0 first)) (.fullArray [node 2 [node 9 []]]) == (false, false)

/-! ## Inside a map -/

/-- The nodes, where a node's array may be any value. -/
def loose : StateSetting :=
  { nodes with typed := fun w t =>
      if setting.sameTy t T.pair then
        match w with
        | .agg false _ (.full _ _) => true
        | _ => false
      else setting.sameTy t (T.arr T.pair) || nodes.typed w t }

def looseSig : EntrySig loose :=
  { fn := "f", params := [("w", T.ref T.pair, true)], ctx := { params := [("w", T.ref T.pair)] },
    contract := { params := ["w"], result := "result", requires := [], ensures := [] } }

/-- A node whose one element is in `slots`. -/
def holding (slots : Owned) : Owned :=
  .agg false 0 (.full (u 1) (.full (.agg false 0 (.full (u 1) (.full (u 1) (.full (u 0) (.full slots .nil))))) .nil))
def single (f : Int) : Parts := .full (u f) .nil
def inSlots (f : Int) : Owned := holding (.agg false 0 (.full (.agg false 1 (single f)) .nil))
/-- A map whose default has the number 2, and one that stores `f` as well. -/
def blank : Sparse := .nil (.filled (.int 64 false 2))
def inMap (f : Int) : Owned := holding (.keyed (.cell 0 (single f) blank))

def inside (before : Owned) : Case loose :=
  { entering := (stateAtEntry loose looseSig).applyAll
      [.lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "nine" (u 9) u64,
       .formRange "run" "size" "w^" [.field "kids"] (T.ref (T.arr T.pair))
         (.interval .contiguous "i0" "i1" none) (lit 1),
       .refPart "e" "run" [.index "i0"] (T.ref T.pair), .declare "p" "p" "e" "p0"]
    loc := { root := "w^", steps := [kids, .run .range, any] }
    path := [.field "f"], passed := .ref cell, run := .range (cell.below [1]).run [item 0 cell], before
    history := made }

#guard (inside (inSlots 2)).formed
#guard (inside (inSlots 2)).follows (reference (item 0 cell)) (inSlots 9) == (true, true)
-- The header's version takes the entry that the store has and the version has by
-- default. The holder's ordinary array has no slot in a table, so no arrival is covered.
#guard (holding (.keyed blank)).writeAt [1, Layout.slots, 0, 0] (some (u 9)) == some (inMap 9)
#guard (inside (holding (.keyed blank))).follows (reference (item 0 cell)) (inMap 9) == (false, true)

/-! ## A parameter the function's row says nothing of -/

/-- The holder has a node of the run, and the loop writes the number of
its first child. The function's row is `row`. -/
def ofRow (row : List (String × RowRegion)) : Σ σ : StateSetting, Case σ :=
  let σ : StateSetting := { nodes with rowWrites := fun _ => row }
  let sig : EntrySig σ :=
    { fn := "f", params := [("w", T.ref T.pair, true)], ctx := { params := [("w", T.ref T.pair)] },
      contract := { params := ["w"], result := "result", requires := [], ensures := [] } }
  ⟨σ, { entering := (stateAtEntry σ sig).applyAll
          [.lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "nine" (u 9) u64,
           .formRange "run" "size" "w^" [.field "kids"] (T.ref (T.arr T.pair))
             (.interval .contiguous "i0" "i1" none) (lit 1),
           .refPart "e" "run" [.index "i0"] (T.ref T.pair), .declare "p" "p" "e" "p0"]
        loc := { root := "w^", steps := [kids, .run .range, any] }
        path := [.field "kids", .index "i0", .field "f"], passed := .ref cell, run := .range (cell.below [1]).run [item 0 cell]
        before := below 2 3 4, history := made }⟩

/-- What `HeaderPartsFollow` asks at an arrival whose cell holds nothing. The
holder's node has no children, so the write gives its version no content. -/
def Case.followsEmpty (c : Case σ) (held : Held) : Bool × Bool :=
  let a := { c.arrival held c.before with store := storeOf [("w", c.passed), ("p", held)] }
  let v := c.valued held c.before
  let w := { v with own := fun x => if x == "H w^" then rootContent c.entering a "w^" else v.own x }
  ((checkCovers σ c.input a v fun _ => "").problems.isEmpty && versionsFollow σ c.input v a &&
      (checkCovers σ c.atHeader a w fun _ => "").problems.isEmpty,
    versionsFollow σ c.atHeader w a)

def childless : Held := reference (item 0 cell)

#guard (ofRow [("w", { path := [] })]).2.formed
-- Of a referent the row has an entry of, a version has a content where the
-- store has one, and the header's keeps the entering one here.
#guard (ofRow [("w", { path := [] })]).2.followsEmpty childless == (false, false)
-- Without an entry nothing compares them, so the header may list no write.
#guard (ofRow []).2.followsEmpty childless == (true, false)
#guard let c := (ofRow []).2
  !c.formed && c.loop.unlisted c.entering c.input == ["w^"]

end HeaderPartsPlaced

end StateCounter

namespace Fixture.BackEdges

open Kernel

/-- STATE-4 and STATE-5. The continue writes only left. On the other
edge a call through a joined reference can also write right. The outer
loop sees both fields through the inner header. -/
def program := "struct Pair {
  left: u64;
  right: u64;
}

fn put(x: &u64) -> result: unit writes(x) {
  set x^ = 7_u64;
  return unit;
}

fn turn(p: &Pair) -> result: unit writes(p.left), writes(p.right) {
  for (i in 0_u64..4_u64) {
    loop {
      if i == 0_u64 {
        break;
      }
      if i == 1_u64 {
        set p^.left = i;
        continue;
      }
      let r = &p^.left;
      if i == 2_u64 {
        set r = &p^.right;
      }
      put(x: r);
    }
  }
  return unit;
}
"

/-- Replay one header with exactly the named fields of the pair. Count its inputs
and how many pass separately, then check them together. -/
def results (fields : List String) : List (Nat × Nat × Bool) := Id.run do
  let .derived tree _ := judgeRecord .source (program.toUTF8.toList.map (·.toNat)) | return []
  let src := readSource tree
  let d := typeDeclsOf tree
  let sym := srcCode src (fnInfos tree src d) d
  return sym.table.filterMap fun (q, into) => do
    let .header e acts h := into | none
    let listed := h.writes.filter (·.1 != "p^") ++ fields.map fun f => ("p^", { path := [.field f] })
    let test := if fields.isEmpty then h else { h with writes := listed }
    let code := { sym with table := sym.table.map fun (p, i) =>
      (p, if p == q then .header e acts test else i) }
    let states := statesOf code srcDerives
    let entering := (← states.lookup e).applyAll acts
    let edges ← code.nexts.lookup q
    let inputs ← edges.mapM fun (p, back) => (states.lookup p).map (·.applyAll back)
    guard (test.unlisted entering (← states.lookup q)).isEmpty
    return (inputs.length, (inputs.filter fun s => test.keptByNexts entering [s]).length,
      test.keptByNexts entering inputs)

#guard
  let full := results []
  full.length == 2 && full.contains (1, 1, true) && full.contains (2, 2, true)
#guard
  let partialList := results ["left"]
  partialList.length == 2 && partialList.contains (2, 1, false) && partialList.contains (1, 0, false)

end Fixture.BackEdges
