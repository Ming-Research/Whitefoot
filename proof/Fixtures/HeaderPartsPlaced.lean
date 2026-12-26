import Fixtures.HeaderPartsSaved

/-!
# Where a loop's header places the reference its holder saved

A header's location gives the shape of a holder's place below a root, or a
known prefix of it, and the header lists what the iteration writes below that
shape [REF-1, STATE-5]. Each arrival here comes over the back edge of a loop
that writes through its holder: where the holder's place has the location's
shape the header's version follows the store, and where it has another, the
write is at a place the header does not list.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace HeaderPartsPlaced

open HeaderPartsSaved (nodes node kid)

/-- A loop that writes through its holder at `path` below the location. The
parameter `w` has `passed`, the cell it refers to holds `before`, and `run` is
the run the holder is first bound below. -/
structure Case (σ : StateSetting) where
  entering : State σ
  loc : HeaderLoc
  path : SPath
  passed : Held
  run : Held
  before : Owned

variable {σ : StateSetting}

def Case.loop (c : Case σ) : HeaderInfo :=
  { name := "H", writes := [("p", { path := [] })] ++ (c.loc.changed { path := c.path }).toList,
    summaries := [("p", [c.loc])] }
def Case.atHeader (c : Case σ) : State σ := header σ (fun _ _ => false) c.entering c.loop
def Case.body (c : Case σ) : List (Act σ) := [.through "H p summary" c.path (.value "nine") "put"]
def Case.input (c : Case σ) : State σ := c.atHeader.applyAll c.body

def Case.arrival (c : Case σ) (held : Held) (now : Owned) : ArrivalAt σ :=
  { store := storeOf [("cell", .owned now), ("w", c.passed), ("p", held)]
    entry := storeOf [("cell", .owned c.before), ("w", c.passed)]
    history := ["cell", "w", "p"].map rootOf, took := fun _ => none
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
      else some held
    took := fun _ => none, place := (c.arrival held now).place }

def Case.formed (c : Case σ) : Bool :=
  c.entering.WellFormed && c.loop.formedIn c.entering [c.input] && c.atHeader.actsFormed c.body && c.input.WellFormed

/-- What `HeaderPartsFollow` asks at an arrival over the back edge, whose
iteration wrote `now` through a holder of `held`, and whether the header's
versions then follow the store. -/
def Case.follows (c : Case σ) (held : Held) (now : Owned) : Bool × Bool :=
  let v := c.valued held c.before
  let w := c.valued held now
  let a := c.arrival held now
  ((checkCovers σ c.input a v fun _ => "").problems.isEmpty && versionsFollow σ c.input v a &&
      (checkCovers σ c.atHeader a w fun _ => "").problems.isEmpty,
    versionsFollow σ c.atHeader w a)

def cell : Place := pl "cell"
def reference (p : Place) : Held := .ref p

/-! ## Below a run -/

/-- The nodes of the cell's array, the second with an array of its own. -/
def below (first second deep : Int) : Owned := node 1 [node first [], node second [node deep []]]
def item (k : Nat) (p : Place) : Place := p.below [1, Layout.slots, k]

def inNode (steps : List ShapeStep) (cover : Bool) (mode : Option RangeMode) (path : SPath) : Case nodes :=
  { entering := HeaderPartsSaved.entering, loc := { root := "w^", steps, cover, mode }, path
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
#guard belowElement.follows (reference (item 1 cell)) (below 2 9 4) == (true, false)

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
    path := [.field "f"], passed := .ref cell, run := .range (cell.below [0]).run [leaf], before := tree variant 2 }

#guard (payload 1).formed
#guard (payload 1).follows (reference leaf) (tree 1 9) == (true, true)
-- The cell holds the other variant, whose parts the location does not name.
#guard (payload 0).follows (reference leaf) (tree 0 9) == (true, false)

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
    path := [.field "f"], passed := .ref cell, run := .range (cell.below [1]).run [item 0 cell], before := both 2 3 }

#guard anywhere.formed
#guard anywhere.follows (reference (item 0 cell)) (both 9 3) == (true, true)
-- The holder of a node has the place of the record, whose number is the part
-- a node's `f` is.
#guard anywhere.follows (reference (cell.below [2])) (both 2 9) == (true, false)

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
    passed := passed [first], run := passed [first], before := .fullArray [node 2 [node 3 []]] }

#guard (ofRun true).formed && (ofRun false).formed
#guard (ofRun true).follows (passed [first]) (.fullArray [node 9 [node 3 []]]) == (true, true)
#guard (ofRun false).follows (reference first) (.fullArray [node 9 [node 3 []]]) == (true, true)
-- An element of the run, or the holder, is one array deeper.
#guard (ofRun true).follows (passed [item 0 first]) (.fullArray [node 2 [node 9 []]]) == (true, false)
#guard (ofRun false).follows (reference (item 0 first)) (.fullArray [node 2 [node 9 []]]) == (true, false)

/-- What each arrival above gives and which premises it lacks. -/
def report : List (Bool × Bool × List String × List String) :=
  let one {σ : StateSetting} (c : Case σ) (held : Held) (now : Owned) :=
    let r := c.follows held now
    (r.1, r.2, (checkCovers σ c.input (c.arrival held now) (c.valued held c.before) fun _ => "").problems,
      (checkCovers σ c.atHeader (c.arrival held now) (c.valued held now) fun _ => "").problems)
  [one element (reference (item 1 cell)) (below 2 9 4),
   one slice (.range (cell.below [1]).run [item 1 cell]) (below 2 9 4),
   one nodeBelow (reference (item 0 (item 1 cell))) (below 2 3 9),
   one runBelow (.range ((item 1 cell).below [1]).run [item 0 (item 1 cell)]) (below 2 3 9),
   one belowElement (reference (item 0 (item 1 cell))) (below 2 3 9),
   one belowElement (reference (item 1 cell)) (below 2 9 4),
   one (payload 1) (reference leaf) (tree 1 9), one (payload 0) (reference leaf) (tree 0 9),
   one anywhere (reference (item 0 cell)) (both 9 3), one anywhere (reference (cell.below [2])) (both 2 9),
   one (ofRun true) (passed [first]) (.fullArray [node 9 [node 3 []]]),
   one (ofRun false) (reference first) (.fullArray [node 9 [node 3 []]]),
   one (ofRun true) (passed [item 0 first]) (.fullArray [node 2 [node 9 []]]),
   one (ofRun false) (reference (item 0 first)) (.fullArray [node 2 [node 9 []]])]

#eval show IO Unit from throw (IO.userError (toString (report.zipIdx.map fun x => s!"\n{x.2}: {repr x.1}")))

end HeaderPartsPlaced

end StateCounter
