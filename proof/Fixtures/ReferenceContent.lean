import Fixtures.StateCounterexamples

/-!
# A reference has content only where it lies where its target says

The content a state gives a reference value to a run, or one a loop's header
saved, is the value's own. `RefTarget.fits` asks that it lies where the state
records it [REF-4], and `nodeContent` gives the reference no content where it
lies elsewhere. Each guard for a reference that lies elsewhere stands beside
the one for the reference its formation gives.
-/

namespace StateCounter.ReferenceContent

open Kernel RelProbe StateProbe

def slot (root : String) (i : Nat) : Place := (pl root).below [Layout.slots, i]
def run (root : String) (is : List Nat) : Held :=
  .range ((pl root).run.advance (is.headD 0)) (is.map (slot root))
def runTy : T := T.ref (T.arr u64)
def words : Owned := arrV [10, 11, 12, 13, 14, 15]
def base : Cx := ({} : Cx).applyAll
  [.lit "X" words (T.arr u64), .declare "xs" "xs" "X" "xs0", .lit "Y" words (T.arr u64), .declare "ys" "ys" "Y" "ys0",
   .lit "one" (u 1) u64, .lit "two" (u 2) u64, .lit "three" (u 3) u64, .lit "five" (u 5) u64]
def a : ArrivalAt cx := arriveCx [("xs", .owned words), ("ys", .owned words)]
/-- The content a state gives `x` where the values own what `own` lists. -/
def content (st : Cx) (own : List (String × Held)) (x : String) : Option Held :=
  contentIn (evalAll cx (val a [] own) st) x
/-- Whether `x` has the content `h` when that is its own value. -/
def holds (st : Cx) (x : String) (h : Held) (others : List (String × Held) := []) : Bool :=
  sameHeld (content st ((x, h) :: others) x) (some h)
/-- Whether `x` has no content when `h` is its own value. -/
def refused (st : Cx) (x : String) (h : Held) (others : List (String × Held) := []) : Bool :=
  (content st ((x, h) :: others) x).isNone

/-! ### An interval: `&xs[2..5]` -/

def formed : Cx := base.perform
  (.formRange "r" "size" "xs" [] runTy (.interval .contiguous "two" "five" none) (lit 3))

#guard holds formed "r" (run "xs" [2, 3, 4])
-- Elements 0 to 2, the right ones in another order, too few of them, too
-- many, and those of another array.
#guard refused formed "r" (run "xs" [0, 1, 2])
#guard refused formed "r" (run "xs" [3, 2, 4])
#guard refused formed "r" (run "xs" [2, 3])
#guard refused formed "r" (run "xs" [2, 3, 4, 5])
#guard refused formed "r" (run "ys" [2, 3, 4])

/-! ### A slice: `&r[1..3]`, elements 3 and 4 of `xs` -/

def sliced : Cx := formed.perform (.slice "s" "s size" "r" .contiguous "one" "three" runTy (lit 2))
def parent : List (String × Held) := [("r", run "xs" [2, 3, 4])]

#guard holds sliced "s" (run "xs" [3, 4]) parent
#guard refused sliced "s" (.range ((pl "xs").run.advance 1) [slot "xs" 3, slot "xs" 4]) parent
-- The first elements of the parent, elements outside it, and a part of a
-- parent that has no content itself.
#guard refused sliced "s" (run "xs" [2, 3]) parent
#guard refused sliced "s" (run "xs" [4, 5]) parent
#guard refused sliced "s" (run "xs" [3, 4]) [("r", run "xs" [0, 1, 2])]

/-- `let p = &xs; let s = &p[1..3];`: the slots 1 and 2 of the place `p` leads
to. -/
def throughPlace : Cx := (base.perform (.form "p" "xs" [] runTy none)).perform
  (.slice "s" "s size" "p" .contiguous "one" "three" runTy (lit 2))
#guard holds throughPlace "s" (run "xs" [1, 2])
#guard refused throughPlace "s" (run "xs" [0, 1])
#guard refused throughPlace "s" (run "ys" [1, 2])
#guard refused throughPlace "s" (.range (pl "ys").run [slot "xs" 1, slot "xs" 2])

/-! ### What a loop's header holds for a reference the loop rebinds -/

def target (path : SPath) (capture : Capture) (choice : Option String := none) : RefTarget :=
  { cond := [], root := "xs", ver := "xs0", path, capture, choice }
def summarized (t : RefTarget) (ty : T) : Cx :=
  (base.addNode "c" (.val .own) ty).addNode "h" (.val (.summary [{ t with choice := some "c" }])) ty
/-- What the header saved: its choice holds the same reference. -/
def keeps (st : Cx) (h : Held) : Bool := holds st "h" h [("c", h)]
def drops (st : Cx) (h : Held) : Bool := refused st "h" h [("c", h)]

-- A saved reference to one place, an element of the array.
def saved : Cx := summarized (target [.index "two"] (.saved { root := "xs", steps := [.place (.index "*")] })) (T.ref u64)
#guard keeps saved (.ref (slot "xs" 2))
#guard drops saved (.ref (slot "xs" 3))
#guard drops saved (.ref (slot "ys" 2))
#guard drops saved (.ref (pl "xs"))

-- A saved run: each element lies in the array of the path, at any offsets.
def savedRun : Cx := summarized (target [] (.saved { root := "xs", steps := [.run .range], mode := some .contiguous })) runTy
#guard keeps savedRun (run "xs" [0, 1]) && keeps savedRun (run "xs" [3, 4])
#guard drops savedRun (.range (pl "xs").run [slot "xs" 0, slot "ys" 1])
-- The array itself is no element of it.
#guard drops savedRun (.range (pl "xs").run [pl "xs"])

-- A run is taken of a saved reference to the array. None is taken of one that the
-- header says is, or may be, a length of selected entries: a length has no elements.
def below (length lengths : Bool) : Cx := summarized
  { target [] (.saved { root := "xs", steps := [], cover := true, lengths }) with entriesLength := length, lengths } runTy
def divides (st : Cx) : Bool :=
  (Act.slice "s" "s size" "h" .contiguous "one" "three" runTy (lit 2) : Act cx).formedIn st
#guard divides (below false false)
#guard !divides (below true false)
#guard !divides (below false true)

-- So with an interval of the root that names its parent.
def parented (lengths : Bool) : Bool :=
  (Act.formRange "s" "s size" "xs" [] runTy (.interval .contiguous "one" "three" (some "r")) (lit 2) : Act cx).formedIn
    (base.addNode "r" (.val (.ref [{ target [] (.interval .contiguous "two" "five" none) with lengths }])) runTy)
#guard parented false
#guard !parented true

-- A plain target names the place itself.
def plain : Cx := summarized (target [.index "two"] .plain) (T.ref u64)
#guard keeps plain (.ref (slot "xs" 2))
#guard drops plain (.ref (slot "xs" 3))

-- A holder whose use has ended selects no target, and keeps its value.
def ended : Cx := (base.addNode "c" (.val .own) (T.ref u64)).addNode "h"
  (.val (.summary [target [.index "two"] .plain (some "c")])) (T.ref u64)
#guard holds ended "h" (.ref (slot "xs" 3))
#guard refused ended "h" (.ref (slot "xs" 3)) [("c", .ref (slot "xs" 3))]

-- Two targets chosen at once give no content, as at no arrival.
def two : Cx := ((base.addNode "c" (.val .own) (T.ref u64)).addNode "d" (.val .own) (T.ref u64)).addNode "h"
  (.val (.summary [target [.index "two"] .plain (some "c"),
    { target [.index "two"] .plain (some "d") with root := "ys", ver := "ys0" }])) (T.ref u64)
#guard holds two "h" (.ref (slot "xs" 2)) [("c", .ref (slot "xs" 2))]
#guard holds two "h" (.ref (slot "ys" 2)) [("d", .ref (slot "ys" 2))]
#guard refused two "h" (.ref (slot "ys" 2)) [("c", .ref (slot "xs" 2))]
#guard refused two "h" (.ref (slot "xs" 2)) [("c", .ref (slot "xs" 2)), ("d", .ref (slot "ys" 2))]

/-! ### A range parameter's own reference is the one the entry gives -/

def entered : Cx := entryRoots cx { sigOf [("p", runTy, true)] with ranges := [("p", .contiguous)] }
#guard holds entered "&p" (run "xs" [1, 2]) && holds entered "&p" (run "xs" [4])

end StateCounter.ReferenceContent
