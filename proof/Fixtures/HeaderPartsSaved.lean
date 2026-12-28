import Fixtures.HeaderPartsGrown

/-!
# A loop that writes through a reference it saved from a run

A reference to an element of a run has one static shape, so the header of a
loop that rebinds it lists the written part of an element of that storage and
nothing else [REF-1, STATE-5]. A valuation may give the header's version of the
holder an element further down, as a type that holds values of itself has one,
where the header lists no write. That is no place the location names, so the
holder has no content (`RefTarget.placed`), and the valuation covers no
arrival.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace HeaderPartsSaved

/-- A node: a number and an array of nodes. The function `f` writes what `w`
refers to. -/
def nodes : StateSetting :=
  { cx with
    toRelSetting := { setting with
      field := fun t f => if setting.sameTy t T.pair then
          (if f == "f" then some (0, u64) else if f == "kids" then some (1, T.arr T.pair) else none)
        else tField t f }
    partSteps := fun t => if setting.sameTy t T.pair then [(.field "f", u64), (.field "kids", T.arr T.pair)]
      else tPartSteps t
    typed := fun w t =>
      if setting.sameTy t T.pair then
        match w with
        | .agg false 0 (.full _ (.full _ .nil)) => true
        | _ => false
      else if setting.sameTy t (T.arr T.pair) then w.arraySlots.isSome else cxTyped w t
    rowWrites := fun f => if f == "f" then [("w", { path := [] })] else cx.rowWrites f }

def node (f : Int) (kids : List Owned) : Owned := .agg false 0 (.full (u f) (.full (.fullArray kids) .nil))

def sig : EntrySig nodes :=
  { fn := "f", params := [("w", T.ref T.pair, true)], ctx := { params := [("w", T.ref T.pair)] },
    contract := { params := ["w"], result := "result", requires := [], ensures := [] } }

/-- `let run = &w^.kids[0..1]; let p = &run^[0];` before the loop. -/
def entering : State nodes := (stateAtEntry nodes sig).applyAll
  [.lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "nine" (u 9) u64,
   .formRange "run" "size" "w^" [.field "kids"] (T.ref (T.arr T.pair)) (.interval .contiguous "i0" "i1" none) (lit 1),
   .refPart "e" "run" [.index "i0"] (T.ref T.pair), .declare "p" "p" "e" "p0"]

/-- An element of the run. -/
def element : HeaderLoc := { root := "w^", steps := [.place (.field "kids"), .run .range, .place (.index "*")] }
def number : RowRegion := { path := [.field "f"] }

/-- The loop writes `p^.f` and binds `p` again to an element of the run. -/
def loop : HeaderInfo :=
  { name := "H", writes := [("p", { path := [] })] ++ (element.changed number).toList, summaries := [("p", [element])] }
def atHeader : State nodes := header nodes (fun _ _ => false) entering loop
def body : List (Act nodes) := [.through "H p summary" [.field "f"] (.value "nine") "put"]
def input : State nodes := atHeader.applyAll body

def root : Place := pl "cell"
def kid (p : Place) : Place := p.below [1, Layout.slots, 0]

def content (top kid deep : Int) : Owned := node top [node kid [node deep []]]
def before : Owned := content 1 2 3

def arrival (at_ : Place) (now : Owned) : ArrivalAt nodes :=
  { store := storeOf [("cell", .owned now), ("w", .ref root), ("p", .ref at_)]
    entry := storeOf [("cell", .owned before), ("w", .ref root)]
    history := ["cell", "w", "p"].map rootOf, took := fun _ => none
    place := fun r => some (pl (if r == "w^" then "cell" else r)) }

/-- The saved reference at `at_`, and the header's version of the node. -/
def valued (at_ : Place) (head : Owned) : SValuation :=
  { base := fun x => if x == "entry w^" then some before else none
    own := fun x =>
      if x == "H w^" then some (.owned head)
      else if x == "size" then some (.owned (u 1))
      else if x == "run" then some (.range (root.below [1]).run [kid root])
      else some (.ref at_)
    took := fun _ => none, place := (arrival at_ before).place }

def problems (st : State nodes) (at_ : Place) (now : Owned) (v : SValuation) : List String :=
  (checkCovers nodes st (arrival at_ now) v fun _ => "").problems

/-- What `HeaderPartsFollow` asks at an arrival over the back edge that wrote
the saved reference's place, and whether the header's versions then follow the
store. -/
def follows (at_ : Place) (now : Owned) : Bool × Bool :=
  let v := valued at_ before
  let w := valued at_ now
  ((problems input at_ now v).isEmpty && versionsFollow nodes input v (arrival at_ now) &&
      (problems atHeader at_ now w).isEmpty &&
      sameHeld (w.own "H w^") (rootContent entering (arrival at_ now) "w^"),
    versionsFollow nodes atHeader w (arrival at_ now))

#guard entering.WellFormed && loop.formedIn entering [input] && atHeader.actsFormed body && input.WellFormed &&
  entering.locations (fun _ => none) "e" == [element] &&
  loop.writes.contains ("w^", { path := [.field "kids", .index "*", .field "f"] }) &&
  Fixture.listsExactly loop entering (·.applyAll body)
-- The saved reference is an element of the run's storage: the header's
-- version follows the store.
#guard follows (kid root) (content 1 9 3) == (true, true)
-- The saved reference is an element of that element's own array.
#guard follows (kid (kid root)) (content 1 2 9) == (false, false)

/-! ## A run known by a prefix

Where the entering reference and the loop's have different shapes below one
root, the header says only that the holder lies at or below a known prefix. A
write to an element of a run then lists the slots of every value there. The
prefix's own place is no slot, so no run has it as an element, though the
prefix is of a type without elements. -/

namespace Prefix

def run : HeaderLoc := { root := "w^", steps := [], cover := true, mode := some .contiguous }
def written : RowRegion := { path := [.index "i0", .field "f"] }

def entering : State nodes := (stateAtEntry nodes sig).applyAll
  [.lit "i0" (u 0) u64, .lit "i1" (u 1) u64, .lit "nine" (u 9) u64,
   .formRange "run" "size" "w^" [.field "kids"] (T.ref (T.arr T.pair)) (.interval .contiguous "i0" "i1" none) (lit 1),
   .declare "p" "p" "run" "p0"]
def loop : HeaderInfo :=
  { name := "H", writes := [("p", { path := [] })] ++ (run.changed written).toList, summaries := [("p", [run])] }
def atHeader : State nodes := header nodes (fun _ _ => false) entering loop
def body : List (Act nodes) := [.through "H p summary" [.index "i0", .field "f"] (.value "nine") "put"]
def input : State nodes := atHeader.applyAll body

def held (at_ : Place) : Held := .range (root.below [1]).run [at_]

def arrival (at_ : Place) (now : Owned) : ArrivalAt nodes :=
  { HeaderPartsSaved.arrival at_ now with
    store := storeOf [("cell", .owned now), ("w", .ref root), ("p", held at_)] }

def valued (at_ : Place) (head : Owned) : SValuation :=
  { HeaderPartsSaved.valued at_ head with
    own := fun x =>
      if x == "H w^" then some (.owned head)
      else if x == "size" then some (.owned (u 1))
      else if x == "run" then some (.range (root.below [1]).run [kid root])
      else some (held at_) }

def problems (st : State nodes) (at_ : Place) (now : Owned) (v : SValuation) : List String :=
  (checkCovers nodes st (arrival at_ now) v fun _ => "").problems

def follows (at_ : Place) (now : Owned) : Bool × Bool :=
  let v := valued at_ before
  let w := valued at_ now
  ((problems input at_ now v).isEmpty && versionsFollow nodes input v (arrival at_ now) &&
      (problems atHeader at_ now w).isEmpty &&
      sameHeld (w.own "H w^") (rootContent entering (arrival at_ now) "w^"),
    versionsFollow nodes atHeader w (arrival at_ now))

#guard entering.WellFormed && loop.formedIn entering [input] && atHeader.actsFormed body && input.WellFormed &&
  Fixture.listsExactly loop entering (·.applyAll body)
#guard follows (kid root) (content 1 9 3) == (true, true)
#guard follows (kid (kid root)) (content 1 2 9) == (true, true)
-- The run's one element is the prefix's own place.
#guard follows root (content 9 2 3) == (false, false)

end Prefix

end HeaderPartsSaved

end StateCounter
