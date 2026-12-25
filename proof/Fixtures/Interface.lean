import Fixtures.Lowering
import Fixtures.Relations

/-!
# What part L4 gives its neighbours, put to the machine

`derefStep` reads through a range reference, and so does the relation
language, whose setting takes this part's history and validity
(`RelSetting.withOwnership`); `resolvePlace` keeps the index a
reference captured at its formation after the binding that gave it is
written; and `edgeReleasesFor` orders the releases of an edge that leaves two
scopes, innermost first and in reverse declaration order within each.
-/

namespace OwnFixture

open Kernel

/-- The storage binding `a` of activation 0, the base of its ranges. -/
def aPlace : Place := Place.binding ([], 0) "a"

/-- The slot `k` of the storage binding `a` of activation 0. -/
def slotOf (k : Nat) : Place := aPlace.below [Layout.slots, k]

#guard derefStep (.range aPlace.run [slotOf 0, slotOf 1, slotOf 2]) (.index 1) == some (.inl (slotOf 1))
#guard derefStep (.range aPlace.run [slotOf 0, slotOf 1, slotOf 2]) .len == some (.inr 3)
#guard derefStep (.ref (slotOf 0)) .whole == some (.inl (slotOf 0))
#guard derefStep (.range aPlace.run [slotOf 0]) .whole == none
#guard derefStep (.range aPlace.run []) .len == some (.inr 0)

/-- A body that formed `r = &a[i]` while `i` was 1, and then set `i` to 0. -/
def capturedBody : Body T :=
  { locals := [("a", "Array<u64>", .own), ("i", "u64", .own), ("r", "u64", .ref)],
    syms := [(7, "i")],
    nodes := [
      nd [.init "a" (.leaf (lit (storage 3 3 0 [some (u 0), some (u 1), some (u 2)])))] [1],
      nd [.init "i" (.leaf (lit (u 1)))] [2],
      nd [.formRef "r" (at_ "a" [.index "Array<u64>" 7])] [3],
      nd [.assign (B "i") (.leaf (lit (u 0))), .scopeExit []] [4],
      nd [.read (via "r")] []] }

/-- The store at the read: `i` holds 0, and `r` the slot it selected. -/
def capturedStore : Store :=
  { roots := [(.binding ([], 0) "a", .owned (storage 3 3 0 [some (u 0), some (u 1), some (u 2)])),
              (.binding ([], 0) "i", .owned (u 0)),
              (.binding ([], 0) "r", .ref (slotOf 1))] }

/-- The values of the symbols now: `i`'s symbol is 0. -/
def nowVal : Valuation := fun s => if s == 7 then 0 else s.own

#guard ((resolvePlace cells capturedBody nowVal capturedStore ([], 0) (via "r")).map Sel.places) ==
  some [slotOf 1]

/-- A store in which `cur` holds a reference to the window `w` of one element,
`e` an enum of variant 1 and `ce` a reference to it, and `run` a range of two
slots of `a`. -/
def throughStore : Store :=
  { roots := [(.binding ([], 0) "w", .owned (storage 1 2 0 [some (u 5), none])),
              (.binding ([], 0) "cur", .ref (Place.binding ([], 0) "w")),
              (.binding ([], 0) "e", .owned (.agg false 1 (.full (u 4) .nil))),
              (.binding ([], 0) "ce", .ref (Place.binding ([], 0) "e")),
              (.binding ([], 0) "a", .owned (storage 3 3 0 [some (u 0), some (u 1), some (u 2)])),
              (.binding ([], 0) "run", .range aPlace.run [slotOf 0, slotOf 1])] }

/-- The identity valuation: symbol `n` is `n`. -/
def idVal : Valuation := Sym.own

-- A question about a written place through a reference variable asks about
-- the storage the reference selects [REF-1], as the summarized formations ask.
#guard Query.holds cells idVal throughStore ([], 0) (.leLen 1 (via "cur"))
#guard !Query.holds cells idVal throughStore ([], 0) (.leLen 2 (via "cur"))
#guard Query.holds cells idVal throughStore ([], 0) (.variant (via "ce") 1)
#guard !Query.holds cells idVal throughStore ([], 0) (.variant (via "ce") 0)
#guard Query.holds cells idVal throughStore ([], 0) (.leLen 2 (via "run"))
#guard !Query.holds cells idVal throughStore ([], 0) (.leLen 3 (via "run"))

/-- A body of three bindings, `c` in a scope inside that of `a` and `b`. -/
def nestedBody : Body T :=
  { locals := [("a", "Box<u64>", .own), ("b", "u64", .own), ("c", "Box<u64>", .own)] }

#guard (edgeReleasesFor cells nestedBody { scope := ["a", "b", "c"], live := ["a", "b", "c"] }
    [["c"], ["a", "b"]] ([], 0)).2.map (·.1) ==
  [Place.binding ([], 0) "c", Place.binding ([], 0) "b", Place.binding ([], 0) "a"]

#guard (edgeReleasesFor cells nestedBody { scope := ["a", "b", "c"], live := ["a", "c"] }
    [["c"], ["a", "b"]] ([], 0)).2.map (·.1) ==
  [Place.binding ([], 0) "c", Place.binding ([], 0) "a"]

#guard (edgeReleasesFor cells nestedBody { scope := ["a", "b", "c"], live := ["a", "b", "c"] }
    [["c"], ["a", "b"]] ([], 0)).1 ==
  [Root.binding ([], 0) "c", Root.binding ([], 0) "a", Root.binding ([], 0) "b"]

/-! ## References passed to an activation lie outside it

What the frame invariant reads of the references a store holds
(`heldWellFormed`): the target a reference parameter was passed on entry, and
what an argument temporary of a self-tail call passes the function's entry,
lie outside the activation, and so does a range's base, which the trace reads
where the range has no element (`passedRefsOutside`). -/

/-- The activation of a callee, and of its caller. -/
def calleeAct : ActId := ([], 1)
def callerAct : ActId := ([], 0)

/-- The caller's binding `y`, the callee's binding `x`, and the callee's
binding `n` holding `held`. -/
def passedStore (n : String) (held : Held) : Store :=
  { roots := [(.binding callerAct "y", .owned (u 2)), (.binding calleeAct "x", .owned (u 1)),
      (.binding calleeAct n, held)],
    acts := [callerAct, calleeAct] }

-- An argument temporary holding a reference to the callee's own `x` breaks
-- the clause; one holding a reference to the caller's `y` does not.
#guard !heldWellFormed (passedStore (tempName "arg" 1) (.ref (Place.binding calleeAct "x"))) calleeAct
#guard heldWellFormed (passedStore (tempName "arg" 1) (.ref (Place.binding callerAct "y"))) calleeAct
-- An entry binding holding a range of no element based at the callee's own
-- `x` breaks it; one based at the caller's `y` does not.
#guard !heldWellFormed (passedStore (entryName "r") (.range (Place.binding calleeAct "x").run [])) calleeAct
#guard heldWellFormed (passedStore (entryName "r") (.range (Place.binding callerAct "y").run [])) calleeAct

/-! ## Through the relation language (part L7)

Part L7's probe setting with this part's `History` and `refValid`. A frame
whose root `r` holds a range reference to the elements 0 and 1 of `a`, `p` a
reference to element 2, and `e` an empty range of `a`, which selects no
element, bound so by the trace; `after` is what the trace records after the
bindings. -/

def relSetting : RelSetting := RelProbe.setting.withOwnership

def relRoot (x : String) : Root := .binding ([], 0) x

def elemOf (k : Nat) : Place := ⟨relRoot "a", [Layout.slots, k]⟩

/-- The whole of `a`, the base of the ranges `r` and `e`. -/
def relA : Place := ⟨relRoot "a", []⟩

def relStore : Store := { roots := [(relRoot "a", .owned (RelProbe.arrV [10, 20, 30]))] }

def relFrame (after : List EvKind) : RelFrame relSetting :=
  { entry := relStore, now := relStore,
    history := (([EvKind.refBind (relRoot "r") [elemOf 0, elemOf 1] ⟨some relA.run, []⟩,
      .refBind (relRoot "p") [elemOf 2] ⟨none, []⟩, .refBind (relRoot "e") [] ⟨some relA.run, []⟩] ++ after).map
        fun k => ({ strand := [], kind := k, origin := [] } : Event)).toArray,
    roots := [
      { name := "r", root := relRoot "r", held := .range relA.run [elemOf 0, elemOf 1],
        ty := (RelProbe.T.ref (.arr RelProbe.u64) : RelProbe.T) },
      { name := "e", root := relRoot "e", held := .range relA.run [],
        ty := (RelProbe.T.ref (.arr RelProbe.u64) : RelProbe.T) },
      { name := "p", root := relRoot "p", held := .ref (elemOf 2), ty := (RelProbe.T.ref RelProbe.u64 : RelProbe.T) }] }

def rAt (k : Int) : Term := .index (.deref (.name "r")) (.lit 64 false k)

-- A subscript through a range reference reads its element in logical order,
-- and its `len` is the number of its elements [REF-4]; a plain reference
-- reads its one place.
#guard evalInt relSetting (relFrame []) (rAt 1) == some 20
#guard evalInt relSetting (relFrame []) (rAt 0) == some 10
#guard evalInt relSetting (relFrame []) (rAt 2) == none
#guard evalInt relSetting (relFrame []) (.measure (.deref (.name "r")) "len") == some 2
#guard evalInt relSetting (relFrame []) (.deref (.name "p")) == some 30
#guard (evalVal relSetting (relFrame []) (.deref (.name "r"))).isNone

-- A write of an element keeps both references valid; a write of the whole of
-- `a`, a proper prefix of every selected place, ends them [REF-2].
#guard evalInt relSetting (relFrame [.access { kind := .write, place := elemOf 1 }]) (rAt 1) == some 20
#guard evalInt relSetting (relFrame [.access { kind := .write, place := elemOf 2 }]) (.deref (.name "p")) == some 30
#guard evalInt relSetting (relFrame [.access { kind := .write, place := ⟨relRoot "a", []⟩ }]) (rAt 1) == none
#guard evalInt relSetting (relFrame [.access { kind := .write, place := ⟨relRoot "a", []⟩ }]) (.deref (.name "p")) == none

-- A consumption of `a`, a prefix of every selected place, ends them too.
#guard evalInt relSetting (relFrame [.access { kind := .consume, place := relA }]) (rAt 1) == none
#guard evalInt relSetting (relFrame [.access { kind := .consume, place := relA }]) (.deref (.name "p")) == none

/-- At the exact target of `p`, an ordinary consumption ends validity
and the take of an in-place update preserves it [REF-2, OP-12]. -/
def pValidAfterTake (mark : Bool) : Bool :=
  let a : Access := { kind := .consume, place := elemOf 2, updateTarget := mark }
  refValid (relFrame [.access a]).history (relRoot "p")

#guard !pValidAfterTake false
#guard pValidAfterTake true

/-- The `len` of the empty range `e`. -/
def eLen : Term := .measure (.deref (.name "e")) "len"

-- An empty range selects no place, so its validity is read from its path
-- `a[lo..hi]` through its base: a write or a consumption of `a`, or `a`'s
-- root leaving scope, ends it; a write of an element of `a` is below its
-- base, a content write, and ends nothing [REF-2].
#guard evalInt relSetting (relFrame []) eLen == some 0
#guard evalInt relSetting (relFrame [.access { kind := .write, place := elemOf 0 }]) eLen == some 0
#guard evalInt relSetting (relFrame [.access { kind := .consume, place := relA }]) eLen == none
#guard evalInt relSetting (relFrame [.access { kind := .write, place := relA }]) eLen == none
#guard evalInt relSetting (relFrame [.scopeEnd [relRoot "a"]]) eLen == none

-- The holder's leaving scope ends its reference and no other.
#guard evalInt relSetting (relFrame [.scopeEnd [relRoot "r"]]) (rAt 1) == none
#guard evalInt relSetting (relFrame [.scopeEnd [relRoot "r"]]) (.deref (.name "p")) == some 30

/-- A body with an own-mode parameter `n`, a reference parameter `w`, and a
counted loop over `i` whose head is node 3, entered after `gone` was moved
into `kept` and a reference `r` to `acc` was formed. -/
def liveBody : Body T :=
  { params := [("n", "u64", .own), ("w", "Slots<u64>", .ref)],
    locals := [("acc", "u64", .own), ("gone", "Box<u64>", .own), ("kept", "Box<u64>", .own),
      ("r", "u64", .ref), ("i", "u64", .own)],
    nodes := [
      nd [.init "acc" (.leaf (lit (u 0))), .init "gone" (.leaf (lit (boxed (u 1))))] [1],
      nd [.init "kept" (.leaf (mv (B "gone"))), .formRef "r" (B "acc")] [2],
      nd [.init "i" (.leaf (lit (u 0)))] [3],
      nd [] [4, 5] none (some "i"),
      nd [.read (via "r")] [] (some 3),
      nd [.scopeExit [["acc", "gone", "kept", "r", "i"], ["n"]]] [6],
      nd [.ret (some (.leaf (lit (status 0)))) none] []] }

/-- The fixture's types in the relation language's probe setting. -/
def tyInRel : T → RelProbe.T
  | "u64" => RelProbe.u64
  | "Slots<u64>" => .arr RelProbe.u64
  | _ => .pair

def liveAtHead : PlaceCtx relSetting :=
  ({} : PlaceCtx relSetting).atNode tyInRel liveBody (analyzeBody cells (fun _ _ => false) liveBody) 3

-- At the head, the live parameters, the other live bindings, the moved `gone`
-- left out, and the counted binder apart from them.
#guard liveAtHead.params.map (·.1) == ["n", "w"]
#guard liveAtHead.live.map (·.1) == ["acc", "kept", "r"]
#guard liveAtHead.counted.map (·.1) == some "i"
#guard (liveAtHead.counted.map fun (_, t) => (t : RelProbe.T)) == some RelProbe.u64

-- At the loop's body node no loop head is written, so no counted binder.
#guard (({} : PlaceCtx relSetting).atNode tyInRel liveBody
  (analyzeBody cells (fun _ _ => false) liveBody) 4).counted.isNone

end OwnFixture
