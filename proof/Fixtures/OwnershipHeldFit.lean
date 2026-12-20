import Fixtures.OwnershipCounterexamples
import Fixtures.OwnershipAtomicRealizesWalk

/-! # A parameter and a second atomic binding of the same state

At function 1 node 0 the row has written its binding. Applying its control
would stop the strand. `RowHeldFit` speaks of the result of the row itself.
The two declarations of the handle agree when `asWindow` is false. -/

namespace OwnCounter

open Kernel OwnFixture

/-- The caller passes a reference to a field at the offsets of slot zero,
and the handle by value. The record always has that field. In the window
view the length must count it filled. -/
def stateOverField (n : Nat) (asWindow : Bool) : Lowered :=
  let ty := if asWindow then "Slots<u64>" else "WindowRecord"
  let handle := if asWindow then "Shared<Slots<u64>>" else "Shared<WindowRecord>"
  { prog := [
    { locals := [("h", "Shared<WindowRecord>", .own), ("v", "WindowRecord", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (storage n 1 0 [some (u 7)]))) "WindowRecord"] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.call 1 [.ref (via "v" [.field Layout.slots, .field 0]), .own (mv (B "h"))] [] none false] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref), ("h", handle, .own)], row := [rowReads "p"],
      locals := [("w", ty, .ref)],
      nodes := [
        nd [.atomicBegin "w" (B "h") []] [1],
        nd [.read (via "p")] [2],
        nd [.atomicEnd "w"] [3],
        nd [.scopeExit [["w"]]] [4],
        nd [.scopeExit [["h"]]] [5],
        nd [retUnit] []] }] }

private def casesAtBegin : List Lowered :=
  [stateOverField 0 true, stateOverField 1 true, stateOverField 0 false]

-- The decidable data of `realizes_of_walk`. The lowering uses the unpatched
-- creation walk, the default entry, no cached analysis and no positive answers.
#eval expectEq "state over field, program and constants" (casesAtBegin.map fun L =>
    (staticPremises cells L.pr L.prog, premisesMissed L, noReboundHolders cells L.pr L.prog,
      L.insAgree, rootFaults cells L))
  (List.replicate 3 (true, [], true, true, []))
#eval expectEq "state over field, realization excludes only the second begin" (casesAtBegin.map fun L =>
    (walk L ({} : Env).unordered (realizedTest L) (fun _ _ => ()) (fun _ _ => true) 8 () (Machine.start L),
      (checkRun L).of "realizes"))
  (let found := "function 1 node 0: atomic sources"
   let typed := "function 1 node 0: creation type"
   [(false, [found, typed]), (false, [found, typed]), (false, [found])])

/-- There is just one hole, the parameter's entry target. Check the input
target map and the other row obligations beside `finalFit`. -/
private def atSecondBegin (L : Lowered) :
    Option (Option T × Bool × Bool × List Finding × Option (Bool × Bool × Bool)) := do
  let (m, f, .ok s _ (.atomicBegin o _ _)) ← stepAt L (1, 0) | none
  let (st, _) ← rootFrame m
  let (c, a, _) ← nodeAt? cells L.prog L.pr 1 0
  let q : Place := ⟨.state o, []⟩
  guard (st.holding == [o] && m.ended.isNone && st.pending.isEmpty &&
    frameTypes L st.frames m.store q.root == some "WindowRecord" &&
    (match st.mode with | .run => true | _ => false) &&
    (match stepStrand L {} m st.id with
     | .stop (.stuck why) => why == "an atomic statement inside another"
     | _ => false))
  return (frameTypes L st.frames s q.root,
    targetsShared cells Sym.own m.store (frameTypes L st.frames m.store) c.body f.act (fun _ => none) a,
    rowHoles m.store c.body f.act [] == [q.below [Layout.slots, 0]] &&
      entriesTyped cells s (frameTypes L st.frames s) c.body f.act,
    rowFindings cells L [] m st f, finalFit L L.pr 1 0 "w" q)

#eval expectEq "state over field, selection and fit" (casesAtBegin.map atSecondBegin)
  [some (some "Slots<u64>", true, true, [], some (false, true, false)),
   some (some "Slots<u64>", true, true, [], some (false, true, true)),
   some (some "WindowRecord", true, true, [], some (false, true, true))]
-- Agreement after a begin defers the new binding's fit until the statement
-- takes effect (`Control.waitingBinder`), so the length-zero window's lost
-- fit shows only in `finalFit` above.
#eval expectEq "state over field, agreement after the row"
  (casesAtBegin.map fun L => (checkRun L).of "RowEventsAgree") [[], [], []]

/-- Isolate each boundary of the realization check by using an ordinary
parameter read, which does not begin, so the frames below are not read.
These are variations of a reached store, not claims about which stores
are reachable. A reference to a field is not a statement binding to the
whole state. -/
private def stateOriginInputs : Option (List Bool) := do
  let l := stateOverField 0 true
  let (m, f, .ok s _ (.atomicBegin o _ _)) ← stepAt l (1, 0) | none
  let (c, a, _) ← nodeAt? cells l.prog l.pr 1 0
  let read := nd [.read (via "p")] [1]
  let both := fun before after => atomicSources c before after f.act a read true
  let incoming := Root.binding f.act (entryName "p")
  let here := Root.binding f.act "w"
  let q : Place := ⟨.state o, []⟩
  let other : Place := ⟨.state (o.1, o.2 + 1), []⟩
  let empty := m.store.setRoot incoming (some (.range q []))
  let different := m.store.setRoot here (some (.ref other))
  let caller := m.store.setRoot (.binding (f.act.1, f.act.2 + 1) "w") (some (.ref q))
  let noRow := { c with body := { c.body with row := [] } }
  return [both s m.store, both m.store s, both s s, both empty (s.setRoot incoming none),
    both different different, both caller caller, both m.store (s.setRoot here (some (.ref (q.below [0])))),
    atomicSources noRow s s f.act a read true, both (m.store.setRoot incoming none) s]

#eval expectEq "saved entry, both boundaries, object and activation" stateOriginInputs
  (some [false, false, false, false, true, true, true, true, true])

/-! ## A second begin below a frame that holds the state (#1517)

The same nesting as `shadowStateType`, with the reference into the state
held by a frame that waits below the one that begins: a helper's entry,
or the first statement's own binding. The draft excludes the second
begin: an atomic statement counts as a waiting call, and the first
statement's block reaches it [SHARE-2, WAIT-1]. A statement that has
ended before the call is no such nesting. -/

/-- Function 0 begins on `h` and passes its state to function 1, which
reads it and passes the handle on to function 2. Function 2 begins on
the same object with the declaration `mismatch` selects. -/
def deeperShadow (mismatch : Bool) : Lowered :=
  let handle := if mismatch then "Shared<Ring<Shared>>" else "Shared"
  let state := if mismatch then "Ring<Shared>" else "u64"
  { prog := [
    { locals := [("h", "Shared", .own), ("v", "u64", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.call 1 [.own (mv (B "h")), .ref (via "v")] [] none false] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    { params := [("cell", handle, .own), ("p", "u64", .ref)],
      row := [rowReads "p"],
      nodes := [
        nd [.read (via "p")] [1],
        nd [.call 2 [.own (mv (B "cell"))] [] none false] [2],
        nd [.scopeExit [["cell", "p"]]] [3],
        nd [retUnit] []] },
    { params := [("cell", handle, .own)],
      locals := [("w", state, .ref)],
      nodes := [
        nd [.atomicBegin "w" (B "cell") []] [1],
        nd [.atomicEnd "w"] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [.scopeExit [["cell"]]] [4],
        nd [retUnit] []] }] }

/-- The frame that holds the statement passes only the handle, straight
to the function that begins again. Its own statement binding is the
reference into the state. -/
def handleOnlyShadow (mismatch : Bool) : Lowered :=
  let l := deeperShadow mismatch
  let caller := l.prog.getD 0 {}
  let caller := { caller with nodes := caller.nodes.set 2 (nd [.call 2 [.own (mv (B "h"))] [] none false] [3]) }
  { l with prog := l.prog.set 0 caller }

/-- At function 2's begin: the type of what binding `x` of the frame at
`k` on the stack selects before and after the row, whether that is the
begun object's whole state, and the realization findings up to that step. -/
private def waitingAtBegin (l : Lowered) (k : Nat) (x : String) :
    Option (Option T × Option T × Bool × List String) := do
  let (m, _, .ok s _ (.atomicBegin o _ _)) ← stepAt l (2, 0) | none
  let (st, _) ← rootFrame m
  let waiting ← st.frames[k]?
  let .ref p ← m.store.root? (.binding waiting.act x) | none
  return (frameTypes l st.frames m.store p.root, frameTypes l st.frames s p.root,
    p == ⟨.state o, []⟩, (checkRunUntil l (· == (2, 0))).of "realizes")

#eval expectEq "second begin below a held state, program premises"
  ([deeperShadow false, deeperShadow true, handleOnlyShadow false, handleOnlyShadow true].map fun l =>
    (rejectionsOf l, unformedNodes l, judgedPremisesHold l, premisesMissed l, entryTakesNothing l.prog))
  (List.replicate 4 ([], [], true, [], true))

-- The waiting frame's entry type, or that of its statement binding,
-- changes only with the different declaration. Realization must exclude
-- the nested begin in all four, as it does one call higher (`shadowStateType`).
#eval expectEq "second begin below a held state, waiting type and realization"
  ([false, true].flatMap fun mismatch =>
    [waitingAtBegin (deeperShadow mismatch) 1 (entryName "p"), waitingAtBegin (handleOnlyShadow mismatch) 1 "v"])
  (let found := ["function 2 node 0: atomic sources"]
   let typed := found ++ ["function 2 node 0: creation type"]
   [some (some "u64", some "u64", true, found), some (some "u64", some "u64", true, found),
    some (some "u64", some "Ring<Shared>", true, typed), some (some "u64", some "Ring<Shared>", true, typed)])

/-- The caller ends its statement before it passes the handle on, so the
helper's statement begins on a strand that holds nothing, while the ended
statement's binding still stores its reference into the state. -/
def statementsInTurn : Lowered :=
  let l := deeperShadow false
  let first : Body T := {
    locals := [("h", "Shared", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.atomicEnd "v"] [3],
      nd [.scopeExit [["v"]]] [4],
      nd [.call 2 [.own (mv (B "h"))] [] none false] [5],
      nd [.scopeExit [["h"]]] [6],
      nd [retStatus 0] []] }
  { l with prog := l.prog.set 0 first }

#eval expectEq "statements in turn, the stored binding, program and run"
  (let r := checkRun statementsInTurn
   (show Option Bool from do
      let (m, _, .ok _ _ (.atomicBegin o _ _)) ← stepAt statementsInTurn (2, 0) | none
      let (st, _) ← rootFrame m
      let caller ← st.frames[1]?
      return m.store.root? (.binding caller.act "v") == some (.ref ⟨.state o, []⟩),
    premisesHold statementsInTurn, r.exit, r.findings))
  (some true, true, some 0, [])

/-! ## A selection formed over storage the row has cut short (#1579)

`RowFormedPlacesPresent` asks, of each access that writes the record of a
reference variable its node binds, that the places the record selects exist
in the store before the access and, outside the activation, fit the
variable's declared shape. These runs are the one access: a local window `v`
of which `r` takes the second slot, with its slots whole and with an earlier
write having left it one; and a reference `r` to an object's state, which
holds a number or an empty record. The place a window's slot names is not
read from its descriptor, so only the count of the slots' parts says whether
it exists (`Sel.lenShaped` checks `len ≤ cap`, `Store.placeExists` the
parts). -/

private def formedAct : ActId := ([], 0)
private def formedObj : ObjId := ([], 0)

private def formedBody : Body T := { locals := [("v", "Slots<u64>", .own), ("r", "u64", .ref)] }

/-- The store of activation `formedAct` whose window `v` holds `slots`. -/
private def cutWindow (slots : List (Option Owned)) : Store :=
  ({ acts := [formedAct] } : Store).setRoot (.binding formedAct "v")
    (some (.owned (storage 2 4 0 slots)))

/-- The findings at the access that writes `r`'s record, selecting `target`,
in the store `before`, where the node binds the variables `bound`. -/
private def formedFound (before : Store) (target : Place) (bound : List String := ["r"]) : List Finding :=
  formedPlacesFindings cells formedBody formedAct bound (fun _ => []) "run"
    [{ before, prior := [], access := ⟨.write, Place.binding formedAct "r", false, false⟩,
       added := [.refBind (.binding formedAct "r") [target] none], after := before }]

private def secondSlot : Place := ⟨.binding formedAct "v", [Layout.slots, 1]⟩

#eval expectEq "a selection formed over a window cut short" (
  [formedFound (cutWindow [some (u 1), some (u 2)]) secondSlot,
   formedFound (cutWindow [some (u 1)]) secondSlot,
   formedFound (cutWindow [some (u 1)]) secondSlot []])
  [[], [("RowFormedPlacesPresent", "run: r")], []]

/-- The window's store and an object's state holding `v`. -/
private def withState (v : Owned) : Store :=
  (cutWindow [some (u 1), some (u 2)]).setRoot (.state formedObj) (some (.owned v))

#eval expectEq "a selection formed over a state of another shape" (
  [formedFound (withState (u 5)) ⟨.state formedObj, []⟩,
   formedFound (withState (strct [])) ⟨.state formedObj, []⟩])
  [[], [("RowFormedPlacesPresent", "run: r fit")]]

/-! ### The records judged on runs of the machine

The two cases above judge handmade accesses. The runs below take the records
through `rowFormedJudged` and `rowFindings`, the way a row's execution does,
so a binding list or a set of holes that came out empty would show. -/

/-- `p = &a[1]` of an array whose descriptor counts two elements and whose
slots hold `slots`. -/
private def formedArray (slots : List (Option Owned)) : Lowered :=
  { prog := [{
      locals := [("a", "Array<u64>", .own), ("p", "u64", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit (storage 2 2 0 slots)))] [1],
        nd [.formRef "p" (at_ "a" [.index "Array<u64>" 1])] [2],
        nd [.scopeExit [["a", "p"]]] [3],
        nd [retStatus 0] []] }] }

/-- The records judged at the node of `pt` of the root frame, through
`rowFormedJudged`, and the findings of that statement `rowFindings` gives. -/
private def formedThroughRow (L : Lowered) (pt : Pt) :
    Option (List (String × Bool × Bool) × List Finding) := do
  let (m, f, .ok _ _ _) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  return (rowFormedJudged cells L m st f,
    (rowFindings cells L [] m st f).filter (·.1 == "RowFormedPlacesPresent"))

-- `contentWrite` is an accepted case whose node 1 binds `p` to `a[1]`.
#eval expectEq "a binding of an accepted case, judged through the row"
  [formedThroughRow contentWrite.low (0, 1), formedThroughRow (formedArray [some (u 1), some (u 2)]) (0, 1)]
  (List.replicate 2 (some ([("p", true, true)], [])))

-- The machine forms the reference from the descriptor words alone, so the
-- same program over the cut storage binds `p` to a place that does not exist.
#eval expectEq "a binding over a window cut short, judged through the row"
  (formedThroughRow (formedArray [some (u 1)]) (0, 1))
  (some ([("p", false, true)], [("RowFormedPlacesPresent", "function 0 node 1: p")]))

/-- The caller passes a reference to the one slot of an array, which holds no
value. The callee binds `r` to that place, which lies outside its activation
and under the target its row reaches. -/
private def formedHole : Lowered :=
  { prog := [
    { locals := [("a", "Array<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (storage 1 1 0 [none])))] [1],
        nd [.call 1 [.ref (at_ "a" [.index "Array<u64>" 0])] [] none false] [2],
        nd [.scopeExit [["a"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowReads "p"],
      locals := [("r", "u64", .ref)],
      nodes := [
        nd [.formRef "r" (via "p")] [1],
        nd [.scopeExit [["r", "p"]]] [2],
        nd [retUnit] []] }] }

/-- Whether the place `r` selects holds no value, the records judged through
the row, the same records with no hole, and the findings. -/
private def formedAtHole :
    Option (Bool × List (String × Bool × Bool) × List (String × Bool × Bool) × List Finding) := do
  let (m, f, .ok _ evs _) ← stepAt formedHole (1, 0) | none
  let (st, _) ← rootFrame m
  let b ← formedHole.prog[1]?
  let hole ← (rowHoles m.store b f.act []).head?
  let steps := rowAccesses st.reach f.point (formedHole.rowAt f.point f.act) m.store (RowEvent.accesses evs).length
  return (m.store.get? hole == none, rowFormedJudged cells formedHole m st f,
    formedPlacesJudged cells b f.act ["r"] (fun _ => []) steps,
    (rowFindings cells formedHole [] m st f).filter (·.1 == "RowFormedPlacesPresent"))

-- The slot is present and holds nothing, so the declared shape is met only
-- where the row's hole exempts it.
#eval expectEq "a binding under a hole, judged through the row" formedAtHole
  (some (true, [("r", true, true)], [("r", true, false)], []))

end OwnCounter
