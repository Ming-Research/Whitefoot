import Fixtures.OwnershipCounterexamples
import Fixtures.OwnershipAtomicRealizes
import Fixtures.OwnershipAtomicTesting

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
-- The run's report also names the creation type at the two window views. The
-- walk judges that at its ends, and stops before them at the source check,
-- which alone refuses the view at the created type.
#eval expectEq "state over field, realization excludes only the second begin" (casesAtBegin.map fun L =>
    (walk L ({} : Env).unordered (realizedTest L) (createdAlong L) typedEnd 8 (createdStart L) (Machine.start L),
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

/- In the window of length zero the boundary walk reports `w`, whose slot
selection lies outside the window, as `finalFit` does, and the parameter's
entry target, the field at slot zero's offsets of the record at the row's
start, which the begin's window view of length zero leaves outside its window:
`EntryOccupancyKept` and the entry clause of `RowBoundarySelected` both report
it. `atomicSources` excludes this begin, so the step meets no
statement's premises. -/
#eval expectEq "state over field, selection and fit" (casesAtBegin.map atSecondBegin)
  [some (some "Slots<u64>", true, true,
    [("EntryOccupancyKept", "function 1 node 0: boundary 1"),
      ("RowBoundarySelected", "function 1 node 0: entry target { root := Kernel.Root.state ([], 0), path := [3, 0] }"),
      ("RowBoundarySelected", "function 1 node 0: w")],
    some (false, true, false)),
   some (some "Slots<u64>", true, true, [], some (false, true, true)),
   some (some "WindowRecord", true, true, [], some (false, true, true))]
-- The window still loses its fit without exemptions (`finalFit` above). The
-- row's agreement exempts the new binder's state until its guard reads it
-- [SHARE-3], so it reports none of the three.
#eval expectEq "state over field, agreement after the row"
  (casesAtBegin.map fun L => (checkRun L).of "RowEventsAgree") [[], [], []]

/-- As in `windowOverSlot`, only the slot parameter is reached. The
window is the caller's object state and the callee writes the slot
through the reference parameter, without opening another statement. -/
def stateOverSlot : Lowered :=
  let slot := via "v" [.index "Slots<u64>" 1]
  { prog := [
    { locals := [("h", "Shared<Slots<u64>>", .own), ("v", "Slots<u64>", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (full [u 1, u 2]))) "Slots<u64>"] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.call 1 [.ref (via "v"), .ref slot] [slot] none false] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    (windowOverSlot true).prog.getD 1 {}] }

#eval expectEq "state over slot, program and run"
  (let r := checkRun stateOverSlot
   (premisesHold stateOverSlot, r.exit, r.findings)) (true, some 0, [])
#eval expectEq "state over slot, selected window and changed element"
  (show Option (Bool × Bool × Option (Bool × Bool × Bool)) from do
    let (m, _, .ok s _ _) ← stepAt stateOverSlot (1, 0) | none
    let (st, _) ← rootFrame m
    let [o] := st.holding | none
    let q : Place := ⟨.state o, []⟩
    let slot := q.below [Layout.slots, 1]
    return (holesAt stateOverSlot (1, 0) == some [slot],
      m.store.get? slot == some (.owned (u 2)) && s.get? slot == some (.owned (u 9)),
      finalFit stateOverSlot stateOverSlot.pr 1 0 "r" q))
  (some (true, true, some (false, true, true)))

namespace CompareOrigins

-- `shadowStateType` and `readPassedState` are those of
-- `Fixtures.OwnershipCounterexamples`: the caller passes the whole object
-- state, and the second handle agrees on its type or gives it a ring type.

/-- Begin on the same handle, stored at its own type or at the handle
type of a ring. Both handles have the same representation. -/
def stateBegin (ring : Bool) : Lowered :=
  let t := if ring then "Shared<Ring<Shared>>" else "Shared"
  let s := if ring then "Ring<Shared>" else "u64"
  { prog := [{
    locals := [("h", "Shared", .own), ("k", t, .own), ("v", s, .ref)]
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "k" (.leaf (mv (B "h")))] [2],
      nd [.atomicBegin "v" (B "k") []] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h", "k"]]] [6],
      nd [retStatus 0] []] }] }

/-- As in `stateBegin`, but first open the object at its original type
and close that statement, including the scope of its binding. -/
def stateReopen (ring : Bool) : Lowered :=
  let b := (stateBegin ring).prog.getD 0 {}
  { prog := [{ b with
      locals := ("earlier", "u64", .ref) :: b.locals
      nodes := [
        nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
        nd [.atomicBegin "earlier" (B "h") []] [2],
        nd [.read (via "earlier")] [3],
        nd [.atomicEnd "earlier"] [4],
        nd [.scopeExit [["earlier"]]] [5],
        nd [.init "k" (.leaf (mv (B "h")))] [6],
        nd [.atomicBegin "v" (B "k") []] [7],
        nd [.atomicEnd "v"] [8],
        nd [.scopeExit [["v"]]] [9],
        nd [.scopeExit [["h", "k"]]] [10],
        nd [retStatus 0] []] }] }

/-- Change only the store used to look up the root type. The binding
record, the state and the store used for the typed position stay fixed. -/
private def reopenedType (L : Lowered) : Option (Option T × Bool × Option T × Bool) := do
  let (m, f, .ok s _ (.atomicBegin o _ _)) ← stepAt L (0, 6) | none
  let (st, _) ← rootFrame m
  let b ← L.prog[0]?
  let (t, .ref) ← b.decl? "v" | none
  let q : Place := ⟨.state o, []⟩
  let old := Root.binding f.act "earlier"
  guard (st.holding.isEmpty && m.store.root? old == some (.ref q) &&
    s.root? (.binding f.act "v") == some (.ref q))
  let original := frameTypes L st.frames s
  let removed := frameTypes L st.frames (s.setRoot old none)
  return (original q.root, typedAt cells s original t q, removed q.root, typedAt cells s removed t q)

/-- Check the state sources of each successful row independently of
the first diagnostic and before the machine applies the control. -/
private def conflicts (l : Lowered) : List Pt :=
  (machinesFrom l 80 (Machine.start l) []).filterMap fun (m, _) => do
    let (st, f) ← rootFrame m
    let ([], .run) := (st.pending, st.mode) | none
    let (c, a, node) ← nodeAt? cells l.prog l.pr f.point.1 f.point.2
    let .ok s _ _ := execRow st.reach (l.rowAt f.point f.act) m.store [] | none
    guard (!atomicSources c m.store s f.act a node
      (callersOutsideState (nodeAt? cells l.prog l.pr) { node := some } (st.frames.drop 1) m.store))
    return f.point

private def nested : List Lowered :=
  casesAtBegin ++ [shadowStateType true, shadowStateType false]

/-- Inspect the preceding clauses directly, even when the source check
prevents a step from satisfying the realization premise. -/
private def beginChecks (l : Lowered) : Option (Bool × Bool × Bool × List Bool) := do
  let (m, f, .ok s evs ctl) ← stepAt l (1, 0) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells l.prog l.pr 1 0
  let .atomicBegin o _ _ := ctl | none
  let .ref q ← m.store.root? (.binding f.act (entryName "p")) | none
  guard (c.body.inRow "p" && q.root == .state o)
  let val := valOf [] f.act
  let before := rowStoreBefore l m st f
  return (stepActs c 1 l.prog { node := some } st.frames val m.store f.act before a node s evs ctl,
    stepLeaves c l.prog val m.store f.act before a node s evs ctl,
    rowSources c l.prog val m.store (frameTypes l st.frames) f.act before ⟨a, 0, 0, []⟩ node.evs,
    [!node.beginsAtomic, c.body.stateApart f.act m.store o, c.body.stateApart f.act s o])

#eval expectEq "same and different views, original clauses and first source conflict"
  (nested.map fun l => (beginChecks l, conflicts l))
  (List.replicate 5 (some (true, true, true, [false, true, false]), [(1, 0)]))

#eval expectEq "five second begins fail realization at their source"
  (nested.map fun l => (checkRun l).of "realizes")
  [["function 1 node 0: atomic sources", "function 1 node 0: creation type"],
   ["function 1 node 0: atomic sources", "function 1 node 0: creation type"],
   ["function 1 node 0: atomic sources"],
   ["function 1 node 0: atomic sources", "function 1 node 0: creation type"],
   ["function 1 node 0: atomic sources"]]

/-- Unit inputs to the whole check of a row passed (`rowPassesAt`). Replace the begin with
a parameter read, varying only which store contains the local binding.
The read makes no edits, so each access sees its input store. -/
private def readAtBoundary : Option (List Bool) := do
  let l := stateOverField 0 true
  let (m, f, .ok s _ _) ← stepAt l (1, 0) | none
  let (st, _) ← rootFrame m
  let (c, a, _) ← nodeAt? cells l.prog l.pr 1 0
  let read := nd [.read (via "p")] [1]
  let row := evsRow l c c.body 1 f.act read [] [] 0 a read.evs
  let .ok _ evs ctl := execRow st.reach row m.store [] | none
  let check := fun entry after =>
    rowPassesAt (some (c, a, read)) (nodeAt? cells l.prog l.pr) (valOf [] f.act) l.prog { node := some } 1 entry f.act
      (fun _ => some entry) st.frames (.ok after evs ctl)
  return [check m.store m.store, check s m.store, check m.store s, check s s]

#eval expectEq "parameter read, neither, input, output and both conflicting"
  readAtBoundary (some [true, false, false, false])

#eval expectEq "ordinary callee, statement on a handle and repeated statement"
  ([readPassedState, calleeWritesState, statementThroughRefParam, statementInLoop, stateOverSlot,
    windowOverSlot true, windowOverSlot false].map fun l =>
    let r := checkRun l
    (conflicts l, realizedThroughout r, r.exit))
  (List.replicate 7 ([], true, some 0))

-- The source check passes both. The ring declaration moves a `Shared`
-- handle into a binding of another handle type, which the event typing
-- refuses at that initialization and nowhere else (`srcTyped`). The run's
-- own checks refuse it too: its creation type and guard state at the begin
-- and its open state at the end. A closed binding's type does not hide it.
-- The walk over every boundary reports `v` at the begin's boundary as well.
#eval expectEq "closed binding at a later begin, with or without a type change"
  ([false, true].map fun ring =>
    let l := stateReopen ring
    let r := checkRun l
    (premisesHold l, r.of "realizes", r.exit, conflicts l, reopenedType l, r.rowStatements))
  [(true, [], some 0, [], some (some "u64", true, some "u64", true), []),
   (false, ["function 0 node 6: creation type", "function 0 node 6: guard state",
      "function 0 node 7: open state"], some 0, [], some (some "u64", false, some "Ring<Shared>", true),
     [("RowLastBinding", "function 0 node 6: v"), ("RowBoundarySelected", "function 0 node 6: v")])]

#guard missesOnly (stateReopen true) ["callsTyped"] && untypedEvents (stateReopen true) == [(0, 5, 0)]

/-- Unit inputs only. Keep the reached stores and vary just the named
roots or the node. These are not additional claims of reachability. A read
rooted at the function's own statement passes: what the check compares is the
binding, which here names nothing, so the read reaches no state. -/
private def isolate : Option (List Bool) := do
  let l := stateOverField 0 true
  let (m, f, .ok s _ (.atomicBegin o _ _)) ← stepAt l (1, 0) | none
  let (c, a, node) ← nodeAt? cells l.prog l.pr 1 0
  let read := nd [.read (via "p")] [1]
  let localRead := nd [.read ⟨.state "w", []⟩] [1]
  let both := fun entry after => atomicSources c entry after f.act a read true
  let incoming := Root.binding f.act (entryName "p")
  let here := Root.binding f.act "w"
  let q : Place := ⟨.state o, []⟩
  let other : Place := ⟨.state (o.1, o.2 + 1), []⟩
  let e := m.store.setRoot incoming (some (.range q.run []))
  let u := m.store.setRoot here (some (.ref other))
  let v := m.store.setRoot (.binding (f.act.1, f.act.2 + 1) "w") (some (.ref q))
  let noRow := { c with body := { c.body with row := [] } }
  let noParams := { c with body := { c.body with params := [], row := [] } }
  let noHolders := { a with holders := [] }
  return [
    both s m.store, both m.store s, both s s, both e (s.setRoot incoming none),
    both u u, both v v, both m.store (s.setRoot here (some (.ref (q.below [0])))),
    atomicSources noRow s s f.act a read true,
    atomicSources c m.store m.store f.act a localRead true,
    atomicSources noRow m.store s f.act a node true,
    atomicSources c m.store m.store f.act noHolders node true,
    atomicSources noRow m.store s f.act noHolders node true,
    both (m.store.setRoot incoming none) s,
    atomicSources noParams s s f.act a read true,
    atomicSources noParams m.store s f.act noHolders node true]

#eval expectEq "independent clauses, input selection, object and activation"
  isolate (some [false, false, false, false, true, true, true, false,
    true, false, false, false, true, true, true])

/-- Unit inputs for the quantifiers in the state-origin rule. The two
parameters and the two statement bindings are independent lists. A mixed
range isolates the last target from its base without claiming that a
source range can span objects. Both output ranges have been replaced. -/
private def rangeOrigins : List Bool :=
  let act : ActId := ([], 1)
  let node := nd [] [1]
  let body : Body T := {
    params := [("p", "Range<u64>", .ref), ("r", "Range<u64>", .ref)]
    row := [rowReads "p", rowWrites "r"]
    nodes := [node, nd [.atomicBegin "x" (B "h") []] [2], nd [.atomicEnd "x"] [3],
      nd [.atomicBegin "y" (B "k") []] [4], nd [.atomicEnd "y"] []] }
  let c : Ctx T := { tc := cells, pr := fun _ _ => false, body, node := 0 }
  let base := Place.binding ([], 0) "buffer"
  let first : Place := ⟨.state ([], 0), []⟩
  let last : Place := ⟨.state ([1], 0), []⟩
  let other : Place := ⟨.state ([2], 0), []⟩
  let ranges := fun (p r : Held) => ({ roots := [
    (.binding act (entryName "p"), p), (.binding act (entryName "r"), r)] } : Store)
  let saved := ranges (.range first.run []) (.range base.run [base.below [0], last.below [1]])
  let empty := ranges (.range base.run []) (.range base.run [])
  let bind := fun (s : Store) (x : String) (q : Place) =>
    s.setRoot (.binding act x) (some (.ref q))
  let check := fun (s : Store) (res : RowResult Pt) =>
    rowPassesAt (some (c, {}, node)) (fun _ _ => none) (valOf [] act) [body] { node := some } 0 s act (fun _ => some s) [] res
  let finish := fun (s : Store) => RowResult.ok s [] (.goto (0, 1))
  let after := bind empty "x" other
  [check saved (finish after),
   check saved (finish (bind after "y" last)),
   check saved (finish (bind after "y" first)),
   check (bind saved "x" last) (finish after),
   check (bind saved "x" last) (.stuck "undefined row")]

#eval expectEq "later range target, crossed parameters and binders, undefined row"
  rangeOrigins [true, false, false, false, true]

/-- At a begin with no row entries, only valid holders matter. Keep an
invalid holder first and vary the validity of a second, empty range.
The first two take the frames below to hold no state. The whole relation
reads them, and the caller's open statement refuses this begin. The first two
also drop what the parameter was passed, which names the state and refuses
the begin by itself. -/
private def holderOrigins : Option (List Bool) := do
  let l := stateOverField 0 true
  let (m, f, res) ← stepAt l (1, 0)
  let .ok s _ (.atomicBegin o ..) := res | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells l.prog l.pr 1 0
  let ctx := { c with body := { c.body with row := [] } }
  let entry := m.store.setRoot (.binding f.act "r") (some (.range ⟨⟨.state o, []⟩, false⟩ []))
  let unpassed := entry.setRoot (.binding f.act (entryName "p")) none
  let input := fun (invalid : Option String) =>
    { a with holders := [{ name := "p", targets := [], invalid := some "ended" },
      { name := "r", targets := [], invalid := invalid }] }
  let check := fun (invalid : Option String) =>
    atomicSources ctx unpassed s f.act (input invalid) node true
  return [check (some "ended"), check none,
    rowPassesAt (some (ctx, input (some "ended"), node)) (nodeAt? cells l.prog l.pr) (valOf [] f.act)
      l.prog { node := some } 1 entry f.act (rowStoreBefore l m st f) st.frames res]

#eval expectEq "invalid state holder followed by an invalid or valid empty state range"
  holderOrigins (some [true, false, false])

end CompareOrigins

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
    (h : Holder Ty) (w : RowSelection Ty) (mem : h ∈ d.output.holders) (valid : h.invalid = none)
    (sel : RowSelected d.toRowRun h d.store d.events w)
    (fit : fitsIn d.R.tc d.store d.b d.f.act d.ctl.pendingDest d.output = true)
    (q : Place) (target : q ∈ w.targets)

include mem valid sel fit target

-- In an open statement a missing value leaves the descriptor obligation.
example (occupied : RowSelectedOccupied) (t : Place)
    (opened : d.b.openState d.j d.m.store d.f.act = some t) (under : t.covers q = true) (strict : t ≠ q)
    (other : q ∉ rowEntryTargets d.m.store d.b d.f.act d.j)
    (clear : ∀ p ∈ d.ctl.pendingDest, p.covers q = false) (absent : d.store.holds q = false) :
    slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = true :=
  (occupied C P Ty d h w mem valid sel fit q target
    (.inr ⟨t, by simp [rowEntryTargets, opened], under, strict⟩) other clear).resolve_left
    (by simp [absent])

-- Two parameters can supply the same slot. Neither occurrence hides it.
example (occupied : RowOuterEntryOccupied) (ext : outsideAct d.f.act q = true)
    (nc : ∀ x, q.root ≠ .constant x) (e : Place) (entries : rowHoles d.m.store d.b d.f.act [] = [e, e])
    (below : q.covers e = true) (strict : e.covers q = false) (ne : q ≠ e)
    (clear : ∀ p ∈ d.ctl.pendingDest, p.covers e = false) :
    slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) e = true := by
  refine occupied C P Ty d h w mem valid sel fit q target ext nc ?_ e ?_ below ne clear ?_
  all_goals simp [entries, strict]

end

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
    (rejectionsOf l, unformedNodes l, judgedPremisesHold l, premisesMissed l, entryHasNoParameter l.prog))
  (List.replicate 4 ([], [], true, [], true))

-- The waiting frame's entry type, or that of its statement binding,
-- changes only with the different declaration. `atomicSources` must exclude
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
variable's declared shape, and that the key sets the reference depends on
lie outside `r`'s own binding. These runs are the one access: a local window
`v` of which `r` takes the second slot, with its slots whole, with an earlier
write having left it one, and with a key set named at `r`'s binding; and a
reference `r` to an object's state, which holds a number or an empty record. The place a window's slot names is not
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

/-- The findings at the access that writes `r`'s record, selecting `target`
with the key sets `keys`, in the store `before`, where the node binds the
variables `bound`. -/
private def formedFound (before : Store) (target : Place) (bound : List String := ["r"])
    (keys : List Place := []) : List Finding :=
  formedPlacesFindings cells formedBody formedAct bound (fun _ => []) "run"
    [{ before, prior := [], access := ⟨.write, Place.binding formedAct "r", false, false⟩,
       added := [.refBind (.binding formedAct "r") [target] ⟨none, keys⟩], after := before }]

private def secondSlot : Place := ⟨.binding formedAct "v", [Layout.slots, 1]⟩

#eval expectEq "a selection formed over a window cut short" (
  [formedFound (cutWindow [some (u 1), some (u 2)]) secondSlot,
   formedFound (cutWindow [some (u 1)]) secondSlot,
   formedFound (cutWindow [some (u 1)]) secondSlot [],
   formedFound (cutWindow [some (u 1), some (u 2)]) secondSlot (keys := [Place.binding formedAct "r"])])
  [[], [("RowFormedPlacesPresent", "run: r")], [], [("RowFormedPlacesPresent", "run: r")]]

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

/-! ## The typing of written values, an end take beside an unreached parameter, and the boundary clauses (#1611)

An initialization, an assignment and a creation write a value of their
destination's declared type (`srcTyped`, which `evTyped` asks) [TYPE-5,
SET-1, EXEC-2]. `RowOccupied.EntryInnerFilled` asks, at each event boundary,
that each place of the entry target of a parameter the row reaches that lies
strictly under a reached entry target is a filled slot. `g(&v, &v[1])`, whose
row writes `p` and has no entry for `r`, takes `p`'s last element, after which
`r`'s target lies outside the window: the clause over every reference
parameter is false there, and over the parameters the row reaches it holds.
Two rows write a value of another shape than the place's, bind a reference
into it and write the place again: a local record, emptied, and a field of an
object's state. Event typing refuses both; each has a typed twin. -/

/-- The judgment `srcTyped` of what a node writes, at a type, in the body of
`ringRelease`, which declares `x1`, a handle, and `slots`, a struct of two
handles: a literal of the type, the ring's own aggregate, a struct's and an
enum's aggregates; and a literal of another shape, a use of another type, a
struct's aggregate of one part too few, an enum's of a tag it does not have, a
ring's whose slots struct has fewer fields than its `cap`, and a ring's whose
`len` leaves one of the struct's slots outside its window; and an operation
chapter 7 does not model, of its result type and of another. -/
private def writtenTyped : List Bool :=
  let b := (ringRelease false).low.prog.headD {}
  [srcTyped cells b "u64" (.leaf (lit (u 1))),
   srcTyped cells b "Ring<Shared>" (.agg false 0 [lit (u 2), lit (u 2), lit (u 1), mv (B "slots")]),
   srcTyped cells b "Outer" (.agg false 0 [lit (strct [u 1]), lit (u 2)]),
   srcTyped cells b "E" (.agg false 1 [lit (u 1), lit (u 2)]),
   srcTyped cells b "Outer" (.leaf (lit (strct []))),
   srcTyped cells b "u64" (.leaf (bare (B "x1"))),
   srcTyped cells b "Outer" (.agg false 0 [lit (strct [u 1])]),
   srcTyped cells b "E" (.agg false 2 [lit (u 1), lit (u 2)]),
   srcTyped cells b "Ring<Shared>" (.agg false 0 [lit (u 3), lit (u 3), lit (u 0), mv (B "slots")]),
   srcTyped cells b "Ring<Shared>" (.agg false 0 [lit (u 1), lit (u 2), lit (u 0), mv (B "slots")]),
   srcTyped cells b "u64" (.op "u64" [lit (u 1), bare (B "x1")]),
   srcTyped cells b "Outer" (.op "u64" [lit (u 1)])]

#eval expectEq "written values typed: four of their types, six not, and an operation of its result type, not another"
  writtenTyped [true, true, true, true, false, false, false, false, false, false, true, false]

/-- The findings at the boundaries of the row the root frame runs at its
first step at point `pt` (`boundaryFindings`). -/
private def boundaryAt (L : Lowered) (pt : Pt) : Option (List Finding) := do
  let (m, f, _) ← stepAt L pt
  let (st, _) ← rootFrame m
  return boundaryFindings cells L [] m st f

/-- `g(&v, &v[1])`, `g`'s effect row `row`, the call recording the written
paths `ws`; `g` takes `p`'s last element. -/
def popBeside (row : List RowEntry) (ws : List (RPlace T) := [B "v"]) : Lowered :=
  { prog := [{
      locals := [("v", "Slots<u64>", .own)],
      nodes := [
        nd [.init "v" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref (B "v"), .ref (at_ "v" [.index "Slots<u64>" 1])] ws none false] [2],
        nd [.scopeExit [["v"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Slots<u64>", .ref), ("r", "u64", .ref)], locals := [("y", "u64", .own)],
      row := row,
      nodes := [
        nd [.pop (via "p") "y"] [1],
        nd [.scopeExit [["y"]]] [2],
        nd [retUnit] []] }] }

/-- `g` writes `p`, and its row has no entry for `r`. -/
def popBesideUnreached : Lowered := popBeside [rowWrites "p"]

/-- `EntryInnerFilled` in store `s` over the reference parameters `names`, of
activation `act` of body `b` at node `j`, whose row started from `entry`:
over the parameters the row reaches, the clause `RowOccupied.EntryInnerFilled`
states; over every reference parameter, the clause it narrowed. -/
private def entryInnerIn (b : Body T) (act : ActId) (j : Nat) (entry s : Store) (rt : Root → Option T)
    (names : List String) : Bool :=
  names.all fun name =>
    match rootSel s act (.refParam name) with
    | some x =>
      x.places.all fun q =>
        !(!outsideAct act q || (rowEntryTargets entry b act j).any fun t => t.covers q && t != q) ||
          slotFilled cells s rt q
    | none => true

/-- At `g`'s node, `EntryInnerFilled` before and after the take, over every
reference parameter and over those the row reaches. -/
private def entryInnerAround : Option (List Bool × List Bool) := do
  let (m, f, .ok s _ _) ← stepAt popBesideUnreached (1, 0) | none
  let (st, _) ← rootFrame m
  let b ← popBesideUnreached.prog[1]?
  let rt := fun (x : Store) => stackRootTy popBesideUnreached.prog { node := fun p => some p } st.frames x
  let all := b.params.map (·.1)
  let reached := all.filter b.inRow
  return ([m.store, s].map fun x => entryInnerIn b f.act 0 m.store x (rt x) all,
    [m.store, s].map fun x => entryInnerIn b f.act 0 m.store x (rt x) reached)

#eval expectEq "an end take beside an unreached parameter: premises, run, findings, EntryInnerFilled"
  (premisesHold popBesideUnreached, realizedThroughout (checkRun popBesideUnreached),
    (checkRun popBesideUnreached).exit, (checkRun popBesideUnreached).findings, entryInnerAround)
  (true, true, some 0, ([] : List Finding), some ([true, false], [true, true]))

/-- Whether the slot `v[1]`, `r`'s target, is filled before and after the
take, where the clause judges it: where it is a reached entry target, as
`EntryOccupancyKept` states, which it is not here; and where it is at or
under one, which `p`'s target `v` is, a clause the take refutes. -/
private def entrySlotAround : Option (List Bool × List Bool) := do
  let (m, f, .ok s _ _) ← stepAt popBesideUnreached (1, 0) | none
  let (st, _) ← rootFrame m
  let b ← popBesideUnreached.prog[1]?
  let rt := fun (x : Store) => stackRootTy popBesideUnreached.prog { node := fun p => some p } st.frames x
  let entered := rowEntryTargets m.store b f.act 0
  let slot : Place := (Place.binding (st.frames.getLastD f).act "v").below [Layout.slots, 1]
  let judged := fun (under : Bool) (x : Store) =>
    !(entered.any fun t => t == slot || (under && t.covers slot)) || slotFilled cells x (rt x) slot
  return ([m.store, s].map (judged false), [m.store, s].map (judged true))

#eval expectEq "an end take: the slot r's target is, at and under the reached entry targets"
  entrySlotAround (some ([true, true], [true, false]))

/-- `popBeside` with a row of `entry` for `p` and a `reads` entry for `r`,
so the row reaches both parameters, the call recording `ws`. -/
def popBesideReached (entry : RowEntry) (ws : List (RPlace T) := [B "v"]) : Lowered :=
  popBeside [entry, rowReads "r"] ws

-- Probe (i): the row writes `p` and reads `r`, and `r`'s argument lies under
-- `p`'s written entry: the two are not kept apart (`refArgsApart`), the one
-- premise it misses. The take vacates the slot `r`'s target is, strictly
-- under `p`'s, which `EntryInnerFilled`, `EntryOccupancyKept` and the reached
-- entry targets' fit report at the boundary after it.
#eval expectEq "probe (i): writes(p), reads(r): judged premises, premises missed, boundaries"
  (accepted cells (popBesideReached (rowWrites "p")).pr (popBesideReached (rowWrites "p")).prog,
    programFormed cells (popBesideReached (rowWrites "p")).pr (popBesideReached (rowWrites "p")).prog,
    programArgsApart cells (popBesideReached (rowWrites "p")).pr (popBesideReached (rowWrites "p")).prog,
    premisesMissed (popBesideReached (rowWrites "p")), boundaryAt (popBesideReached (rowWrites "p")) (1, 0))
  (true, true, true, ["refArgsApart"],
    some [("BoundaryShaped", "function 1 node 0: boundary 1"), ("EntryInnerFilled", "function 1 node 0: boundary 1"),
      ("EntryOccupancyKept", "function 1 node 0: boundary 1")])

/-- Probe (ii)'s program: the row writes only `p`'s `len`, which the call
records, and reads `r`. -/
def popBesideLen : Lowered :=
  popBesideReached (rowWrites "p" [.measure Layout.len]) [at_ "v" [.measure Layout.len]]

-- Probe (ii): part L4's judgment has no effect-row rejection, so it
-- accepts the program; the take through `p`, a consumption the row does not
-- cover, is refused by the premise that rows cover what the bodies reach
-- (`rowsCover`), the one premise it misses.
#eval expectEq "probe (ii): writes(p.len), reads(r): premises missed, rejections"
  (missesOnly popBesideLen ["rowsCover"], rejectionsOf popBesideLen)
  (true, ([] : List String))

/-- The row writes `p`'s `len` and, apart from it, `r`, the last element. -/
def popBesideParts : Lowered :=
  popBeside [rowWrites "p" [.measure Layout.len], rowWrites "r"]
    [at_ "v" [.measure Layout.len], at_ "v" [.index "Slots<u64>" 1]]

-- The two entries together name what the take writes, and none of them covers
-- the element at a position the descriptor gives: the row does not cover the
-- take (`rowsCover`), the one premise the program misses, and the take
-- vacates `r`'s target.
#eval expectEq "writes(p.len), writes(r), a take of p's last element: premises missed, boundaries"
  (missesOnly popBesideParts ["rowsCover"], boundaryAt popBesideParts (1, 0))
  (true,
    some [("BoundaryShaped", "function 1 node 0: boundary 1"), ("EntryInnerFilled", "function 1 node 0: boundary 1"),
      ("EntryOccupancyKept", "function 1 node 0: boundary 1")])

/-- `g(&v, &v.1[0])`: `g` writes `p.0`, a ring, and takes its last element;
`r`'s target is a slot of `p.1`, the ring beside it. -/
def popBesideNested : Lowered :=
  { prog := [{
      locals := [("v", "RingPair", .own)],
      nodes := [
        nd [.init "v" (.leaf (lit (strct
          [storage 2 2 0 [some (u 1), some (u 2)], storage 2 2 0 [some (u 3), some (u 4)]])))] [1],
        nd [.call 1 [.ref (B "v"), .ref (at_ "v" [.field 1, .index "Ring<u64>" 0])]
          [at_ "v" [.field 0]] none false] [2],
        nd [.scopeExit [["v"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "RingPair", .ref), ("r", "u64", .ref)], locals := [("y", "u64", .own)],
      row := [rowWrites "p" [.field 0], rowReads "r"],
      nodes := [
        nd [.pop (via "p" [.field 0]) "y"] [1],
        nd [.scopeExit [["y"]]] [2],
        nd [retUnit] []] }] }

/-- Whether `r`'s target at `g`'s node lies strictly under `p`'s and is a
filled slot. -/
private def nestedTarget : Option Bool := do
  let (m, f, _) ← stepAt popBesideNested (1, 0)
  let (st, _) ← rootFrame m
  let b ← popBesideNested.prog[1]?
  let rt := stackRootTy popBesideNested.prog { node := fun p => some p } st.frames m.store
  let v := Place.binding (st.frames.getLastD f).act "v"
  let slot := v.below [1, Layout.slots, 0]
  let entered := rowEntryTargets m.store b f.act 0
  return entered.contains v && entered.contains slot && slotFilled cells m.store rt slot

#eval expectEq "a take of a ring beside the one that holds r's target: premises, nested target, run, findings"
  (premisesHold popBesideNested, nestedTarget, realizedThroughout (checkRun popBesideNested),
    (checkRun popBesideNested).exit, (checkRun popBesideNested).findings, boundaryAt popBesideNested (1, 0))
  (true, some true, true, some 0, ([] : List Finding), some [])

/-- Within an atomic statement over an `Outer` state, `x = move v^.0`. -/
def stateFieldMoved : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Outer>", .own), ("v", "Outer", .ref), ("x", "Inner", .own)],
      nodes := [
        nd [.share "h" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.init "x" (.leaf (mv (via "v" [.field 0]))), .scopeExit [["x"]]] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] }] }

-- Probe (iii): a consumption out of the open state, which no own-mode
-- binding roots [OWN-1], so no boundary's open state lacks a moved part.
#eval expectEq "probe (iii): a move out of an object's state: rejections"
  (rejectionsOf stateFieldMoved) ["OWN-1 at node 2"]

/-- `o` holds `Outer(Inner(1), 2)`; then, in one node, `o` takes `written`,
`y = &o.0`, and `o` takes `Outer(Inner(3), 4)` again. -/
def fieldRewrittenWith (written : Owned) : Lowered :=
  { prog := [{
      locals := [("o", "Outer", .own), ("y", "Inner", .ref)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.assign (B "o") (.leaf (lit written)), .formRef "y" (at_ "o" [.field 0]),
            .assign (B "o") (.leaf (lit (strct [strct [u 3], u 4]))), .scopeExit []] [2],
        nd [.scopeExit [["o", "y"]]] [3],
        nd [retStatus 0] []] }] }

/-- The emptied record: `o` takes a record of no parts. -/
def fieldRewritten : Lowered := fieldRewrittenWith (strct [])

/-- Its typed twin: `o` takes `Outer(Inner(0), 0)`. -/
def fieldRewrittenTyped : Lowered := fieldRewrittenWith (strct [strct [u 0], u 0])

/-- Within an atomic statement over an `Outer` state: `v^.0 = written`,
`y = &v^.0`, `v^.0 = Inner(3)`, then a read through `y`. -/
def stateRewrittenWith (written : Owned) : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Outer>", .own), ("v", "Outer", .ref), ("y", "Inner", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.share "h" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.assign (via "v" [.field 0]) (.leaf (lit written)), .formRef "y" (via "v" [.field 0]),
            .assign (via "v" [.field 0]) (.leaf (lit (strct [u 3]))), .scopeExit []] [3],
        nd [.init "seen" (.leaf (bare (via "y" [.field 0]))), .scopeExit [["y", "seen"]]] [4],
        nd [.atomicEnd "v"] [5],
        nd [.scopeExit [["v"]]] [6],
        nd [.scopeExit [["h"]]] [7],
        nd [retStatus 0] []] }] }

/-- A number where `Inner` is declared. -/
def stateRewrittenUnderBinding : Lowered := stateRewrittenWith (u 9)

/-- Its typed twin: `Inner(9)`. -/
def stateRewrittenTyped : Lowered := stateRewrittenWith (strct [u 9])

/-- Whether the reference variable `x` is valid after node `j` of the root
function, and the findings `rowFindings` gives at that node of `RowFormedPlacesPresent`
and `RowLastBinding`. -/
private def rewrittenAt (L : Lowered) (j : Nat) (x : String) : Option (Bool × List Finding) := do
  let (m, f, .ok _ _ _) ← stepAt L (0, j) | none
  let (st, _) ← rootFrame m
  let b ← L.prog[0]?
  let out ← ((analyzeBody cells (L.pr 0) b).pass.outs[j]?).bind id
  let h ← out.holders.find? (·.name == x)
  return (h.invalid.isNone, (rowFindings cells L [] m st f).filter fun k =>
    k.1 == "RowFormedPlacesPresent" || k.1 == "RowLastBinding")

-- Event typing refuses the two ill-shaped writes and nothing else of either
-- program: `callsTyped` is the one premise each misses, at the write alone.
-- Before it typed written values, both met every premise, every step
-- realized its node and each run exited 0 (LEAN-L4.md, #1611).
#eval expectEq "ill-shaped writes: the premises missed, and the events not typed"
  (missesOnly fieldRewritten ["callsTyped"], untypedEvents fieldRewritten,
    missesOnly stateRewrittenUnderBinding ["callsTyped"], untypedEvents stateRewrittenUnderBinding)
  (true, [(0, 1, 0)], true, [(0, 2, 0)])

#eval expectEq "typed twins: premises, rejections, realization, exit, findings"
  [(premisesHold fieldRewrittenTyped, rejectionsOf fieldRewrittenTyped,
      realizedThroughout (checkRun fieldRewrittenTyped), (checkRun fieldRewrittenTyped).exit,
      (checkRun fieldRewrittenTyped).findings),
    (premisesHold stateRewrittenTyped, rejectionsOf stateRewrittenTyped,
      realizedThroughout (checkRun stateRewrittenTyped), (checkRun stateRewrittenTyped).exit,
      (checkRun stateRewrittenTyped).findings)]
  [(true, ([] : List String), true, some 0, ([] : List Finding)), (true, [], true, some 0, [])]

/-- `fieldRewrittenTyped`, whose code writes `o` a record of no parts where
the node's first assignment writes `Outer(Inner(0), 0)`. -/
def fieldRewrittenByCode : Lowered :=
  { fieldRewrittenTyped with
    patch := [((0, 1), patchRow (fun p h =>
      match p.root, p.path, h with
      | .binding _ "o", [], .owned w => if w == strct [strct [u 0], u 0] then .owned (strct []) else h
      | _, _, _ => h) id)] }

-- The typed source meets every premise. Realization once read only the
-- places an initialization or an assignment accesses and the shapes a row
-- leaves, so this step realized its node, the run exited 0, and the
-- boundaries after the first write lacked `o`'s shape while `y` selected a
-- field the store did not have (LEAN-L4.md, #1611). It now checks that each
-- write is its source's value (`writesMatchSources`), which this one is not.
#eval expectEq "a typed source whose code writes an ill-shaped value: premises, first unrealized step"
  (premisesHold fieldRewrittenByCode, firstUnrealized fieldRewrittenByCode)
  (true, some "function 0 node 1: what it writes")

/-! ### What a write writes

Each initialization, assignment and creation writes the value its source
gives (`writesMatchSources`): a use the value its access read, an aggregate
the aggregate of its operands' values, a literal itself, and an operation
chapter 7 does not model a value of its result type. In each control below
the code writes a value of the destination's type that is not the source's,
so no fit clause refuses it, and the step that writes it is the first not to
realize its node, refused by that check. -/

/-- `x = 1`, then `y = x`, both words; `patched` has the code write `y` the
word 2. -/
def useWrittenAs (patched : Bool) : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.init "y" (.leaf (bare (B "x")))] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] }],
    patch := if patched then [((0, 1), patchRow (fun p v =>
      match p with
      | ⟨.binding _ "y", []⟩ => .owned (u 2)
      | _ => v) id)] else [] }

/-- `unitStruct`'s `x = Pair(1, 2)`, the code writing `Pair(1, 3)`. -/
def pairWrittenAs : Lowered :=
  { unitStruct with
    patch := [((0, 0), patchRow (fun _ v =>
      match v with
      | .owned _ => .owned (strct [u 1, u 3])
      | v => v) id)] }

/-- `ringRelease`'s creation of `x1` with state `0`, the code creating it
with `1`. -/
def shareCreatedWith : Lowered :=
  { (ringRelease true).low with
    patch := [((0, 0), patchRow (fun _ v => v) fun c =>
      match c with
      | .create k w _ d n => .create k w (u 1) d n
      | c => c)] }

/-- `x = 1`, then `y = op(x)`, an operation of result type `u64` chapter 7
does not model; `value` is the code's value for it, none leaving the
lowering's stand-in, the aggregate of its operands. -/
def opWrittenAs (value : Option Owned) : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.init "y" (.op "u64" [bare (B "x")])] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] }],
    patch := match value with
      | some v => [((0, 1), patchRow (fun p h =>
          match p with
          | ⟨.binding _ "y", []⟩ => .owned v
          | _ => h) id)]
      | none => [] }

#eval expectEq "writes not their sources' values: premises and first unrealized step"
  ([useWrittenAs true, pairWrittenAs, shareCreatedWith, opWrittenAs none].map fun L =>
    (premisesHold L, firstUnrealized L))
  [(true, some "function 0 node 1: what it writes"), (true, some "function 0 node 0: what it writes"),
   (true, some "function 0 node 0: what it writes"), (true, some "function 0 node 1: what it writes")]

#eval expectEq "their twins writing their sources' values: realization and exit"
  ([useWrittenAs false, opWrittenAs (some (u 2)), (ringRelease true).low].map fun L =>
    (premisesHold L, realizedThroughout (checkRun L), (checkRun L).exit))
  (List.replicate 3 (true, true, some 0))

-- The refused programs still run. In the emptied record `RowFormedPlacesPresent`
-- fails at `y` (`o.0` does not exist at the binding), and so does
-- `RowLastBinding` at the boundary after the binding, where `y` is valid and
-- selects no place; `o`'s second write then ends `y`. In the state's, the
-- open state is exempted at an intermediate cut (`selectionHoles`), so
-- `v^.0`'s number is no finding there.
#eval expectEq "a place written again under a binding: validity and findings"
  [rewrittenAt fieldRewritten 1 "y", rewrittenAt stateRewrittenUnderBinding 2 "y"]
  [some (false, [("RowFormedPlacesPresent", "function 0 node 1: y"), ("RowLastBinding", "function 0 node 1: y")]),
    some (true, [])]

-- The boundary clauses on the refused runs: the emptied record is a live
-- binding of no `Outer` shape, and the number an open state of no `Outer`
-- shape, at the two boundaries between the ill-shaped write and the write
-- that restores the shape. `boundaryFindings` reports each.
#eval expectEq "ill-shaped writes: the boundaries the shape fails at"
  [boundaryAt fieldRewritten (0, 1), boundaryAt stateRewrittenUnderBinding (0, 2)]
  [some [("BoundaryShaped", "function 0 node 1: boundary 1"), ("BoundaryShaped", "function 0 node 1: boundary 2")],
   some [("BoundaryShaped", "function 0 node 2: boundary 1"), ("BoundaryShaped", "function 0 node 2: boundary 2")]]

-- A valid reference to a constant selects a place outside the activation and
-- under no entry target, so no boundary's holes exempt it. Over a constant
-- short of one of its type's two parts, `boundaryFindings` reports the
-- reference at both boundaries of the row that reads it, and over a whole
-- constant none.
#eval expectEq "a valid reference to a short and to a whole constant: the boundaries it does not fit at"
  [boundaryAt { prog := constLocal.prog, consts := [("C", strct [u 1])] } (0, 1), boundaryAt constLocalHeld (0, 1)]
  [some [("BoundarySelected", "function 0 node 1: boundary 0"), ("BoundarySelected", "function 0 node 1: boundary 1")],
   some []]

-- A run's report keeps the clause (`Report.rowStatements`), here at the
-- boundary after the formation.
#eval expectEq "the boundary clause of a valid reference, read from the reports of the two runs"
  ([{ prog := constLocal.prog, consts := [("C", strct [u 1])] }, constLocalHeld].map fun L =>
    (checkRun L).rowStatements.contains ("BoundarySelected", "function 0 node 0: boundary 1"))
  [true, false]

/-! ### A reference into the destination of the node's own update (#1638)

`r = &x.0`, then `x = f(move x)`, in one node: an update is its node's last
event, and it reads `x` before it leaves the destination empty for the
callee's result. So `x` holds its value at the boundary `r` is formed at, and
only the boundary after the update takes the pending destination as a hole
(`boundaryHoles`). -/

/-- `x = Outer(Inner(1), 2)`; then, in one node, `r = &x.0` and an atomic
update of `x` by a callee that returns its argument. With `emptied`, the code
writes `x` a record of no parts instead. -/
def formedInUpdateTarget (emptied : Bool) : Lowered :=
  { prog := [{
      locals := [("x", "Outer", .own), ("r", "Inner", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.formRef "r" (at_ "x" [.field 0]), .update (B "x") 1 [] []] [2],
        nd [.scopeExit [["x", "r"]]] [3],
        nd [retStatus 0] []] },
    { params := [("v", "Outer", .own)], result := some "Outer",
      nodes := [nd [.ret (some (.leaf (mv (B "v")))) none] []] }],
    patch := if emptied then [((0, 0), patchRow (fun p h =>
      match p.root, p.path, h with
      | .binding _ "x", [], .owned _ => .owned (strct [])
      | _, _, _ => h) id)] else [] }

/-- Whether the live bindings on entry to the row at point `pt` have their
declared shapes, with no hole and with the row's pending destination as one. -/
private def liveOnEntry (L : Lowered) (pt : Pt) : Option (Bool × Bool) := do
  let (m, f, .ok _ _ ctl) ← stepAt L pt | none
  let b ← L.prog[pt.1]?
  let a ← ((analyzeBody cells (L.pr pt.1) b).pass.ins[pt.2]?).bind id
  return (liveFit cells m.store b f.act [] a, liveFit cells m.store b f.act ctl.pendingDest a)

#eval expectEq "a reference into the update's own destination: premises, realization, exit, findings, the records judged"
  (premisesHold (formedInUpdateTarget false), realizedThroughout (checkRun (formedInUpdateTarget false)),
    (checkRun (formedInUpdateTarget false)).exit, (checkRun (formedInUpdateTarget false)).findings,
    boundaryAt (formedInUpdateTarget false) (0, 1), formedThroughRow (formedInUpdateTarget false) (0, 1))
  (true, true, some 0, ([] : List Finding), some [], some ([("r", true, true)], []))

-- Over the emptied record, `r` selects a field the store does not have. The
-- boundaries before the update report `x`'s shape; with the pending
-- destination as a hole there, `x` would pass.
#eval expectEq "an emptied update destination: the boundaries its shape fails at, the holes' effect, the records judged"
  (boundaryAt (formedInUpdateTarget true) (0, 1), liveOnEntry (formedInUpdateTarget true) (0, 1),
    formedThroughRow (formedInUpdateTarget true) (0, 1))
  (some [("BoundaryShaped", "function 0 node 1: boundary 0"), ("BoundaryShaped", "function 0 node 1: boundary 1")],
    some (false, true),
    some ([("r", false, true)], [("RowFormedPlacesPresent", "function 0 node 1: r")]))

/-! ### What an exchange, an end take and a destructuring write (#1637)

`writesMatchSources` compares every value a step writes with what its event
gives it (`evWrites`). An exchange, an end take and a destructuring write
values they read. In each program below the typed node is patched so that its
code writes a value of another shape, which a later assignment of the node
replaces: no check of what the step leaves reads it, and the boundary between
the two events is not shaped (`BoundaryShaped`). The unpatched twins realize
their nodes. -/

/-- `x` and `y` exchanged, `r = &x.0`, then `x = Outer(Inner(5), 6)`; the
code writes `x` a record of no parts at the exchange. -/
def exchangeByCode (patched : Bool) : Lowered :=
  { prog := [{
      locals := [("x", "Outer", .own), ("y", "Outer", .own), ("r", "Inner", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [strct [u 1], u 2]))),
            .init "y" (.leaf (lit (strct [strct [u 3], u 4])))] [1],
        nd [.swap (B "x") (B "y"), .formRef "r" (at_ "x" [.field 0]),
            .assign (B "x") (.leaf (lit (strct [strct [u 5], u 6]))), .scopeExit []] [2],
        nd [.scopeExit [["x", "y", "r"]]] [3],
        nd [retStatus 0] []] }],
    patch := if patched then [((0, 1), patchRow (fun p h =>
      match p.root, p.path, h with
      | .binding _ "x", [], .owned w => if w == strct [strct [u 3], u 4] then .owned (strct []) else h
      | _, _, _ => h) id)] else [] }

/-- `y` takes `v`'s last element, then `y = 5`; the code writes `y` a record
of no parts at the take. -/
def takeByCode (patched : Bool) : Lowered :=
  { prog := [{
      locals := [("v", "Slots<u64>", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "v" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.pop (B "v") "y", .assign (B "y") (.leaf (lit (u 5))), .scopeExit []] [2],
        nd [.scopeExit [["v", "y"]]] [3],
        nd [retStatus 0] []] }],
    patch := if patched then [((0, 1), patchRow (fun p h =>
      match p.root, p.path, h with
      | .binding _ "y", [], .owned w => if w == u 2 then .owned (strct []) else h
      | _, _, _ => h) id)] else [] }

/-- `t` destructured into `a` and `b`, then `a = Inner(5)`; the code writes `a` a
record of no parts at the destructuring. -/
def destructureByCode (patched : Bool) : Lowered :=
  { prog := [{
      locals := [("t", "Outer", .own), ("a", "Inner", .own), ("b", "u64", .own)],
      nodes := [
        nd [.init "t" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.destructure (mv (B "t")) [("a", 0), ("b", 1)] [], .assign (B "a") (.leaf (lit (strct [u 5]))), .scopeExit []] [2],
        nd [.scopeExit [["t", "a", "b"]]] [3],
        nd [retStatus 0] []] }],
    patch := if patched then [((0, 1), patchRow (fun p h =>
      match p.root, p.path, h with
      | .binding _ "a", [], .owned w => if w == strct [u 1] then .owned (strct []) else h
      | _, _, _ => h) id)] else [] }

#eval expectEq "values an exchange, a take and a destructuring write: premises, first unrealized step, exit, findings"
  ([exchangeByCode, takeByCode, destructureByCode].flatMap fun L => [false, true].map fun k =>
    let r := checkRun (L k)
    (premisesHold (L k), firstUnrealized (L k), r.exit, r.rowStatements))
  ((List.replicate 3 [(true, none, some 0, []),
    (true, some "function 0 node 1: what it writes", some 0, [])]).flatten)

/-- `takeByCode`'s program with the take's code leaving the length `2`. -/
def takeKeepsLength : Lowered :=
  { takeByCode false with
    patch := [((0, 1), patchRow (fun p h =>
      match p.root, p.path, h with
      | .binding _ "v", [0], .owned w => if w == u 1 then .owned (u 2) else h
      | _, _, _ => h) id)] }

#eval expectEq "a take whose code leaves the length as it was: premises, first unrealized step"
  (premisesHold takeKeepsLength, firstUnrealized takeKeepsLength)
  (true, some "function 0 node 1: what it writes")

/-! ### What a node writes into its temporaries (#1637)

An assignment keeps the value it displaces in a temporary, a consuming arm or
destructuring each field `..` covers, a self-tail call each argument, and the
self transfer moves each argument from its temporary into the parameter. The
control releases the first two, and the next activation owns the last. Each
program below is patched so that its code writes another value of the same
type there. -/

/-- The box `v` replaced by the box of 9 where the code writes it at `name`. -/
private def otherBoxAt (name : String) (v : Owned) : Row Pt → Row Pt :=
  patchRow (fun p h =>
    match p.root, p.path, h with
    | .binding _ x, [], .owned w => if x == name && w == v then .owned (boxed (u 9)) else h
    | _, _, _ => h) id

/-- `x = box(2)` over the live box of 1. -/
def displacedByCode (patched : Bool) : Lowered :=
  { prog := [{
      locals := [("x", "Box<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
        nd [.assign (B "x") (.leaf (lit (boxed (u 2)))), .scopeExit []] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] }],
    patch := if patched then [((0, 1), otherBoxAt (tempName "old" 0) (boxed (u 1)))] else [] }

/-- `let Holder { .. } = move h`, whose one field is a box. -/
def coveredByCode (patched : Bool) : Lowered :=
  { prog := [{
      locals := [("h", "Holder", .own)],
      nodes := [
        nd [.init "h" (.agg false 0 [lit (boxed (u 1))])] [1],
        nd [.destructure (mv (B "h")) [] [0], .scopeExit []] [2],
        nd [.scopeExit [["h"]]] [3],
        nd [retStatus 0] []] }],
    patch := if patched then [((0, 1), otherBoxAt (coverName 0 0) (boxed (u 1)))] else [] }

/-- `releasingTransfer`, whose self-tail call passes the box of 3. -/
def preparedByCode (patched : Bool) : Lowered :=
  { releasingTransfer with
    patch := if patched then [((1, 2), otherBoxAt (tempName "arg" 1) (boxed (u 3)))] else [] }

/-- `releasingTransfer`, whose transfer moves the box of 3 into `left`. -/
def transferredByCode (patched : Bool) : Lowered :=
  { releasingTransfer with
    patch := if patched then [((1, 3), otherBoxAt "left" (boxed (u 3)))] else [] }

/-- An owned selection of variant `variant` of an `Either` that holds `v`,
its arm covering the field with `..`, or binding it as `w` where `bound`. -/
def selectedByCode (variant : Nat) (v : Owned) (bound : Bool := false) : Lowered :=
  { prog := [{
      locals := [("e", "Either", .own), ("w", if variant == 0 then "Slots<u8>" else "u64", .own)],
      nodes := [
        nd [.init "e" (.leaf (lit v))] [1],
        nd [.select (mv (B "e")) variant (if bound then [("w", 0)] else []) (if bound then [] else [0]),
            .scopeExit []] [2],
        nd [.scopeExit [if bound then ["e", "w"] else ["e"]]] [3],
        nd [retStatus 0] []] }] }

/-- The arm that binds the word 7, its code writing 8 into the binder. -/
def binderByCode : Lowered :=
  { selectedByCode 1 eitherWord true with
    patch := [((0, 1), patchRow (fun p h =>
      match p.root, p.path, h with
      | .binding _ "w", [], .owned w => if w == u 7 then .owned (u 8) else h
      | _, _, _ => h) id)] }

#eval expectEq "values a node writes into its temporaries: premises, first unrealized step, exit, findings"
  ([displacedByCode, coveredByCode, preparedByCode, transferredByCode].flatMap fun L => [false, true].map fun k =>
    let r := checkRun (L k)
    (premisesHold (L k), firstUnrealized (L k), r.exit, r.rowStatements))
  [(true, none, some 0, []), (true, some "function 0 node 1: what it writes", some 0, []),
   (true, none, some 0, []), (true, some "function 0 node 1: what it writes", some 0, []),
   (true, none, some 0, []), (true, some "function 1 node 2: what it writes", some 0, []),
   (true, none, some 0, []), (true, some "function 1 node 3: what it writes", some 0, [])]

-- An arm that binds nothing writes the part it covers, which no check of
-- what the step leaves reads, so only the operand's tag tells the variant.
#eval expectEq "an owned selection of the variant the value holds, and of another: premises, first unrealized step"
  ([(0, eitherWindow), (1, eitherWord), (0, eitherWord), (1, eitherWindow)].flatMap fun (k, v) =>
    [false, true].map fun bound => (premisesHold (selectedByCode k v bound), firstUnrealized (selectedByCode k v bound)))
  (List.replicate 4 (true, none) ++ List.replicate 4 (true, some "function 0 node 1: what it writes"))

#eval expectEq "an arm whose code writes another word into its binder: premises, first unrealized step"
  (premisesHold binderByCode, firstUnrealized binderByCode) (true, some "function 0 node 1: what it writes")

/-! ### The type of what a read finds (#1637)

A place that names a range is typed at the range's own type, and the elements
it selects are not of that type. A step that read one of them for the range
would give its destination a value of another shape. Here the destination
leaves scope in the same step, so no check of what the step leaves reads it,
and only the type of the address read refuses the step (`RowEdit.editTyped`). -/

/-- `r = &w[0..1]`, then `x` takes a bare use of what `r` names, or of its
first element, and leaves scope in the same node. -/
def rangeRead (element : Bool) : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("r", "Range<u64>", .ref),
        ("x", if element then "u64" else "Range<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.formRange "r" (B "w") 0 1] [2],
        nd [.init "x" (.leaf (bare (via "r" (if element then [.index "Range<u64>" 0] else [])))),
            .scopeExit [["x"]]] [3],
        nd [.scopeExit [["w", "r"]]] [4],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 1), (0, .leLen 1 (B "w")), (0, .ltLen 0 (via "r"))]
    -- The lowering has no code for one value read from a whole range.
    patch := if element then [] else [((0, 2), fun _ =>
      .read (Place.binding oneAct "r") fun h =>
        match h with
        | .range _ (q :: _) => .read q fun v =>
          .write (Place.binding oneAct "x") v (.finish (.scopeExit ["x"]
            [(Place.binding oneAct "x", releaseWalk cells "Range<u64>")] (0, 3)))
        | _ => .outside "an empty range")] }

/-- Whether that step's accesses are at the written places' addresses and
types (`accessesHeld`), are its node's (`accessesMatch`), and its control is
its node's (`controlMatches`). -/
def rangeReadActs (element : Bool) : Option (Bool × Bool × Bool) := do
  let l := rangeRead element
  let (m, f, res) ← stepAt l (0, 2)
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells l.prog l.pr 0 2
  let .ok s rows ctl := res | none
  let val := valOf [] f.act
  let before := stepStoreBefore l m
  let ss := nodeAccesses (keyWidths val) c a node.evs
  return (accessesHeld c val m.store before (stackRootTy l.prog { node := some } st.frames) f.act rows ss,
    accessesMatch cells val m.store before f.act ctl.pendingDest (RowEvent.accesses rows) ss,
    controlMatches c 0 l.prog { node := some } val a node.evs s f.act ctl)

#eval expectEq "a bare use of a range's element, and of the range: addresses, accesses, control"
  ([true, false].map rangeReadActs) [some (true, true, true), some (false, true, true)]

-- The event types a use of the whole range; its step does not realize it.
#eval expectEq "a bare use of a range's element, and of the range: premises, first unrealized step, exit, findings"
  ([true, false].map fun k =>
    let r := checkRun (rangeRead k)
    (premisesHold (rangeRead k), firstUnrealized (rangeRead k), r.exit, r.rowStatements))
  [(true, none, some 0, []), (true, some "function 0 node 2", some 0, [])]

/-- `v = [1, 2]`, then an assignment to its last element, as the slot at
offset 1 or as the window's part. -/
def assignLast (part : Bool) : Lowered :=
  { prog := [{
      locals := [("v", "Slots<u64>", .own)],
      nodes := [
        nd [.init "v" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.assign (at_ "v" [if part then .part "Slots<u64>" .last else .index "Slots<u64>" 1]) (.leaf (lit (u 5)))] [2],
        nd [.scopeExit [["v"]]] [3],
        nd [retStatus 0] []] }],
    facts := [(1, .ltLen 1 (B "v"))] }

-- A window's part is no program's to write [TYPE-10].
#eval expectEq "an assignment to an element, and to the window part that is the same slot: events not typed"
  ([false, true].map fun k => untypedEvents (assignLast k)) [[], [(0, 1, 0)]]

/-- The fixtures' cells with a descriptor word whose type is not primitive. -/
def recordWordCells : TypeCells T := { cells with word := "Outer" }

-- The integer a read of `len` finds would not be of the read's type.
example : ¬ LawfulCells recordWordCells := fun h => absurd h.word_primitive (by decide)

/-- The fixtures' cells with every offset of a window at its first slot, and
with a window whose `cap` slots all hold an element whatever its `len`. -/
def oneSlotCells : TypeCells T := { cells with subscript := fun _ => ⟨false, false, fun _ _ _ => 0⟩ }

def fullWindowCells : TypeCells T := { cells with segmented := fun t => t == "Slots<u64>" }

-- Taking the last element would leave an offset below `len` without a value,
-- or a slot past `len` that must hold one.
example : ¬ LawfulCells oneSlotCells := fun h =>
  absurd (h.window_slots "Slots<u64>" (by decide)).1 (by decide)

example : ¬ LawfulCells fullWindowCells := fun h =>
  absurd (h.window_slots "Slots<u64>" (by decide)).2 (by decide)

end OwnCounter
