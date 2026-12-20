import Fixtures.OwnershipCounterexamples
import Fixtures.OwnershipAtomicRealizesWalk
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
#eval expectEq "state over field, realization excludes only the second begin" (casesAtBegin.map fun L =>
    (walk L ({} : Env).unordered (realizedTest L) (fun _ _ => ()) (fun _ _ => true) 8 () (Machine.start L),
      (checkRun L).of "realizes"))
  (List.replicate 3 (false, ["function 1 node 0: atomic sources"]))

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
#eval expectEq "state over field, agreement after the row"
  (casesAtBegin.map fun L => (checkRun L).of "RowEventsAgree") [["function 1 node 0"], [], []]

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

-- Read #1517 at 65c4af094 in isolation while neither work depends on the other.
/-- A reference into a shared state, including the base of an empty range. -/
def namesState (h : Held) : Bool :=
  let state := fun p : Place => match p.root with
    | .state _ => true
    | _ => false
  h.base.any state || (h.targets.getD []).any state

/-- A statement cannot begin while this frame has a live reference
into a state. An access through a statement's own binding cannot be
inside another statement that supplied a reached reference parameter.
An ordinary helper can use the state through its parameters [SHARE-2,
WAIT-1]. The check concerns live references, since old bindings may
remain in the store after their scopes end. -/
def atomicSources {Ty : Type} [DecidableEq Ty] (c : Ctx Ty) (st : Store) (act : ActId)
    (a : AState Ty) (node : Node Ty) : Bool :=
  let names := fun x => (st.root? (.binding act x)).any namesState
  let begins := node.evs.any fun
    | .atomicBegin .. => true
    | _ => false
  (!begins || a.holders.all fun h => h.invalid.isSome || !names h.name) &&
    ((c.body.row.all fun e => !names (entryName e.path.param)) ||
      (!begins && (nodeAccesses c a node.evs).all fun sa =>
        sa.locs.all fun l => match l.root with
          | .state _ => false
          | _ => true))

def shadowStateType (mismatch : Bool) : Lowered :=
  let handle := if mismatch then "Shared<Ring<Shared>>" else "Shared"
  let state := if mismatch then "Ring<Shared>" else "u64"
  { prog := [{
      locals := [("h", "Shared", .own), ("v", "u64", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.call 1 [.own (mv (B "h")), .ref (via "v")] [] none false] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    { params := [("cell", handle, .own), ("p", "u64", .ref)],
      locals := [("w", state, .ref)],
      row := [rowReads "p"],
      nodes := [
        nd [.atomicBegin "w" (B "cell") []] [1],
        nd [.atomicEnd "w"] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [.scopeExit [["cell", "p"]]] [4],
        nd [retUnit] []] }] }

/-- The same caller passes the state to a helper that reads it directly. -/
def readPassedState : Lowered :=
  let l := shadowStateType false
  let helper : Body T := {
    params := [("cell", "Shared", .own), ("p", "u64", .ref)],
    row := [rowReads "p"],
    nodes := [
      nd [.read (via "p")] [1],
      nd [.scopeExit [["cell", "p"]]] [2],
      nd [retUnit] []] }
  { l with prog := l.prog.set 1 helper }

-- Read #1516 at 205b41fa3. Keep the lookup and the statement status separate.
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
private def stateReopen (ring : Bool) : Lowered :=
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

/-- Candidate extra requirement, evaluated separately at each boundary.
The names used for lookup are exactly the ones stackRootTy can inspect. -/
private def separate (b : Body T) (act : ActId) (entry now : Store) : Bool :=
  let away := fun (q : Place) =>
    match q.root with
    | .state o => b.atomicBinders.all fun x =>
        now.root? (.binding act x) != some (.ref ⟨.state o, []⟩)
    | _ => true
  b.row.all fun e =>
    match entry.root? (.binding act (entryName e.path.param)) with
    | some h => h.base.all away && (h.targets.getD []).all away
    | none => true

private def conditions (c : Ctx T) (a : AState T) (node : Node T) (act : ActId)
    (entry after : Store) : List Bool :=
  [atomicSources c entry act a node, separate c.body act entry entry, separate c.body act entry after]

-- The single-strand runs stop at their own controls. Inspect every successful
-- row before applying its control, even if the first condition already fails.
private def conflicts (l : Lowered) : List (Pt × List Bool) :=
  (machinesFrom l 80 (Machine.start l) []).filterMap fun (m, _) => do
    let (st, f) ← rootFrame m
    let ([], .run) := (st.pending, st.mode) | none
    let (c, a, node) ← nodeAt? cells l.prog l.pr f.point.1 f.point.2
    let .ok s _ _ := execRow st.reach (l.rowAt f.point f.act) m.store [] | none
    let checks := conditions c a node f.act m.store s
    if checks.contains false then some (f.point, checks) else none

private def nested : List Lowered :=
  casesAtBegin ++ [shadowStateType true, shadowStateType false]

/-- Inspect the preceding clauses directly, even when the source check
prevents a step from satisfying the realization premise. -/
private def originalClauses (l : Lowered) : Option (Bool × Bool × Bool) := do
  let (m, f, .ok s evs ctl) ← stepAt l (1, 0) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells l.prog l.pr 1 0
  let val := valOf [] f.act
  let before := rowStoreBefore l m st f
  return (stepActs c 1 l.prog some st.frames val m.store f.act before a node s evs ctl,
    stepLeaves c l.prog val m.store f.act before a node s evs ctl,
    rowSources c l.prog val m.store (frameTypes l st.frames) f.act before ⟨a, 0, 0, []⟩ node.evs)

#eval expectEq "same and different views, original clauses and first source conflict"
  (nested.map fun l => (originalClauses l, conflicts l))
  (List.replicate 5 (some (true, true, true), [((1, 0), [false, true, false])]))

#eval expectEq "five second begins fail realization at their source"
  (nested.map fun l => (checkRun l).of "realizes")
  (List.replicate 5 ["function 1 node 0: atomic sources"])

/-- Unit inputs to the whole realization check. Replace the begin with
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
    stepRealizesAt (some (c, a, read)) (valOf [] f.act) l.prog some 1 entry f.act
      (fun _ => some entry) st.frames (.ok after evs ctl)
  return [check m.store m.store, check s m.store, check m.store s, check s s]

#eval expectEq "parameter read, neither, input, output and both conflicting"
  readAtBoundary (some [true, false, false, false])

#eval expectEq "ordinary callee, statement on a handle and repeated statement"
  ([readPassedState, calleeWritesState, statementThroughRefParam, statementInLoop, stateOverSlot,
    windowOverSlot true, windowOverSlot false].map fun l => (conflicts l, (checkRun l).exit))
  (List.replicate 7 ([], some 0))

#eval expectEq "closed binding at a later begin, with or without a type change"
  ([false, true].map fun ring =>
    let l := stateReopen ring
    let r := checkRun l
    (premisesHold l, realizedThroughout r, r.exit, conflicts l, reopenedType l, r.rowStatements))
  [(true, true, some 0, [], some (some "u64", true, some "u64", true), []),
   (true, true, some 0, [], some (some "u64", false, some "Ring<Shared>", true),
     [("RowLastBinding", "function 0 node 6: v")])]

/-- Unit inputs only. Keep the reached stores and vary just the named
roots or the node. These are not additional claims of reachability. -/
private def isolate : Option (List (List Bool)) := do
  let l := stateOverField 0 true
  let (m, f, .ok s _ (.atomicBegin o _ _)) ← stepAt l (1, 0) | none
  let (c, a, node) ← nodeAt? cells l.prog l.pr 1 0
  let read := nd [.read (via "p")] [1]
  let localRead := nd [.read ⟨.state "w", []⟩] [1]
  let both := conditions c a read f.act
  let incoming := Root.binding f.act (entryName "p")
  let here := Root.binding f.act "w"
  let q : Place := ⟨.state o, []⟩
  let other : Place := ⟨.state (o.1, o.2 + 1), []⟩
  let e := m.store.setRoot incoming (some (.range q []))
  let u := m.store.setRoot here (some (.ref other))
  let v := m.store.setRoot (.binding (f.act.1, f.act.2 + 1) "w") (some (.ref q))
  let noRow := { c with body := { c.body with row := [] } }
  let noHolders := { a with holders := [] }
  return [
    both s m.store, both m.store s, both s s, both e (s.setRoot incoming none),
    both u u, both v v, both m.store (s.setRoot here (some (.ref (q.below [0])))),
    conditions noRow a read f.act s s,
    conditions c a localRead f.act m.store m.store,
    conditions noRow a node f.act m.store s,
    conditions c noHolders node f.act m.store m.store,
    conditions noRow noHolders node f.act m.store s,
    both (m.store.setRoot incoming none) s]

#eval expectEq "independent clauses, input selection, object and activation"
  isolate (some [[true, false, true], [true, true, false], [true, false, false],
    [true, true, false], [true, true, true], [true, true, true], [true, true, true],
    [true, true, true], [false, true, true], [false, true, true], [false, true, true],
    [true, true, true], [true, true, true]])

end CompareOrigins

end OwnCounter
