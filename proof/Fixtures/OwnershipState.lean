import Fixtures.OwnershipCounterexamples
import Whitefoot.WalkRealizes

/-!
# Types and shapes of shared state in the ownership model

The lowered graphs exercise the execution premises independently of source
typing. The unit inputs below also vary individual declarations, object
records and stores without asserting that the changes are reachable.
-/

namespace OwnCounter.SharedState

open Kernel OwnFixture

/-- Bind `r` through the atomic statement's reference between two writes.
Only the first write varies. Both rows leave the state holding a word. -/
def stateAtBinding (v : Owned) : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("v", "u64", .ref), ("r", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.assign (via "v") (.leaf (lit v)), .formRef "r" (via "v"),
          .assign (via "v") (.leaf (lit (u 2))), .scopeExit []] [3],
      nd [.scopeExit [["r"]]] [4],
      nd [.atomicEnd "v"] [5],
      nd [.scopeExit [["v"]]] [6],
      nd [.scopeExit [["h"]]] [7],
      nd [retStatus 0] []] }] }

/-- At the actual binding, check both entry invariants, then compare the
selection with the ordinary row holes and with the captured state exempted. -/
def stateBindingChecks (L : Lowered) : Option (Bool × Bool × Bool) := do
  let (m, f, .ok _ es ctl) ← OwnCounter.stepAt L (0, 2) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 2
  let rt := stackRootTy L.prog { node := fun p => some p } st.frames
  guard (frameAgrees (fun _ => false) cells Sym.own m.store m.trace (rt m.store) c.body f.act [] [] a)
  guard (targetsShared cells Sym.own m.store (rt m.store) c.body f.act (fun _ => none) a)
  let out := node.evs.foldl (fun s e => (evStep c s e).1) a
  let h ← out.holders.find? (·.name == "r")
  guard h.invalid.isNone
  let steps := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses es).length
  let x ← steps.find? fun x => x.access.place == Place.binding f.act h.name
  let some (.ref q) := x.after.root? (.binding f.act h.name) | none
  guard (x.added.any fun
    | .refBind r ts support => r == .binding f.act h.name && ts == [q] && support.base.isNone && support.selectors.isEmpty
    | _ => false)
  let holes := rowHoles m.store c.body f.act ctl.pendingDest
  guard (holes.isEmpty && outsideAct f.act q)
  let trace := (m.afterRow st.id x.after (x.prior ++ x.added)).trace
  let selected := fun ps => h.targets.any fun l =>
    selectedIn (fun _ => false) cells Sym.own x.after trace (rt x.after) c.body f.act ps h ⟨.ref q, [q], l⟩ &&
      (Held.ref q).qualified cells x.after (rt x.after) c.body h &&
      l.knownTyped cells Sym.own x.after (rt x.after) f.act
  return (heldFits (fun _ => false) cells x.after holes c.body h.name (.ref q), selected holes, selected [q])

#eval expectEq "state at binding, shape and selection" ([u 1, .agg false 0 .nil].map fun v =>
    stateBindingChecks (stateAtBinding v))
  [some (true, true, true), some (false, false, true)]

-- The empty aggregate is no word: the event typing refuses its write, and
-- only it (`srcTyped`), and the state at the boundaries it stands between
-- is not of the statement's type (`BoundaryShaped`).
#eval expectEq "state at binding, word and empty aggregate" ([u 1, .agg false 0 .nil].map fun v =>
    let L := stateAtBinding v
    let r := checkRun L
    (judgedPremisesHold L, premisesMissed L, r.exit, r.findings))
  [(true, [], some 0, []),
   (true, ["callsTyped"], some 0, [("RowsKeepHandles", "function 0 node 2"),
     ("BoundaryShaped", "function 0 node 2: boundary 1"), ("BoundaryShaped", "function 0 node 2: boundary 2")])]
#guard untypedEvents (stateAtBinding (.agg false 0 .nil)) == [(0, 2, 0)] &&
  untypedEvents (stateAtBinding (u 1)) == []

/-- Exchange a local with the state, bind through the statement's
reference, and optionally exchange back. No assignment saves an old
value. The local goes out of scope in this node. -/
def stateExchange (v : Owned) (restore : Bool) : Lowered :=
  let b := (stateAtBinding (u 1)).prog.getD 0 {}
  let swap : Ev T := .swap (via "v") (B "x")
  let events : List (Ev T) := [.init "x" (.leaf (lit v)), swap, .formRef "r" (via "v")] ++
    (if restore then [swap] else []) ++ [.scopeExit [["x"]]]
  { prog := [{ b with locals := ("x", "u64", .own) :: b.locals, nodes := b.nodes.set 2 (nd events [3]) }] }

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
      nd [.atomicBegin "v" (B "k") {}] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h", "k"]]] [6],
      nd [retStatus 0] []] }] }

/-- Take the last element of a shared ring. The consume precedes the
length write, and the reference to the whole ring stays valid. -/
def stateTake : Lowered :=
  let b := (ringRelease true).low.prog.getD 0 {}
  { prog := [{ b with
    locals := ("v", "Ring<Shared>", .ref) :: ("taken", "Shared", .own) :: b.locals
    nodes := b.nodes.take 5 ++ [
      nd [.atomicBegin "v" (B "holder") {}] [6],
      nd [.pop (via "v") "taken"] [7],
      nd [.scopeExit [["taken"]]] [8],
      nd [.atomicEnd "v"] [9],
      nd [.scopeExit [["v"]]] [10],
      nd [.scopeExit [["x1", "x2", "slots", "r", "holder"]]] [11],
      nd [retStatus 0] []] }] }

/-- Compare the actual selection with the selection with only the state
exempted. Check the state separately against the statement's type in the
store the row leaves. -/
private def stateShape (L : Lowered) (j : Nat) (take : Bool) : Option (Bool × Bool × Bool) := do
  let (m, f, .ok s es ctl) ← OwnCounter.stepAt L (0, j) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 j
  let rt := stackRootTy L.prog { node := fun p => some p } st.frames
  guard (frameAgrees (fun _ => false) cells Sym.own m.store m.trace (rt m.store) c.body f.act [] [] a &&
    targetsShared cells Sym.own m.store (rt m.store) c.body f.act (fun _ => none) a)
  let out := node.evs.foldl (fun z e => (evStep c z e).1) a
  let h ← out.holders.find? (·.name == "v")
  let (t, .ref) ← c.body.decl? "v" | none
  let .ref q ← s.root? (.binding f.act "v") | none
  let .state o := q.root | none
  guard (h.invalid.isNone && q.path.isEmpty && ctl.pendingDest.isEmpty)
  let steps := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses es).length
  let x ← steps.find? fun x => if take then x.access.kind == .consume else
    x.access.place == Place.binding f.act "v" && x.access.kind == .write
  guard (if take then st.holding.contains o && q.covers x.access.place else
    x.added.any fun
      | .refBind r ts support => r == .binding f.act "v" && ts == [q] && support.base.isNone && support.selectors.isEmpty
      | _ => false)
  let trace := (m.afterRow st.id x.after (x.prior ++ x.added)).trace
  let selected := fun ps => h.targets.any fun l =>
    selectedIn (fun _ => false) cells Sym.own x.after trace (rt x.after) c.body f.act ps h ⟨.ref q, [q], l⟩ &&
      (Held.ref q).qualified cells x.after (rt x.after) c.body h &&
      l.knownTyped cells Sym.own x.after (rt x.after) f.act
  return (selected [], selected [q], holdsFitExcept cells s t q [])

/-- Check the outcome and all the disagreements of the run.
An exchange makes no displaced temporary, even when it restores the word. -/
private def stateReport (L : Lowered) : Bool × List Finding :=
  let r := checkRun L
  (premisesHold L && r.exit == some 0, r.findings)

#eval expectEq "state, controls" ([stateExchange (u 1) true, stateExchange (u 1) false,
    stateBegin false].map stateReport)
  (List.replicate 3 (true, []))

-- The local initialized with the empty aggregate is a word binding: the
-- event typing refuses that initialization alone (`srcTyped`). With the
-- word restored, the state between the exchanges is not of its type
-- (`BoundaryShaped`).
#eval expectEq "exchanging an aggregate into a word" ([true, false].map fun restore =>
    let L := stateExchange (.agg false 0 .nil) restore
    (stateBindingChecks L, stateReport L))
  ([true, false].map fun restore => (some (false, false, true), false,
    if restore then
      [("BoundaryShaped", "function 0 node 2: boundary 1"), ("BoundaryShaped", "function 0 node 2: boundary 2"),
       ("BoundaryShaped", "function 0 node 2: boundary 3"), ("BoundaryShaped", "function 0 node 2: boundary 4")]
    else
      [("realizes", "function 0 node 2: open state"), ("RowEventsAgree", "function 0 node 2"),
       ("FrameAgrees owed", "function 0 node 3"), ("realizes", "function 0 node 3: open state"),
       ("FrameAgrees", "function 0 node 3"), ("RowEventsAgree", "function 0 node 3"),
       ("realizes", "function 0 node 4: open state"), ("FrameAgrees", "function 0 node 4")]))
#guard [true, false].all fun restore =>
  missesOnly (stateExchange (.agg false 0 .nil) restore) ["callsTyped"] &&
    untypedEvents (stateExchange (.agg false 0 .nil) restore) == [(0, 2, 0)]

-- The ring declaration moves a `Shared` handle into a binding of another
-- handle type, which the event typing refuses at that initialization alone
-- (`srcTyped`); the run's own checks refuse that row, whose handle has a type
-- no handle to its object had on entry (`PrefixHandleOrigins`), the begin and
-- the state after it.
#eval expectEq "state at begin and after a take" ([(stateBegin false, 2), (stateBegin true, 2),
    (stateTake, 6)].map fun (L, j) => (stateShape L j (j == 6), stateReport L))
  [(some (true, true, true), true, []),
   (some (false, true, false), false, [("PrefixHandleOrigins", "function 0 node 1"),
     ("realizes", "function 0 node 2: creation type"),
     ("realizes", "function 0 node 2: guard state"), ("realizes", "function 0 node 3: open state"),
     ("FrameAgrees", "function 0 node 3")]),
   (some (false, true, true), true, [])]
#guard missesOnly (stateBegin true) ["callsTyped"] && untypedEvents (stateBegin true) == [(0, 1, 0)] &&
  untypedEvents (stateBegin false) == []

/-- As in `stateBegin`, but first open the object at its original type
and close that statement, including the scope of its binding. -/
private def stateReopen (ring : Bool) : Lowered :=
  let b := (stateBegin ring).prog.getD 0 {}
  { prog := [{ b with
      locals := ("earlier", "u64", .ref) :: b.locals
      nodes := [
        nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
        nd [.atomicBegin "earlier" (B "h") {}] [2],
        nd [.read (via "earlier")] [3],
        nd [.atomicEnd "earlier"] [4],
        nd [.scopeExit [["earlier"]]] [5],
        nd [.init "k" (.leaf (mv (B "h")))] [6],
        nd [.atomicBegin "v" (B "k") {}] [7],
        nd [.atomicEnd "v"] [8],
        nd [.scopeExit [["v"]]] [9],
        nd [.scopeExit [["h", "k"]]] [10],
        nd [retStatus 0] []] }] }

/-- Change only the store used to look up the root type. The binding
record, the state and the store used for the typed position stay fixed. -/
private def reopenedType (L : Lowered) : Option (Option T × Bool × Option T × Bool) := do
  let (m, f, .ok s _ (.atomicBegin o _ _)) ← OwnCounter.stepAt L (0, 6) | none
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

/- With the ring's creation type the begin at node 6 realizes no step, and
the binding `v` has no selection its type admits (`stateShape` is all false):
`RowLastBinding` reports it at the binding, and the walk of the row's event
boundaries reports `RowBoundarySelected` at the same boundary. -/
#eval expectEq "type at a second statement after the first scope ends" ([false, true].map fun ring =>
    let L := stateReopen ring
    let r := checkRun L
    (premisesHold L, realizedThroughout r, r.exit, r.rowStatements, stateShape L 6 false, reopenedType L))
  [(true, true, some 0, [], some (true, true, true), some (some "u64", true, some "u64", true)),
   (false, false, some 0, [("RowLastBinding", "function 0 node 6: v"), ("RowBoundarySelected", "function 0 node 6: v")],
    some (false, false, false), some (some "u64", false, some "Ring<Shared>", true))]
#guard missesOnly (stateReopen true) ["callsTyped"] && untypedEvents (stateReopen true) == [(0, 5, 0)]

/-- The type at the open statement's binding and the state root it
names in the store on entry, independently of the holder being bound. -/
private def stateAtExit (L : Lowered) (j : Nat) : Option Bool := do
  let (m, f, .ok s _ ctl) ← OwnCounter.stepAt L (0, j) | none
  let b ← L.prog[0]?
  let some (some x) ← b.opensOnEntry[j]? | none
  let (t, .ref) ← b.decl? x | none
  let .ref ⟨.state o, []⟩ ← m.store.root? (.binding f.act x) | none
  return holdsFitExcept cells s t ⟨.state o, []⟩ ctl.pendingDest

#eval expectEq "state shape in the final store" ([
    stateAtExit (stateAtBinding (.agg false 0 .nil)) 2,
    stateAtExit (stateExchange (.agg false 0 .nil) true) 2,
    stateAtExit (stateExchange (.agg false 0 .nil) false) 2,
    stateAtExit stateTake 6])
  [some true, some true, some false, some true]

/-- Two handles name the ring. While the parent updates the state by
passing it to an identity function, the child begins a statement on it. -/
def stateDuringUpdate : Lowered :=
  let b := (ringRelease true).low.prog.getD 0 {}
  let t := "Shared<Ring<Shared>>"
  let s := "Ring<Shared>"
  { prog := [{ b with
    locals := [("v", s, .ref), ("k", t, .own), ("pending", "unit", .own)] ++ b.locals
    nodes := b.nodes.take 5 ++ [
      nd [.handle "k" (B "holder")] [6],
      nd [.start 1 [mv (B "k")] (some "pending")] [7],
      nd [.atomicBegin "v" (B "holder") {}] [8],
      nd [.update (via "v") 2 [] []] [9],
      nd [.atomicEnd "v"] [10],
      nd [.scopeExit [["v"]]] [11],
      nd [.joinOne "pending"] [12],
      nd [.scopeExit [["x1", "x2", "slots", "r", "holder", "k", "pending"]]] [13],
      nd [retStatus 0] []] },
    { params := [("h", t, .own)], locals := [("w", s, .ref)], results := ["unit"],
      nodes := [
        nd [.atomicBegin "w" (B "h") {}] [1],
        nd [.read (via "w")] [2],
        nd [.atomicEnd "w"] [3],
        nd [.scopeExit [["w"]]] [4],
        nd [.scopeExit [["h"]]] [5],
        nd [retUnit] []] },
    { params := [("old", s, .own)], results := [s],
      nodes := [nd [.ret [.leaf (mv (B "old"))] none] []] }] }

/-- Stop the parent just before or just after the identity returns.
Check the child's actual begin row, the wait before the effect, and
the child's entry to the block once the parent releases the state. -/
private def waitingBegin (returned : Bool) : Option (Bool × Bool × List Finding) := do
  let L := stateDuringUpdate
  let (m, created) ← (List.range (if returned then 11 else 10)).foldlM
    (fun (m, created) _ => do
      let next ← stepBy L {} m []
      return (next, noteCreations L m next created)) (Machine.start L, [])
  let parent ← m.strand? []
  let [o] := parent.holding | none
  let child ← m.strand? [0]
  let [f] := child.frames | none
  guard (f.point == (1, 0))
  let wait ← stepBy L {} m child.id
  let w ← wait.strand? child.id
  let .atomic target _ _ _ := w.mode | none
  guard (target == o && (stepBy L {} wait w.id).isNone)
  guard (strandRealizedB L cells L.prog L.pr { node := some } Sym.own L.insOf wait w &&
    !(machineChecks cells L [] wait created).contains ("realizes", "function 1 node 0: guard state"))
  let q : Place := ⟨.state o, []⟩
  guard (wait.store.root? (.binding f.act "w") == some (.ref q))
  let committed ← if returned then some wait else stepBy L {} wait []
  let ready ← stepBy L {} committed []
  guard (holdsFitExcept cells ready.store "Ring<Shared>" q [])
  let entered ← stepBy L {} ready child.id
  let active ← entered.strand? child.id
  let [g] := active.frames | none
  guard (active.holding == [o] && g.point == (1, 1) && (frameChecks cells L [] entered active g created).isEmpty)
  return (premisesHold L, holdsFitExcept cells m.store "Ring<Shared>" q [],
    frameChecks cells L [] m child f created)

#eval expectEq "begin before and after the update commits" ([false, true].map waitingBegin)
  [some (true, false, []), some (true, true, [])]

/-- No incoming state and just one begin. The caller passes a handle
to a word. Only the callee's declarations change. -/
private def handleAtCall (asWindow : Bool) : Lowered :=
  let ty := if asWindow then "Slots<u64>" else "u64"
  let handle := if asWindow then "Shared<Slots<u64>>" else "Shared"
  { prog := [
    { locals := [("h", "Shared", .own)],
      nodes := [
        nd [.share "h" (.leaf (lit (u 7))) "u64"] [1],
        nd [.call 1 [.own (mv (B "h"))] [] [] false] [2],
        nd [.scopeExit [["h"]]] [3],
        nd [retStatus 0] []] },
    { params := [("h", handle, .own)], locals := [("w", ty, .ref)],
      nodes := [
        nd [.atomicBegin "w" (B "h") {}] [1],
        nd [.atomicEnd "w"] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [.scopeExit [["h"]]] [4],
        nd [retUnit] []] }] }

/-- Each object with a record, at each type of `types`. -/
private def createdAt (types : List T) (m : Machine Pt) : List (ObjId × T) :=
  m.walks.flatMap fun (o, _) => types.map (o, ·)

/-- Run the walk's test at one machine independently of the diagnostic
checks in the fixture runner. Each program here creates its one object with a
word. -/
private def realized (l : Lowered) (m : Machine Pt) : Bool :=
  realizedAt l cells l.prog l.pr { node := some } Sym.own l.insOf m &&
    beginsTyped l cells l.prog { node := some } (createdAt ["u64"] m) m

/-- The entry frame, formation sources, the walk's test and the first
reported failure at this begin, of a run that meets the premises or is a
typing control, missing only the event typing. Keep reading the selection
even when the type of the captured handle disagrees with its creation. -/
private def beginReport (l : Lowered) (p : Pt) :
    Option (Bool × Bool × Bool × List String × List Finding) := do
  let (m, f, .ok _ _ (.atomicBegin ..)) ← OwnCounter.stepAt l p | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells l.prog l.pr p.1 p.2
  let rt := frameTypes l st.frames
  let r := checkRunUntil l (· == p)
  guard ((premisesHold l || missesOnly l ["callsTyped"]) && (checkRun l).exit == some 0)
  let sources := rowSources c l.prog Sym.own m.store rt f.act (rowStoreBefore l m st f)
    ⟨a, 0, 0, []⟩ node.evs
  return (frameAgrees (fun _ => false) cells Sym.own m.store m.trace (rt m.store) c.body f.act [] [] a &&
    targetsShared cells Sym.own m.store (rt m.store) c.body f.act (fun _ => none) a,
    sources, realized l m, r.of "realizes", rowFindings cells l [] m st f)

#eval expectEq "creation type after a move, a value argument and a closed binding"
  ([false, true].flatMap fun bad =>
    [beginReport (stateBegin bad) (0, 2), beginReport (handleAtCall bad) (1, 0),
     beginReport (stateReopen bad) (0, 6)])
  (List.replicate 3 (some (true, true, true, [], [])) ++
    [some (true, true, false, ["function 0 node 2: creation type"], []),
     some (true, true, false, ["function 1 node 0: creation type"], []),
     some (true, true, false, ["function 0 node 6: creation type"],
       [("RowLastBinding", "function 0 node 6: v"), ("RowBoundarySelected", "function 0 node 6: v")])])

/-- The fixtures' cells with the values of `u64` at every primitive type, so
that a value cannot tell `u8` from `u64` and only the declarations can. -/
private def oneScalarCells : TypeCells T := { cells with scalar := fun _ => cells.scalar "u64" }

/-- Compare the state check alone with the whole walk's check at the
second begin. Keep the creation of a word fixed. Under `oneScalarCells` both
scalar types fit the stored integer and have the same empty walk. -/
private def declarationInputs : Option (List (Bool × Bool)) := do
  let l := stateReopen false
  let (m, f, .ok s _ (.atomicBegin o _ _)) ← OwnCounter.stepAt l (0, 6) | none
  let (st, _) ← rootFrame m
  let b ← l.prog[0]?
  let [(key, w)] := m.walks | none
  let .owned v ← s.root? (.state o) | none
  let q : Place := ⟨.state o, []⟩
  guard (key == o && ["v", "earlier"].all (fun x => s.root? (.binding f.act x) == some (.ref q)) &&
    ["u64", "u8"].all (fun t => fitsTy oneScalarCells t v && (releaseWalk oneScalarCells t v).isEmpty))
  let check := fun (candidate : Lowered) (now : Machine Pt) =>
    (strandStatesB candidate oneScalarCells candidate.prog { node := some } now st &&
      beginsTyped candidate oneScalarCells candidate.prog { node := some } (createdAt ["u64"] now) now,
      realizedAt candidate oneScalarCells candidate.prog candidate.pr { node := some } Sym.own candidate.insOf now &&
        beginsTyped candidate oneScalarCells candidate.prog { node := some } (createdAt ["u64"] now) now)
  let vary := fun (old handle binder : T) =>
    let locals := b.locals.map fun (x, t, mode) =>
      (x, if x == "earlier" then old else if x == "k" then handle else if x == "v" then binder else t, mode)
    check { l with prog := [{ b with locals }] } m
  return [check l m, check l { m with walks := [((o.1, o.2 + 1), w)] },
    vary "u8" "Shared" "u64", vary "u8" "Shared<u8>" "u8",
    vary "u64" "Shared<u8>" "u64", vary "u64" "Shared" "u8"]

#eval expectEq "captured object, earlier declaration, handle and binder"
  declarationInputs (some ((true, true) :: List.replicate 5 (false, false)))

/-- Vary the contents just as a guard becomes ready, even when it
returns false. A changed word forces a retry. Before the word is read the
statement cannot test the state. -/
private def guardInputs (fit : Bool) : Option (List (Bool × Bool)) := do
  let l := stateBegin false
  let (m, _, .ok _ _ (.atomicBegin o h next)) ← OwnCounter.stepAt l (0, 2) | none
  let before ← stepBy l {} m []
  let st ← before.strand? []
  let word := (o.1, o.2 + 1)
  let p : Place := ⟨.word word, []⟩
  let s := before.store.setRoot p.root (some (.owned (u 1)))
  let waiting := { before with
    objects := (word, { kind := .word, handles := 1, claims := 1 }) :: before.objects
    store := if fit then s else s.setRoot (.state o) (some (.owned (strct []))) }
  let no : Atomic := { test := fun _ => .result false }
  let retry := { no with words := [p] }
  let atGuard := fun (header : Atomic) (seen : List (Held × Nat)) =>
    waiting.setStrand { st with mode := .atomic o header seen next }
  let changed := atGuard retry [(.owned (u 0), 0)]
  let again ← stepBy l {} changed []
  let reread ← stepBy l {} again []
  guard ((stepBy l {} reread []).isNone && (stepBy l {} (atGuard no []) []).isNone)
  return [atGuard h [], atGuard no [], changed, again, reread].map fun n =>
    (realized l n, (machineChecks cells l [] n []).contains ("realizes", "function 0 node 2: guard state"))

#eval expectEq "before guard evaluation, false test and retry" ([true, false].map guardInputs)
  [some (List.replicate 5 (true, false)),
   some [(false, true), (false, true), (false, true), (true, false), (false, true)]]

/-- An OP-12 take leaves the first field vacant. At the same update
and handback, supply each shape of the other field. -/
private def fieldUpdate : Lowered :=
  let init := strct [strct [u 1], u 2]
  { prog := [
    { locals := [("h", "Shared<Outer>", .own), ("v", "Outer", .ref)]
      nodes := [
        nd [.share "h" (.leaf (lit init)) "Outer"] [1],
        nd [.atomicBegin "v" (B "h") {}] [2],
        nd [.update (via "v" [.field 0]) 1 [] []] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    { params := [("old", "Inner", .own)], results := ["Inner"]
      nodes := [nd [.ret [.leaf (mv (B "old"))] none] []] }] }

/-- Start from the lowered update and handback. Supply the store after
each row directly, varying just the two fields and keeping the control,
including the actual call destination. -/
private def fieldInputs (j : Nat) : Option (List (Bool × Bool)) := do
  let l := fieldUpdate
  let (m, f, .ok s es ctl) ← OwnCounter.stepAt l (0, j) | none
  let (st, _) ← rootFrame m
  let [o] := st.holding | none
  let q : Place := ⟨.state o, []⟩
  let atNode ← nodeAt? cells l.prog l.pr 0 j
  guard (m.store.root? (.binding f.act "v") == some (.ref q) &&
    ctl.pendingDest == (if j == 2 then [q.below [0]] else []) &&
    s.holds (q.below [0]) == (j == 3))
  let test := fun a b =>
    let v := Owned.agg false 0 (Parts.ofList [a, b])
    let after := s.setRoot q.root (some (.owned v))
    (openStateFit atNode.1 m.store after f.act atNode.2.2 ctl,
      rowPassesAt (some atNode) (nodeAt? cells l.prog l.pr) Sym.own l.prog { node := some } 0 m.store f.act
        (rowStoreBefore l m st f) st.frames (.ok after es ctl))
  let inner := some (strct [u 1])
  let word := some (u 2)
  let wrong := some (strct [])
  return [test none word, test none none, test none wrong, test inner none,
    test inner wrong, test inner word, test wrong word]

#eval expectEq "only the consumed first field is exempt at exit" (fieldInputs 2)
  (some ([true, false, false, false, false, true, true].map fun ok => (ok, ok)))
#eval expectEq "both fields restored before handback" (fieldInputs 3)
  (some ([false, false, false, false, false, true, false].map fun ok => (ok, ok)))

/-- As in `windowOverSlot`, only the slot parameter is reached. The
window is the caller's object state and the callee writes the slot
through the reference parameter, without opening another statement. -/
def stateOverSlot : Lowered :=
  let slot := via "v" [.index "Slots<u64>" 1]
  { prog := [
    { locals := [("h", "Shared<Slots<u64>>", .own), ("v", "Slots<u64>", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (full [u 1, u 2]))) "Slots<u64>"] [1],
        nd [.atomicBegin "v" (B "h") {}] [2],
        nd [.call 1 [.ref (via "v"), .ref slot] [slot] [] false] [3],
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
    let (m, _, .ok s _ _) ← OwnCounter.stepAt stateOverSlot (1, 0) | none
    let (st, _) ← rootFrame m
    let [o] := st.holding | none
    let q : Place := ⟨.state o, []⟩
    let slot := q.below [Layout.slots, 1]
    return (holesAt stateOverSlot (1, 0) == some [slot],
      m.store.get? slot == some (.owned (u 2)) && s.get? slot == some (.owned (u 9)),
      finalFit stateOverSlot stateOverSlot.pr 1 0 "r" q))
  (some (true, true, some (false, true, true)))

/-- Keep both physical slots present, with only offset zero counted by
the descriptor. Check occupancy directly without a formation test. An
empty range has no offsets but still has a typed base. -/
private def slotInputs : Option (List Bool) := do
  let l := stateOverSlot
  let (m, f, _) ← OwnCounter.stepAt l (0, 2)
  let (st, _) ← rootFrame m
  let [o] := st.holding | none
  let q : Place := ⟨.state o, []⟩
  let b ← l.prog[0]?
  let s := m.store.setRoot q.root (some (.owned (storage 1 2 0 [some (u 1), some (u 2)])))
  let rt := frameTypes l st.frames s
  let a := q.below [Layout.slots, 0]
  let z := q.below [Layout.slots, 1]
  let inBlock := bindingSlotOk cells m.store b f s rt
  let atBegin := bindingSlotOk cells m.store b { f with point := (0, 1) } s rt
  let empty := Held.range q.run []
  let view : Body T := { locals := [("r", "Range<u64>", .ref)] }
  guard (s.holds a && s.holds z && empty.targets == some [] && rt q.root == some "Slots<u64>")
  return [slotFilled cells s rt a, slotFilled cells s rt z, inBlock a, inBlock z, atBegin z,
    empty.qualified cells s rt view { name := "r", targets := [] }, empty.qualified cells s (fun _ => some "Slots<u8>") view { name := "r", targets := [] }]

#eval expectEq "open state slot, waiting begin and empty range base" slotInputs
  (some [true, false, true, false, true, true, false])

/-- At the call inside the statement of `stateOverSlot`, in the machine's
store and in `slotInputs`' store, whose slot 1 holds a value outside the
window: whether the running frame agrees on entry, as a row's context reads
it (`agreesIn`, `RowRun.agrees`), and whether the atomic binding `v`, a
reference variable the analysis binds to the whole state, has a referent of
its type's shape (`heldFits`). Here `v` is valid, so agreement asks for the
shape of the whole state. Where only another reference into the state is
valid it does not (`deadBinder`). -/
private def stateEntryShape : Option (List (Bool × Bool)) := do
  let l := stateOverSlot
  let (m, f, _) ← OwnCounter.stepAt l (0, 2)
  let (st, _) ← rootFrame m
  let [o] := st.holding | none
  let q : Place := ⟨.state o, []⟩
  let b ← l.prog[0]?
  let held ← m.store.root? (.binding f.act "v")
  let outside := m.store.setRoot q.root (some (.owned (storage 1 2 0 [some (u 1), some (u 2)])))
  return [m.store, outside].map fun s => (agreesIn l (0, 2) (fun _ _ => s), heldFits (fun _ => false) cells s [] b "v" held)

#eval expectEq "open state on entry to a row inside it, as run and with a slot outside its window"
  stateEntryShape (some [(true, true), (false, false)])

/-- A callee with a reference that is valid inside an open statement whose own
binding the analysis holds invalid. Node 5 has no predecessor and binds only
`r`, so where it meets the loop's exit (node 6) `v` is invalid and `r` is
valid. The loop, which the run does not enter, would rebind `r` from a slot of
the state's first storage to one of its second, so at the head `r` has a cover
of the whole state, which checks no subscript. Node 6 forms `r2` through `r`
and then updates the element, which leaves its slot vacant at the row's
exit. -/
private def deadBinder : Lowered :=
  let slot := fun k => via "v" [.field k, .index "Slots<Box<u64>>" 0]
  { prog := [
    { locals := [("h", "Shared<Shelves>", .own), ("k", "Box<u64>", .own), ("go", "bool", .own)],
      nodes := [
        nd [.init "k" (.leaf (lit (boxed (u 3)))), .init "go" (.leaf (lit (bool false))),
            .share "h" (.leaf (lit (strct [full [boxed (u 1)], full [boxed (u 2)]]))) "Shelves"] [1],
        nd [.call 1 [.ref (B "h"), .ref (B "k"), .ref (B "go")] [B "k"] [] false] [2],
        nd [.scopeExit [["h", "k", "go"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Shared<Shelves>", .ref), ("q", "Box<u64>", .ref), ("go", "bool", .ref)],
      row := [rowReads "p", rowWrites "q", rowReads "go"],
      locals := [("v", "Shelves", .ref), ("r", "Box<u64>", .ref), ("r2", "Box<u64>", .ref)],
      nodes := [
        nd [.atomicBegin "v" (via "p") {}] [1],
        nd [.formRef "r" (slot 0)] [2],
        nd [.branch (via "go")] [3, 6],
        nd [.formRef "r" (slot 1)] [4],
        nd [.scopeExit []] [] (some 2),
        nd [.formRef "r" ⟨.refParam "q", []⟩] [6],
        nd [.formRef "r2" (via "r"), .update (via "r") 2 [] []] [7],
        nd [.atomicEnd "v"] [8],
        nd [.scopeExit [["v"]]] [9],
        nd [retUnit] []] },
    { params := [("old", "Box<u64>", .own)], results := ["Box<u64>"],
      nodes := [nd [.ret [.leaf (mv (B "old"))] none] []] }] }

#eval expectEq "statement binding invalid, program and run"
  (let r := checkRun deadBinder
   (premisesHold deadBinder, premisesMissed deadBinder, r.exit, r.findings)) (true, [], some 0, [])
#eval expectEq "statement binding invalid, reference into its state valid through a cover"
  (let l := deadBinder
   let an := analyzeBody cells (l.pr 1) (l.prog.getD 1 {})
   ((l.prog.getD 1 {}).openBinder 6, staticValid an 6 "v", staticValid an 6 "r",
     coveredAt l 1 2 "r"))
  (some "v", false, true, true)

/-- At node 6 of `deadBinder`, with `window` in place of the state's first
storage: whether the running frame agrees on entry (`agreesIn`), whether its
valid references read below the targets their loop heads captured
(`targetsShared`), whether the row realizes its node, whether the whole state
is of its type's shape on entry (what `OpenStateShapedOnEntry` says), and the
names of the statements of block D the row does not meet. The store is
supplied directly, without asserting that a run reaches it. -/
private def deadBinderRow (window : Owned) : Option (Bool × Bool × Bool × Bool × List String) := do
  let l := deadBinder
  let (m, f, _) ← OwnCounter.stepAt l (1, 6)
  let (st, _) ← rootFrame m
  let [o] := st.holding | none
  let q : Place := ⟨.state o, []⟩
  let s := m.store.setRoot q.root (some (.owned (strct [window, full [boxed (u 2)]])))
  let n := { m with store := s }
  let (c, a, node) ← nodeAt? cells l.prog l.pr 1 6
  let target : TargetMap := fun t => if t == (2, "r") then some (.one (q.below [0, Layout.slots, 0])) else none
  let result := execRow st.reach (l.rowAt (1, 6) f.act) s []
  return (agreesIn l (1, 6) (fun _ _ => s),
    targetsShared cells Sym.own s (frameTypes l st.frames s) c.body f.act target a,
    rowPassesAt (some (c, a, node)) (nodeAt? cells l.prog l.pr) Sym.own l.prog { node := some } 1 s f.act
      (rowStoreBefore l n st f) st.frames result,
    holdsFitExcept cells s "Shelves" q [],
    ((rowFindings cells l [] n st f).map (·.1)).eraseDups)

#eval expectEq "invalid statement binding, slot counted" (deadBinderRow (storage 1 2 0 [some (boxed (u 1)), none]))
  (some (true, true, true, true, []))
-- Neither the frame's agreement nor the row's realization excludes this
-- entry store, and the boundary's occupancy clause fails in it. Only the
-- shape of the state on entry excludes it.
#eval expectEq "invalid statement binding, slot outside its window"
  (deadBinderRow (storage 0 2 0 [some (boxed (u 1)), none]))
  (some (true, true, true, false, ["BoundaryShaped", "RowBoundarySelected", "RowBindingOccupied"]))

/-- Which physical slots of `w`, a storage of type `t` holding `v`, its
descriptor counts filled (`slotFilled`), from the slot at offset zero up. -/
private def filledSlots (tc : TypeCells T) (t : T) (v : Owned) (n : Nat) : List Bool :=
  let w := Place.binding oneAct "w"
  let s : Store := { roots := [(w.root, .owned v)], acts := [oneAct] }
  let rt : Root → Option T := fun r => if r == w.root then some t else none
  (List.range n).map fun j => slotFilled tc s rt (w.below [Layout.slots, j])

/-- A ring of capacity three holding two elements from head two wraps: its
offsets zero and one are the physical slots two and zero, so slot zero is the
last filled slot and slot one, the first slot past the elements, is vacant. A
paged storage of length three fills its slots zero to two, and a run of two
segments over three elements counts the element total, not the segment count,
so slots zero to two are filled and slot three is the first vacant one, which
the same value in a storage that is not segmented does not agree on. -/
private def slotKinds : List (List Bool) :=
  let segmented : TypeCells T := { cells with segmented := fun t => t == "Slots<u64>" }
  let run := segmentRunOf 2 [0, 2, 3] [u 1, u 2, u 3]
  [filledSlots cells "Ring<u64>" (storage 2 3 2 [some (u 1), some (u 2), some (u 3)]) 3,
   filledSlots cells "Paged<u64>" (storage 3 4 0 [some (u 1), some (u 2), some (u 3), some (u 4)]) 4,
   filledSlots segmented "Slots<u64>" run 4,
   filledSlots cells "Slots<u64>" run 4]

#eval expectEq "filled slots by kind of storage, last filled and first vacant" slotKinds
  [[true, false, true], [true, true, true, false], [true, true, true, false],
   [true, true, false, false]]

/-- The binding's occupancy check (`bindingSlotOk`) asks for a vacant slot in
the activation and for one strictly under a reached entry target, but not for
the entry target itself or for a slot elsewhere. -/
private def judgedSlots : List Bool :=
  let act := oneAct
  let other : ActId := ([], 7)
  let mine := Place.binding act "w"
  let theirs := Place.binding other "w"
  let window := storage 1 2 0 [some (u 1), some (u 2)]
  let s : Store := {
    roots := [(mine.root, .owned window), (theirs.root, .owned window)]
    acts := [act, other] }
  let rt : Root → Option T := fun r => if r == mine.root || r == theirs.root then some "Slots<u64>" else none
  let b : Body T := { params := [("p", "Slots<u64>", .ref)], row := [⟨.reads, ⟨"p", []⟩⟩] }
  let f : Frame Pt := { point := (0, 1), act := act, origin := [] }
  let entryOf : Place → Store := fun target =>
    { roots := [(.binding act (entryName "p"), .ref target)], acts := [act] }
  let vacant := theirs.below [Layout.slots, 1]
  [bindingSlotOk cells (entryOf theirs) b f s rt (mine.below [Layout.slots, 1]),
   bindingSlotOk cells (entryOf theirs) b f s rt vacant,
   bindingSlotOk cells (entryOf vacant) b f s rt vacant,
   bindingSlotOk cells (entryOf theirs) b f s rt (theirs.below [Layout.slots, 0]),
   bindingSlotOk cells (entryOf theirs) b f s rt ((Place.binding ([], 9) "z").below [Layout.slots, 1])]

#eval expectEq "occupancy asked in the activation and strictly under an entry target" judgedSlots
  [false, false, true, true, true]

/-- A reference `r1` holds slot one of the window `w` through a loop head's
cover rooted at `w`, and a binding takes `r2 = &r1^`, which checks no
subscript: the slot `r2` selects is as filled as `r1`'s was when the event
began. With the slot counted (length two) the occupancy check on `r1` before,
the cover's selection check after (`locHolds`) and the occupancy check on
`r2`'s slot after all hold. With the slot the first vacant offset (length one)
the cover still selects it, so the selection check passes, and the occupancy
checks fail. The path `w[1]` bounds the subscript by the length, so its check
fails there too: only a cover leaves the slot to the earlier event. -/
private def inheritedCover (len : Nat) : List Bool :=
  let act := oneAct
  let w := Place.binding act "w"
  let slot := w.below [Layout.slots, 1]
  let rt : Root → Option T := fun r => if r == w.root then some "Slots<u64>" else none
  let window := storage len 2 0 [some (u 1), some (u 2)]
  let before : Store := {
    roots := [(w.root, .owned window), (.binding act "r1", .ref slot)]
    acts := [act] }
  let after := before.setRoot (.binding act "r2") (some (.ref slot))
  let b : Body T := {}
  let f : Frame Pt := { point := (0, 1), act := act, origin := [] }
  let cover : Loc T := .cover (B "w") (0, "cur") [] {}
  let path : Loc T := .path (at_ "w" [.index "Slots<u64>" 1])
  [bindingSlotOk cells before b f before rt slot,
   locHolds cells Sym.own after act cover [slot] none,
   bindingSlotOk cells before b f after rt slot,
   locHolds cells Sym.own after act path [slot] none]

#eval expectEq "inherited cover, slot counted" (inheritedCover 2) [true, true, true, true]
#eval expectEq "inherited cover, first vacant offset" (inheritedCover 1) [false, true, false, false]

end OwnCounter.SharedState
