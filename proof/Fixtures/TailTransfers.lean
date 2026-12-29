import Fixtures.FirstCaseExecution
import Whitefoot.ReadyArrivals
import Fixtures.HandleTypes
import Fixtures.OwnershipAtomicRealizes

/-!
# Self-tail calls that realize their node, and steps the relation refuses

A self-tail call and the scope exit after it are one node, and its step ends
in the transfer that begins the next activation and releases what this one
still owns [FN-10, STOR-3]. `nestedScopes` leaves two scopes that own a box
each and passes a reference its parameter gives; it meets the whole of
`RealizesProgram` under every environment (`nestedScopes_realizes`). The same
holds for `OwnCounter.HandleTypes.throughTransfer false`, which passes two
owned handles (`throughTransfer_realizes`). Its run also checks the handle
balance and the release walks at each step.

Each refused step below differs from a realized one in one respect, and the
check that names it is the one that refuses it: `refusedBy` gives the clauses
of the relation the step fails, and `unformed` the parts of the program's form
a program misses. Others stand beside the statements they are about:
`ownArgThroughTail` (`tailArgsFromParams`), `transferLocal` (`scopesClosed`)
and `tailAsJump` in `OwnershipCounterexamples.lean`.
-/

namespace OwnTail

open Kernel OwnFixture OwnCounter

/-! ## Accepted programs -/

/-- `main` passes `y` by reference to `f`, whose first activation binds a box
in each of two nested scopes and calls itself with the same reference. -/
def nestedMain : Body T :=
  { locals := [("y", "Box<u64>", .own)],
    nodes := [
      nd [.init "y" (.leaf (lit (boxed (u 1))))] [1],
      nd [.call 1 [.own (lit (bool true)), .ref (B "y")] [] [] false] [2],
      nd [.scopeExit [["y"]]] [3],
      nd [retStatus 0] []] }

/-- `f`, with the events of its self-tail call's node after the call. -/
def nestedCallee (exits : List (Ev T)) : Body T :=
  { params := [("more", "bool", .own), ("r", "Box<u64>", .ref)],
    locals := [("outer", "Box<u64>", .own), ("inner", "Box<u64>", .own)], row := [rowReads "r"],
    nodes := [
      nd [.branch (B "more")] [1, 4],
      nd [.init "outer" (.leaf (lit (boxed (u 2))))] [2],
      nd [.init "inner" (.leaf (lit (boxed (u 3))))] [3],
      nd (.call 1 [.own (lit (bool false)), .ref (via "r")] [] [] true :: exits) [],
      nd [.read (via "r")] [5],
      nd [.scopeExit [["more", "r"]]] [6],
      nd [retUnit] []] }

def nestedBody : Body T := nestedCallee [.scopeExit [["inner"], ["outer"], ["more", "r"]]]

/-- The program, with the analysis's states as literals the rows read. -/
def nestedScopes : Lowered :=
  { prog := [nestedMain, nestedBody],
    ins := [(0, lit% (analyzeBody cells (fun _ _ => false) nestedMain).pass.ins),
      (1, lit% (analyzeBody cells (fun _ _ => false) nestedBody).pass.ins)] }

theorem nestedScopes_agree : nestedScopes.insAgree = true := by decide +kernel

theorem nestedScopes_walk :
    walk nestedScopes ({} : Env).unordered (realizedTest nestedScopes) (createdAlong nestedScopes) typedEnd 40
      (createdStart nestedScopes) (Machine.start nestedScopes) = true := by
  decide +kernel

theorem nestedScopes_realizes (env : Env) :
    RealizesProgram nestedScopes env cells nestedScopes.pr nestedScopes.prog { node := fun p => some p }
      (fun _ _ => Sym.own) := by
  refine realizes_of_walk (by decide +kernel) rfl (.empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel))
    (lowering_creationsWalkTheirType nestedScopes rfl) cells_lawful
    (by decide +kernel) (insOf_eq nestedScopes nestedScopes_agree) nestedScopes_walk
    (realizedTest_parts nestedScopes) ?_ env
  -- The program asks for no separation, so no answer needs a ground.
  intro m _ _ _ _ _ _ fn j _ p q yes
  change false = true at yes
  cases yes

/-- info: 'OwnTail.nestedScopes_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nestedScopes_realizes

#guard premisesHold nestedScopes
#eval expectEq "nestedScopes's run" ((checkRun nestedScopes).findings, (checkRun nestedScopes).exit) ([], some 0)

/-- What the step at the self-tail call's node ends with: where the next
activation starts, what it is passed, and what this one releases, the inner
scope's box first. -/
def transferOf (L : Lowered) (pt : Pt) : Option (Pt × List String × List Place) :=
  match stepAt L pt with
  | some (_, _, .ok _ _ (.tail entry args rel)) => some (entry, args.map (·.1), rel.map (·.1))
  | _ => none

/-- The place of a binding of `f`'s first activation. -/
def first (x : String) : Place := Place.binding ([], 1) x

#guard transferOf nestedScopes (1, 3) ==
  some ((1, 0), ["more", "r", entryName "r"], [first "inner", first "outer", first "more"])

/-- The replacement is installed at the entry point while releases and
the drop are pending. Only the last of these snapshots is ready [FN-10]. -/
private def entrySnapshots : List (Nat × Bool × Bool) := Id.run do
  let mut seen := []
  for m in FirstCaseProbe.picked nestedScopes ({} : Env) 40 (Machine.start nestedScopes) do
    let some st := m.strand? [] | continue
    let f :: _ := st.frames | continue
    unless f.act == ([], 2) && f.point == (1, 0) do continue
    seen := seen ++ [(st.pending.length, (readyOf m).any (fun a => a.2.act == f.act),
      (m.store.root? (.binding ([], 1) "r")).isSome)]
  return seen

#guard entrySnapshots.head? == some (4, false, true)
#guard entrySnapshots.getLast? == some (0, true, false)
#guard entrySnapshots.any (· == (1, false, true))
#guard entrySnapshots.all (fun (n, ready, _) => ready == (n == 0))

abbrev passedHandles := HandleTypes.throughTransfer false

theorem throughTransfer_walk :
    walk passedHandles ({} : Env).unordered (realizedTest passedHandles) (createdAlong passedHandles) typedEnd 40 (createdStart passedHandles)
      (Machine.start passedHandles) = true := by
  decide +kernel

/-- The unpatched lowering gives both objects their state types' release
walks. The entry receives nothing and the program asks for no separation. -/
theorem throughTransfer_realizes (env : Env) :
    RealizesProgram passedHandles env cells passedHandles.pr passedHandles.prog
      { node := fun p => some p } (fun _ _ => Sym.own) := by
  refine realizes_of_walk (by decide +kernel) rfl (.empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel))
    (lowering_creationsWalkTheirType passedHandles rfl) cells_lawful
    (by decide +kernel) (insOf_eq passedHandles rfl) throughTransfer_walk
    (realizedTest_parts passedHandles) ?_ env
  intro m _ _ _ _ _ _ fn j _ p q yes
  change false = true at yes
  cases yes

#guard (stepAt passedHandles (1, 1)).any fun (_, _, res) =>
  res matches .ok _ _ (.tail (1, 0) [_, ("h", .owned (.handle _)), ("g", .owned (.handle _))] _)
#eval expectEq "the complete run passing both handles through a self-tail call"
  (let r := checkRun passedHandles
   (r.findings, r.exit)) ([], some 0)

/-- An atomic update whose callee calls itself twice before it returns the
new value: the return writes the target the first activation's caller named. -/
def updateAfterTails : Lowered :=
  { prog := [
      { locals := [("x", "u64", .own)],
        nodes := [
          nd [.init "x" (.leaf (lit (u 1)))] [1],
          nd [.update (B "x") 1 [.own (lit (bool true)), .own (lit (bool true))] []] [2],
          nd [.scopeExit [["x"]]] [3],
          nd [retStatus 0] []] },
      { params := [("v", "u64", .own), ("more", "bool", .own), ("again", "bool", .own)],
        locals := [("out", "u64", .own)], results := ["u64"],
        nodes := [
          nd [.branch (B "more")] [1, 2],
          nd [.call 1 [.own (lit (u 9)), .own (bare (B "again")), .own (lit (bool false))] [] [] true,
            .scopeExit [["v", "more", "again"]]] [],
          nd [.init "out" (.leaf (bare (B "v")))] [3],
          nd [.scopeExit [["v", "more", "again"]]] [4],
          nd [.ret [.leaf (bare (B "out"))] none] []] }] }

#guard premisesHold updateAfterTails
#eval expectEq "updateAfterTails's run" ((checkRun updateAfterTails).findings, (checkRun updateAfterTails).exit)
  ([], some 0)
#guard (stepAt updateAfterTails (0, 2)).any fun (m, _, _) =>
  (m.store.root? (.binding ([], 0) "x")).map natOf == some 9

/-! ## Steps the relation refuses -/

/-- The clauses of the relation the first step at `pt` fails. The step's
control is judged by `controlMatches`, whose releases `releasesMatch`
compares. `stepLeaves` checks argument shapes and references with
`callArgsMatch` and owned operand values with `tailValuesMatch`. -/
def refusedBy (L : Lowered) (pt : Pt) : Option (List String) := do
  let (m, f, .ok store es ctl) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr pt.1 pt.2
  let before := stepStoreBefore L m
  let roots := stackRootTy L.prog { node := some } st.frames
  let sites := nodeAccesses (keyWidths Sym.own) c a node.evs
  let releases :=
    match ctl with
    | .tail _ _ rel | .scopeExit _ rel _ => releasesMatch cells Sym.own store f.act (nodeReleases c a node.evs).1 rel
    | _ => true
  let clauses := [
    ("accessesHeld", accessesHeld c Sym.own m.store before roots f.act es sites),
    ("accessesMatch", accessesMatch cells Sym.own m.store before f.act ctl.pendingDest (RowEvent.accesses es) sites),
    ("controlMatches", controlMatches c pt.1 L.prog { node := some } Sym.own a node.evs store f.act ctl),
    ("releasesMatch", releases),
    ("callArgsMatch", callArgsMatch c L.prog Sym.own store f.act a node.evs es ctl),
    ("tailValuesMatch", tailValuesMatch (keyWidths Sym.own) c before (RowEvent.accesses es) a node.evs ctl),
    ("stepLeaves", stepLeaves c L.prog Sym.own m.store f.act before a node store es ctl),
    ("rowSources", rowSources c L.prog Sym.own m.store roots f.act before ⟨a, 0, 0, []⟩ node.evs)]
  return clauses.filterMap fun (name, ok) => if ok then none else some name

/-- `nestedScopes` with the control of its self-tail call's step changed. -/
def changed (g : Control Pt → Control Pt) : Lowered :=
  { nestedScopes with patch := [((1, 3), patchRow (fun _ v => v) g)] }

/-- The transfer's releases changed. -/
def releasing (g : List (Place × (Owned → List ObjId)) → List (Place × (Owned → List ObjId))) : Lowered :=
  changed fun
    | .tail entry args rel => .tail entry args (g rel)
    | c => c

#eval expectEq "the lowering's transfer" (refusedBy nestedScopes (1, 3)) (some [])

-- The next activation starts at the function's own entry [FN-10].
#eval expectEq "a transfer to another node, or to another function's entry"
  ([(1, 1), (0, 0)].map fun to => refusedBy (changed fun
    | .tail _ args rel => .tail to args rel
    | c => c) (1, 3))
  (List.replicate 2 (some ["controlMatches"]))

#eval expectEq "an argument bound under another name"
  (refusedBy (changed fun
    | .tail entry args rel => .tail entry (args.map fun (x, h) => (if x == "more" then "other" else x, h)) rel
    | c => c) (1, 3))
  (some ["controlMatches"])

-- An owned value of another type; a reference to another place than the
-- argument's; and a parameter's entry target that is not its argument.
#eval expectEq "an argument of another value"
  ([changed (tailBinds fun x v => if x == "more" then .owned (u 5) else v),
    changed (tailBinds fun x v => if x == "more" then v else .ref (first "outer")),
    changed (tailBinds fun x v => if x == entryName "r" then .ref (first "outer") else v)].map (refusedBy · (1, 3)))
  [some ["callArgsMatch", "tailValuesMatch", "stepLeaves"],
   some ["callArgsMatch", "stepLeaves"], some ["callArgsMatch", "stepLeaves"]]

#eval expectEq "the other truth value fits the parameter but differs from the literal"
  (refusedBy (changed (tailBinds fun x v => if x == "more" then .owned (bool true) else v)) (1, 3))
  (some ["tailValuesMatch", "stepLeaves"])

/-- The call comes after a read of the old `z` (0). It passes a reference,
then a pair, then the first field of that pair (2) through `r` as the new
`z`. All three arguments have accesses before the read that supplies 2. -/
private def readBeforeTail : Lowered :=
  { captureArgs with prog := captureArgs.prog.modify 1 fun b =>
      { b with nodes := b.nodes.modify 2 fun n => { n with evs := .read (B "z") :: n.evs } } }

#eval expectEq "a copy after earlier events and a reference argument"
  (refusedBy readBeforeTail (1, 2)) (some [])
#eval expectEq "the earlier read cannot supply the copied argument"
  (refusedBy { readBeforeTail with patch := [((1, 2), patchRow (fun _ v => v)
    (tailBinds fun x v => if x == "z" then .owned (u 0) else v))] } (1, 2))
  (some ["tailValuesMatch", "stepLeaves"])

#eval expectEq "a release left out, one too many, and the two in the other order"
  ([releasing (·.drop 1), releasing (· ++ [(first "more", fun _ => [])]), releasing List.reverse].map
    (refusedBy · (1, 3)))
  (List.replicate 3 (some ["controlMatches", "releasesMatch"]))

-- No other control ends a self-tail call's node.
#eval expectEq "a jump and a scope exit at a self-tail call's node"
  ([changed fun _ => .goto (1, 0),
    changed fun
      | .tail _ _ rel => .scopeExit ["inner", "outer", "more", "r"] rel (1, 4)
      | c => c].map (refusedBy · (1, 3)))
  (List.replicate 2 (some ["controlMatches"]))

-- A node without a self-tail call has no transfer and no arguments to pass.
#eval expectEq "a transfer at another node"
  (refusedBy { nestedScopes with patch := [((1, 5), patchRow (fun _ v => v) fun
      | .scopeExit _ rel _ => .tail (1, 0)
          (("more", .owned (bool false)) :: ["r", entryName "r"].map fun x => (x, .ref (Place.binding ([], 0) "y"))) rel
      | c => c)] } (1, 5))
  (some ["controlMatches", "callArgsMatch", "tailValuesMatch", "stepLeaves"])

/-! ## Programs whose form is refused -/

/-- The parts of `programFormed` a program misses. -/
def unformed (L : Lowered) : List String :=
  [("programNodesFormed", programNodesFormed cells L.pr L.prog), ("edgesFormed", L.prog.all (·.edgesFormed)),
   ("scopesClosed", scopesClosed cells L.pr L.prog), ("resultsLandDead", resultsLandDead cells L.pr L.prog),
   ("rowsOnRefParams", rowsOnRefParams L.prog), ("atomicsFormed", L.prog.all (·.atomicsFormed)),
   ("hostsFormed", hostsFormed L.prog)].filterMap fun (name, ok) => if ok then none else some name

/-- Acceptance, argument separation and the default entry's shape, the
premises beside the form, and the parts of the form a program misses. -/
def verdict (L : Lowered) : Bool × List String × List String :=
  (accepted cells L.pr L.prog && programArgsApart cells L.pr L.prog &&
    entryHasNoParameter L.prog && entryReturnsOne L.prog, premisesMissed L, unformed L)

#eval expectEq "nestedScopes's verdict" (verdict nestedScopes) (true, [], [])
#eval expectEq "a self-tail call passing a reference to a local"
  (verdict ownArgThroughTail) (true, ["tailArgsFromParams"], [])
#eval expectEq "a self-tail call leaving a live owner outside its releases"
  (verdict transferLocal) (true, [], ["scopesClosed"])

/-- `nestedScopes` with a scope exit for each scope: the node's step ends once,
so its last event alone leaves the scopes. -/
def twoExits : Lowered :=
  { prog := [nestedMain, nestedCallee [.scopeExit [["inner"]], .scopeExit [["outer"], ["more", "r"]]]] }

#eval expectEq "a self-tail call before two scope exits" (verdict twoExits, unformedNodes twoExits)
  ((true, [], ["programNodesFormed"]), [(1, 3)])

/-- A self-tail call where the statement on `h` is open, or, with `ended`,
after its end and its binding's scope exit [SHARE-2, FN-10]. -/
def tailInStatement (ended : Bool) : Lowered :=
  let call : Ev T := .call 1 [.own (lit (bool false))] [] [] true
  { prog := [
      { nodes := [nd [.call 1 [.own (lit (bool true))] [] [] false] [1], nd [retStatus 0] []] },
      { params := [("more", "bool", .own)], locals := [("h", "Shared", .own), ("w", "u64", .ref)],
        nodes := [
          nd [.branch (B "more")] [1, if ended then 6 else 4],
          nd [.share "h" (.leaf (lit (u 0))) "u64"] [2],
          nd [.atomicBegin "w" (B "h") {}] [3]] ++
          (if ended then [
            nd [.atomicEnd "w"] [4],
            nd [.scopeExit [["w"]]] [5],
            nd [call, .scopeExit [["h"], ["more"]]] []]
          else [nd [call, .scopeExit [["w"], ["h"], ["more"]]] []]) ++ [
          nd [.scopeExit [["more"]]] [if ended then 7 else 5],
          nd [retUnit] []] }] }

#eval expectEq "a self-tail call after a statement, and inside one"
  ([true, false].map fun ended => verdict (tailInStatement ended)) [(true, [], []), (true, [], ["atomicsFormed"])]
#eval expectEq "the run of a self-tail call after a statement"
  ((checkRun (tailInStatement true)).findings, (checkRun (tailInStatement true)).exit) ([], some 0)

/-! ## A transfer whose walk is not its type's as a function

`OwnCounter.walkOnShell` with the row that takes `r` apart in a self-tail
call's node. The walk the transfer carries for `r` agrees with its type's at
the value the row leaves, so the step realizes its node; at the emptied node
the release meets, it ends a handle of `g`. The premise on the walks an edge
carries (`ExitsWalkTheirType`) is what refuses it. -/

def shellThroughTail (other : Bool) : Lowered :=
  { prog := [
      { nodes := [nd [.call 1 [.own (lit (bool true))] [] [] false] [1], nd [retStatus 0] []] },
      { params := [("more", "bool", .own)],
        locals := [("g", "Shared", .own), ("h", "Shared", .own), ("r", "BoxHandle", .own), ("taken", "Box<u64>", .own)],
        nodes := [
          nd [.branch (B "more")] [1, 5],
          nd [.share "g" (.leaf (lit (u 0))) "u64"] [2],
          nd [.share "h" (.leaf (lit (u 0))) "u64"] [3],
          nd [.init "r" (.agg false 0 [lit (boxed (u 1)), mv (B "h")])] [4],
          nd [.init "taken" (.leaf (mv (at_ "r" [.field 0]))), .call 1 [.own (lit (bool false))] [] [] true,
            .scopeExit [["g", "h", "r", "taken"], ["more"]]] [],
          nd [.scopeExit [["more"]]] [6],
          nd [retUnit] []] }],
    patch := if other then [((1, 4), patchRow (fun _ v => v) fun
      | .tail entry args rel =>
        .tail entry args (rel.map fun (q, w) => if q == first "r" then (q, walkOrFirst w) else (q, w))
      | c => c)] else [] }

#guard premisesHold (shellThroughTail true)
#eval expectEq "the type's walks"
  ((checkRun (shellThroughTail false)).findings, (checkRun (shellThroughTail false)).exit)
  ([], some 0)
#eval expectEq "a walk that agrees at the value the row leaves alone"
  (let r := checkRun (shellThroughTail true)
   (r.of "realizes", r.of "RowsKeepHandles", r.of "ExitsWalkTheirType", r.stuck (shellThroughTail true)))
  ([], [], ["function 1 node 4"], true)

end OwnTail
