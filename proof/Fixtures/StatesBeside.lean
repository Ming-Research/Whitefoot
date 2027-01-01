import Whitefoot.ReadBodies.AtomicAuthority
import Fixtures.FirstCaseCorners
import Fixtures.OwnershipCounterexamples
import Fixtures.OwnershipAtomicRealizes
import Fixtures.ViewsAgree
import Whitefoot.Attempts
import Whitefoot.EventReads

/-!
# Statements that open states beside their target (#2125)

An atomic statement names its target and cancellation states beside it, which
its guard and its block only read [SHARE-2]. The programs here are written as
chapter 7's bodies and run through the fixtures' lowering, whose begin reads
every handle in the order written, binds each binding to its object's state and
begins on all of them.

`cancelled` opens a `u64` and beside it a cancellation, a `CancelState` named
through a `SharedRead<CancelState>`, whose field `fired` its guard reads. It
realizes its program under every environment (`cancelled_realizes`). `twice`
names the cancellation in two bindings, of which the machine holds it once.
`inOrder` writes a state beside before the target and another after it.

`inOrder`, `alike`, `writesWhole` and the bodies of the last section open plain
values beside the target, to test the order, the comparison of types, a write of
a whole window and the views. The specification refuses such a statement as written, since it names two objects whose states
may change more than once [SHARE-2]. Chapter 7 judges a body and does not ask
which types settle once.

Each refusal changes one thing of such a program and names what refuses it. A
write of a state beside, in the block or by a callee's row, is refused by
`readOnlyStatesKept`. A begin on other objects than the bindings', or on more,
fewer or exchanged ones, is refused by `controlMatches`. A binding of another
type than its state is refused by `callsTyped`, and at the begin by the
creation type. A row that does not write one binding fails to realize its node.
A state of another shape is refused by `guardStateFit` and `openStateFit`,
whichever of the states it is. A scope exit that leaves one binding behind is
refused by `atomicsFormed`. A reference into a state beside dies at the
statement's end.

The last section writes a statement in both chapters' views: a call in the
block may write the target and read the state beside it where their types
differ, and not where both have one type, which leaves open that they are one
object [OWN-7].
-/

namespace StatesBesideTesting

open Kernel OwnFixture OwnCounter

/-! ## Programs that are accepted -/

/-- A guard that reads one `Bool`. -/
def isSet : List Held → Bool
  | [h] => (OwnFixture.ownedOf h).isTrue
  | _ => false

/-- A guard that reads one `Bool` and waits while it is `True`. -/
def isUnset : List Held → Bool
  | [h] => !(OwnFixture.ownedOf h).isTrue
  | _ => false

/-- `main` shares a `u64` as `h` and takes `opens`, each a node, which give the
bindings `handles`; begins the statement of binding `v` on `h` with `head`, runs
`block` and ends the scopes `ends` of the statement. `extra` are the block's own
bindings and `ty` is `c`'s type. Unless given, `opens` shares an unfired
cancellation as `s` and takes a read-only handle `k` of it. -/
def stating (head : AtomicHead T) (block : List (List (Ev T))) (ends : List String := ["v", "c"])
    (extra : List (String × T × BindMode) := []) (ty : T := "CancelState")
    (handles : List (String × T × BindMode) :=
      [("s", "Shared<CancelState>", .own), ("k", "SharedRead<CancelState>", .own)])
    (opens : List (List (Ev T)) :=
      [[.share "s" (.agg false 0 [lit (bool false)]) "CancelState"], [.handle "k" (B "s")]]) : Body T :=
  let events : List (List (Ev T)) :=
    [[.share "h" (.leaf (lit (u 0))) "u64"]] ++ opens ++ [[.atomicBegin "v" (B "h") head]] ++ block ++
      [[.atomicEnd "v"], [.scopeExit [ends]], [.scopeExit [["h"] ++ handles.map (·.1) ++ extra.map (·.1)]]]
  { locals := [("h", "Shared", .own)] ++ handles ++ [("v", "u64", .ref), ("c", ty, .ref)] ++ extra
    nodes := (events.zipIdx.map fun (es, i) => nd es [i + 1]) ++ [nd [retStatus 0] []] }

/-- `fired` of the cancellation bound to `x`. -/
def fired (x : String) : RPlace T := via x [.field 0]

/-- `atomic v = &h, c = &k when bnot(c^.fired)`. -/
def head : AtomicHead T := { beside := [("c", B "k")], guard := [fired "c"] }

/-- `set v^ = 1_u64`. -/
def writeTarget : List (Ev T) := [.assign (via "v") (.leaf (lit (u 1))), .scopeExit []]

/-- A program of one body whose statement's guard reads one `Bool`. -/
def guarded (b : Body T) (test : List Held → Bool := isUnset) : Lowered :=
  { prog := [b], guards := [((0, "v"), test)] }

def cancelledMain : Body T := stating head [writeTarget]

def cancelled : Lowered :=
  { guarded cancelledMain with ins := [(0, lit% (analyzeBody cells (noFacts 0) cancelledMain).pass.ins)] }

/-- `atomic c = &k, v = &h, w = &g when c^ { set v^ = 1; let y = w^; }` -/
def inOrder : Lowered := guarded (test := isSet)
  { locals := [("h", "Shared", .own), ("k", "Shared<bool>", .own), ("g", "Shared<u8>", .own), ("v", "u64", .ref),
      ("c", "bool", .ref), ("w", "u8", .ref), ("y", "u8", .own)]
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.share "k" (.leaf (lit (bool true))) "bool"] [2],
      nd [.share "g" (.leaf (lit (.int 8 false 3))) "u8"] [3],
      nd [.atomicBegin "v" (B "h") { beside := [("c", B "k"), ("w", B "g")], before := 1, guard := [via "c"] }] [4],
      nd writeTarget [5],
      nd [.init "y" (.leaf (bare (via "w")))] [6],
      nd [.atomicEnd "v"] [7],
      nd [.scopeExit [["v", "c", "w"]]] [8],
      nd [.scopeExit [["h", "k", "g", "y"]]] [9],
      nd [retStatus 0] []] }

/-- `atomic v = &h, c = &k, d = &k when bnot(c^.fired)`. -/
def twice : Lowered :=
  let b := stating { head with beside := [("c", B "k"), ("d", B "k")] }
    [writeTarget, [.init "y" (.leaf (bare (fired "d")))]] ["v", "c", "d"] [("y", "bool", .own)]
  guarded { b with locals := b.locals ++ [("d", "CancelState", .ref)] }

def named : List (String × Lowered) := [("cancelled", cancelled), ("in order", inOrder), ("named twice", twice)]

#eval expectNone "statements with states beside the target" (named.flatMap fun (n, L) => walksClean n L ++
    problem (readOnlyStatesKept cells L.pr L.prog) s!"{n}: a state beside is written")

#guard cancelled.insAgree

/-- The machines of a program's run in one order of its steps. -/
def machines (L : Lowered) : Nat → Machine Pt → List (Machine Pt)
  | 0, m => [m]
  | n + 1, m => m :: match nextMachines L {} m with
    | m' :: _ => machines L n m'
    | [] => []

def run (L : Lowered) : List (Machine Pt) := machines L 60 (Machine.start L)

/-- What the root context holds while its statement is open. -/
def held (L : Lowered) : List (List ObjId) :=
  ((run L).filterMap fun m => (m.strand? []).map (·.holding)).eraseDups

-- The target is held first and an object named twice once.
#guard held cancelled == [[], [([], 0), ([], 1)]]
#guard held inOrder == [[], [([], 0), ([], 1), ([], 2)]]
#guard held twice == [[], [([], 0), ([], 1)]]

-- Each name denotes one place even when two names share the same object.
#guard referencesFormed twice.prog (fun _ _ => none) []
#guard ["v", "c", "d"].all fun name =>
  !referencesFormed twice.prog (fun _ x => if x == name then some false else none) []

theorem cancelled_walk :
    walk cancelled ({} : Env).unordered (realizedTest cancelled) (createdAlong cancelled) typedEnd 40
      (createdStart cancelled) (Machine.start cancelled) = true := by
  decide +kernel

/-- The program with a cancellation beside its target realizes its program under
every environment. -/
theorem cancelled_realizes (env : Env) :
    RealizesProgram cancelled env cells cancelled.pr cancelled.prog { node := fun p => some p } (fun _ _ => Sym.own) := by
  refine realizes_of_walk (by decide +kernel) rfl (.empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel))
    (lowering_creationsWalkTheirType cancelled rfl) cells_lawful (by decide +kernel)
    (insOf_eq cancelled (by decide +kernel)) cancelled_walk (realizedTest_parts cancelled) ?_ env
  intro m _ _ _ _ _ _ fn j _ p q h
  change false = true at h
  contradiction

/-- Every machine it reaches meets the premises of the statements about
runs, so each of them holds of the program. -/
theorem cancelled_premises (env : Env) (m : Machine Pt)
    (hr : Reaches cancelled env (Machine.start cancelled) m) :
    RunPremises cancelled env cells cancelled.pr cancelled.prog { node := fun p => some p } (fun _ _ => Sym.own) m :=
  runPremises_of_walk cancelled_realizes (insOf_eq cancelled (by decide +kernel)) cancelled_walk
    (realizedTest_parts cancelled) (realizedTest_live cancelled) typedEnd_ok typedEnd_raceFree (fun _ _ _ => rfl)
    (by decide +kernel) (realizedTest_frozen cancelled) (realizedTest_words cancelled) env m hr

/-! ## A state beside is only read -/

/-- The checks other than read-only authority pass. The row at the assignment
must be reached and stop on the write. -/
def writesBeside (n : String) (L : Lowered) (pt : Pt) : List String :=
  let stop := match stepAt L pt with
    | some (_, _, .stuck why) => some why
    | _ => none
  problem (accepted cells L.pr L.prog && programFormed cells L.pr L.prog && callsTyped cells L.prog)
      s!"{n}: refused otherwise, {((checkOwnership cells L.pr L.prog).map (·.rule)).take 2}" ++
    problem (!readOnlyStatesKept cells L.pr L.prog) s!"{n}: the write is not seen" ++
    problem (stop == some whyWriteUndefined) s!"{n}: expected an undefined write at {pt}, got {stop}"

/-- The block writes `c^.fired`. -/
def writesHere : Lowered :=
  guarded (stating head [writeTarget, [.assign (fired "c") (.leaf (lit (bool true))), .scopeExit []]])

/-- Both calls pass `&c^.fired`. The callee either reads or writes through `p`. -/
def callBelow (writes : Bool) : Lowered :=
  let L := guarded (stating head [writeTarget,
    [.call 1 [.ref (fired "c")] (if writes then [fired "c"] else []) [] false]])
  let use : Ev T := if writes then .assign (via "p") (.leaf (lit (bool false))) else .read (via "p")
  { L with prog := L.prog ++ [
      { params := [("p", "bool", .ref)], row := [if writes then rowWrites "p" else rowReads "p"]
        nodes := [nd [use, .scopeExit []] [1], nd [retUnit] []] }] }

def writesBelow : Lowered := callBelow true
def readsBelow : Lowered := callBelow false

#eval expectNone "a read of a state beside the target by a callee"
  (walksClean "read by a callee" readsBelow ++
    problem (readOnlyStatesKept cells readsBelow.pr readsBelow.prog) "the read is refused")

#eval expectNone "a write of a state beside the target"
  (writesBeside "in the block" writesHere (0, 5) ++ writesBeside "by a callee" writesBelow (1, 0))

/-- The first binding writes in all three programs. The second writes
only in the assignment and the call with a substituted write. -/
private def writeNodes (L : Lowered) (ordinal : Nat) : Option (List Nat) := do
  let writes ← ReadBodies.bindingWrites cells L.pr L.prog 0 3 ordinal
  return writes.map (·.node)

#guard writeNodes writesHere 0 == some [4]
#guard writeNodes writesHere 1 == some [5]
#guard writeNodes writesBelow 1 == some [5]
#guard writeNodes readsBelow 1 == some []
#guard (writeNodes readsBelow 2).isNone
#guard (writeNodes { writesBelow with prog := writesBelow.prog.take 1 } 1).isNone

private def writesAlias := guarded (stating head
  [[.formRef "r" (fired "c")], [.assign (via "r") (.leaf (lit (bool true)))]]
  (extra := [("r", "bool", .ref)]))

#guard writeNodes writesAlias 1 == some [5]

-- The same mutable handle occurs twice. The written binding is the
-- selected one even though both references will denote the same object.
private def aliasWrite : Lowered := guarded {
  locals := [("s", "Shared<CancelState>", .own), ("x", "CancelState", .ref), ("y", "CancelState", .ref)]
  nodes := [
    nd [.share "s" (.agg false 0 [lit (bool false)]) "CancelState"] [1],
    nd [.atomicBegin "x" (B "s") { beside := [("y", B "s")] }] [2],
    nd [.assign (fired "x") (.leaf (lit (bool true)))] [3],
    nd [.read (fired "y")] [4],
    nd [.atomicEnd "x"] [5],
    nd [.scopeExit [["x", "y"]]] [6],
    nd [.scopeExit [["s"]]] [7],
    nd [retStatus 0] []] }

#guard (ReadBodies.bindingWrites cells aliasWrite.pr aliasWrite.prog 0 1 0).map List.length == some 1
#guard (ReadBodies.bindingWrites cells aliasWrite.pr aliasWrite.prog 0 1 1).map List.length == some 0
#guard readOnlyStatesKept cells aliasWrite.pr aliasWrite.prog

-- The reference names a local on one way into the join and, where
-- `rebound`, the state on the other. One alternative is enough to count.
private def joinedWrite (rebound : Bool) : Lowered := guarded {
  params := [("s", "Shared<CancelState>", .own), ("more", "bool", .own)]
  locals := [("x", "CancelState", .ref), ("l", "bool", .own), ("r", "bool", .ref)]
  nodes := [
    nd [.atomicBegin "x" (B "s") {}] [1],
    nd [.init "l" (.leaf (lit (bool false))), .formRef "r" (B "l")] [2],
    nd [.branch (B "more")] [3, 4],
    nd [if rebound then .formRef "r" (fired "x") else .read (fired "x")] [4],
    nd [.assign (via "r") (.leaf (lit (bool true)))] [5],
    nd [.atomicEnd "x"] [6],
    nd [.scopeExit [["x", "l", "r"]]] [7],
    nd [.scopeExit [["s", "more"]]] [8],
    nd [retStatus 0] []] }

private def joinedNodes (rebound : Bool) : Option (List Nat) := do
  let L := joinedWrite rebound
  let writes ← ReadBodies.bindingWrites cells L.pr L.prog 0 0 0
  return writes.map (·.node)

#guard joinedNodes true == some [4]
#guard joinedNodes false == some []

private def numbered : ReadBodies.ReadBody T :=
  { body := cancelledMain, points := [(([1], 0), 3), (([1, 0, 0], 0), 4), (([1], 7), 6)] }

#guard numbered.pointOf? 5 == some ([1, 0, 0], 0)
#guard (numbered.pointOf? 2).isNone
#guard (numbered.pointOf? cancelledMain.nodes.length).isNone

-- Check each operation at the same entry to the block, independently
-- of whether the source has permission to perform it.
private def touches (e : Ev T) (name : String) : Option Bool := do
  let (c, st, _) ← nodeAt? cells cancelled.prog cancelled.pr 0 4
  let ws ← ReadBodies.eventWrites writesBelow.prog c st e
  return ws.any fun w => w.2.root == .state name

#guard touches (.swap (via "v") (via "c")) "v" == some true
#guard touches (.swap (via "v") (via "c")) "c" == some true
#guard touches (.init "tmp" (.leaf (.use (via "c") .move))) "c" == some true
#guard touches (.update (fired "c") 1 [] []) "c" == some true
#guard (touches (.swap (via "missing") (via "c")) "c").isNone

/-! ## The begin names the objects of the bindings -/

/-- `controlMatches` of the begin at node `j` with its control changed. -/
def beginMatches (L : Lowered) (j : Nat) (change : Control Pt → Control Pt := id) : Option Bool := do
  let (_, f, .ok store _ ctl) ← stepAt L (0, j) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 j
  return controlMatches c 0 L.prog { node := some } Sym.own a node.evs store f.act (change ctl)

/-- A begin with `target` in place of its target and the objects beside it
changed. -/
def onOthers (change : List ObjId → List ObjId) (target : ObjId → ObjId := id) : Control Pt → Control Pt
  | .atomicBegin o h n => .atomicBegin (target o) { h with beside := change h.beside } n
  | c => c

#eval expectEq "the begin's objects against its bindings"
  [beginMatches cancelled 3, beginMatches cancelled 3 (onOthers fun _ => [([], 0)]),
    beginMatches cancelled 3 (onOthers fun _ => []), beginMatches cancelled 3 (onOthers fun os => os ++ os),
    beginMatches cancelled 3 (onOthers id fun _ => ([], 1)),
    beginMatches cancelled 3 (onOthers (fun _ => [([], 0)]) fun _ => ([], 1)),
    beginMatches inOrder 3, beginMatches inOrder 3 (onOthers List.reverse), beginMatches twice 3,
    beginMatches twice 3 (onOthers (List.take 1))]
  [some true, some false, some false, some false, some false, some false, some true, some false, some true, some false]

/-- The binding `c` is declared a `u64` and its state is a `CancelState`. -/
def otherType : Lowered := { prog := [stating { head with guard := [] } [writeTarget] (ty := "u64")] }

#eval expectNone "a binding of another type than its state"
  (let r := checkWalk otherType
   problem (!callsTyped cells otherType.prog) "typed" ++
     problem (accepted cells otherType.pr otherType.prog && programFormed cells otherType.pr otherType.prog)
       "refused otherwise" ++
     problem ((r.of "realizes").any (at_node 0 3)) s!"no finding at the begin: {r.text}")

/-- A row without its writes of binding `x` of the root's activation. -/
def withoutWrite (x : String) : Row Pt → Row Pt
  | .write p v next => if p == Place.binding ([], 0) x then withoutWrite x next else .write p v (withoutWrite x next)
  | .read p k => .read p fun h => withoutWrite x (k h)
  | .consume p k mark => .consume p (fun h => withoutWrite x (k h)) mark
  | .claim p n k => .claim p n fun h => withoutWrite x (k h)
  | row => row

#eval expectNone "a begin that leaves out one binding"
  (["v", "c"].flatMap fun x =>
    let r := checkWalk { cancelled with patch := [((0, 3), withoutWrite x)] }
    problem ((r.of "realizes").any (at_node 0 3)) s!"no finding without the write of {x}: {r.text}")

/-- How many values the begin at node `j` says it writes (`evWrites`), and how
many of its accesses write. -/
def beginWrites (L : Lowered) (j : Nat) : Option (Nat × Nat) := do
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 j
  let e ← node.evs.getLast?
  return ((evWrites oneRead c a (fun _ => none) [] 0 0 e).length,
    ((evAccesses oneRead c a 0 e).filter (·.kind == .write)).length)

-- One for each binding, whether or not two name one object.
#guard beginWrites cancelled 3 == some (2, 2)
#guard beginWrites inOrder 3 == some (3, 3)
#guard beginWrites twice 3 == some (3, 3)

/-! ## Every state fits its type -/

/-- A store in which object `o`'s state is no value of the fixtures' state
types. -/
def misfit (o : ObjId) (s : Store) : Store := s.setRoot (.state o) (some (.owned .unit))

/-- The machines at which the guard is about to be tested, and whether the fit
of every state there fails once object `o`'s has another shape. -/
def guardRefuses (L : Lowered) (o : ObjId) : Bool :=
  let fit := fun (m : Machine Pt) => m.strands.all (guardStateFit cells L.prog { node := some } m)
  let bad := (run L).filter fun m => !fit { m with store := misfit o m.store }
  (run L).all fit && !bad.isEmpty

#guard guardRefuses cancelled ([], 0) && guardRefuses cancelled ([], 1)
#guard guardRefuses inOrder ([], 2) && guardRefuses twice ([], 1)

/-- `openStateFit` of the step at node `j` of the block, with object `o`'s
state changed after it, if one is given. -/
def blockFits (L : Lowered) (j : Nat) (o : Option ObjId := none) : Option Bool := do
  let (m, f, .ok store _ ctl) ← stepAt L (0, j) | none
  let (c, _, node) ← nodeAt? cells L.prog L.pr 0 j
  return openStateFit c m.store ((o.map (misfit · store)).getD store) f.act node ctl

#eval expectEq "the states after a step of the block"
  [blockFits cancelled 4, blockFits cancelled 4 (some ([], 0)), blockFits cancelled 4 (some ([], 1)),
    blockFits inOrder 4 (some ([], 2)), blockFits twice 4 (some ([], 1))]
  [some true, some false, some false, some false, some false]

/-! ## The bindings' scope and what refers into the states -/

/-- A reference `r = &c^.fired` formed in the block, and used after the statement's
end where `after`. -/
def refersBeside (after : Bool) : Body T :=
  let use : Ev T := .init "y" (.leaf (bare (via "r")))
  let b := stating head ([[.formRef "r" (fired "c")]] ++ if after then [] else [[use]])
    (extra := [("r", "bool", .ref), ("y", "bool", .own)])
  if after then
    { b with nodes := b.nodes.zipIdx.map fun (node, j) => if j == 7 then { node with evs := use :: node.evs } else node }
  else b

#eval expectNone "the bindings' scope"
  (problem cancelledMain.atomicsFormed "the statement is not formed" ++
    problem (!(stating head [writeTarget] ["v"]).atomicsFormed) "a binding left behind is formed" ++
    walksClean "a reference into the state beside" (guarded (refersBeside false)) ++
    problem ((analyzeBody cells (noFacts 0) (refersBeside true)).rejections.any (·.node == 7))
      "a reference used after the end is not rejected")

/-- `apartGround` of the states of the bindings `v` and `c` in the block. -/
def statesApartAt (L : Lowered) (j : Nat) : Option Bool := do
  let (m, f, _) ← stepAt L (0, j)
  let b ← L.prog[0]?
  return apartGround cells (L.pr 0 j) b Sym.own m.store f.act ⟨.state "v", []⟩ ⟨.state "c", []⟩

/-- A statement on two objects of one type. -/
def alike : Lowered :=
  { prog := [stating { beside := [("c", B "k")] } [writeTarget] (ty := "u64")
      (handles := [("k", "Shared", .own)]) (opens := [[.share "k" (.leaf (lit (u 7))) "u64"]])] }

#eval expectNone "a statement on two objects of one type" (walksClean "alike" alike)
#guard statesApartAt cancelled 4 == some true
#guard statesApartAt alike 3 == some false

/-- A whole write of a window state while a reference names a field of the
other state. -/
def writesWhole (facts : List ((Nat × Nat) × Query T)) : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Slots<u64>>", .own), ("k", "Shared<Outer>", .own), ("v", "Slots<u64>", .ref),
        ("c", "Outer", .ref), ("r", "u64", .ref), ("y", "u64", .own)]
      nodes := [
        nd [.share "h" (.leaf (lit (full [u 1, u 2]))) "Slots<u64>"] [1],
        nd [.share "k" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [2],
        nd [.atomicBegin "v" (B "h") { beside := [("c", B "k")] }] [3],
        nd [.formRef "r" (via "c" [.field 1])] [4],
        nd [.assign (via "v") (.leaf (lit (full [u 3, u 4]))), .scopeExit []] [5],
        nd [.init "y" (.leaf (bare (via "r")))] [6],
        nd [.atomicEnd "v"] [7],
        nd [.scopeExit [["v", "c"]]] [8],
        nd [.scopeExit [["h", "k", "r", "y"]]] [9],
        nd [retStatus 0] []] }]
    nodeFacts := facts }

/-- The answers that the two states are apart, asked in either order. -/
def apartStates : List ((Nat × Nat) × Query T) :=
  [[], [.field 1]].flatMap fun ss =>
    [((0, 4), .apart ⟨.state "v", []⟩ ⟨.state "c", ss⟩), ((0, 4), .apart ⟨.state "c", ss⟩ ⟨.state "v", []⟩)]

#eval expectNone "a whole write of the target keeps a reference into the state beside"
  (walksClean "whole write" (writesWhole apartStates) ++
    problem (!accepted cells (writesWhole []).pr (writesWhole []).prog) "kept without the states being apart")

/-! ## Both chapters' views -/

open ViewsFixture
open Probe.Calls (ent)

/-- A call in the block that writes the target and reads the state beside it,
whose handle is a `handle` and whose type is `ty`. -/
def callsInside (handle ty : T) (value : Owned) : Both where
  low := { prog := [
      stating { beside := [("c", B "k")] } [[.call 1 [.ref (via "v"), .ref (via "c")] [via "v"] [] false]]
        (ty := ty) (handles := [("k", handle, .own)]) (opens := [[.share "k" (.leaf (lit value)) ty]]),
      { params := [("p", "u64", .ref), ("q", ty, .ref)], row := [rowReads "q", rowWrites "p"]
        locals := [("y", ty, .own)]
        nodes := [
          nd [.init "y" (.leaf (bare (via "q")))] [1],
          nd [.assign (via "p") (.leaf (lit (u 2))), .scopeExit []] [2],
          nd [.scopeExit [["y"]]] [3],
          nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, step 2, step 3,
      (callTo 1 [.ref [⟨.state "v", []⟩], .ref [⟨.state "c", []⟩]], [4], []), step 5, step 6, step 7, done],
    fn 1 (bnd [refP "p" "u64", refP "q" ty] [ent .reads "q" [], ent .writes "p" []])
      [step 1 [rd (par "q")], step 2 [wr (par "p")], step 3, done]]
  nodes := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3]]

def differing : Both := callsInside "Shared<bool>" "bool" (bool true)

#eval expectNone "a call on two states of different types in both views" differing.failures

#eval expectNone "a call on two states of one type"
  (let x := callsInside "Shared" "u64" (u 7)
   problem x.agrees s!"the views differ: {x.refusedBy}" ++ problem (!x.acceptedByBoth) "accepted")

#eval expectEq "the open states of chapter 9's view against chapter 7's bindings"
  (let ofMain := fun (opened : List (String × T)) (f : String) (i : Nat) =>
      { differing.states f i with opened := if f == fnName 0 then opened else [] }
   ([[("v", "u64"), ("c", "bool")], [("v", "u64"), ("c", "u64")], [("v", "u64")]].map fun opened =>
      bodiesAgree differing.low.prog differing.prog (ofMain opened) differing.map))
  [true, false, false]

/-- `raise(cell: move h, by: &k)`, whose statement reads the handle beside its
target through the parameter. `seen` is what chapter 9's view says it reads. -/
def handleThrough (seen : List PathAccess) : Both where
  low := { prog := [
      { locals := [("h", "Shared", .own), ("k", "Shared<bool>", .own)]
        nodes := [
          nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
          nd [.share "k" (.leaf (lit (bool true))) "bool"] [2],
          nd [.call 1 [.own (mv (B "h")), .ref (B "k")] [] [] false] [3],
          nd [.scopeExit [["h", "k"]]] [4],
          nd [retStatus 0] []] },
      { params := [("cell", "Shared", .own), ("by", "Shared<bool>", .ref)]
        locals := [("v", "u64", .ref), ("c", "bool", .ref)], row := [rowReads "by"]
        nodes := [
          nd [.atomicBegin "v" (B "cell") { beside := [("c", via "by")] }] [1],
          nd writeTarget [2],
          nd [.atomicEnd "v"] [3],
          nd [.scopeExit [["v", "c"]]] [4],
          nd [.scopeExit [["cell"]]] [5],
          nd [retUnit] []] }] }
  prog := [
    fn 0 (bnd [] []) [step 1, step 2, (callTo 1 [moveArg (own "h"), .ref [own "k"]], [3], []), step 4, done],
    fn 1 (bnd [valP "cell" "Shared", refP "by" "Shared<bool>"] [ent .reads "by" []])
      [step 1 seen, step 2, step 3, step 4, step 5, done]]
  nodes := [[0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5]]

#eval expectNone "a handle beside the target read through a parameter" (handleThrough [rd (par "by")]).failures
#eval expectNone "that read left out"
  (problem ((handleThrough []).refusedBy == ["accesses"]) s!"refused by {(handleThrough []).refusedBy}")

/-! ## Source sites for a numbered ownership body

These fixtures supply the typed events and their points explicitly. Only
the source view, binding projection and verdict are computed here. -/

private def issuer : Modules.ModId := { pkg := ["std"], path := ["time"] }
private def caller : Modules.ModId := { pkg := ["pkg"], path := [] }

private def projected (operation : String) (event : String → Ev T)
    (writer : Option Modules.ModId := some caller) (duplicate : Bool := false)
    (missingPoint : Bool := false) (ro : Bool := false)
    (ordinary : Bool := false) (replaceState : Bool := false) (helper : Bool := false)
    (workOrdinal : Option Nat := none) (allSites : Bool := false) (severalArgs : Bool := false) :
    Option (List (String × String)) := do
  let second := if duplicate then ", y = &h" else ""
  let targets := match workOrdinal with
    | some 0 => "work = &a, x = &h"
    | some _ => "x = &h, work = &a"
    | none => "x = &h" ++ second
  let extra := if workOrdinal.isSome then ["    set work^ = 1_u64;"]
    else if duplicate then ["    let seen = y^.fired;"] else []
  let handleName := if ro then "SharedRead" else "Shared"
  let stateName := if ordinary then "u64" else "std::time::CancelState"
  let param := if workOrdinal.isSome then ", a: Shared<u64>" else if replaceState then ", fresh: std::time::CancelState" else ""
  let text := FirstCaseCorners.textOf ([
    "fn main(h: " ++ handleName ++ "<" ++ stateName ++ ">" ++ param ++ ") -> result: unit pure waits {",
    "  atomic " ++ targets ++ " {",
    "    " ++ operation] ++ extra ++ ["  }", "  return unit;", "}"])
  let src ← FirstCaseCorners.sourceOf text
  let x := binderName "x" [0, 0]
  let y := binderName "y" [0, 0]
  let beside := if duplicate then [(y, B "h")] else []
  let authority := if writer == some caller && !ro && !ordinary then x :: beside.map Prod.fst else []
  let locals := if duplicate then [(y, "CancelState", BindMode.ref)] else []
  let read := if duplicate then [Ev.read (fired y)] else []
  let work := binderName "work" [0, 0]
  let handle := if ordinary then "Shared" else handleName ++ "<CancelState>"
  let state := if ordinary then "u64" else "CancelState"
  let params := if replaceState then [("fresh", "CancelState", BindMode.own)] else []
  let (target, object, header, others, args, rest) := match workOrdinal with
    | none => (x, "h", ({ beside, externalSettling := authority } : AtomicHead T), locals, params, read)
    | some k => (work, "a", { beside := [(x, B "h")], before := k, externalSettling := authority },
        [(work, "u64", .ref)], [("a", "Shared", .own)], [.assign (via work) (.leaf (lit (u 1)))])
  let b : Body T := {
    params := [("h", handle, .own)] ++ args
    locals := [(x, state, .ref), ("taken", "CancelState", .own)] ++ others
    nodes := [
      nd [.atomicBegin target (B object) header] [1],
      nd (event x :: rest) [2], nd [.atomicEnd target] [3], nd [retUnit] []] }
  let q := if missingPoint then [99] else [0, 0, 0]
  let part : ReadBodies.ReadBody T :=
    { body := b, points := [(([0], 0), 0), ((q, 0), 1)] }
  let callee : Body T := if severalArgs then
      { params := [("p", "bool", .ref), ("skip", "bool", .ref), ("q", "bool", .ref)]
        row := [rowWrites "p", rowReads "skip", rowWrites "q"] }
    else { params := [("p", "bool", .ref)], row := [rowWrites "p"] }
  let r : ReadBodies.ReadBodies T :=
    { prog := if helper then [b, callee] else [b]
      parts := if helper then [("main", some part), ("change", none)] else [("main", some part)] }
  let settlesAt := fun i => !ordinary && workOrdinal != some i
  let prm := { firstCaseParams with
    settles := fun _ _ i => some (settlesAt i)
    readOnlyTarget := fun _ _ _ => some ro }
  let inp : ReadBodies.Inputs T :=
    { prm, src, tc := cells, types := fun _ => none, sigs := if helper then [("main", b), ("change", callee)] else [("main", b)],
      atomicModules := fun _ _ _ => writer.map (·, issuer) }
  let ty ← r.atomicTyping inp (fun _ _ _ => false)
    { firstCaseTyping with
      settles := fun _ _ i => settlesAt i
      handle := fun _ _ _ => if ro then .sharedRead else .shared }
  if allSites then
    return (ty.atomicWrites "main" [0] 0).map fun site => ("site", site)
  return (sourceRejections prm src ty).map fun e => (e.rule, e.location)

private def storeFlag (x : String) : Ev T := .assign (fired x) (.leaf (lit (bool true)))
private def flagSet := "set x^.fired = True();"
private def site := "main [0, 0, 0] phase 0 node 1 event 0"
private def atStore := some [("SHARE-2", site ++ " access 1")]

#guard projected flagSet storeFlag == atStore
#guard projected flagSet storeFlag (duplicate := true) == atStore
#guard projected flagSet storeFlag (workOrdinal := some 0) == atStore
#guard projected flagSet storeFlag (workOrdinal := some 1) == atStore
#guard projected "let seen = x^.fired;" (fun x => .read (fired x)) (workOrdinal := some 0) == some []
#guard projected flagSet storeFlag (writer := some issuer) == some []
#guard projected flagSet storeFlag (writer := some issuer) (ro := true) == atStore
#guard projected "let seen = x^.fired;" (fun x => .read (fired x)) == some []
private def sameSwap (x : String) : Ev T := .swap (via x) (via x)
#guard projected "swap(first: x, second: x);" sameSwap ==
  some [("SHARE-2", site ++ " access 0 argument 1 (first)")]
#guard projected "swap(first: x, second: x);" sameSwap (allSites := true) ==
  some [("site", site ++ " access 0 argument 1 (first)"), ("site", site ++ " access 1 argument 2 (second)")]
#guard projected "let taken = move x^;" (fun x => .init "taken" (.leaf (mv (via x)))) ==
  some [("SHARE-2", site ++ " access 0")]
#guard (projected flagSet storeFlag (writer := none)).isNone
#guard (projected flagSet storeFlag (missingPoint := true)).isNone

#guard projected "set x^ = move fresh;" (fun x => .assign (via x) (.leaf (mv (B "fresh"))))
  (replaceState := true) == some [("SHARE-2", site ++ " access 2")]
#guard projected "change(p: &x^.fired);" (fun x => .call 1 [.ref (fired x)] [fired x] [] false)
  (helper := true) == some [("SHARE-2", site ++ " access 0 argument 1 (p)")]

-- Isolate SHARE-2 from the separate call-overlap judgment. A read
-- between two writes must not renumber the last written argument.
private def multiple := "change(p: &x^.fired, skip: &x^.fired, q: &x^.fired);"
private def multiCall (x : String) : Ev T :=
  .call 1 [.ref (fired x), .ref (fired x), .ref (fired x)] [fired x, fired x] [] false
#guard projected multiple multiCall (helper := true) (severalArgs := true) ==
  some [("SHARE-2", site ++ " access 0 argument 1 (p)")]
#guard projected multiple multiCall (helper := true) (severalArgs := true) (allSites := true) ==
  some [("site", site ++ " access 0 argument 1 (p)"), ("site", site ++ " access 1 argument 3 (q)")]
#guard projected "set x^ = 1_u64;" (fun x => .assign (via x) (.leaf (lit (u 1))))
  (ordinary := true) == some []

end StatesBesideTesting
