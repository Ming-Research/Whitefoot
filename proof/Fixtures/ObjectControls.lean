import Fixtures.OwnershipAtomicRealizes
import Fixtures.OwnershipCounterexamples
import Whitefoot.TypeProof.Storage

/-!
# The realization relation admits every step of an object (#1899)

A program may make a frozen object (`frozen_new`), take a further handle of
one (`frozen_share`), make a decision cell (`decision_cell_new`) and close a
shared object (`shared_close`) [EXEC-2, PRE-1]. Each of the four programs here
takes one of these steps, runs to its end with the handles and values the
specification gives, and meets the whole of `RealizesProgram` under every
environment.

Each refused program departs from an accepted one in one thing, and the clause
that refuses it is named: the control of a node (`controlMatches`) or the
types of its last event (`evTyped`). The last part asks the event types of the
type table the construct rows use, in place of the fixtures' own.
-/

namespace OwnFixture

open Kernel

/-! ## The accepted programs -/

def freezesBody : Body T :=
  { results := ["Status"]
    locals := [("f", "Frozen<u64>", .own)]
    nodes := [
      nd [.share "f" (.leaf (lit (u 1))) "u64"] [1],
      nd [.scopeExit [["f"]]] [2],
      nd [retStatus 0] []] }

/-- `frozen_new` of a value; the handle's scope then ends. -/
def freezes : Lowered :=
  { prog := [freezesBody], ins := [(0, lit% (analyzeBody cells (noFacts 0) freezesBody).pass.ins)] }

def sharesFrozenBody : Body T :=
  { results := ["Status"]
    locals := [("f", "Frozen<u64>", .own), ("g", "Frozen<u64>", .own)]
    nodes := [
      nd [.share "f" (.leaf (lit (u 1))) "u64"] [1],
      nd [.handle "g" (B "f")] [2],
      nd [.scopeExit [["f", "g"]]] [3],
      nd [retStatus 0] []] }

/-- `frozen_share` of the handle `frozen_new` gave. -/
def sharesFrozen : Lowered :=
  { prog := [sharesFrozenBody], ins := [(0, lit% (analyzeBody cells (noFacts 0) sharesFrozenBody).pass.ins)] }

def decidesBody : Body T :=
  { results := ["Status"]
    locals := [("cell", "DecisionCell", .own)]
    nodes := [
      nd [.share "cell" (.leaf (lit (.agg false 0 .nil))) "DecisionState"] [1],
      nd [.scopeExit [["cell"]]] [2],
      nd [retStatus 0] []] }

/-- `decision_cell_new`; the cell's scope then ends. -/
def decides : Lowered :=
  { prog := [decidesBody], ins := [(0, lit% (analyzeBody cells (noFacts 0) decidesBody).pass.ins)] }

def closesBody : Body T :=
  { results := ["Status"]
    locals := [("h", "Shared", .own), ("g", "Shared", .own), ("first", "Option<u64>", .own),
      ("second", "Option<u64>", .own)]
    nodes := [
      nd [.share "h" (.leaf (lit (u 7))) "u64"] [1],
      nd [.handle "g" (B "h")] [2],
      nd [.close "first" "h"] [3],
      nd [.close "second" "g"] [4],
      nd [.scopeExit [["h", "g", "first", "second"]]] [5],
      nd [retStatus 0] []] }

/-- `shared_close` of each of an object's two handles: the first is not the
last, and the second is, so it receives the state. -/
def closes : Lowered :=
  { prog := [closesBody], ins := [(0, lit% (analyzeBody cells (noFacts 0) closesBody).pass.ins)] }

/-- A lowering with no patch, no fact and a true walk realizes its program. -/
theorem realizes_of_true_walk {L : Lowered} {n : Nat} (patch : L.patch = [])
    (params : L.prog[0]?.all (·.params.isEmpty) = true) (rows : rowsOnRefParams L.prog = true)
    (static : staticPremises cells L.pr L.prog = true) (cap : noReboundHolders cells L.pr L.prog = true)
    (agree : L.insAgree = true) (silent : ∀ fn j q, L.pr fn j q = false)
    (walked : walk L ({} : Env).unordered (realizedTest L) (createdAlong L) typedEnd n (createdStart L)
      (Machine.start L) = true) (env : Env) :
    RealizesProgram L env cells L.pr L.prog { node := some } (fun _ _ => Sym.own) := by
  refine realizes_of_walk static rfl (.empty rfl (fun _ => rfl) params rows) (lowering_creationsWalkTheirType L patch) cells_lawful cap (insOf_eq L agree)
    walked (realizedTest_parts L) ?_ env
  intro m _ _ _ _ _ _ fn j _ p q h
  rw [silent] at h
  cases h

theorem freezes_realizes (env : Env) :
    RealizesProgram freezes env cells freezes.pr freezes.prog { node := some } (fun _ _ => Sym.own) :=
  realizes_of_true_walk (n := 12) rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ _ => rfl) (by decide +kernel) env

theorem sharesFrozen_realizes (env : Env) :
    RealizesProgram sharesFrozen env cells sharesFrozen.pr sharesFrozen.prog { node := some }
      (fun _ _ => Sym.own) :=
  realizes_of_true_walk (n := 14) rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ _ => rfl) (by decide +kernel) env

theorem decides_realizes (env : Env) :
    RealizesProgram decides env cells decides.pr decides.prog { node := some } (fun _ _ => Sym.own) :=
  realizes_of_true_walk (n := 12) rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ _ => rfl) (by decide +kernel) env

theorem closes_realizes (env : Env) :
    RealizesProgram closes env cells closes.pr closes.prog { node := some } (fun _ _ => Sym.own) :=
  realizes_of_true_walk (n := 16) rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ _ => rfl) (by decide +kernel) env

/-- Every machine the closing program reaches meets the premises of the
statements about runs, the fit of the state a close is about to receive among
them (`StatesFit.closeFit`). -/
theorem closes_premises (env : Env) (m : Machine Pt) (hr : Reaches closes env (Machine.start closes) m) :
    RunPremises closes env cells closes.pr closes.prog { node := some } (fun _ _ => Sym.own) m :=
  runPremises_of_walk (n := 16) closes_realizes (insOf_eq closes (by decide +kernel)) (by decide +kernel)
    (realizedTest_parts closes) (realizedTest_live closes) typedEnd_ok typedEnd_raceFree (fun _ _ _ => rfl)
    (by decide +kernel) (realizedTest_frozen closes) (realizedTest_words closes) env m hr

/-- info: 'OwnFixture.closes_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closes_realizes

/-- How a run ends: its exit, its findings, the handles given and ended of its
one object, and how many values of objects are left. -/
def endOf (L : Lowered) : Option Nat × List Finding × Nat × Nat × Nat :=
  let r := checkRun L
  let o : ObjId := ([], 0)
  (r.exit, r.findings, handlesGiven r.machine.trace o, handlesEnded r.machine.trace o,
    (r.machine.store.roots.filter (·.1.object?.isSome)).length)

#eval expectEq "a frozen object made and released" (endOf freezes) (some 0, [], 1, 1, 0)
#eval expectEq "a frozen object shared and released" (endOf sharesFrozen) (some 0, [], 2, 2, 0)
#eval expectEq "a decision cell made and released" (endOf decides) (some 0, [], 1, 1, 0)
#eval expectEq "a shared object closed twice" (endOf closes) (some 0, [], 2, 2, 0)

/-- What a binding of `main` holds when the step at a point is next. -/
def bindingAt (L : Lowered) (pt : Pt) (x : String) : Option Held :=
  (OwnCounter.stepAt L pt).bind fun (m, f, _) => m.store.root? (.binding f.act x)

-- The objects are of the kinds the handles' types give, with their values.
#guard ((OwnCounter.stepAt freezes (0, 1)).bind fun (m, _, _) => m.store.root? (.frozen ([], 0))) == some (.owned (u 1))
#guard ((OwnCounter.stepAt decides (0, 1)).bind fun (m, _, _) => m.store.root? (.word ([], 0))) ==
  some (.owned (.agg false 0 .nil))
-- A close that is not the last gives `None` and leaves the state in the
-- object, and the last gives `Some` with the state and leaves none.
#guard bindingAt closes (0, 3) "first" == some (.owned (.agg false 0 .nil))
#guard ((OwnCounter.stepAt closes (0, 3)).bind fun (m, _, _) => m.store.root? (.state ([], 0))) == some (.owned (u 7))
#guard bindingAt closes (0, 4) "first" == some (.owned (.agg false 0 .nil))
#guard bindingAt closes (0, 4) "second" == some (.owned (.agg false 1 (.full (u 7) .nil)))
#guard ((OwnCounter.stepAt closes (0, 4)).bind fun (m, _, _) => m.store.root? (.state ([], 0))) == none

/-! ## The refused programs -/

/-- Whether the control of the step at a point is one its node admits
(`controlMatches`); `none` where the run does not come there. -/
def controlAt (L : Lowered) (pt : Pt) : Option Bool := do
  let (_, f, .ok store _ ctl) ← OwnCounter.stepAt L pt | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr pt.1 pt.2
  return controlMatches c pt.1 L.prog { node := some } Sym.own a node.evs store f.act ctl

#guard [controlAt freezes (0, 0), controlAt sharesFrozen (0, 1), controlAt decides (0, 0), controlAt closes (0, 2),
  controlAt closes (0, 3)].all (· == some true)

/-- The programs whose step takes another control than its node's: a creation
of a shared object, or of a decision cell, where the binding's type names a
frozen one; a frozen object's creation with a walk that is not its type's; a
decision cell made with a number; and a close that gives its result to another
binding. -/
def otherControls : List (String × Lowered × Pt) := [
  ("another kind of object", patched freezes (0, 0) fun
    | .create _ w v d n => .create .shared w v d n
    | c => c, (0, 0)),
  ("a frozen object for a shared one", patched closes (0, 0) fun
    | .create _ w v d n => .create .frozen w v d n
    | c => c, (0, 0)),
  ("another walk", patched freezes (0, 0) fun
    | .create k _ v d n => .create k (fun _ => [([], 9)]) v d n
    | c => c, (0, 0)),
  ("a decision cell of a number", patched decides (0, 0) fun
    | .create k w _ d n => .create k w (u 1) d n
    | c => c, (0, 0)),
  ("a close to another binding", patched closes (0, 2) fun
    | .close h _ n => .close h (Place.binding ([], 0) "second") n
    | c => c, (0, 2)),
  ("a close of another handle", patched closes (0, 2) fun
    | .close _ d n => .close (Place.binding ([], 0) "g") d n
    | c => c, (0, 2))]

#eval expectEq "the programs whose control is another"
  (otherControls.map fun (name, L, pt) => (name, controlAt L pt, (OwnCounter.firstUnrealized L).isSome,
    callsTyped cells L.prog))
  (otherControls.map fun (name, _, _) => (name, some false, true, true))

/-- The closing program with one of its bindings at another type. -/
def closesWith (x t : String) : OwnProgram T :=
  [{ closesBody with locals := closesBody.locals.map fun d => if d.1 == x then (x, t, d.2.2) else d }]

/-- A statement begun on the handle of an object made with `v`, a `content`. -/
def beginsOn (handle content : T) (v : Owned) : OwnProgram T := [
  { results := ["Status"]
    locals := [("h", handle, .own), ("x", content, .ref)]
    nodes := [
      nd [.share "h" (.leaf (lit v)) content] [1],
      nd [.atomicBegin "x" (B "h") {}] [2],
      nd [.atomicEnd "x"] [3],
      nd [.scopeExit [["x"]]] [4],
      nd [.scopeExit [["h"]]] [5],
      nd [retStatus 0] []] }]

-- The types of the events admit a close of a shared handle to an option of the
-- state's type, and a statement on a shared handle.
#guard callsTyped cells (closesWith "h" "Shared") && callsTyped cells (beginsOn "Shared" "u64" (u 1))
-- A close of a read-only handle.
#guard !callsTyped cells (closesWith "g" "SharedRead")
-- A close of a frozen handle, whose creation is typed.
#guard !callsTyped cells [{ sharesFrozenBody with
  locals := sharesFrozenBody.locals ++ [("got", "Option<u64>", .own)]
  nodes := sharesFrozenBody.nodes.set 2 (nd [.close "got" "g"] [3]) }]
-- A close whose result is no option of the state's type: the state's own type,
-- the option of another, and an enum of another shape.
#guard ["u64", "Option<u8>", "Opt<Three>", "Slots<u64>"].all fun t => !callsTyped cells (closesWith "first" t)
-- Even with the same variants, a heap cell cannot receive the inline Some.
#guard closeResult cells "Option<u64>" "u64"
#guard !closeResult { cells with cell := fun t => t == "Option<u64>" } "Option<u64>" "u64"
-- A statement on a frozen object and on a decision cell.
#guard !callsTyped cells (beginsOn "Frozen<u64>" "u64" (u 1))
#guard !callsTyped cells (beginsOn "DecisionCell" "DecisionState" (.agg false 0 .nil))

/-! ## The type table of the construct rows -/

namespace RealTypes

local instance : DecidableEq Ty := Ty.decEq

/-- The cells a source's construct rows read, with no declaration of its own. -/
def table : TypeCells Ty := L3.actualCells (Inventory.of []) fun _ => none

def shared : Ty := Ty.prelude "Shared" [Ty.u64]
def sharedRead : Ty := Ty.prelude "SharedRead" [Ty.u64]
def frozen : Ty := Ty.prelude "Frozen" [Ty.u64]
def decisionCell : Ty := Ty.prelude "DecisionCell" []
def decisionState : Ty := Ty.prelude "DecisionState" []
def option : Ty := Ty.prelude "Option" [Ty.u64]

-- A type of handles names its object's kind and the type of its content, and
-- only a shared object's gives a state.
#guard [shared, sharedRead, frozen, decisionCell].map (fun t => (table.object t, table.state t)) ==
  [(some (.shared, Ty.u64), some Ty.u64), (some (.shared, Ty.u64), some Ty.u64), (some (.frozen, Ty.u64), none),
    (some (.word, decisionState), none)]
#guard [Ty.u64, Ty.prelude "Box" [Ty.u64], Ty.prelude "ConcurrentHashMap" [Ty.u64],
  .named (.host "std::fs::ReadFile") [] [] []].all fun t => table.object t == none && table.state t == none

/-- Whether an event is typed in a body with the given bindings. -/
def typed (locals : List (String × Ty × BindMode)) (e : Ev Ty) : Bool := evTyped table [] 0 { locals } e

/-- The creation of an object by a handle's type, and a further handle. -/
def made (handle content : Ty) (v : Owned) : Bool := typed [("h", handle, .own)] (.share "h" (.leaf (.lit v)) content)

def further (handle : Ty) : Bool :=
  typed [("h", handle, .own), ("g", handle, .own)] (.handle "g" ⟨.binding "h", []⟩)

def begun (handle content : Ty) : Bool :=
  typed [("h", handle, .own), ("x", content, .ref)] (.atomicBegin "x" ⟨.binding "h", []⟩ {})

def closed (handle result : Ty) : Bool :=
  typed [("h", handle, .own), ("got", result, .own)] (.close "got" "h")

#guard made shared Ty.u64 (u 1) && made frozen Ty.u64 (u 1) && made decisionCell decisionState (.agg false 0 .nil)
#guard !made frozen Ty.u8 (.int 8 false 1) && !made decisionCell Ty.u64 (u 1) && !made (Ty.prelude "Box" [Ty.u64]) Ty.u64 (u 1)
#guard further shared && further frozen && further decisionCell && !further (Ty.prelude "Box" [Ty.u64])
#guard begun shared Ty.u64 && !begun frozen Ty.u64 && !begun decisionCell decisionState
#guard closed shared option
#guard !closed sharedRead option && !closed frozen option && !closed decisionCell option && !closed shared Ty.u64

end RealTypes

end OwnFixture
