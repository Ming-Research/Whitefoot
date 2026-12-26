import Fixtures.ScopeExitResearch

/-!
# The states a frame's selections use are held by its strand (#1585)

An executable reading of `StateRootsHeld` (`OwnProofs/ExitStacks.lean`) over
every interleaving of a program. At each machine, for every frame of every
strand, the frame's saved destinations, the actual selection of each holder
the analysis still holds valid at the frame's point, and the entry copy and
prepared argument of each reference parameter select, with their range base
even when no element is selected, only state objects that the strand holds.
The analysis state read at a point is the state on entry to its node, as the
statement reads it.

The reading is checked on the programs of #1071 and on programs that pass a
state reference down a call and through a self transfer, that begin a
statement again, that select the base of an empty range and that update the
state in place through a call. The reading
skips a holder the analysis has invalidated, since the store keeps such a
holder's old selection until its scope exits: the first control below reads
that selection and finds it unheld, and the others change the strand's
holding or an actual selection and find the reading refuse. The later
sections read the facts the proof of `StateRootsHeld` keeps along a run: the
origins of state selections and the states a frame names.
-/

namespace OwnFixture.StateRootsHeld

open Kernel OwnFixture OwnFixture.ScopeExitResearch

/-- A state selection names an object the strand holds. -/
def stateHeldB (objects : List ObjId) (r : Root) : Bool :=
  match r with
  | .state o => objects.contains o
  | _ => true

/-- The binding's actual selection and range base use only held state. -/
def selectionHeldB (store : Store) (objects : List ObjId) (act : ActId) (x : String) : Bool :=
  match store.root? (.binding act x) with
  | some held =>
    match held.targets with
    | some ts =>
      ts.all (fun q => stateHeldB objects q.root) &&
        (match held.base with
         | some q => stateHeldB objects q.root
         | none => true)
    | none => true
  | none => true

/-- What `StateRootsHeld` reads of one frame. With `validOnly` false the
holders the analysis has invalidated are read too. -/
def frameHeldB (b : Body T) (a : AState T) (validOnly : Bool) (store : Store)
    (objects : List ObjId) (f : Frame Pt) : Bool :=
  let held := selectionHeldB store objects f.act
  f.dests.all (fun d => stateHeldB objects d.root) &&
  a.holders.all (fun h => (validOnly && h.invalid.isSome) || held h.name) &&
  b.params.zipIdx.all fun (p, i) =>
    match p with
    | (x, _, .ref) => (!b.inRow x || held (entryName x)) && held (tempName "arg" i)
    | _ => true

/-- The analysis states on entry to each function's nodes. -/
def entries (tc : TypeCells T) (L : Lowered) : List (List (Option (AState T))) :=
  L.prog.zipIdx.map fun (b, i) => (analyzeBody tc (L.pr i) b).pass.ins

def heldAt (L : Lowered) (ins : List (List (Option (AState T)))) (validOnly : Bool)
    (m : Machine Pt) : Bool :=
  m.ended.isSome || m.strands.all fun st =>
    st.frames.all fun f =>
      match L.prog[f.point.1]?, (ins.getD f.point.1 []).getD f.point.2 none with
      | some b, some a => frameHeldB b a validOnly m.store st.holding f
      | _, _ => true

/-- Whether every machine of every interleaving, to the walk's depth, passes. -/
def heldEverywhere (tc : TypeCells T) (L : Lowered) (validOnly : Bool := true) : Bool :=
  let ins := entries tc L
  walk L env (heldAt L ins validOnly) (fun _ _ => ()) (fun _ _ => true) 60 () (Machine.start L)

/-! ## The programs of #1071 -/

#guard heldEverywhere cells firstAtomic
#guard heldEverywhere cells statementInLoop
#guard heldEverywhere cells branchAndLoopInBlock
#guard heldEverywhere statusCells (outsideBlock true ordinary)
#guard heldEverywhere statusCells (outsideBlock false ordinary)
#guard heldEverywhere statusCells (withCallee (interference true) ordinary)

/-! ## A stale selection is not read

After its statement ends, `outsideBlock`'s `r` still names the state in the
store while the strand holds nothing. The analysis has invalidated it, so the
reading, which skips it, passes, and the reading that does not skip it fails. -/

#guard !heldEverywhere statusCells (outsideBlock true ordinary) (validOnly := false)

/-! ## A state reference passed to a callee

The caller's statement holds the object while the callee runs, so the
callee's entry copy and prepared argument and the caller's waiting frame select
a held state. -/

def reader : Body T :=
  { params := [("p", "u64", .ref)], row := [rowReads "p"],
    nodes := [nd [.read (via "p")] [1], nd [retUnit] []] }

/-- The caller passes its statement's binding, or a holder formed from it. -/
def passState (viaHolder : Bool) : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("v", "u64", .ref), ("r", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.formRef "r" (via "v")] [3],
      nd [.call 1 [.ref (via (if viaHolder then "r" else "v"))] [] none false] [4],
      nd [.atomicEnd "v"] [5],
      nd [.scopeExit [["v"]]] [6],
      nd [.scopeExit [["r", "h"]]] [7],
      nd [retStatus 0] []] },
  reader] }

#guard [false, true].all fun b => statics cells (passState b) && realized cells (passState b)
#guard [false, true].all fun b => heldEverywhere cells (passState b)

/-- The callee's frame sits above the caller's in the waiting frame check:
changing the strand's holding or the object a selection names is refused. -/
def tampered (L : Lowered) (pt : Pt) (change : Strand Pt → Strand Pt) : Bool :=
  let ins := entries cells L
  (untilPoint L pt 30 (Machine.start L)).any fun m =>
    heldAt L ins true m && !(heldAt L ins true
      { m with strands := m.strands.map fun st => if st.id == [] then change st else st })

#guard tampered (passState true) (1, 0) fun st => { st with holding := [] }
#guard tampered (passState true) (1, 0) fun st => { st with holding := [([0], 0)] }
#guard tampered (passState false) (1, 0) fun st => { st with holding := [] }

/-! ## A self transfer that passes a state reference on -/

/-- The callee passes its reference parameter on in a self tail call, so a
prepared argument and the entry copy select the state of the caller's
statement. -/
def selfPass : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("v", "u64", .ref), ("total", "u64", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.call 1 [.own (lit (bool true)), .ref (via "v")] [] (some "total") false] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h", "total"]]] [6],
      nd [retStatus 0] []] },
  { params := [("more", "bool", .own), ("p", "u64", .ref)],
    locals := [("seen", "u64", .own)], result := some "u64", row := [rowReads "p"],
    nodes := [
      nd [.branch (B "more")] [1, 3],
      nd [.call 1 [.own (lit (bool false)), .ref (via "p")] [] none true,
        .scopeExit [["more", "p"]]] [2],
      nd [.transfer 1 2] [],
      nd [.init "seen" (.leaf (bare (via "p")))] [4],
      nd [.scopeExit [["more", "p"]]] [5],
      nd [.ret (some (.leaf (bare (B "seen")))) none] []] }] }

#guard statics cells selfPass && realized cells selfPass
#guard heldEverywhere cells selfPass

/-! ## The base of an empty range -/

/-- The range over the state has no element, and still selects its base. -/
def emptyRange : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Slots<u64>>", .own), ("v", "Slots<u64>", .ref),
        ("view", "Range<u64>", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (full [u 1, u 2]))) "Slots<u64>"] [1],
        nd [.atomicBegin "v" (B "h") {}] [2],
        nd [.formRange "view" (via "v") 0 0] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h", "view"]]] [6],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 0), (0, .leLen 0 (via "v")), (0, .leLen 0 ⟨.state "v", []⟩)] }

#guard statics cells emptyRange && realized cells emptyRange
#guard heldEverywhere cells emptyRange
#guard (untilPoint emptyRange (0, 3) 30 (Machine.start emptyRange)).any fun m =>
  (m.store.root? (.binding ([], 0) "view")).any fun held =>
    held.targets == some [] && held.base.isSome
-- With nothing held the reading refuses, though the range selects no element.
#guard tampered emptyRange (0, 3) fun st => { st with holding := [] }

/-! ## A join the analysis keeps an extra state alternative at

Both arms give `r` a target. The second predecessor of node 5 has no path
from the entry, but the analysis keeps its state alternative at the join:
the valid `r` can name the state of `v`, while the run selects the local
`x` and the strand holds nothing. The reading is of the actual selection,
so it holds here, and the alternative alone would not tie the holder to an
open statement. -/

def extraTarget : Lowered := { prog := [{
  locals := [("h", "Shared", .own), ("x", "u64", .own), ("v", "u64", .ref), ("r", "u64", .ref)],
  nodes := [
    nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
    nd [.init "x" (.leaf (lit (u 1))), .formRef "r" (B "x")] [5],
    nd [.share "h" (.leaf (lit (u 0))) "u64"] [3],
    nd [.atomicBegin "v" (B "h") {}] [4],
    nd [.init "x" (.leaf (lit (u 1))), .formRef "r" (via "v")] [5],
    nd [.scopeExit [["r", "x", "h"]]] [6],
    nd [retStatus 0] []] }] }

#guard statics cells extraTarget && realized cells extraTarget
#guard heldEverywhere cells extraTarget
-- The analysis keeps `r` valid at node 5 with the state alternative.
#guard (show Option Bool from do
  let b ← extraTarget.prog[0]?
  let a ← ((analyzeBody cells (extraTarget.pr 0) b).pass.ins[5]?).bind id
  let h ← a.holders.find? (·.name == "r")
  return h.invalid.isNone && h.targets.any (fun l => l.root == .state "v")) == some true
-- The run reaches node 5 holding nothing, with `r` selecting `x`.
#guard (untilPoint extraTarget (0, 5) 30 (Machine.start extraTarget)).any fun m =>
  (m.strand? []).any fun st => st.holding.isEmpty &&
    m.store.root? (.binding ([], 0) "r") == some (.ref (Place.binding ([], 0) "x"))

/-! ## Where a frame's state selections come from (#1628)

The third part of the proof shows that each state a frame's valid holder or
argument temporary selects is the state of the statement open at the frame's
node, which the strand holds, or a state the last recorded binding of one of
the frame's entry targets selects (`FrameStateOrigins` of
`OwnProofs/StateOrigins.lean`, which `originsB` reads as `ExitFacts.originsAt`).
Its induction keeps more: the holder has a target rooted at the open
statement's binding, and a valid statement binding stands only where its
statement is open (`trackedB` reads as `ExitFacts.trackedAt`). Both readings
are checked here on every interleaving, with a reading of the states a callee's
entry records select against its caller's (`chainEverywhere`) and a callee that
starts a strand and waits at a join (`joinInCallee`). -/

/-- The objects whose state a reference uses: its targets, its range base
and the key sets it depends on (`ExitFacts.UsesState`). -/
def statesOf (ts : List Place) (support : RefSupport) : List ObjId :=
  (ts.map (·.root) ++ support.places.map (·.root)).filterMap fun
    | .state o => some o
    | _ => none

/-- The objects whose state a binding of the activation selects. -/
def bindingStates (store : Store) (act : ActId) (x : String) : List ObjId :=
  match store.root? (.binding act x) with
  | some held =>
    match held.targets with
    | some ts => statesOf ts held.support
    | none => []
  | none => []

/-- The objects the last recorded binding of each entry target of the
activation selects, whatever parameter's name it carries
(`ExitFacts.entryRecords`). In these programs only a reference parameter's
entry target is ever bound, so the body is not read. -/
def entryStates (trace : History) (act : ActId) (_b : Body T) : List ObjId :=
  let names := trace.toList.filterMap fun e =>
    match e.kind with
    | .refBind (.binding a x) _ _ => if a == act && x.startsWith "$in" then some x else none
    | _ => none
  names.eraseDups.flatMap fun x =>
    match lastBind trace (.binding act x) with
    | some (_, ts, base) => statesOf ts base
    | none => []

def labelAt (b : Body T) (j : Nat) : Option (Option String) := (b.opensOnEntry[j]?).bind id

/-- What the statement of the third part reads of one frame. Each origin can
be left out, and with `validOnly` false the invalidated holders are read too. -/
def originsB (b : Body T) (a : AState T) (j : Nat) (store : Store) (trace : History)
    (holding : List ObjId) (f : Frame Pt) (useLabel useEntry validOnly : Bool) : Bool :=
  let isOpen := match labelAt b j with
    | some (some _) => useLabel
    | _ => false
  let entry := if useEntry then entryStates trace f.act b else []
  let origin := fun o => (isOpen && holding.contains o) || entry.contains o
  (a.holders.all fun h => (validOnly && h.invalid.isSome) || (bindingStates store f.act h.name).all origin) &&
  (List.range b.params.length).all fun i => (bindingStates store f.act (tempName "arg" i)).all origin

def originsAt (L : Lowered) (ins : List (List (Option (AState T)))) (useLabel useEntry validOnly : Bool)
    (m : Machine Pt) : Bool :=
  m.ended.isSome || m.strands.all fun st =>
    st.frames.all fun f =>
      match L.prog[f.point.1]?, (ins.getD f.point.1 []).getD f.point.2 none with
      | some b, some a => originsB b a f.point.2 m.store m.trace st.holding f useLabel useEntry validOnly
      | _, _ => true

def originsEverywhere (tc : TypeCells T) (L : Lowered)
    (useLabel useEntry validOnly : Bool := true) : Bool :=
  let ins := entries tc L
  walk L env (originsAt L ins useLabel useEntry validOnly) (fun _ _ => ()) (fun _ _ => true) 60 ()
    (Machine.start L)

/-- What the induction keeps at a frame of a running or waiting-at-begin
strand (`ExitFacts.trackedAt`): a state selection not from an entry target is
held and reached through a target rooted at the binding `binder` names, the
state an argument temporary selects is the open statement's or an entry
target's, and a valid statement binding stands where its statement is open. -/
def trackedB (b : Body T) (a : AState T) (j : Nat) (store : Store) (trace : History)
    (holding : List ObjId) (f : Frame Pt) (binder : ObjId → Option String)
    (bindingRoot : String → SRoot := .state) : Bool :=
  let entry := entryStates trace f.act b
  let opened := match labelAt b j with
    | some (some _) => true
    | _ => false
  (a.holders.all fun h => h.invalid.isSome ||
    (bindingStates store f.act h.name).all fun o =>
      entry.contains o ||
        match binder o with
        | some x => holding.contains o &&
            (h.targets.any (·.root == .state x) || h.dependencies.any (·.selector.root == .state x))
        | none => false) &&
  (List.range b.params.length).all (fun i =>
    (bindingStates store f.act (tempName "arg" i)).all fun o =>
      (opened && holding.contains o) || entry.contains o) &&
  b.atomicBinders.all fun x =>
    a.holders.all fun h => h.name != x || h.invalid.isSome ||
      (labelAt b j == some (some x) && h.targets.any (·.root == bindingRoot x))

/-- With `byStore` the binding is any statement binding the store has naming
the object, instead of the binding of the statement open at the node. A
`bindingRoot` other than the binding's state reads the targets a valid
statement binding must have at the wrong root. -/
def trackedAt (L : Lowered) (ins : List (List (Option (AState T)))) (byStore : Bool)
    (bindingRoot : String → SRoot) (m : Machine Pt) : Bool :=
  m.ended.isSome || m.strands.all fun st =>
    (match st.mode with
     | .run | .atomic .. => false
     | _ => true) ||
    st.frames.all fun f =>
      match L.prog[f.point.1]?, (ins.getD f.point.1 []).getD f.point.2 none with
      | some b, some a =>
        let binder : ObjId → Option String :=
          if byStore then fun o => b.atomicBinders.find? fun x =>
              m.store.root? (.binding f.act x) == some (.ref ⟨.state o, []⟩)
          else fun _ => match labelAt b f.point.2 with
            | some (some x) => some x
            | _ => none
        trackedB b a f.point.2 m.store m.trace st.holding f binder bindingRoot
      | _, _ => true

def trackedEverywhere (tc : TypeCells T) (L : Lowered) (byStore : Bool := false)
    (bindingRoot : String → SRoot := .state) : Bool :=
  let ins := entries tc L
  walk L env (trackedAt L ins byStore bindingRoot) (fun _ _ => ()) (fun _ _ => true) 60 ()
    (Machine.start L)

#guard originsEverywhere cells firstAtomic && trackedEverywhere cells firstAtomic
#guard originsEverywhere cells statementInLoop && trackedEverywhere cells statementInLoop
#guard originsEverywhere cells branchAndLoopInBlock && trackedEverywhere cells branchAndLoopInBlock
#guard [true, false].all fun w => originsEverywhere statusCells (outsideBlock w ordinary) &&
  trackedEverywhere statusCells (outsideBlock w ordinary)
#guard originsEverywhere statusCells (withCallee (interference true) ordinary) &&
  trackedEverywhere statusCells (withCallee (interference true) ordinary)
#guard [false, true].all fun b => originsEverywhere cells (passState b) && trackedEverywhere cells (passState b)
#guard originsEverywhere cells selfPass && trackedEverywhere cells selfPass
#guard originsEverywhere cells emptyRange && trackedEverywhere cells emptyRange
#guard originsEverywhere cells extraTarget && trackedEverywhere cells extraTarget

-- Each origin is needed: the open statement inside a statement, an entry
-- target in a callee and in a self transfer, and the reading skips the
-- holders the analysis has invalidated.
#guard !originsEverywhere cells firstAtomic (useLabel := false)
#guard !originsEverywhere cells (passState true) (useEntry := false)
#guard !originsEverywhere cells selfPass (useEntry := false)
#guard !originsEverywhere statusCells (outsideBlock true ordinary) (validOnly := false)
-- A valid statement binding's target is rooted at the binding's state: read
-- at the parameter root of the same name, the statement's own binding fails.
#guard !trackedEverywhere cells firstAtomic (bindingRoot := .refParam)

/-! ## Two statements on one object

After the first statement ends, its binding still names the object in the
store, and the second statement's binding names it too. The binding a
holder's target must be rooted at is the open statement's, given by the
node's label: taking it from the store instead finds the first one. -/

def twoStatements : Lowered := { prog := [{
  locals := [("h", "Shared", .own), ("v", "u64", .ref), ("w", "u64", .ref), ("r", "u64", .ref),
    ("q", "u64", .ref)],
  nodes := [
    nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
    nd [.atomicBegin "v" (B "h") {}] [2],
    nd [.formRef "r" (via "v")] [3],
    nd [.atomicEnd "v"] [4],
    nd [.scopeExit [["v"]]] [5],
    nd [.atomicBegin "w" (B "h") {}] [6],
    nd [.formRef "q" (via "w")] [7],
    nd [.atomicEnd "w"] [8],
    nd [.scopeExit [["w"]]] [9],
    nd [.scopeExit [["r", "q", "h"]]] [10],
    nd [retStatus 0] []] }] }

#guard statics cells twoStatements && realized cells twoStatements
#guard heldEverywhere cells twoStatements
#guard originsEverywhere cells twoStatements && trackedEverywhere cells twoStatements
#guard !trackedEverywhere cells twoStatements (byStore := true)
-- Inside the second statement both bindings name the object the strand holds.
#guard (untilPoint twoStatements (0, 7) 30 (Machine.start twoStatements)).any fun m =>
  (m.strand? []).any fun st => !st.holding.isEmpty &&
    m.store.root? (.binding ([], 0) "v") == m.store.root? (.binding ([], 0) "w") &&
    (m.store.root? (.binding ([], 0) "w")).isSome

/-! ## A callee's entry states have its caller's origins

The row that calls gives the callee's entry targets the states the call's
reference arguments select. The reading takes each callee frame and the
caller frame it sits on: every state the callee's entry records select is the
state of the statement open at the caller's resume point, which the strand
holds, or a state the caller's own entry records select. Without the open
statement's origin it fails on a program that passes a state reference down a
call. -/

def chainAt (L : Lowered) (useLabel : Bool) (m : Machine Pt) : Bool :=
  m.ended.isSome || m.strands.all fun st =>
    (st.frames.zip (st.frames.drop 1)).all fun (g, f) =>
      match L.prog[g.point.1]?, L.prog[f.point.1]? with
      | some bg, some bf =>
        let opened := match labelAt bf f.point.2 with
          | some (some _) => useLabel
          | _ => false
        let callerEntry := entryStates m.trace f.act bf
        (entryStates m.trace g.act bg).all fun o =>
          (opened && st.holding.contains o) || callerEntry.contains o
      | _, _ => true

def chainEverywhere (L : Lowered) (useLabel : Bool := true) : Bool :=
  walk L env (chainAt L useLabel) (fun _ _ => ()) (fun _ _ => true) 60 () (Machine.start L)

#guard [false, true].all fun b => chainEverywhere (passState b)
#guard chainEverywhere selfPass
#guard chainEverywhere (withCallee (interference true) ordinary)
-- Without the open statement the callee's entry state has no origin.
#guard !chainEverywhere (passState false) (useLabel := false)
#guard !chainEverywhere selfPass (useLabel := false)

/-! ## A callee that starts a strand and waits for it

The callee's strand waits at a join while its reference parameter selects the
state of the caller's statement, and its frame stays at the join node. The
reading of its states at that point has only the entry target to rely on. -/

/-- The callee starts `echo` and joins it, with or without a result binding,
and then reads its reference parameter. -/
def joinCallee (one : Bool) : Body T :=
  { params := [("p", "u64", .ref)], locals := [("c", "u64", .own)], row := [rowReads "p"],
    nodes :=
      if one then [
        nd [.start 2 [lit (u 3)] (some "c")] [1],
        nd [.joinOne "c"] [2],
        nd [.read (via "p")] [3],
        nd [.scopeExit [["c"]]] [4],
        nd [retUnit] []]
      else [
        nd [.start 2 [lit (u 3)] none] [1],
        nd [.join] [2],
        nd [.read (via "p")] [3],
        nd [retUnit] []] }

def joinInCallee (one : Bool) : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.call 1 [.ref (via "v")] [] none false] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h"]]] [6],
      nd [retStatus 0] []] },
  joinCallee one, echo] }

#guard [false, true].all fun b => statics cells (joinInCallee b) && realized cells (joinInCallee b)
#guard [false, true].all fun b => heldEverywhere cells (joinInCallee b)
#guard [false, true].all fun b => originsEverywhere cells (joinInCallee b) &&
  trackedEverywhere cells (joinInCallee b) && chainEverywhere (joinInCallee b)
-- The callee's strand waits at the join with the reference parameter valid.
#guard [false, true].all fun b =>
  ((untilPoint (joinInCallee b) (1, 1) 30 (Machine.start (joinInCallee b))).bind
    fun m => stepBy (joinInCallee b) env m []).any fun m =>
  (m.strand? []).any fun st => !st.holding.isEmpty && st.frames.length == 2 &&
    st.frames.head?.any (·.point == (1, 1)) &&
    (match st.mode with | .joining .. => true | _ => false)
-- Without the entry target the waiting callee's state has no origin.
#guard !originsEverywhere cells (joinInCallee true) (useEntry := false)

/-! ## The states a frame names (#1625)

The last part of the proof shows that a strand holds each object whose state
one of its frames names, by an entry record or by a destination it saves for
its return, and that a frame below it has an open statement (`NamesHeld` of
`OwnProofs/StateHeld.lean`). An in-place update of the state saves such a
destination in a callee that has no reference parameter, so its frame alone
reads what the entry records of the programs above cannot. -/

/-- The objects whose state the frame names: its entry records' and its saved
destinations'. -/
def namedStates (trace : History) (b : Body T) (f : Frame Pt) : List ObjId :=
  entryStates trace f.act b ++ statesOf f.dests ⟨none, []⟩

/-- Whether a statement is open at the frame's point. -/
def openedB (L : Lowered) (f : Frame Pt) : Bool :=
  match (L.prog[f.point.1]?).bind fun b => labelAt b f.point.2 with
  | some (some _) => true
  | _ => false

/-- What the induction keeps at one frame over the frames below it. -/
def namesHeldB (L : Lowered) (trace : History) (holding : List ObjId) (f : Frame Pt)
    (rest : List (Frame Pt)) : Bool :=
  match L.prog[f.point.1]? with
  | some b => (namedStates trace b f).all fun o => holding.contains o && rest.any (openedB L)
  | none => false

def stackNamesHeld (L : Lowered) (trace : History) (holding : List ObjId) : List (Frame Pt) → Bool
  | [] => true
  | f :: rest => namesHeldB L trace holding f rest && stackNamesHeld L trace holding rest

def namesHeldEverywhere (L : Lowered) : Bool :=
  walk L env (fun m => m.ended.isSome || m.strands.all fun st => stackNamesHeld L m.trace st.holding st.frames)
    (fun _ _ => ()) (fun _ _ => true) 60 () (Machine.start L)

/-- The statement updates the first field of the state through a callee that
returns its one value argument. -/
def updateState : Lowered := { prog := [
  { locals := [("h", "Shared<Outer>", .own), ("v", "Outer", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.update (via "v" [.field 0]) 1 [] []] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h"]]] [6],
      nd [retStatus 0] []] },
  { params := [("old", "Inner", .own)], result := some "Inner",
    nodes := [nd [.ret (some (.leaf (mv (B "old")))) none] []] }] }

#guard statics cells updateState && realized cells updateState
#guard heldEverywhere cells updateState
#guard originsEverywhere cells updateState && trackedEverywhere cells updateState

/-- Reads the callee's frame, with the frames below it, at the callee's first
point. -/
def atCallee (L : Lowered) (read : Machine Pt → Strand Pt → Frame Pt → List (Frame Pt) → Bool) : Bool :=
  (untilPoint L (1, 0) 30 (Machine.start L)).any fun m => (m.strand? []).any fun st =>
    match st.frames with
    | f :: rest => read m st f rest
    | [] => false

/-- The reading of `StateRootsHeld` at the callee's frame alone. -/
def calleeHeld (L : Lowered) (holding : Strand Pt → List ObjId) : Bool :=
  atCallee L fun m st f _ =>
    match L.prog[1]?, ((entries cells L).getD 1 []).getD 0 none with
    | some b, some a => frameHeldB b a true m.store (holding st) f
    | _, _ => false

-- The callee's frame saves a destination in the state the strand holds, and
-- has no entry record.
#guard atCallee updateState fun m st f _ =>
  (match st.holding with
   | [o] => statesOf f.dests ⟨none, []⟩ == [o]
   | _ => false) &&
  (updateState.prog[1]?).any fun b => (entryStates m.trace f.act b).isEmpty
-- That destination needs the holding: read at the callee's frame alone.
#guard calleeHeld updateState (·.holding)
#guard !calleeHeld updateState fun _ => []

#guard namesHeldEverywhere firstAtomic && namesHeldEverywhere statementInLoop
#guard namesHeldEverywhere branchAndLoopInBlock && namesHeldEverywhere extraTarget
#guard [true, false].all fun w => namesHeldEverywhere (outsideBlock w ordinary)
#guard namesHeldEverywhere (withCallee (interference true) ordinary)
#guard [false, true].all fun b => namesHeldEverywhere (passState b)
#guard namesHeldEverywhere selfPass && namesHeldEverywhere emptyRange && namesHeldEverywhere twoStatements
#guard [false, true].all fun b => namesHeldEverywhere (joinInCallee b)
#guard namesHeldEverywhere updateState

-- Both halves are needed at the callee's frame: the holding, and an open
-- statement below it, which a caller past its statement's end does not have.
#guard [updateState, passState true].all fun L => atCallee L fun m st f rest =>
  namesHeldB L m.trace st.holding f rest &&
  !namesHeldB L m.trace [] f rest &&
  !namesHeldB L m.trace st.holding f (rest.map fun g => { g with point := (0, 5) })

end OwnFixture.StateRootsHeld
