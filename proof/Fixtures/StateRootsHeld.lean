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
statement again and that select the base of an empty range. The reading
skips a holder the analysis has invalidated, since the store keeps such a
holder's old selection until its scope exits: the first control below reads
that selection and finds it unheld, and the others change the strand's
holding or an actual selection and find the reading refuse.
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

/-! ## Which targets the analysis keeps for a state selection (#1627)

`OwnProofs/ExitRoots.lean` proves that, whatever root a valid holder's
actual selection reaches, the analysis keeps a target compatible with it. For
a shared state those are the state itself and a reference parameter, which a
caller may have passed a state reference to. The reading below asks it of
every frame at every machine. A strand that waits at a join or an atomic
header is read at the point where it resumes, as the proof reads it: its row
has already run. -/

/-- The actual selection of the binding, range base included, names a state. -/
def selectsStateB (store : Store) (act : ActId) (x : String) : Bool :=
  let isState : Root → Bool := fun r => match r with | .state _ => true | _ => false
  match store.root? (.binding act x) with
  | some held =>
    (match held.targets with
     | some ts => ts.any (fun q => isState q.root)
     | none => false) ||
      (match held.base with
       | some q => isState q.root
       | none => false)
  | none => false

/-- A target that can stand for a selection of state: the state, if
`allowState`, or a reference parameter, if `allowParam`. -/
def standsForStateB (allowState allowParam : Bool) : SRoot → Bool
  | .state _ => allowState
  | .refParam _ => allowParam
  | _ => false

/-- Every valid holder of the analysis state whose selection names a state has
a target that stands for one. -/
def frameTrackedB (a : AState T) (allowState allowParam : Bool) (store : Store)
    (f : Frame Pt) : Bool :=
  a.holders.all fun h =>
    h.invalid.isSome || !selectsStateB store f.act h.name ||
      h.targets.any fun l => standsForStateB allowState allowParam l.root

/-- The frames of a strand, the top one at the point a waiting strand goes on at. -/
def resumed (st : Strand Pt) : List (Frame Pt) :=
  match st.mode, st.frames with
  | .joining _ _ p, f :: rest => { f with point := p } :: rest
  | .atomic _ _ _ p, f :: rest => { f with point := p } :: rest
  | _, fs => fs

def trackedAt (L : Lowered) (ins : List (List (Option (AState T)))) (allowState allowParam : Bool)
    (m : Machine Pt) : Bool :=
  m.ended.isSome || m.strands.all fun st =>
    (resumed st).all fun f =>
      match L.prog[f.point.1]?, (ins.getD f.point.1 []).getD f.point.2 none with
      | some _, some a => frameTrackedB a allowState allowParam m.store f
      | _, _ => true

/-- Whether every machine of every interleaving, to the walk's depth, passes. -/
def trackedEverywhere (tc : TypeCells T) (L : Lowered) (allowState : Bool := true)
    (allowParam : Bool := true) : Bool :=
  let ins := entries tc L
  walk L env (trackedAt L ins allowState allowParam) (fun _ _ => ()) (fun _ _ => true) 60 ()
    (Machine.start L)

/-! ## The programs of #1071 -/

#guard heldEverywhere cells firstAtomic
#guard heldEverywhere cells statementInLoop
#guard heldEverywhere cells branchAndLoopInBlock
#guard heldEverywhere statusCells (outsideBlock true ordinary)
#guard heldEverywhere statusCells (outsideBlock false ordinary)
#guard heldEverywhere statusCells (withCallee (interference true) ordinary)

#guard trackedEverywhere cells firstAtomic
#guard trackedEverywhere cells statementInLoop
#guard trackedEverywhere cells branchAndLoopInBlock
#guard trackedEverywhere statusCells (outsideBlock true ordinary)
#guard trackedEverywhere statusCells (outsideBlock false ordinary)
#guard trackedEverywhere statusCells (withCallee (interference true) ordinary)
-- The atomic statement's own holder keeps a state target and no reference
-- parameter's.
#guard !trackedEverywhere cells firstAtomic (allowState := false)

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
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.formRef "r" (via "v")] [3],
      nd [.call 1 [.ref (via (if viaHolder then "r" else "v"))] [] none false] [4],
      nd [.atomicEnd "v"] [5],
      nd [.scopeExit [["v"]]] [6],
      nd [.scopeExit [["r", "h"]]] [7],
      nd [retStatus 0] []] },
  reader] }

#guard [false, true].all fun b => statics cells (passState b) && realized cells (passState b)
#guard [false, true].all fun b => heldEverywhere cells (passState b)
#guard [false, true].all fun b => trackedEverywhere cells (passState b)
-- The callee's reference parameter names the caller's state, and the analysis
-- keeps only its own entry target for it: no state alternative.
#guard !trackedEverywhere cells (passState false) (allowParam := false)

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
      nd [.atomicBegin "v" (B "h") []] [2],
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
#guard trackedEverywhere cells selfPass

/-! ## The base of an empty range -/

/-- The range over the state has no element, and still selects its base. -/
def emptyRange : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Slots<u64>>", .own), ("v", "Slots<u64>", .ref),
        ("view", "Range<u64>", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (full [u 1, u 2]))) "Slots<u64>"] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.formRange "view" (via "v") 0 0] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h", "view"]]] [6],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 0), (0, .leLen 0 (via "v")), (0, .leLen 0 ⟨.state "v", []⟩)] }

#guard statics cells emptyRange && realized cells emptyRange
#guard heldEverywhere cells emptyRange
#guard trackedEverywhere cells emptyRange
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
    nd [.atomicBegin "v" (B "h") []] [4],
    nd [.init "x" (.leaf (lit (u 1))), .formRef "r" (via "v")] [5],
    nd [.scopeExit [["r", "x", "h"]]] [6],
    nd [retStatus 0] []] }] }

#guard statics cells extraTarget && realized cells extraTarget
#guard heldEverywhere cells extraTarget
#guard trackedEverywhere cells extraTarget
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

end OwnFixture.StateRootsHeld
