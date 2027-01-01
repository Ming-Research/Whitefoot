import Fixtures.OwnershipAtomicRealizes
import Fixtures.OwnershipAtomicTesting

/-!
# Scope exit and the state of an atomic statement (#1071)

Regressions for ScopeExitStepAgrees on the executable model.
No constant, patch, symbol assignment or positive proof answer is supplied.
The raw executions are checked apart from realization and from agreement
at the chosen step. In particular they keep executions that have a frame
finding.
-/

namespace OwnFixture.ScopeExitResearch

open Kernel

def env : Env := ({} : Env).unordered

def steps (L : Lowered) : Machine Pt → List StrandId → Option (Machine Pt)
  | m, [] => some m
  | m, s :: ss => (stepBy L env m s).bind fun n => steps L n ss

def atStep (L : Lowered) (ss : List StrandId) : Option (Machine Pt) :=
  steps L (Machine.start L) ss

def agrees (tc : TypeCells T) (L : Lowered) (m : Machine Pt) (st : Strand Pt) : Bool :=
  (stackChecksWith tc L [] m st.frames st.frames [] (pendingPlaces st.pending) none).isEmpty

def shares (tc : TypeCells T) (L : Lowered) (m : Machine Pt) (st : Strand Pt) : Bool :=
  st.frames.all fun f =>
    match nodeAt? tc L.prog L.pr f.point.1 f.point.2 with
    | some (c, a, _) =>
      targetsShared tc Sym.own m.store (stackRootTy L.prog { node := fun p => some p } st.frames m.store)
        c.body f.act (fun _ => none) a
    | none => false

def source (tc : TypeCells T) (L : Lowered) (m : Machine Pt) : Bool :=
  m.record && m.ended.isNone && m.strands.all fun st => agrees tc L m st && shares tc L m st

def exits (L : Lowered) (m : Machine Pt) (s : StrandId) (pt : Pt) : Bool :=
  match m.strand? s with
  | some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      f.point == pt &&
        match execRow st.reach (Code.rowAt L f.point f.act) m.store [] with
        | .ok _ _ (.scopeExit ..) => true
        | _ => false
    | _, _, _ => false
  | none => false

def statics (tc : TypeCells T) (L : Lowered) : Bool :=
  staticPremises tc L.pr L.prog && noReboundHolders tc L.pr L.prog &&
    constantsHeld tc L.prog (Machine.start L : Machine Pt).store && L.insAgree

/-- `statics` but the typing of events (`callsTyped`). -/
def staticsBesideTyping (tc : TypeCells T) (L : Lowered) : Bool :=
  accepted tc L.pr L.prog && programFormed tc L.pr L.prog && programArgsApart tc L.pr L.prog &&
    tailArgsFromParams tc L.pr L.prog && rowsCover tc L.pr L.prog && writesFromRows L.prog &&
    refArgsApart tc L.pr L.prog && namesFormed L.prog &&
    entryHasNoParameter L.prog && noReboundHolders tc L.pr L.prog &&
    constantsHeld tc L.prog (Machine.start L : Machine Pt).store && L.insAgree

/-- Check the rows independently of the static premises, using the same
analysis at each visit to a node across interleavings. -/
def realized (tc : TypeCells T) (L : Lowered) : Bool :=
  let ins := L.prog.zipIdx.map fun (b, i) => (analyzeBody tc (L.pr i) b).pass.ins
  walk L env (fun m => envFree L m && m.record &&
    realizedAt L tc L.prog L.pr { node := fun p => some p } Sym.own (fun fn _ => ins.getD fn []) m)
    (Created.next L tc L.prog { node := fun p => some p }) (fun a _ => a.ok) 40
    (Created.start L tc L.prog { node := fun p => some p }) (Machine.start L)

/-- Whether the row the root strand's first frame is about to run fails the
check of the open state at the row's exit (`openStateFit`). -/
def stateUnfit (tc : TypeCells T) (L : Lowered) (m : Machine Pt) : Bool :=
  (m.strand? []).any fun st => st.frames.head?.any fun f =>
    match nodeAt? tc L.prog L.pr f.point.1 f.point.2,
      execRow st.reach (Code.rowAt L f.point f.act) m.store [] with
    | some (c, _, node), .ok store _ ctl => !openStateFit c m.store store f.act node ctl
    | _, _ => false

/-! ## A store to the whole state -/

def storeState (v : Owned) : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("x", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "x" (B "h") {}] [2],
      nd [.assign (via "x") (.leaf (lit v)), .scopeExit []] [3],
      nd [.atomicEnd "x"] [4],
      nd [.scopeExit [["x"]]] [5],
      nd [.scopeExit [["h"]]] [6],
      nd [retStatus 0] []] }] }

def storeResult (v : Owned) (ok : Bool) : Bool :=
  let L := storeState v
  (atStep L [[], [], []]).any fun m =>
    source cells L m && exits L m [] (0, 2) &&
      (stepBy L env m []).any fun n =>
        n.record && n.ended.isNone && refValid n.trace (.binding ([], 0) "x") &&
          n.store.root? (.state ([], 0)) == some (.owned v) &&
          (n.strand? []).any fun st => agrees cells L n st == ok &&
            (n.store.root? (.binding ([], 0) "x")).any fun h =>
              (L.prog[0]?).any fun b => heldFits (fun _ => false) cells n.store [] b "x" h == ok

#guard statics cells (storeState (u 1)) && realized cells (storeState (u 1))
#guard storeResult (u 1) true
-- Event typing refuses the empty record stored where `u64` is declared
-- (`srcTyped`), its one event so refused and the one static premise it
-- misses; `storeState (u 1)` is its typed twin.
#guard !callsTyped cells (storeState (strct [])).prog && staticsBesideTyping cells (storeState (strct [])) &&
  untypedEventsIn cells (storeState (strct [])) == [(0, 2, 0)]
-- The raw machine keeps the reference valid but the value fails heldFits.
#guard storeResult (strct []) false
-- Realization refuses the ill-shaped state at the row's exit. Restored,
-- waiting and pending-update controls are in `OwnershipState.lean`.
#guard !realized cells (storeState (strct []))
#guard [strct [], u 1].map (fun v => let L := storeState v;
  (atStep L [[], [], []]).any fun m => exits L m [] (0, 2) && stateUnfit cells L m) == [true, false]

/-! ## A callee enters an end solely by a backedge -/

/-- The shared state is a struct with a field so that a write to the whole
state is to a proper prefix of a held reference. All layout and release
cells keep their fixture definitions. -/
def statusCells : TypeCells T :=
  { cells with object := fun t => if t == "Shared" then some (.shared, "Status") else cells.object t }

def skippedEnd : Body T :=
  { locals := [("z", "Status", .ref)], nodes := [
      nd [] [3],
      nd [.atomicEnd "z"] [2],
      nd [.scopeExit [["z"]]] [4],
      nd [] [] (some 1),
      nd [.ret [] none] []] }

def writer (whole : Bool) : Body T :=
  { params := [("c", "Shared", .own)], locals := [("w", "Status", .ref)], results := ["unit"],
    nodes := [
      nd [.atomicBegin "w" (B "c") {}] [1],
      nd [if whole then .assign (via "w") (.leaf (lit (status 1)))
          else .assign (via "w" [.field 0]) (.leaf (lit (.int 8 false 1))), .scopeExit []] [2],
      nd [.atomicEnd "w"] [3],
      nd [.scopeExit [["w"]]] [4],
      nd [.scopeExit [["c"]]] [5],
      nd [retUnit] []] }

def interference (whole : Bool) : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("g", "Shared", .own), ("x", "Status", .ref), ("r", "u8", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (status 0))) "Status"] [1],
      nd [.handle "g" (B "h")] [2],
      nd [.atomicBegin "x" (B "h") {}] [3],
      nd [.formRef "r" (via "x" [.field 0])] [4],
      nd [.call 2 [] [] [] false] [5],
      nd [.start 1 [mv (B "g")] none] [6],
      nd [.join] [7],
      nd [.atomicEnd "x"] [8],
      nd [.scopeExit [["x"]]] [9],
      nd [.scopeExit [["r", "h", "g"]]] [10],
      nd [retStatus 0] []] },
  writer whole, skippedEnd] }

def parentRef : Root := .binding ([], 0) "r"

def rejectedGraph (L : Lowered) : Bool :=
  accepted statusCells L.pr L.prog && callsTyped statusCells L.prog &&
    !L.prog.all (·.atomicsClosed) && !programFormed statusCells L.pr L.prog

def beforeEnd (m : Machine Pt) : Bool :=
  (m.strand? []).any fun st => st.holding == [([], 0)] &&
    st.frames.head?.any fun f => f.point == (2, 1)

/-- Whether the root strand's frames disagree with the machine while each other
strand's agree. -/
def callerDisagrees (L : Lowered) (m : Machine Pt) : Bool :=
  m.record && m.ended.isNone && m.strands.all fun st => agrees statusCells L m st == (st.id != [])

/-- The callee's end completes the caller's statement: the strand holds the
object no more, and the caller's reference into the state ends with it
[SHARE-2], which the caller's code still has as valid. So the caller's frame
disagrees with the machine from this step on, before another strand writes the
state. -/
def endDropsHolding (L : Lowered) : Bool :=
  (atStep L (List.replicate 8 [])).any fun m =>
    beforeEnd m && source statusCells L m && (stepBy L env m []).any fun n =>
      (n.strand? []).any fun st => st.holding.isEmpty && callerDisagrees L n &&
        !refValid n.trace parentRef

/-- The started call then writes the state, the whole of it or the field alone
that the caller's reference is to. Neither write makes the caller's frame agree
again. -/
def otherStep (whole : Bool) : Bool :=
  let L := interference whole
  (atStep L (List.replicate 13 [] ++ [[0], [0]])).any fun m =>
    callerDisagrees L m && exits L m [0] (1, 1) && !refValid m.trace parentRef &&
      ((m.strand? []).any fun st => st.holding.isEmpty) &&
      ((m.strand? [0]).any fun st => st.holding == [([], 0)]) &&
      (stepBy L env m [0]).any fun n =>
        callerDisagrees L n && n.store.root? (.state ([], 0)) == some (.owned (status 1)) &&
          !refValid n.trace parentRef

#guard skippedEnd.opensOnEntry[1]? == some none
#guard skippedEnd.opensOnEntry[3]? == some (some none)
#guard !skippedEnd.atomicsClosed
#guard !skippedEnd.atomicsFormed
#guard rejectedGraph (interference true)
#guard endDropsHolding (interference true)
#guard otherStep true
#guard rejectedGraph (interference false)
#guard otherStep false

/-- Keep the start and the join outside the statement. The parent writes
the field the guard reads before the call. Let the child write as soon
as the callee has completed the wrong statement, while the caller waits. -/
def outsideBlock (whole : Bool) (callee : Body T) : Lowered :=
  let w := writer whole
  { prog := [
      { locals := [("h", "Shared", .own), ("g", "Shared", .own), ("x", "Status", .ref), ("r", "u8", .ref)],
        nodes := [
          nd [.share "h" (.leaf (lit (status 0))) "Status"] [1],
          nd [.handle "g" (B "h")] [2],
          nd [.start 1 [mv (B "g")] none] [3],
          nd [.atomicBegin "x" (B "h") {}] [4],
          nd [.assign (via "x" [.field 0]) (.leaf (lit (.int 8 false 2))), .scopeExit []] [5],
          nd [.formRef "r" (via "x" [.field 0])] [6],
          nd [.call 2 [] [] [] false] [7],
          nd [.atomicEnd "x"] [8],
          nd [.scopeExit [["x"]]] [9],
          nd [.join] [10],
          nd [.scopeExit [["r", "h", "g"]]] [11],
          nd [retStatus 0] []] },
      { w with nodes := w.nodes.set 0 (nd [.atomicBegin "w" (B "c") { guard := [via "w" [.field 0]] }] [1]) },
      callee], guards := [((1, "w"), nonzero)] }

def untilPoint (L : Lowered) (pt : Pt) : Nat → Machine Pt → Option (Machine Pt)
  | 0, _ => none
  | n + 1, m =>
    if ((m.strand? []).bind (·.frames.head?)).any (·.point == pt) then some m
    else (stepBy L env m []).bind (untilPoint L pt n)

def waitingCaller (whole : Bool) : Bool :=
  let L := outsideBlock whole skippedEnd
  (untilPoint L (2, 1) 18 (Machine.start L)).any fun before =>
    beforeEnd before && source statusCells L before &&
    (steps L before [[], [0], [0]]).any fun m =>
      callerDisagrees L m && exits L m [0] (1, 1) &&
      ((m.strand? []).any fun st =>
        st.holding.isEmpty && st.frames.map (·.point) == [(2, 2), (0, 7)]) &&
      (stepBy L env m [0]).any fun n =>
        callerDisagrees L n && !refValid n.trace parentRef

#guard rejectedGraph (outsideBlock true skippedEnd)
#guard waitingCaller true
#guard rejectedGraph (outsideBlock false skippedEnd)
#guard waitingCaller false

/-- The end's row fails the check of the state handed
back (`openStateFit`), which has no case for an end where the forward pass leaves no
statement open. -/
def endRefused (L : Lowered) : Bool :=
  let ins := L.prog.zipIdx.map fun (b, i) => (analyzeBody statusCells (L.pr i) b).pass.ins
  (untilPoint L (2, 1) 18 (Machine.start L)).any fun m =>
    beforeEnd m && source statusCells L m && stateUnfit statusCells L m &&
      !realizedAt L statusCells L.prog L.pr { node := fun p => some p } Sym.own (fun fn _ => ins.getD fn []) m

#guard [interference true, interference false, outsideBlock true skippedEnd,
  outsideBlock false skippedEnd].all endRefused

/-- With just the spurious end removed, the guard cannot take effect
while the caller still holds the state. -/
def ordinary : Body T := { skippedEnd with nodes := skippedEnd.nodes.set 1 (nd [] [2]) }

#guard statics statusCells (outsideBlock true ordinary)
#guard realized statusCells (outsideBlock true ordinary)
#guard (let L := outsideBlock true ordinary
        (untilPoint L (2, 1) 18 (Machine.start L)).any fun before =>
          (steps L before [[], [0]]).any fun m =>
            ((m.strand? []).any fun st => st.holding == [([], 0)]) &&
              (stepBy L env m [0]).isNone)

/-! ## Backedges and the forward pass -/

def unreachable : Body T := { skippedEnd with nodes := skippedEnd.nodes.set 0 (nd [] [4]) }

-- The begin alone also requires labels, even when the backedge itself
-- carries the closed state and the only begin is elsewhere in the body.
def beginOnly : Body T :=
  { ordinary with nodes := ordinary.nodes.set 4 (nd [.atomicBegin "z" (B "h") {}] []) }

def unlabelledSource : Body T :=
  { nodes := [nd [] [2], nd [.atomicBegin "z" (B "h") {}] [] (some 0), nd [] []] }

def noOutput : Body T := { nodes := [nd [.atomicEnd "z"] []] }

#guard ordinary.atomicsClosed
#guard !beginOnly.atomicsClosed
#guard unreachable.atomicsClosed
#guard unlabelledSource.atomicsClosed
#guard !noOutput.atomicsClosed
#guard [firstAtomic, statementInLoop, branchAndLoopInBlock].all fun L => L.prog.all (·.atomicsClosed)

/-! ## Further backedges

SHARE-2 and SHARE-3 pair each end with the begin of the same statement on
every path, and the selected closure check judges every backedge of a body
with an atomic event at its labelled source. -/

/-- Leave the statement and return into its block, so its end runs again
with none open. -/
def reenter : Body T := { nodes := [
  nd [.atomicBegin "z" (B "h") {}] [1],
  nd [] [2],
  nd [.atomicEnd "z"] [3],
  nd [] [] (some 1)] }

/-- Return from the block of a second statement into the block of the first. -/
def crossStatement : Body T := { nodes := [
  nd [.atomicBegin "a" (B "h") {}] [1],
  nd [.atomicEnd "a"] [2],
  nd [.atomicBegin "b" (B "h") {}] [3],
  nd [] [] (some 1)] }

/-- Return to the entry with a statement open. -/
def entryOpen : Body T := { nodes := [
  nd [] [1],
  nd [.atomicBegin "z" (B "h") {}] [2],
  nd [] [] (some 0)] }

def selfBegin : Body T := { nodes := [nd [] [1], nd [.atomicBegin "z" (B "h") {}] [] (some 1)] }

def selfEnd : Body T := { nodes := [nd [.atomicBegin "z" (B "h") {}] [1], nd [.atomicEnd "z"] [] (some 1)] }

/-- Two closed labels on one self loop after a completed statement. -/
def closedSelfLoop : Body T := { nodes := [
  nd [.atomicBegin "z" (B "h") {}] [1],
  nd [.atomicEnd "z"] [2],
  nd [] [] (some 2)] }

/-- A loop inside the block: two equal open labels. -/
def openLoop : Body T := { nodes := [
  nd [.atomicBegin "z" (B "h") {}] [1],
  nd [] [2],
  nd [] [3] (some 1),
  nd [.atomicEnd "z"] []] }

/-- The selected check reads any atomic event of the body. An end no edge
reaches still makes the backedge into the unlabelled head a rejection. -/
def farEnd : Body T := { ordinary with nodes := ordinary.nodes ++ [nd [.atomicEnd "z"] []] }

#guard !reenter.atomicsClosed
#guard !crossStatement.atomicsClosed
#guard !entryOpen.atomicsClosed
#guard !selfBegin.atomicsClosed
#guard !selfEnd.atomicsClosed
#guard closedSelfLoop.atomicsClosed
#guard openLoop.atomicsClosed
#guard farEnd.edgesFormed && !farEnd.atomicsClosed

/-! ## The same programs with the corrected callee are formed

With the backedge-only end removed, the realization judgment admits both
two-strand programs, so the closure check alone separates them. -/

def withCallee (L : Lowered) (callee : Body T) : Lowered := { L with prog := L.prog.set 2 callee }

def formedParts (L : Lowered) : List Bool :=
  [programNodesFormed statusCells L.pr L.prog, L.prog.all (·.edgesFormed),
   scopesClosed statusCells L.pr L.prog, resultsLandDead statusCells L.pr L.prog,
   rowsOnRefParams L.prog, L.prog.all (·.atomicsClosed), L.prog.all (·.atomicsFormed)]

#guard formedParts (withCallee (interference true) ordinary) == List.replicate 7 true
#guard formedParts (withCallee (interference false) ordinary) == List.replicate 7 true
#guard formedParts (outsideBlock true ordinary) == List.replicate 7 true
#guard formedParts (outsideBlock false ordinary) == List.replicate 7 true
#guard [withCallee (interference true) ordinary, outsideBlock true ordinary].all fun L =>
  accepted statusCells L.pr L.prog && callsTyped statusCells L.prog && programFormed statusCells L.pr L.prog

/-! ## The holding a stack accounts for (`AtomicStackHolds`)

An executable reading of the statement `AtomicStackHolds` over every
interleaving: each stack's labels account for its strand's holding, a waiting
guard holds nothing, and no two strands hold one object. The fixtures'
lowering maps each point to itself (`nodeOf`). -/

def stackHoldingB (L : Lowered) (store : Store) : List (Frame Pt) → List ObjId → Bool
  | [], objects => objects.isEmpty
  | f :: rest, objects =>
    match L.prog[f.point.1]? with
    | none => false
    | some b =>
      if b.hasAtomic then
        match (b.opensOnEntry[f.point.2]?).bind id with
        | none => false
        | some none => stackHoldingB L store rest objects
        | some (some x) =>
          let named := (b.statementBinders x).map (boundState store f.act)
          named.all (·.any fun q => objects.any fun o => q == ⟨.state o, []⟩) &&
            objects.all (fun o => named.contains (some ⟨.state o, []⟩)) && stackHoldingB L store rest []
      else stackHoldingB L store rest objects

def stackHoldsAt (L : Lowered) (m : Machine Pt) : Bool :=
  m.ended.isSome || m.strands.all fun st =>
    stackHoldingB L m.store st.frames st.holding &&
      (match st.mode with
       | .atomic .. => st.holding.isEmpty
       | _ => true) &&
      m.strands.all fun other => other.id == st.id || st.holding.all fun o => !other.holding.contains o

def stackHoldsEverywhere (L : Lowered) : Bool :=
  walk L env (stackHoldsAt L) (fun _ _ => ()) (fun _ _ => true) 60 () (Machine.start L)

#guard stackHoldsEverywhere (outsideBlock true ordinary)
#guard stackHoldsEverywhere (outsideBlock false ordinary)
#guard stackHoldsEverywhere (withCallee (interference true) ordinary)
#guard [firstAtomic, statementInLoop, branchAndLoopInBlock].all stackHoldsEverywhere
-- The reading fails on the counterexample the closure check now refuses.
#guard !stackHoldsEverywhere (interference true)
-- It is not vacuous: while the callee runs inside the caller's statement,
-- the caller's open frame accounts for the held object and for no other.
#guard (let L := outsideBlock true ordinary
        (untilPoint L (2, 1) 18 (Machine.start L)).any fun m =>
          (m.strand? []).any fun st =>
            st.holding == [([], 0)] && stackHoldingB L m.store st.frames st.holding &&
              !stackHoldingB L m.store st.frames [] && !stackHoldingB L m.store st.frames [([0], 0)])

end OwnFixture.ScopeExitResearch
