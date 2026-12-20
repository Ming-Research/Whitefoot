import Fixtures.OwnershipAtomicRealizes

/-!
# Scope exit and the state of an atomic statement (#1071)

Probes of the hypotheses of ScopeExitStepAgrees on the executable model.
No constant, patch, symbol assignment or positive proof answer is supplied.
The complete walk tests realization separately from agreement at the chosen
step. In particular it does not discard executions that have a frame finding.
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
      targetsShared tc Sym.own m.store (stackRootTy L.prog (fun p => some p) st.frames m.store)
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

def realized (tc : TypeCells T) (L : Lowered) : Bool :=
  walk L env (fun m => envFree L m && m.record &&
    realizedAt L tc L.prog L.pr (fun p => some p) Sym.own
      (fun fn b => (analyzeBody tc (L.pr fn) b).pass.ins) m)
    (fun _ _ => ()) (fun _ _ => true) 40 () (Machine.start L)

/-! ## A store to the whole state -/

def storeState (v : Owned) : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("x", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "x" (B "h") []] [2],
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
              (L.prog[0]?).any fun b => heldFits cells n.store [] b "x" h == ok

#guard statics cells (storeState (u 1)) && realized cells (storeState (u 1))
#guard storeResult (u 1) true
#guard statics cells (storeState (strct []))
#guard realized cells (storeState (strct []))
#guard storeResult (strct []) false

/-! ## A callee enters an end solely by a backedge -/

/-- The shared state is a struct with a field so that a write to the whole
state is to a proper prefix of a held reference. All layout and release
cells keep their fixture definitions. -/
def statusCells : TypeCells T :=
  { cells with state := fun t => if t == "Shared" then some "Status" else cells.state t }

def skippedEnd : Body T :=
  { locals := [("z", "Status", .ref)], nodes := [
      nd [] [3],
      nd [.atomicEnd "z"] [2],
      nd [.scopeExit [["z"]]] [4],
      nd [] [] (some 1),
      nd [.ret none none] []] }

def writer (whole : Bool) : Body T :=
  { params := [("c", "Shared", .own)], locals := [("w", "Status", .ref)], result := some "unit",
    nodes := [
      nd [.atomicBegin "w" (B "c") []] [1],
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
      nd [.atomicBegin "x" (B "h") []] [3],
      nd [.formRef "r" (via "x" [.field 0])] [4],
      nd [.call 2 [] [] none false] [5],
      nd [.start 1 [mv (B "g")] none] [6],
      nd [.join] [7],
      nd [.atomicEnd "x"] [8],
      nd [.scopeExit [["x"]]] [9],
      nd [.scopeExit [["r", "h", "g"]]] [10],
      nd [retStatus 0] []] },
  writer whole, skippedEnd] }

def parentRef : Root := .binding ([], 0) "r"

def beforeEnd (m : Machine Pt) : Bool :=
  (m.strand? []).any fun st => st.holding == [([], 0)] &&
    st.frames.head?.any fun f => f.point == (2, 1)

def endDropsHolding (L : Lowered) : Bool :=
  (atStep L (List.replicate 8 [])).any fun m =>
    beforeEnd m && source statusCells L m && (stepBy L env m []).any fun n =>
      (n.strand? []).any fun st => st.holding.isEmpty && source statusCells L n &&
        refValid n.trace parentRef

def otherStep (whole : Bool) : Bool :=
  let L := interference whole
  (atStep L (List.replicate 13 [] ++ [[0], [0]])).any fun m =>
    source statusCells L m && exits L m [0] (1, 1) && refValid m.trace parentRef &&
      ((m.strand? []).any fun st => st.holding.isEmpty) &&
      ((m.strand? [0]).any fun st => st.holding == [([], 0)]) &&
      (stepBy L env m [0]).any fun n =>
        n.record && n.ended.isNone && n.store.root? (.state ([], 0)) == some (.owned (status 1)) &&
          ((n.strand? [0]).any (agrees statusCells L n)) &&
          ((n.strand? []).any fun st => agrees statusCells L n st == !whole) &&
          refValid n.trace parentRef == !whole

#guard skippedEnd.opensOnEntry[1]? == some none
#guard skippedEnd.atomicsClosed && skippedEnd.atomicsFormed
#guard statics statusCells (interference true)
#guard realized statusCells (interference true)
#guard endDropsHolding (interference true)
#guard otherStep true
#guard statics statusCells (interference false) && realized statusCells (interference false)
#guard otherStep false

end OwnFixture.ScopeExitResearch
