import Fixtures.FirstCase
import Fixtures.OwnershipAtomic
import Whitefoot.FirstCaseBodies

/-!
# The construct table's code of the first case against the realization

`RealizesProgram` (`Whitefoot/Realizes.lean`) is the relation chapter 7's
statements ask between a program's rows and its ownership bodies. Here the
rows are those the construct table gives for the first case
(`firstCaseCode`), and the bodies are `firstCaseBodies`. Each row of one
execution is judged at its node, each check of `stepRealizes` by itself, so
that a check that fails is named. The theorem over every execution is of the
model; what this file adds is the name of what fails, and the controls: the
same table under parameters that leave out an assignment's release, or that
take a copy result back by consuming it, fails at the points they change.
-/

namespace OwnFixture

open Kernel

/-- An aggregate holding a handle, at which a walk that ends every handle
found and the derived walk of a type that holds none differ. -/
def heldHandle : Owned := .agg false 0 (.full (.handle ([], 0)) .nil)

/-- What the rows of a source are judged against: bodies of chapter 7 with
the node of each point, the types' cells, the answers the bodies' questions
get, the value of each captured symbol at a frame, and a type that holds no
handle. -/
structure RowNodes (T : Type := String) where
  cells : TypeCells T
  prog : OwnProgram T
  nodeOf : NodeMap SourcePt T
  answers : Nat → Nat → Query T → Bool
  values : Machine SourcePt → Frame SourcePt → Valuation
  plain : T

/-- The temporaries a node's consuming arms and destructurings fill with the
fields `..` covers, by event and field [OWN-13, PROV-7]. -/
def coverNames {T : Type} (evs : List (Ev T)) : List String :=
  evs.zipIdx.flatMap fun (e, k) => match e with
    | .select l _ _ cov | .destructure l _ cov => if l.consumes then cov.map (coverName k) else []
    | _ => []

/-- Whether a row's access is the write of a covered field that its node has
at the same ordinal: of that event's temporary for that field, whole, in the
activation of the row. -/
def coveredWrite {T : Type} (evs : List (Ev T)) (act : ActId) (x : Access) (want : Option (SAccess T)) : Bool :=
  match want with
  | some ⟨.write, [.path ⟨.binding y, []⟩], false, none, none⟩ =>
    (coverNames evs).contains y && x.kind == .write && x.place == Place.binding act y
  | _ => false

/-- What the row of `code` at the frame of strand `st` fails of its node: the
names of the checks, with the machine's own names the row accesses beside
chapter 7's own temporaries, an assignment's and those of covered fields
(`coveredWrite`). -/
def rowDifferences {T : Type} [DecidableEq T] (n : RowNodes T) (code : SourceCodeK)
    (m : Machine SourcePt) (st : Strand SourcePt) :
    List (String × List String) :=
  let prog := n.prog
  let nodeOf := n.nodeOf
  match st.mode, st.pending, st.frames with
  | .run, [], f :: rest =>
    match nodeOf f.point with
    | none => [(ptText f.point, ["no node"])]
    | some (fn, j) =>
      let v := n.values m f
      match nodeAt? n.cells prog n.answers fn j,
          execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
      | some (c, a, node), .ok store evs ctl =>
        let before := rowStoreBefore code m st f
        let accs := RowEvent.accesses evs
        let want := nodeAccesses (keyWidths v) c a node.evs
        let names := (accs.zipIdx.filterMap fun (x, n) => match x.place.root with
          | .binding _ y =>
            if machineName y && y != tempName "old" 0 && !coveredWrite node.evs f.act x want[n]? then some y else none
          | _ => none).eraseDups
        let walk := match ctl with
          | .create _ w _ _ _ => w heldHandle != releaseWalk n.cells n.plain heldHandle
          | _ => false
        let failed :=
          (if names.isEmpty then [] else [s!"machine names {names}"]) ++
          (if accs.length == want.length then [] else ["access count"]) ++
          (if accessesHeld c v m.store before (stackRootTy prog nodeOf st.frames) f.act evs want then []
            else ["accessesHeld"]) ++
          (if accessesMatch c.tc v m.store before f.act ctl.pendingDest accs want then [] else ["accessesMatch"]) ++
          (if controlMatches c fn prog nodeOf v a node.evs store f.act ctl then []
            else ["controlMatches"]) ++
          (if writesMatchSources (keyWidths v) c before accs a node.evs ctl then [] else ["writesMatchSources"]) ++
          (if walk then ["creation walk"] else [])
        let whole := stepRealizes n.cells v prog nodeOf n.answers fn j m.store f.act before (f :: rest)
          (.ok store evs ctl)
        let failed := if whole || !failed.isEmpty then failed else ["stepRealizes"]
        if failed.isEmpty then [] else [(ptText f.point, failed)]
      | none, _ => [(ptText f.point, [s!"node {j} is not reached"])]
      | _, .stuck why => [(ptText f.point, [s!"stuck, {why}"])]
  | _, _, _ => []

/-- The points of one execution of `code` whose rows fail a check, with the
checks. -/
def codeDifferences {T : Type} [DecidableEq T] (n : RowNodes T) (code : SourceCodeK) (env : Env) :
    List (String × List String) :=
  ((FirstCaseProbe.picked code env 2000 (Machine.start code)).flatMap fun m =>
    if m.ended.isSome then [] else m.strands.flatMap (rowDifferences n code m)).eraseDups

/-- The points of the first case's code under `prm` that fail. -/
def firstCaseDifferences (prm : RowParams) : List (String × List String) :=
  codeDifferences { cells := firstCaseCells, prog := firstCaseBodies, nodeOf := firstCaseNodeOf,
                    answers := firstCaseNoFacts, values := fun _ _ => firstCaseValues, plain := "u64" }
    { source := firstCaseSource, params := prm } firstCaseEnv

-- The table's code of the first case realizes the bodies at each step.
#eval expectEq "the first case's rows against their nodes" (firstCaseDifferences firstCaseParams) []

-- Each point the execution arrives at has a node, so no row goes unjudged.
#guard (FirstCaseProbe.mainPoints ++ FirstCaseProbe.childPoints).all fun p => (firstCaseNodeOf p).isSome

-- An assignment that overwrites its target without the release of the value
-- the target held fails its node, at each of the three assignments, the
-- counted binder's update among them [WIN-4].
#eval expectEq "an assignment with no release" ((firstCaseDifferences
    { firstCaseParams with displaced := fun _ _ _ => some .vacant }).map (·.1))
  ["main [1, 0, 2, 0, 0] 0", "wait_until_set [0, 0, 0] 0", "main [1] 3"]

-- A return that consumes the copy value it held fails its node: a value whose
-- type has copy is read [OWN-16].
#eval expectEq "a copy result consumed at the return" ((firstCaseDifferences
    { firstCaseParams with copyResult := fun _ _ => some false }).map (·.1))
  ["wait_until_set [1] 4", "main [2] 4"]

end OwnFixture
