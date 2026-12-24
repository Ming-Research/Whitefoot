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

/-- What the row of `code` at the frame of strand `st` fails of its node: the
names of the checks, with the machine's own names the row accesses beside
chapter 7's own temporary of an assignment. -/
def rowDifferences (code : SourceCodeK) (m : Machine SourcePt) (st : Strand SourcePt) :
    List (String × List String) :=
  let prog := firstCaseBodies
  let nodeOf := firstCaseNodeOf
  let v := firstCaseValues
  match st.mode, st.pending, st.frames with
  | .run, [], f :: rest =>
    match nodeOf f.point with
    | none => [(ptText f.point, ["no node"])]
    | some (fn, j) =>
      match nodeAt? firstCaseCells prog firstCaseNoFacts fn j,
          execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
      | some (c, a, node), .ok store evs ctl =>
        let before := rowStoreBefore code m st f
        let accs := RowEvent.accesses evs
        let want := nodeAccesses c a node.evs
        let names := (accs.filterMap fun x => match x.place.root with
          | .binding _ y => if machineName y && y != tempName "old" 0 then some y else none
          | _ => none).eraseDups
        let walk := match ctl with
          | .create _ w _ _ _ => w heldHandle != releaseWalk firstCaseCells "u64" heldHandle
          | _ => false
        let failed :=
          (if names.isEmpty then [] else [s!"machine names {names}"]) ++
          (if accs.length == want.length then [] else ["access count"]) ++
          (if accessesHeld c v m.store before (stackRootTy prog nodeOf st.frames) f.act evs want then []
            else ["accessesHeld"]) ++
          (if accessesMatch c.tc v m.store before f.act ctl.pendingDest accs want then [] else ["accessesMatch"]) ++
          (if controlMatches c fn prog nodeOf v a node.evs store f.act ctl then []
            else ["controlMatches"]) ++
          (if writesMatchSources c before accs a node.evs ctl then [] else ["writesMatchSources"]) ++
          (if walk then ["creation walk"] else [])
        let whole := stepRealizes firstCaseCells v prog nodeOf firstCaseNoFacts fn j m.store f.act before (f :: rest)
          (.ok store evs ctl)
        let failed := if whole || !failed.isEmpty then failed else ["stepRealizes"]
        if failed.isEmpty then [] else [(ptText f.point, failed)]
      | none, _ => [(ptText f.point, [s!"node {j} is not reached"])]
      | _, .stuck why => [(ptText f.point, [s!"stuck, {why}"])]
  | _, _, _ => []

/-- The points of one execution of the first case's code under `prm` whose
rows fail a check, with the checks. -/
def firstCaseDifferences (prm : RowParams) : List (String × List String) :=
  let code : SourceCodeK := { source := firstCaseSource, params := prm }
  ((FirstCaseProbe.picked code firstCaseEnv 2000 (Machine.start code)).flatMap fun m =>
    if m.ended.isSome then [] else m.strands.flatMap (rowDifferences code m)).eraseDups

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
