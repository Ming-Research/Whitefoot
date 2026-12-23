import Fixtures.OwnershipAtomic

/-!
# The construct table's code of the first case against the realization

`RealizesProgram` (`Whitefoot/Realizes.lean`) is the relation chapter 7's
statements ask between a program's rows and its ownership body. Here the
rows are those the construct table gives for the first case
(`firstCaseCode`), and the body is its transcription (`firstMain`,
`firstWait`). Each row of one execution is judged at its node, each check of
`stepRealizes` by itself, so that a check that fails is named.
-/

namespace OwnFixture

open Kernel

/-- The node of the transcription each point of the construct table's code
stands for. -/
def tableNodes : List (SourcePt × (Nat × Nat)) :=
  let m := fun (pos : List Nat) (phase : Nat) => FirstCaseProbe.sp "main" pos phase
  let w := fun (pos : List Nat) (phase : Nat) => FirstCaseProbe.sp "wait_until_set" pos phase
  [(m [0] 0, (0, 0)), (m [1] 0, (0, 1)), (m [1] 2, (0, 2)), (m [1, 0, 0] 0, (0, 3)), (m [1, 0, 1] 0, (0, 4)),
   (m [1, 0, 2] 0, (0, 5)), (m [1, 0, 2, 0, 0] 0, (0, 6)), (m [1, 0, 2] 7, (0, 7)), (m [1, 0, 2] 8, (0, 8)),
   (m [1, 0, 1] 5, (0, 9)), (m [1, 0, 1] 6, (0, 10)), (m [1] 3, (0, 10)), (m [2] 0, (0, 11)),
   (m [2] 4, (0, 12)), (w [0] 0, (1, 0)), (w [0, 0, 0] 0, (1, 1)), (w [0] 7, (1, 2)), (w [0] 8, (1, 3)),
   (w [1] 0, (1, 4)), (w [1] 4, (1, 5))]

/-- `tableNodes` as the map the relation takes. -/
def tableNodeOf (p : SourcePt) : Option (Nat × Nat) := (tableNodes.find? (·.1 == p)).map (·.2)

/-- An access, for a message. -/
def accessText (a : Access) : String :=
  let kind := match a.kind with
    | .read => "read"
    | .write => "write"
    | .consume => "consume"
  let root := match a.place.root with
    | .binding _ x => x
    | .state _ => "the state"
    | _ => "another root"
  s!"{kind} {root}"

/-- What the row at the frame of strand `st` fails of its node: the names of
the checks, and the accesses of the row and of the node. -/
def rowDifferences (m : Machine SourcePt) (st : Strand SourcePt) : List String :=
  let prog := firstAtomic.prog
  match st.mode, st.pending, st.frames with
  | .run, [], f :: rest =>
    match tableNodeOf f.point with
    | none => [s!"{ptText f.point}: no node"]
    | some (fn, j) =>
      match nodeAt? cells prog noFacts fn j,
          execRow st.reach (Code.rowAt firstCaseCode f.point f.act) m.store [] with
      | some (c, a, node), .ok store evs ctl =>
        let before := rowStoreBefore firstCaseCode m st f
        let v : Valuation := fun _ => 0
        let accs := RowEvent.accesses evs
        let want := nodeAccesses c a node.evs
        let names := (accs.filterMap fun x => match x.place.root with
          | .binding _ y => if machineName y then some y else none
          | _ => none).eraseDups
        let walk := match ctl with
          | .create _ w _ _ _ => w (.handle ([], 0)) != releaseWalk cells "u64" (.handle ([], 0))
          | _ => false
        let failed :=
          (if names.isEmpty then [] else [s!"machine names {names}"]) ++
          (if accs.length == want.length then [] else ["access count"]) ++
          (if accessesHeld c v m.store before (stackRootTy prog tableNodeOf st.frames) f.act evs want then []
            else ["accessesHeld"]) ++
          (if accessesMatch c.tc v m.store before f.act ctl.pendingDest accs want then [] else ["accessesMatch"]) ++
          (if controlMatches c fn prog tableNodeOf v a node.evs store f.act ctl then []
            else [s!"controlMatches ({ctlText ctl})"]) ++
          (if writesMatchSources c before accs a node.evs ctl then [] else ["writesMatchSources"]) ++
          (if walk then ["creation walk"] else [])
        let whole := stepRealizes cells v prog tableNodeOf noFacts fn j m.store f.act before (f :: rest)
          (.ok store evs ctl)
        let failed := if whole || !failed.isEmpty then failed else ["another check of stepRealizes"]
        if failed.isEmpty then []
        else [s!"{ptText f.point}: {failed}; the row {accs.map accessText}; the node {want.length} accesses"]
      | none, _ => [s!"{ptText f.point}: node {j} is not reached"]
      | _, .stuck why => [s!"{ptText f.point}: stuck, {why}"]
  | _, _, _ => []

/-- The differences of the first case's execution. -/
def firstCaseDifferences : List String :=
  (FirstCaseProbe.firstMachines.flatMap fun m =>
    if m.ended.isSome then [] else m.strands.flatMap (rowDifferences m)).eraseDups

#eval expectNone "the first case's rows against their nodes" firstCaseDifferences

end OwnFixture
