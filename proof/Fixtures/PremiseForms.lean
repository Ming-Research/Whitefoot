import Fixtures.OverlapCaseTrees
import Fixtures.MemberSteps

/-!
# The forms of part L12's per-machine premises, on the case and on controls

`Whitefoot/PremiseForms.lean` decides each per-machine premise of part L12's
statements at one machine, and the kernel walks the first case of automatic
overlap with all of them (`Whitefoot/OverlapCasePremisesWalk.lean`). The
first `#guard`s run the same test at every machine of the case's executions
under both choices, as the walks do, and show that with views whose places
stand for nothing it fails. Each later `#guard` pair shows one form false
where its premise fails, on a script of `Fixtures/Concurrency.lean`,
`Fixtures/Examples.lean` or `Fixtures/MemberSteps.lean` or on a machine of
the case changed for it, and true where it holds; the forms made exact show
an instance the earlier, approximate form passed.
-/

namespace PremiseFormsControls

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.MemberSteps OverlapCaseTrees

/-! ## The case -/

#guard (machinesOf overlapCaseCode {}).all (overlapCasePremisesNode {})
#guard (machinesOf overlapCaseCode overlapTaken).all (overlapCasePremisesNode overlapTaken)
#guard !(machinesOf overlapCaseCode overlapTaken).all
  (premisesAt overlapCaseCode overlapCaseCode.judges noPlaces overlapTaken ([], 0))

/-! ## The forms new for the case -/

-- `rootChoosesAt`: a member of the outer site reaches the inner one.
#guard !(machinesOf nestedAccumulation takeAll).all (rootChoosesAt nestedAccumulation ([], 0))
-- `readsNoInput`: each member's row ends with a host call completing at once.
#guard !(machinesOf twoHosts {}).all (readsNoInput twoHosts)
-- `noCellsAt`: the site lists two cells.
#guard !(machinesOf reduction takeAll).all (noCellsAt reduction)
-- `soloRowsAt`: the first member's row is not defined, alone or not.
#guard !(machinesOf stuckMember takeAll).all (soloRowsAt stuckMember takeAll.unordered)
-- `resourcesB`: the execution creates objects whose handles its bindings hold.
#guard !(machinesOf closeInStatement {}).all resourcesB
-- `ordersWithin`: the case's end is a host effect and an end.
#guard !(machinesOf overlapCaseCode {}).all (ordersWithin 0 0 0)

/-- A row that writes a copy's name: defined, and not defined once its
operands are checked against the copies' names. -/
def writesCopy : Script := ⟨[[fun a => .write (copyPlace a 0) (.owned (u8 1)) (.finish (.ret []))]]⟩

/-- The same row writing a binding that is no copy's. -/
def writesOwn : Script := ⟨[[fun a => .write (v a "A") (.owned (u8 1)) (.finish (.ret []))]]⟩

-- `copyNamesAt`
#guard !copyNamesAt writesCopy (Machine.start writesCopy)
#guard copyNamesAt writesOwn (Machine.start writesOwn)

/-- A machine with one more taken member of the case's site, `[7]`, that no
strand runs. -/
def withLostMember (m : Machine SourcePt) : Machine SourcePt :=
  { m with members := m.members ++ [([7], { origin := [], site := 0, index := 2, taken := true })] }

-- `doneOrInnerStepB`: at an end of the case, every member is done and no
-- strand has a step; with a taken member no strand runs, neither holds.
#guard (machinesOf overlapCaseCode overlapTaken).any fun m =>
  m.ended.isSome && doneOrInnerStepB overlapCaseCode overlapTaken.unordered m &&
    !doneOrInnerStepB overlapCaseCode overlapTaken.unordered (withLostMember m)

/-- The machine with each strand owing `x` next. -/
def owing (x : Pending) (m : Machine SourcePt) : Machine SourcePt :=
  { m with strands := m.strands.map fun st => { st with pending := x :: st.pending } }

-- With a step owed that an ended execution does not take, it does not hold.
#guard (machinesOf overlapCaseCode overlapTaken).any fun m =>
  m.ended.isSome && !doneOrInnerStepB overlapCaseCode overlapTaken.unordered (owing (.drop ([], 0)) m)

-- `resourcesB`: the release of the value an assignment displaced passes, and
-- fails with a walk that lists a handle the value does not hold.
#guard (machinesOf overlapCaseCode overlapTaken).any fun m =>
  m.strands.any fun st =>
    match st.pending with
    | .release p walk :: _ =>
      (m.store.get? p).isSome && resourcesB m && resourcesB (owing (.release p walk) m) &&
        !resourcesB (owing (.release p fun _ => [([], 0)]) m)
    | _ => false

/-! ## The forms made exact -/

/-- A store that lists the root activation's binding `r` twice: first
holding a number, then a reference to `A[0]` of another activation. -/
def listedTwice : Store :=
  { roots := [(.binding ([], 0) "r", .owned (u8 0)), (.binding ([], 0) "r", .ref (at' ([], 1) "A" 0))] }

/-- The same store with only the reference. -/
def listedOnce : Store := { roots := [(.binding ([], 0) "r", .ref (at' ([], 1) "A" 0))] }

-- `localB` reads a binding as the store does, by its first entry: the
-- reference listed second is not what `r` holds, so `A[0]` is not local.
-- The earlier form read every entry and passed the first store.
#guard !localB [listedTwice] ([], 0) [] (at' ([], 1) "A" 0)
#guard localB [listedOnce] ([], 0) [] (at' ([], 1) "A" 0)

/-- A machine whose binding `h` holds the handle of object `([], 3)`. -/
def holdsHandle : Machine Pt :=
  { Machine.start writesOwn with store := { roots := [(.binding ([], 0) "h", .owned (.handle ([], 3)))] } }

-- `readFound`: a read marked to update its target gives no handle; the
-- earlier form took every read with no claim.
#guard readFound holdsHandle [] { kind := .read, place := v ([], 0) "h" } == [([], 3)]
#guard readFound holdsHandle [] { kind := .read, place := v ([], 0) "h", updateTarget := true } == []

/-- `launch n`'s site with view `sv` and the scripts' places. -/
def siteChecksOf (sv : SiteView Path') (c : Script) : Bool :=
  siteChecks (fun _ _ _ _ => true) pathJudges { view := fun _ _ => sv, place := fun _ _ _ q => rootPlace q } c
    (Machine.start c)

-- `siteChecks` asks of every cell a use names, not only of the first few
-- beyond the listed ones: a view that marks cell 4, at a site that lists
-- none, accumulates a cell the code does not list.
#guard !siteChecksOf (.run [{ accesses := [{ use := .markWrite 4 "1" true, place := none }] },
  { accesses := [] }]) (launch 2)
#guard siteChecksOf (.run [{ accesses := [{ use := .read, place := none }] }, { accesses := [] }]) (launch 2)

/-- `n` members at a site that lists the cell `C`, marked. -/
def launchCell (n : Nat) : Script := ⟨[
  [fun a => .finish (.overlap (List.replicate n ((1, 0), [])) [{ cell := v a "C", family := .mark (u8 1) }] (0, 1)),
   fun _ => .finish (.ret [])],
  [fun _ => .finish (.ret [])]
]⟩

/-- Nine members, the last of which marks cell 0 at the place `[q]` stands
for. -/
def ninthMarks (q : String) : SiteView Path' :=
  .run (List.replicate 8 { accesses := [] } ++ [{ accesses := [{ use := .markWrite 0 "1" true, place := some [q] }] }])

-- `siteChecks` asks of every member of a run, not only of the first eight:
-- the ninth marks `D` for the listed cell `C`.
#guard !siteChecksOf (ninthMarks "D") (launchCell 9)
#guard siteChecksOf (ninthMarks "C") (launchCell 9)

/-! ## The host's termination

The host may terminate the case while a member runs [HOST-2]. Under the
choice that declines the site and a host that terminates after no host
effect with status 7, some execution the host ends has a frame of a member
that has not returned, so `OverlapCaseInOrderFinals` takes an execution the
host did not terminate. The ended machine takes no step (`endedTakesNoStep`),
so it is final. -/

/-- The choice that declines the site, the host terminating after no host
effect with status 7. -/
def hostEndsInOrder : Env :=
  ({ inputs := { termination := some (0, .owned (exitStatusValue 7)) } } : Env).inOrder

#guard anyWithin overlapCaseCode hostEndsInOrder.unordered
  (fun m => OverlapCaseProbe.endedByHost7 m && !membersReturnedB m) 20 (Machine.start overlapCaseCode)

end PremiseFormsControls
