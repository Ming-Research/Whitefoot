import Fixtures.OverlapCaseTrees

/-!
# Probe for item #1259: the per-machine premises walked by the kernel

A temporary probe before the proofs: whether the kernel walks every
interleaving of the first case of automatic overlap, under the choice that
overlaps nothing and the one that takes its site, with every per-machine
premise's form as the test at each machine, and at what cost. The member
solo checks are tests of each machine, with no nested walk: a member's run
alone passes only machines the walk visits.
-/

namespace OverlapCaseTrees

open Kernel Probe.ConcurrencyPremises Probe.ConcurrencyLemmas

variable {C P : Type} [Code C P] [BEq P]

/-- Each running strand's row whose execution is defined is defined alike
with its operands checked against the copies' names. -/
def copyNamesAt (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .stuck _ => true
      | .ok _ _ _ =>
        match execRow st.reach (Code.rowAt c f.point f.act).checkCopyNames m.store [] with
        | .ok _ _ _ => true
        | .stuck _ => false
    | _, _, _ => true

/-- No site a running strand reaches lists a cell. -/
def noCellsAt (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ (.overlap _ cells _) => cells.isEmpty
      | _ => true
    | _, _, _ => true

/-- Each taken member whose obligations were proved passes the solo row
checks. -/
def soloAt (c : C) (e : Env) (m : Machine P) : Bool :=
  m.members.all fun (y, k) =>
    !k.taken ||
      overlapCaseCode.judges.obligations ((caseSites.view k.origin k.site).member k.index) != .proved ||
      (m.strand? y).all (soloLocations c e m)

/-- No frame of any strand executes for a member. -/
def membersReturnedB (m : Machine P) : Bool :=
  m.strands.all fun st => st.frames.all fun f => m.members.all fun (y, _) => !y.isPrefixOf f.origin

/-- Some strand has a step whose effects are all inner. -/
def innerStepB (c : C) (e : Env) (m : Machine P) : Bool :=
  m.strands.any fun st =>
    match stepStrand c e m st.id with
    | .next _ effs => effs.all (· == .inner)
    | _ => false

/-- The members are done, or some strand has a step no order can block. -/
def doneOrInnerStepB (returned : Bool) (c : C) (e : Env) (m : Machine P) : Bool :=
  (membersCompleteTest m && (!returned || membersReturnedB m)) || innerStepB c e m

/-- The counts of ordered effects that orders naming the one end cover. -/
def ordersCountB (m : Machine P) : Bool :=
  m.shared == 0 && decide (m.hostDone ≤ 1) && decide (m.ends ≤ 1) && m.objects.isEmpty

/-- No stored handle and no pending step. -/
def resourcesB (m : Machine P) : Bool :=
  m.store.roots.all (·.2.handleList.isEmpty) && m.strands.all (·.pending.isEmpty)

/-- Every per-machine form at one machine of the case under `e₀`. -/
def premisesAt (returned : Bool) (e₀ : Env) (m : Machine SourcePt) : Bool :=
  checkedAt overlapCaseCode e₀ ([], 0) m &&
    sitesAtChoice e₀.unordered overlapCaseCode.judges caseSites overlapCaseCode m &&
    rowsStayLocalAt overlapCaseCode e₀.unordered m && handlesCountedAt m &&
    noCellsAt overlapCaseCode m && coveredInB caseSites m && copyNamesAt overlapCaseCode m &&
    soloAt overlapCaseCode e₀.unordered m &&
    doneOrInnerStepB returned overlapCaseCode e₀.unordered m && ordersCountB m && resourcesB m

#guard (machinesOf overlapCaseCode overlapTaken).all (premisesAt false overlapTaken)
#guard (machinesOf overlapCaseCode {}).all (premisesAt true {})

theorem probe_premises_taken :
    walk overlapCaseCode overlapTaken.unordered (premisesAt false overlapTaken)
      (fun _ _ => ()) (fun _ _ => true) 20 () (Machine.start overlapCaseCode) = true := by
  decide +kernel

theorem probe_premises_inOrder :
    walk overlapCaseCode ({} : Env).unordered (premisesAt true {})
      (fun _ _ => ()) (fun _ _ => true) 20 () (Machine.start overlapCaseCode) = true := by
  decide +kernel

end OverlapCaseTrees
